//! Trace settled diagnostic claims through calls for which every target faults.
use super::super::body::CallSiteId;
use super::super::semantic::{CallSiteKey, CallVerdicts, Refusal, SelectedCallee};
use super::RootId;
use super::{ActivationKey, FactKey, Job, World};
use crate::diag::Diagnostic;
use crate::fast_hash::{HashMap, HashSet};

type Evidence<'a> = (&'a Job, &'a Diagnostic);

#[derive(Default)]
struct HeldClaims<'a> {
    direct: HashMap<&'a ActivationKey, Vec<Evidence<'a>>>,
    calls: HashMap<(&'a ActivationKey, CallSiteId), (&'a Job, &'a CallVerdicts)>,
    roots: HashSet<RootId>,
}

impl World {
    fn held_claims(&self, root: Option<RootId>) -> HeldClaims<'_> {
        let mut held = HeldClaims::default();
        for (job, claims) in &self.held_refusals {
            let Job::AnalyzeActivation(key) = job else {
                continue;
            };
            if root.is_some_and(|root| root != key.root) {
                continue;
            }
            held.roots.insert(key.root);
            for claim in claims {
                match claim {
                    Refusal::Body(diagnostic) => held.direct.entry(key).or_default().push((job, diagnostic)),
                    Refusal::Call { site, verdicts } => {
                        held.calls.insert((key, *site), (job, verdicts));
                    }
                }
            }
        }

        held
    }

    pub(super) fn proven_refusals(
        &self,
        root: Option<RootId>,
        any: super::Ty,
        warnings: &mut Vec<Diagnostic>,
    ) -> Vec<Evidence<'_>> {
        if self.held_refusals.is_empty() {
            return Vec::new();
        }
        let HeldClaims {
            mut direct,
            calls,
            roots,
        } = self.held_claims(root);
        let mut doomed: HashSet<_> = direct.keys().copied().collect();
        let mut pending: Vec<_> = doomed.iter().copied().collect();
        let mut sites = Vec::new();
        let mut callers: HashMap<&ActivationKey, Vec<usize>> = HashMap::default();
        let mut reasons: HashMap<&ActivationKey, Vec<usize>> = HashMap::default();
        for (key, summary) in self.callsites.resolved_sites() {
            if !roots.contains(&key.activation.root) || summary.targets.is_empty() {
                continue;
            }
            let index = sites.len();
            let verdicts = calls.get(&(&key.activation, key.callsite));
            let mut site = CallProof {
                key,
                // A call that may answer without naming a target has one more
                // alternative than the targets it names, and that one never faults.
                remaining: summary.targets.len()
                    + verdicts.is_some_and(|(_, verdicts)| verdicts.answers_unnamed) as usize,
                children: Vec::new(),
                diagnostics: Vec::new(),
            };
            for target in &summary.targets {
                // A target chosen by narrowing the argument stays an
                // alternative: the site is never doomed through it and no
                // refusal flows along it.
                if target.narrowed {
                    continue;
                }
                let rejection = match target.callee {
                    SelectedCallee::Function(f) | SelectedCallee::ProviderBoundary(f) => verdicts
                        .and_then(|(job, verdicts)| Some((job, verdicts.rejection(f, target.activation.as_ref())?))),
                    SelectedCallee::Undefined(_) => {
                        site.remaining -= 1;
                        continue;
                    }
                };
                if let Some((job, rejections)) = rejection {
                    if let [rejection] = rejections
                        && summary.targets.len() == 1
                        && site.remaining == 1
                        && !rejection.refused.partial
                        && let Some(child) = &target.activation
                        && let Some(warning) = self.handled_failure(key, child, &rejection.refused.diagnostic, any)
                    {
                        warnings.push(warning);
                        continue;
                    }
                    site.remaining -= 1;
                    site.diagnostics
                        .extend(rejections.iter().map(|rejection| (*job, &rejection.refused.diagnostic)));
                } else if let Some(child) = &target.activation {
                    site.children.push(child);
                    callers.entry(child).or_default().push(index);
                }
            }
            if site.remaining == 0 && !site.diagnostics.is_empty() {
                direct.entry(&key.activation).or_default().append(&mut site.diagnostics);
                if doomed.insert(&key.activation) {
                    pending.push(&key.activation);
                }
            }
            sites.push(site);
        }
        // Each doomed child resolves one outstanding alternative in its callers.
        // A cycle alone supplies no evidence that any member faults.
        while let Some(child) = pending.pop() {
            for &index in callers.get(child).into_iter().flatten() {
                let site = &mut sites[index];
                site.remaining -= 1;
                if site.remaining == 0 {
                    let caller = &site.key.activation;
                    reasons.entry(caller).or_default().push(index);
                    if doomed.insert(caller) {
                        pending.push(caller);
                    }
                }
            }
        }

        for root in roots {
            pending.extend(
                self.work_graph
                    .output_keys(&Job::SeedRoot(root))
                    .filter_map(|out| match out.fact()? {
                        FactKey::Activation(key) if doomed.contains(key) => Some(key),
                        _ => None,
                    }),
            );
        }
        let mut proven = collect_diagnostics(pending, &direct, &sites, &reasons);
        proven.extend(calls.values().flat_map(|(job, verdicts)| {
            verdicts
                .partial_refusals()
                .map(move |refused| (*job, &refused.diagnostic))
        }));
        proven
    }
}

fn collect_diagnostics<'a>(
    mut pending: Vec<&'a ActivationKey>,
    direct: &HashMap<&'a ActivationKey, Vec<Evidence<'a>>>,
    sites: &[CallProof<'a>],
    reasons: &HashMap<&'a ActivationKey, Vec<usize>>,
) -> Vec<Evidence<'a>> {
    let mut visited = HashSet::default();
    let mut diagnostics = Vec::new();
    while let Some(key) = pending.pop() {
        if !visited.insert(key) {
            continue;
        }
        if let Some(claims) = direct.get(key) {
            diagnostics.extend_from_slice(claims);
        }
        for &index in reasons.get(key).into_iter().flatten() {
            diagnostics.extend_from_slice(&sites[index].diagnostics);
            pending.extend(sites[index].children.iter().copied());
        }
    }
    diagnostics
}

struct CallProof<'a> {
    key: &'a CallSiteKey,
    remaining: usize,
    children: Vec<&'a ActivationKey>,
    diagnostics: Vec<Evidence<'a>>,
}
