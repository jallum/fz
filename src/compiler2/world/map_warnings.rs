use super::super::backend_program::BackendProgram;
use super::{ActivationKey, Diagnostic, FactKey, HashSet, Job, ProductScope, World};

impl World {
    pub(crate) fn replace_map_warnings(&mut self, key: &ActivationKey, warnings: Vec<Diagnostic>) {
        if warnings.is_empty() {
            self.map_warnings.remove(key);
        } else {
            self.map_warnings.insert(key.clone(), warnings);
        }
    }

    pub(super) fn collect_map_warnings(
        &self,
        scope: Option<ProductScope>,
        program: Option<&BackendProgram>,
        out: &mut Vec<Diagnostic>,
    ) {
        let Some(program) = program else {
            return self.collect_warnings_from_calls(scope, out);
        };
        for (key, warnings) in &self.map_warnings {
            if program.contains_activation(key, self.types()) {
                out.extend_from_slice(warnings);
            }
        }
    }

    // A failed build or a semantic-only drive has no completed program inventory.
    fn collect_warnings_from_calls(&self, scope: Option<ProductScope>, out: &mut Vec<Diagnostic>) {
        let roots: HashSet<_> = self
            .map_warnings
            .keys()
            .map(|key| key.root)
            .filter(|root| !matches!(scope, Some(ProductScope::Root(requested)) if requested != *root))
            .collect();
        let mut pending = Vec::new();
        for root in roots {
            pending.extend(
                self.work_graph
                    .output_keys(&Job::SeedRoot(root))
                    .filter_map(|out| match out.fact()? {
                        FactKey::Activation(key) => Some(key),
                        _ => None,
                    }),
            );
        }
        let mut seen = HashSet::default();
        while let Some(key) = pending.pop() {
            if !seen.insert(key) {
                continue;
            }
            if let Some(warnings) = self.map_warnings.get(key) {
                out.extend_from_slice(warnings);
            }
            let Some(analysis) = self.activation_analysis(key) else {
                continue;
            };
            for &callsite in &analysis.callsites {
                let site = super::CallSiteKey {
                    activation: key.clone(),
                    callsite,
                };
                if let Some(targets) = self.callsite_targets(&site) {
                    pending.extend(targets.targets.iter().filter_map(|target| target.activation.as_ref()));
                }
            }
        }
    }
}
