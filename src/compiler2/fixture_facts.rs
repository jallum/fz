//! Canonical compiler2 facts for fixtures2 compiler contracts.
//!
//! These facts are derived over a caller-supplied activation inventory (the
//! set of activations a root reaches) rather than old-world dump text. Callers
//! source that inventory from the product path — e.g.
//! `Compiler2::product_activation_inventory` — so runtime-demand/callable-flow
//! reached executables (escaped lambdas) are included. Stable fixture-facing
//! identity comes from source provenance: callsite spans and owner-relative
//! lambda provenance.

use crate::fast_hash::HashMap;

use crate::source::Span;

use super::body::{CallSiteId, LoweredBody, LoweredTail};
use super::identity::{ActivationKey, FunctionId, KeySlot, RootId};
use super::semantic::{CallSiteSummary, SelectedCallee};
use super::types::{ClosureSurfacePos, TypeVarId, decode_closure_surface_var};
use super::world::World;
use fz_engine::SemanticOrd;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CanonicalCallEdgeFact {
    pub caller: String,
    pub callsite: String,
    pub dispatch: String,
    pub targets: Vec<CanonicalCallTargetFact>,
    pub return_ty: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CanonicalCallTargetFact {
    pub target: String,
    pub input_types: Vec<String>,
    pub return_ty: String,
}

pub(crate) fn canonical_call_edge_facts(
    world: &World,
    root: RootId,
    inventory: &[ActivationKey],
) -> Vec<CanonicalCallEdgeFact> {
    let root_code = world.function_definition(world.root_function(root)).0.owner;
    let mut labels = HashMap::default();
    let mut activations = inventory.to_vec();
    activations.retain(|activation| world.function_definition(activation.function).0.owner == root_code);
    activations.sort_by(|left, right| activation_cmp(world, left, right, &mut labels));
    activations.dedup();

    let mut facts = Vec::new();
    for activation in activations {
        let Some(analysis) = world.activation_analysis(&activation) else {
            continue;
        };
        let callsite_kinds = callsite_kinds(&world.lowered_body(activation.function));
        let mut callsites = analysis.callsites.clone();
        callsites.sort_by_key(|callsite| (callsite.span().start, callsite.span().end, callsite.as_u32()));
        for callsite in callsites {
            let key = super::semantic::CallSiteKey {
                activation: activation.clone(),
                callsite,
            };
            let Some(summary) = world.callsite_summary(&key) else {
                continue;
            };
            facts.push(canonical_call_edge_fact(
                world,
                &activation,
                callsite,
                summary,
                callsite_kinds
                    .get(&callsite)
                    .copied()
                    .unwrap_or(CallsiteDispatchKind::Direct),
                &mut labels,
            ));
        }
    }
    facts
}

pub(crate) fn render_canonical_call_edge_snapshot(facts: &[CanonicalCallEdgeFact]) -> String {
    if facts.is_empty() {
        return "(no canonical call edges)\n".to_string();
    }
    let mut out = String::new();
    for fact in facts {
        out.push_str(&format!(
            "{} | {} | {} | {} => {}\n",
            fact.caller,
            fact.callsite,
            fact.dispatch,
            render_target_list(&fact.targets),
            fact.return_ty
        ));
    }
    out
}

fn canonical_call_edge_fact(
    world: &World,
    activation: &ActivationKey,
    callsite: super::body::CallSiteId,
    summary: &CallSiteSummary,
    dispatch_kind: CallsiteDispatchKind,
    labels: &mut HashMap<FunctionId, String>,
) -> CanonicalCallEdgeFact {
    let dispatch = dispatch_kind.as_str(summary);
    let mut targets = summary
        .targets
        .iter()
        .map(|target| CanonicalCallTargetFact {
            target: target_label(world, target.callee.clone(), labels),
            input_types: target
                .surface_inputs
                .iter()
                .map(|ty| stable_type_text(world, world.types().display(ty)))
                .collect(),
            return_ty: target
                .return_ty
                .map(|ty| stable_type_text(world, world.types().display(&ty)))
                .unwrap_or_else(|| "none".to_string()),
        })
        .collect::<Vec<_>>();
    targets.sort_by(|left, right| {
        (&left.target, &left.input_types, &left.return_ty).cmp(&(&right.target, &right.input_types, &right.return_ty))
    });
    CanonicalCallEdgeFact {
        caller: activation_label(world, activation, labels),
        callsite: span_label(callsite.span()),
        dispatch,
        targets,
        return_ty: summary
            .return_ty
            .map(|ty| stable_type_text(world, world.types().display(&ty)))
            .unwrap_or_else(|| "none".to_string()),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CallsiteDispatchKind {
    Direct,
    Closure,
}

impl CallsiteDispatchKind {
    fn as_str(self, summary: &CallSiteSummary) -> String {
        match self {
            Self::Closure => "closure".to_string(),
            Self::Direct if summary.targets.len() > 1 => "direct-multi".to_string(),
            Self::Direct
                if summary
                    .targets
                    .iter()
                    .any(|target| matches!(target.callee, SelectedCallee::ProviderBoundary(_))) =>
            {
                "provider".to_string()
            }
            Self::Direct => "direct".to_string(),
        }
    }
}

fn callsite_kinds(body: &LoweredBody) -> HashMap<CallSiteId, CallsiteDispatchKind> {
    let mut out = HashMap::default();
    let LoweredBody::Clauses { entries, .. } = body;

    for entry in entries {
        match entry.tail {
            LoweredTail::DirectCall { callsite, .. } => {
                out.insert(callsite, CallsiteDispatchKind::Direct);
            }
            LoweredTail::ClosureCall { callsite, .. } => {
                out.insert(callsite, CallsiteDispatchKind::Closure);
            }
            LoweredTail::Value { .. }
            | LoweredTail::If { .. }
            | LoweredTail::Dispatch { .. }
            | LoweredTail::Receive(_)
            | LoweredTail::Try { .. }
            | LoweredTail::Unreachable => {}
        }
    }
    out
}

fn activation_cmp(
    world: &World,
    left: &ActivationKey,
    right: &ActivationKey,
    labels: &mut HashMap<FunctionId, String>,
) -> std::cmp::Ordering {
    canonical_function_label(world, left.function, labels)
        .cmp(&canonical_function_label(world, right.function, labels))
        .then_with(|| left.semantic_cmp(right, world.types()))
}

fn activation_label(world: &World, activation: &ActivationKey, labels: &mut HashMap<FunctionId, String>) -> String {
    format!(
        "{}[{}]",
        canonical_function_label(world, activation.function, labels),
        (0..activation.input_len(world.types()))
            .map(|slot| match activation.slot(world.types(), slot) {
                KeySlot::Type(ty) => stable_type_text(world, world.types().display(&ty)),
                KeySlot::Supplied => "<cycle>".to_string(),
            })
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn target_label(world: &World, callee: SelectedCallee, labels: &mut HashMap<FunctionId, String>) -> String {
    match callee {
        SelectedCallee::Function(function) => canonical_function_label(world, function, labels),
        SelectedCallee::ProviderBoundary(function) => {
            format!("provider:{}", canonical_function_label(world, function, labels))
        }
        SelectedCallee::Undefined(undefined) => format!("undefined:{}/{}", undefined.function, undefined.arity),
    }
}

fn canonical_function_label(world: &World, function: FunctionId, labels: &mut HashMap<FunctionId, String>) -> String {
    if let Some(label) = labels.get(&function) {
        return label.clone();
    }
    let label = world.function_ref(function).label();
    labels.insert(function, label.clone());
    label
}

fn render_target_list(targets: &[CanonicalCallTargetFact]) -> String {
    targets
        .iter()
        .map(|target| {
            format!(
                "{}({}) => {}",
                target.target,
                target.input_types.join(", "),
                target.return_ty
            )
        })
        .collect::<Vec<_>>()
        .join(" || ")
}

fn span_label(span: Span) -> String {
    if span.is_dummy() {
        "<generated>".to_string()
    } else {
        format!("@{}-{}", span.start, span.end)
    }
}

/// Consume a `closure[...]` capture tag (balanced on `[`/`]`, since a
/// captured type can itself be a list and so nest further `[`/`]` pairs),
/// if one starts at the iterator's current position. A no-op (the iterator
/// is left untouched) if the tag isn't present.
fn drop_closure_capture_tag(chars: &mut std::iter::Peekable<std::str::Chars<'_>>) {
    const TAG: &str = "closure[";
    let mut probe = chars.clone();
    if !TAG.chars().all(|expected| probe.next() == Some(expected)) {
        return;
    }
    let mut depth = 1_u32;
    for ch in probe.by_ref() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
    }
    *chars = probe;
}

fn stable_type_text(world: &World, rendered: String) -> String {
    let mut out = String::with_capacity(rendered.len());
    let mut chars = rendered.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '#' && chars.peek().is_some_and(|next| next.is_ascii_digit()) {
            // Drop the volatile interned-id / closure-literal suffix (`…#14`,
            // or `…#14closure[captures]` when the literal is an env-carrying
            // closure — see `format_closure_lit_suffix` in
            // `compiler2::types::format`). Call-edge snapshots key on source
            // provenance (callsite spans, owner-relative lambda labels), not
            // on closure-literal identity, so the whole suffix is noise here.
            while chars.peek().is_some_and(|next| next.is_ascii_digit()) {
                let _ = chars.next();
            }
            drop_closure_capture_tag(&mut chars);
            continue;
        }
        if ch == 'α' && chars.peek().is_some_and(|next| next.is_ascii_digit()) {
            // Project a free var id onto its stable owner-relative label.
            let mut var_id = 0_u32;
            while let Some(digit) = chars.peek().and_then(|next| next.to_digit(10)) {
                var_id = var_id.saturating_mul(10).saturating_add(digit);
                let _ = chars.next();
            }
            out.push_str(&stable_var_label(world, var_id));
            continue;
        }
        out.push(ch);
    }
    out
}

/// Decode a bare free type-variable id (the `N` in a rendered `αN`) into a
/// STABLE, definition-order-independent label.
///
/// A closure-surface var packs `N = fn_id * 64 + position` (`closure_var_id`),
/// and `fn_id` is a registration-order counter — so the raw `αN` drifts
/// whenever an unrelated function is defined ahead of the owning lambda. This
/// projects the id back onto the owner's stable source provenance (the same
/// owner-relative coordinate the call-edge labels already use): `α4352` renders
/// as `main::lambda[@5-20]/1:a0`, and `:r` for the dedicated return slot, so a
/// snapshot survives id churn.
///
/// A free var whose decoded owner/position does not resolve to a real function
/// slot with a matching arity is not a closure-surface var we can attribute, so
/// it keeps the bare `αN`. (A future keying change that tags closure-surface
/// vars distinctly — as structural addresses already are — would remove that
/// residual ambiguity; this decoder is the seam such a change would refine.)
fn stable_var_label(world: &World, var_id: u32) -> String {
    let bare = || format!("α{var_id}");
    let Some((fn_id, position)) = decode_closure_surface_var(TypeVarId(var_id)) else {
        return bare();
    };
    let function = FunctionId::from_closure_target(fn_id);
    let Some(function_ref) = world.try_function_ref(function) else {
        return bare();
    };
    let arity = function_ref.arity;
    let slot = match position {
        ClosureSurfacePos::Ret => "r".to_string(),
        ClosureSurfacePos::Arg(pos) if (pos as usize) < arity => format!("a{pos}"),
        ClosureSurfacePos::Arg(_) => return bare(),
    };
    let label = canonical_function_label(world, function, &mut HashMap::default());
    format!("{label}:{slot}")
}

#[cfg(test)]
#[path = "fixture_facts_test.rs"]
mod fixture_facts_test;
