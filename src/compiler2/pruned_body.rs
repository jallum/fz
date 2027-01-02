//! An executable's body with every clause and entry its analysis proved
//! unreachable removed.

use crate::compiler2::{EntryMap, FunctionId, ValueSet};
use crate::dispatch_matrix::SubjectId;
use crate::fast_hash::HashSet;

use super::body::{
    ControlEntryId, EntryPlan, LoweredBody, LoweredClause, LoweredEntry, LoweredStep, LoweredTail, SubjectPath,
    ValueId, plan_input_of, step_defined_values, step_used_values, tail_used_values,
};
use super::executable_facts::ExecutableFacts;

/// The body an artifact is made from: the clauses its executable can select
/// and the entries those run.
///
/// An entry keeps the id lowering gave it, so a tail, a capture's owner and a
/// transport position name an entry by one id before and after pruning. A
/// dropped entry is not in `entries`: nothing can read it, lower it or count it.
#[derive(Debug, Clone, PartialEq)]
pub struct PrunedBody {
    pub(crate) clauses: Vec<LoweredClause>,
    pub(crate) entries: EntryMap<LoweredEntry>,
    pub(crate) generated: Vec<FunctionId>,
    /// One past the largest value id the function's lowering allocated.
    value_count: usize,
    entry_plan: Option<EntryPlan>,
}

impl PrunedBody {
    #[cfg(test)]
    pub(crate) fn keeping_all(body: &LoweredBody) -> Self {
        let LoweredBody::Clauses { clauses, entries, .. } = body;
        let clauses = (0..clauses.len() as u32).collect::<Vec<_>>();
        let entries = (0..entries.len() as u32)
            .map(ControlEntryId::from_u32)
            .collect::<Vec<_>>();
        prune_lowered_body(body, &clauses, &entries)
    }

    pub(crate) fn value_count(&self) -> usize {
        self.value_count
    }

    /// The parameter of `clause` that its head reads `subject` out of, and the
    /// path to it.
    pub(crate) fn clause_subject_origin(
        &self,
        clause: &LoweredClause,
        subject: SubjectId,
    ) -> (ValueId, SubjectPath<'_>) {
        let plan = self
            .entry_plan
            .as_ref()
            .expect("a clause is fed by its function's entry plan")
            .plan();
        let (ordinal, path) = plan_input_of(plan, subject);
        (clause.params[ordinal], path)
    }

    /// Every value the body takes, holds, defines or reads.
    pub(crate) fn values(&self) -> ValueSet {
        let mut values = ValueSet::for_values(self.value_count);
        for clause in &self.clauses {
            values.extend(clause.params.iter().copied());
        }
        for entry in self.entries.values() {
            values.extend(entry.params.iter().copied());
            values.extend(entry.captures.iter().map(|capture| capture.value()));
            values.extend(entry.physical_captures.iter().copied());
            values.extend(entry.origin.input_value());
            for step in &entry.steps {
                values.extend(step_defined_values(step));
                step_used_values(step, |value| {
                    values.mark(value);
                });
                if let LoweredStep::List {
                    retention: Some(retention),
                    ..
                } = step
                {
                    values.mark(retention.source);
                }
            }
            let mut read = Vec::new();
            tail_used_values(&entry.tail, &mut read);
            values.extend(read);
        }
        values
    }
}

/// The executable's body with every clause and entry its analysis proved
/// unreachable removed. Every transport position an artifact asks for is a
/// position of this body.
pub(super) fn prune_executable_body(facts: &ExecutableFacts) -> PrunedBody {
    // An extern has no clauses or entries to prune: `analysis` may still
    // carry reachability evidence keyed to a body this executable does not
    // have, and clause ids from that evidence do not index into an empty body.
    let dispatch_outcomes = match facts.extern_wire() {
        Some(_) => &[][..],
        None => facts.analysis().entry_reachability.clauses(),
    };
    prune_lowered_body(facts.body(), dispatch_outcomes, facts.reached_entries())
}

/// Types `none` every input of an entry outside `reached` that has no type:
/// control never enters it, so nothing arrives there. An input it shares
/// with a reached entry, such as a capture, keeps the type it has there.
pub(crate) fn type_unreached_inputs(
    entries: &[LoweredEntry],
    reached: &[ControlEntryId],
    none: super::types::Ty,
    value_types: &mut crate::compiler2::ValueMap<super::types::Ty>,
) {
    let reached = reached.iter().copied().collect::<HashSet<_>>();
    let unreached = entries
        .iter()
        .enumerate()
        .filter(|(index, _)| !reached.contains(&ControlEntryId::from_u32(*index as u32)))
        .map(|(_, entry)| entry);
    for entry in unreached {
        let inputs = entry
            .params
            .iter()
            .copied()
            .chain(entry.captures.iter().map(|capture| capture.value()))
            .chain(entry.origin.input_value());
        for input in inputs {
            value_types.entry(input).or_insert(none);
        }
    }
}

/// Keeps the clauses `reachable_clauses` names, the entries `reached` names,
/// and every entry one of those still names without control arriving there.
fn prune_lowered_body(body: &LoweredBody, reachable_clauses: &[u32], reached: &[ControlEntryId]) -> PrunedBody {
    let LoweredBody::Clauses {
        clauses,
        entries,
        generated,
        entry_plan,
        value_count,
        ..
    } = body;
    let reached = reached.iter().copied().collect::<HashSet<_>>();
    let named = reached
        .iter()
        .flat_map(|id| named_entries(&entries[id.as_u32() as usize].tail, &reached))
        .collect::<HashSet<_>>();
    PrunedBody {
        clauses: reachable_clauses
            .iter()
            .map(|clause_id| clauses[*clause_id as usize].clone())
            .collect(),
        entries: entries
            .iter()
            .enumerate()
            .map(|(index, entry)| (ControlEntryId::from_u32(index as u32), entry))
            .filter(|(id, _)| reached.contains(id) || named.contains(id))
            .map(|(id, entry)| (id, specialize_entry(entry, reached.contains(&id))))
            .collect(),
        generated: generated.clone(),
        value_count: *value_count,
        entry_plan: entry_plan.clone(),
    }
}

/// The entries `tail` names: those it branches to, and the one it delivers to.
fn named_entries<'a>(
    tail: &'a LoweredTail,
    reached: &'a HashSet<ControlEntryId>,
) -> impl Iterator<Item = ControlEntryId> + 'a {
    assert!(
        !matches!(tail, LoweredTail::Dispatch { dispatch, .. } if dispatch.targets().any(|id| !reached.contains(&id))),
        "a dispatch names only entries its trimmed plan can reach: {tail:?}"
    );
    let delivered = match tail {
        LoweredTail::Value { dest, .. }
        | LoweredTail::DirectCall { dest, .. }
        | LoweredTail::ClosureCall { dest, .. } => dest.delivered(),
        LoweredTail::Receive(receive) => receive.dest.delivered(),
        LoweredTail::If { .. } | LoweredTail::Dispatch { .. } | LoweredTail::Try { .. } | LoweredTail::Unreachable => {
            None
        }
    };
    (0..).map_while(|index| tail.branch(index)).chain(delivered)
}

/// The steps and tail `entry` runs: its own when control reaches it, and
/// otherwise none and an unreachable tail, since nothing arrives there.
pub(crate) fn as_run(entry: &LoweredEntry, reached: bool) -> (&[LoweredStep], &LoweredTail) {
    const UNREACHED: &LoweredTail = &LoweredTail::Unreachable;
    if reached {
        (&entry.steps, &entry.tail)
    } else {
        (&[], UNREACHED)
    }
}

fn specialize_entry(entry: &LoweredEntry, is_reachable: bool) -> LoweredEntry {
    let (steps, tail) = as_run(entry, is_reachable);
    LoweredEntry {
        span: entry.span,
        origin: entry.origin.clone(),
        params: entry.params.clone(),
        captures: entry.captures.clone(),
        physical_captures: entry.physical_captures.clone(),
        physical_params: entry.physical_params.clone(),
        steps: steps.to_vec(),
        tail: tail.clone(),
    }
}

#[cfg(test)]
#[path = "pruned_body_test.rs"]
mod pruned_body_test;
