//! Which parameters of an executable it only reads.
//!
//! A parameter is borrowed when the specialized body does nothing with it but
//! look: a dispatch or guard test, an extern argument, or an argument handed to
//! a callee parameter that is itself borrowed. It is never returned, stored,
//! captured, used as an update base or passed to a closure call, except on a
//! path whose result is `none`: a raise, a dispatch's last resort or a call that
//! never returns hands control nowhere, so what it does with a parameter is not
//! an escape. A function head that binds a part of a parameter (`{a, _}`, `[h | t]`)
//! hands the body a value derived from it, which this module does not follow:
//! that parameter is not borrowed. A head that only tests a parameter, or binds
//! it whole, leaves it judged by its uses. Anything this module
//! cannot prove counts as not borrowed, and a parameter handed to a member of
//! its own recursive group is not borrowed: nothing here widens a cycle's
//! answer toward "borrowed".
//!
//! The answer is per executable, because the executable's key decides which
//! clauses the body keeps.

use super::super::artifact::{BorrowedParams, MaterializedExecutable};
use super::super::body::{
    ControlEntryId, LoweredBody, LoweredClause, LoweredEntry, LoweredStep, LoweredTail, SubjectOriginRoot,
    SubjectOwner, ValueId, ValueRole, outcome_argument_subjects, step_used_values, tail_used_values,
};
use super::super::identity::ExecutableKey;
use crate::fast_hash::HashMap;

/// The parameters of `materialized` that are only read. `callee_borrowed`
/// answers whether a callee's parameter is borrowed; a parameter handed to a
/// callee parameter it refuses is not borrowed.
pub(crate) fn borrowed_params(
    materialized: &MaterializedExecutable,
    callee_borrowed: impl Fn(&ExecutableKey, usize) -> bool,
) -> BorrowedParams {
    let Some(uses) = param_uses(materialized) else {
        return BorrowedParams::ALL;
    };
    uses.iter()
        .enumerate()
        .filter(|(_, usage)| match usage {
            ParamUse::Escapes => false,
            ParamUse::Reads { passes } => passes.iter().all(|(callee, at)| callee_borrowed(callee, *at)),
        })
        .fold(BorrowedParams::default(), |mask, (position, _)| mask.with(position))
}

/// What the body alone shows of one parameter.
#[derive(Debug, Clone)]
enum ParamUse {
    Escapes,
    /// Only read, except that it is handed to these callee parameters, each of
    /// which must itself be borrowed.
    Reads {
        passes: Vec<(ExecutableKey, usize)>,
    },
}

/// The use of each parameter, or `None` for an extern, whose arguments are all
/// borrowed.
fn param_uses(materialized: &MaterializedExecutable) -> Option<Vec<ParamUse>> {
    if materialized.extern_wire.is_some() {
        return None;
    }
    let LoweredBody::Clauses { clauses, entries, .. } = &materialized.body;
    let arity = clauses.iter().map(|clause| clause.params.len()).max().unwrap_or(0);
    let mut walk = ParamWalk {
        uses: vec![ParamUse::Reads { passes: Vec::new() }; arity],
        position_of: HashMap::default(),
    };
    for (index, clause) in clauses.iter().enumerate() {
        for (position, value) in clause.params.iter().enumerate() {
            walk.position_of.insert(*value, position);
        }
        walk.head_bindings(&materialized.body, index as u32, clause);
    }
    let diverging = diverging_entries(materialized, entries);
    for (index, entry) in entries.iter().enumerate() {
        if diverging[index] {
            continue;
        }
        entry.steps.iter().for_each(|step| walk.step(step));
        walk.tail(materialized, &entry.tail);
    }
    Some(walk.uses)
}

/// The entries whose every path ends in a raise or a call that never returns:
/// their result is `none`, so control never leaves them for the caller's
/// continuation, and what they do with a parameter is not an escape.
fn diverging_entries(materialized: &MaterializedExecutable, entries: &[LoweredEntry]) -> Vec<bool> {
    let mut diverges = vec![false; entries.len()];
    loop {
        let grown = (0..entries.len())
            .filter(|index| !diverges[*index] && tail_diverges(materialized, &entries[*index].tail, &diverges))
            .collect::<Vec<_>>();
        if grown.is_empty() {
            return diverges;
        }
        grown.into_iter().for_each(|index| diverges[index] = true);
    }
}

fn tail_diverges(materialized: &MaterializedExecutable, tail: &LoweredTail, diverges: &[bool]) -> bool {
    let entry_diverges = |entry: &ControlEntryId| diverges[entry.as_u32() as usize];
    match tail {
        LoweredTail::Unreachable => true,
        LoweredTail::If {
            then_entry, else_entry, ..
        } => entry_diverges(then_entry) && entry_diverges(else_entry),
        LoweredTail::Try { body, handler, .. } => entry_diverges(body) && entry_diverges(handler),
        LoweredTail::Dispatch { dispatch, .. } => dispatch.successors().all(|entry| entry_diverges(&entry)),
        LoweredTail::DirectCall { callsite, .. } | LoweredTail::ClosureCall { callsite, .. } => materialized
            .call_edges
            .get(callsite)
            .is_some_and(|edge| edge.target().never_returns()),
        LoweredTail::Value { .. } | LoweredTail::Receive(_) => false,
    }
}

/// The reading of one body: what each parameter has been seen to do.
struct ParamWalk {
    uses: Vec<ParamUse>,
    position_of: HashMap<ValueId, usize>,
}

impl ParamWalk {
    fn escape(&mut self, value: &ValueId) {
        if let Some(position) = self.position_of.get(value) {
            self.uses[*position] = ParamUse::Escapes;
        }
    }

    fn escape_all(&mut self, values: &[ValueId]) {
        values.iter().for_each(|value| self.escape(value));
    }

    /// What a clause's head hands its body. A binding of a whole parameter is
    /// that parameter under another name, so its uses count as the
    /// parameter's. A binding of a part is a value derived from the parameter,
    /// which this analysis does not follow: that parameter escapes. A head
    /// that only tests a parameter binds nothing and leaves it as it was.
    fn head_bindings(&mut self, body: &LoweredBody, clause_index: u32, clause: &LoweredClause) {
        for argument in clause.arguments.iter() {
            let (root, path) = body.dispatch_subject_origin(SubjectOwner::Clause(clause_index), argument.subject);
            let SubjectOriginRoot::Value(root) = root else {
                unreachable!("a clause's head reads the function's parameters")
            };
            let Some(position) = self.position_of.get(&root).copied() else {
                continue;
            };
            if path.is_empty() && argument.role == ValueRole::Semantic {
                self.position_of.insert(argument.parameter, position);
            } else {
                self.uses[position] = ParamUse::Escapes;
            }
        }
    }

    fn step(&mut self, step: &LoweredStep) {
        match step {
            // Their results are scalars or booleans; a read.
            LoweredStep::BinaryOp { .. } | LoweredStep::UnaryOp { .. } => {}
            step => {
                let mut operands = Vec::new();
                step_used_values(step, &mut operands);
                self.escape_all(&operands);
            }
        }
    }

    fn tail(&mut self, materialized: &MaterializedExecutable, tail: &LoweredTail) {
        match tail {
            LoweredTail::If { .. } | LoweredTail::Try { .. } | LoweredTail::Unreachable => {}
            LoweredTail::DirectCall {
                callsite, args, callee, ..
            } => {
                callee.module_value().iter().for_each(|value| self.escape(value));
                let callees = materialized
                    .call_edges
                    .get(callsite)
                    .and_then(|edge| edge.target().only_local_callees());
                for (index, arg) in args.iter().enumerate() {
                    self.pass(&arg.value, callees.as_deref(), index);
                }
            }
            LoweredTail::Dispatch {
                inputs,
                bindings,
                dispatch,
            } => {
                let binds_a_part = outcome_argument_subjects(&dispatch.outcomes).next().is_some();
                for input in inputs {
                    if binds_a_part || dispatch.map_base.is_some() {
                        self.escape(input);
                    }
                }
                self.escape_all(&bindings.pinned);
                self.escape_all(&bindings.prepared);
            }
            tail => {
                let mut operands = Vec::new();
                tail_used_values(tail, &mut operands);
                self.escape_all(&operands);
            }
        }
    }

    /// A call argument: borrowed only if it is a parameter and every callee
    /// position it reaches is; a call with no resolvable local callee keeps it.
    fn pass(&mut self, value: &ValueId, callees: Option<&[&ExecutableKey]>, index: usize) {
        let Some(position) = self.position_of.get(value).copied() else {
            return;
        };
        match (&mut self.uses[position], callees) {
            (ParamUse::Reads { passes }, Some(callees)) => {
                passes.extend(callees.iter().map(|callee| ((*callee).clone(), index)));
            }
            (usage, _) => *usage = ParamUse::Escapes,
        }
    }
}

#[cfg(test)]
#[path = "borrows_test.rs"]
mod borrows_test;
