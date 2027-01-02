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

use super::super::artifact::MaterializedExecutable;
use super::super::body::{
    ControlEntryId, LoweredClause, LoweredStep, LoweredTail, ValueId, ValueRole, step_used_values, tail_used_values,
};
use super::super::identity::ExecutableKey;
use super::super::param_set::ParamSet;
use super::super::pruned_body::PrunedBody;
use crate::fast_hash::{HashMap, HashSet};

/// The parameters of `materialized` that are only read. `callee_borrowed`
/// answers whether a callee's parameter is borrowed; a parameter handed to a
/// callee parameter it refuses is not borrowed.
pub(crate) fn borrowed_params(
    materialized: &MaterializedExecutable,
    callee_borrowed: impl Fn(&ExecutableKey, usize) -> bool,
) -> ParamSet {
    let Some(uses) = param_uses(materialized) else {
        return ParamSet::ALL;
    };
    uses.iter()
        .enumerate()
        .filter(|(_, usage)| match usage {
            ParamUse::Escapes => false,
            ParamUse::Reads { passes } => passes.iter().all(|(callee, at)| callee_borrowed(callee, *at)),
        })
        .fold(ParamSet::default(), |mask, (position, _)| mask.with(position))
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
    let body = &materialized.body;
    let clauses = &body.clauses;
    let arity = clauses.iter().map(|clause| clause.params.len()).max().unwrap_or(0);
    let mut walk = ParamWalk {
        uses: vec![ParamUse::Reads { passes: Vec::new() }; arity],
        position_of: HashMap::default(),
    };
    for clause in clauses {
        for (position, value) in clause.params.iter().enumerate() {
            walk.position_of.insert(*value, position);
        }
        walk.head_bindings(body, clause);
    }
    let diverging = diverging_entries(materialized);
    for (id, entry) in &body.entries {
        if diverging.contains(&id) {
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
fn diverging_entries(materialized: &MaterializedExecutable) -> HashSet<ControlEntryId> {
    let mut diverges = HashSet::default();
    loop {
        let grown = materialized
            .body
            .entries
            .iter()
            .filter(|(id, entry)| !diverges.contains(id) && tail_diverges(materialized, &entry.tail, &diverges))
            .map(|(id, _)| id)
            .collect::<Vec<_>>();
        if grown.is_empty() {
            return diverges;
        }
        diverges.extend(grown);
    }
}

fn tail_diverges(
    materialized: &MaterializedExecutable,
    tail: &LoweredTail,
    diverges: &HashSet<ControlEntryId>,
) -> bool {
    let entry_diverges = |entry: &ControlEntryId| diverges.contains(entry);
    match tail {
        LoweredTail::Unreachable => true,
        LoweredTail::If {
            then_entry, else_entry, ..
        } => entry_diverges(then_entry) && entry_diverges(else_entry),
        LoweredTail::Try { body, handler, .. } => entry_diverges(body) && entry_diverges(handler),
        LoweredTail::Dispatch { dispatch, .. } => dispatch.targets().all(|entry| entry_diverges(&entry)),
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
    fn head_bindings(&mut self, body: &PrunedBody, clause: &LoweredClause) {
        for argument in clause.arguments.iter() {
            let (root, path) = body.clause_subject_origin(clause, argument.subject);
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
            step => step_used_values(step, |value| self.escape(&value)),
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
                let binds_a_part = dispatch.argument_subjects().next().is_some();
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
