//! The remembered answers to "which clauses can this row reach".
//!
//! [`calculate_supported_dispatch`] is a pure function of its arguments, and
//! every analysis run of a function walks its whole body again, so the same
//! question about the same plan returns many times. The table answers a repeat
//! from memory. A question names its plan by the plan's `Rc`, compared and
//! hashed by pointer; the key holds the `Rc`, so the plan outlives its entry
//! and the pointer can never come to name another plan.
//!
//! No answer is ever wrong, so none is invalidated for correctness. For
//! memory, answers are grouped by the function that owns the plan and dropped
//! when that function's entry dispatch or lowered body is defined again.

use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::fast_hash::HashMap;

use super::dispatch_reachability::{DispatchReachability, RowSupport, calculate_supported_dispatch};
use super::identity::FunctionId;
use super::types::{AnswerCounts, Ty, Types};

/// A plan compared by identity: two plans with equal contents are two plans.
struct PlanIdentity(Rc<PatternDispatchPlan<Ty>>);

impl PartialEq for PlanIdentity {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for PlanIdentity {}

impl Hash for PlanIdentity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Rc::as_ptr(&self.0).hash(state);
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Question {
    plan: PlanIdentity,
    inputs: Box<[Ty]>,
    scope_pins: Box<[Option<Ty>]>,
    support: RowSupport,
}

#[derive(Default)]
pub(crate) struct ReachabilityAnswers {
    by_owner: HashMap<FunctionId, HashMap<Question, Rc<DispatchReachability>>>,
    /// Answers held now, across every function.
    live: usize,
    counts: AnswerCounts,
}

impl ReachabilityAnswers {
    pub(crate) fn ask(
        &mut self,
        types: &mut Types,
        owner: FunctionId,
        plan: &Rc<PatternDispatchPlan<Ty>>,
        inputs: &[Ty],
        scope_pins: &[Option<Ty>],
        support: &RowSupport,
    ) -> Rc<DispatchReachability> {
        let question = Question {
            plan: PlanIdentity(Rc::clone(plan)),
            inputs: inputs.into(),
            scope_pins: scope_pins.into(),
            support: support.clone(),
        };
        let answers = self.by_owner.entry(owner).or_default();
        let remembered = answers.get(&question);
        self.counts.ask(remembered.is_some());
        if let Some(answer) = remembered {
            return Rc::clone(answer);
        }
        let answer = Rc::new(calculate_supported_dispatch(types, plan, inputs, scope_pins, support));
        answers.insert(question, Rc::clone(&answer));
        self.live += 1;
        answer
    }

    /// Drops every answer kept for the plans `owner` owned.
    pub(crate) fn forget(&mut self, owner: FunctionId) {
        if let Some(answers) = self.by_owner.remove(&owner) {
            self.live -= answers.len();
        }
    }

    /// The counts since the last call; the repeat counters restart.
    pub(crate) fn take_tally(&mut self) -> AnswerCounts {
        self.counts.taken(self.live)
    }
}

#[cfg(test)]
#[path = "reachability_answers_test.rs"]
mod tests;
