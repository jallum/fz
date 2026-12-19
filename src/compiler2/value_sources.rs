//! Which decision input each decision-handed value is carved out of, and
//! which values are called.
//!
//! The body's definition table names the step that builds a value, but a
//! value an arm receives is defined by no step, and "is this value ever the
//! callee of a closure call" is a question about tails. Searching the body for
//! either costs a walk of every entry per value asked, and a body that holds
//! a value live across each of its calls asks once per value per call. Built
//! once from the body, this table answers each in constant time.

use super::body::{LoweredBody, LoweredTail, SubjectOriginRoot, SubjectOwner, ValueId};
use super::{ValueMap, ValueSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ValueSources {
    carved_from: ValueMap<ValueId>,
    closure_callees: ValueSet,
}

impl ValueSources {
    pub(crate) fn empty() -> Self {
        Self {
            carved_from: ValueMap::for_values(0),
            closure_callees: ValueSet::for_values(0),
        }
    }

    pub(crate) fn of(body: &LoweredBody) -> Self {
        let LoweredBody::Clauses { entries, .. } = body;
        let mut carved_from = ValueMap::for_values(body.value_count());
        let mut closure_callees = ValueSet::for_values(body.value_count());
        for (index, entry) in entries.iter().enumerate() {
            match &entry.tail {
                LoweredTail::ClosureCall { callee, .. } => {
                    closure_callees.mark(*callee);
                }
                LoweredTail::Dispatch { dispatch, .. } => {
                    let owner = SubjectOwner::Entry(super::body::ControlEntryId::from_u32(index as u32));
                    for argument in dispatch.outcomes.iter().flat_map(|edge| edge.arguments.iter()) {
                        let (SubjectOriginRoot::Value(input), _) =
                            body.dispatch_subject_origin(owner, argument.subject)
                        else {
                            continue;
                        };
                        carved_from.entry(argument.parameter).or_insert(input);
                    }
                }
                _ => {}
            }
        }
        Self {
            carved_from,
            closure_callees,
        }
    }

    /// The input of the inline decision that hands `value` to one of its arms.
    pub(crate) fn carved_from(&self, value: ValueId) -> Option<ValueId> {
        self.carved_from.get(&value).copied()
    }

    pub(crate) fn is_closure_callee(&self, value: ValueId) -> bool {
        self.closure_callees.contains(value)
    }
}
