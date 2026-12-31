//! The exact links between executables: what flows into each input, and who
//! receives each return.

use crate::fast_hash::HashSet;
use std::rc::Rc;

use super::body::ValueId;
use super::identity::ExecutableKey;
use super::semantic::JoinContribution;
use super::types::Types;
use fz_engine::SemanticOrd;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InputSlot {
    pub executable: ExecutableKey,
    pub semantic_index: usize,
}

impl SemanticOrd<Types> for InputSlot {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        self.executable
            .semantic_cmp(&other.executable, types)
            .then_with(|| self.semantic_index.cmp(&other.semantic_index))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IncomingInputSource {
    pub producer: ExecutableKey,
    pub value: ValueId,
    pub role: IncomingInputRole,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IncomingInputRole {
    CallArgument,
    CallableCapture {
        construction: ValueId,
        capture_index: usize,
    },
}

impl SemanticOrd<Types> for IncomingInputSource {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        self.producer
            .semantic_cmp(&other.producer, types)
            .then_with(|| self.value.as_u32().cmp(&other.value.as_u32()))
            .then_with(|| self.role.cmp(&other.role))
    }
}

/// Someone who gets what an executable returns.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReturnReceiver {
    pub executable: ExecutableKey,
    /// The result of a call that enters the executable, or a callable that
    /// does: whoever that callable reaches can call it for the return.
    pub value: ValueId,
}

impl SemanticOrd<Types> for ReturnReceiver {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        self.executable
            .semantic_cmp(&other.executable, types)
            .then_with(|| self.value.as_u32().cmp(&other.value.as_u32()))
    }
}

pub(crate) type IncomingInputSources = ExactLinks<IncomingInputSource>;
pub(crate) type ReturnReceivers = ExactLinks<ReturnReceiver>;

/// A set of links in semantic order. A link that arrives or leaves always
/// changes the set, so whoever reads it hears of every one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ExactLinks<T>(pub Rc<[T]>);

impl<T> Default for ExactLinks<T> {
    fn default() -> Self {
        Self(Rc::from([]))
    }
}

impl<T: SemanticOrd<Types>> ExactLinks<T> {
    pub(crate) fn new(links: HashSet<T>, types: &Types) -> Self {
        let mut links = links.into_iter().collect::<Vec<_>>();
        links.sort_by(|left, right| left.semantic_cmp(right, types));
        Self(links.into())
    }
}

impl<T: Clone + PartialEq + SemanticOrd<Types>> JoinContribution for ExactLinks<T> {
    type Ctx = Types;
    const EXACT: bool = true;

    fn bottom() -> Self {
        Self::default()
    }

    fn join_assign(&mut self, other: &Self, types: &mut Types) -> bool {
        if other.0.is_empty() || self == other {
            return false;
        }
        if self.0.is_empty() {
            self.0 = Rc::clone(&other.0);
            return true;
        }
        let merged = self.merged_with(other, types);
        let grew = merged.len() != self.0.len();
        if grew {
            self.0 = merged.into();
        }
        grew
    }
}

impl<T: Clone + PartialEq + SemanticOrd<Types>> ExactLinks<T> {
    /// The union of two sets already in semantic order, in semantic order:
    /// one linear merge, so joining a contribution never re-sorts what both
    /// sides already hold in order.
    fn merged_with(&self, other: &Self, types: &Types) -> Vec<T> {
        let (mut left, mut right) = (self.0.iter().peekable(), other.0.iter().peekable());
        let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
        loop {
            let next = match (left.peek(), right.peek()) {
                (Some(l), Some(r)) => match l.semantic_cmp(r, types) {
                    std::cmp::Ordering::Less => left.next(),
                    std::cmp::Ordering::Greater => right.next(),
                    std::cmp::Ordering::Equal => {
                        let link = left.next();
                        if link == right.peek().copied() {
                            right.next();
                        }
                        link
                    }
                },
                (Some(_), None) => left.next(),
                (None, Some(_)) => right.next(),
                (None, None) => break,
            };
            merged.extend(next.cloned());
        }
        merged
    }
}

#[cfg(test)]
#[path = "incoming_inputs_test.rs"]
mod incoming_inputs_test;
