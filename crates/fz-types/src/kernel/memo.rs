//! The memo of a walker that maps each type to a value.
//!
//! A pure walker answers the same for the same [`Ty`] every time, so it
//! computes once per handle and every later question about that handle, from
//! any parent that shares it, is a table read. That is what makes such a walker
//! cost the number of distinct handles, not the size of the tree they unfold to.

use crate::fast_hash::HashMap;

use super::recursive::Mapper;
use super::{Ty, Types};

pub(crate) struct TyMemo<V>(HashMap<Ty, V>);

/// What the answers to one question about handles did since their counts
/// were last taken.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AnswerCounts {
    /// Questions asked.
    pub asks: u64,
    /// Asks answered from memory.
    pub repeats: u64,
    /// Answers held now.
    pub live: u64,
}

impl AnswerCounts {
    pub(super) fn ask(&mut self, repeated: bool) {
        self.asks += 1;
        self.repeats += u64::from(repeated);
    }

    pub(super) fn taken(&mut self, live: usize) -> Self {
        let counts = Self {
            live: live as u64,
            ..*self
        };
        self.asks = 0;
        self.repeats = 0;
        counts
    }
}

/// The answers [`Types`] keeps per handle, one count set for each question.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct HandleAnswerTally {
    /// The lane a type travels in.
    pub lane: AnswerCounts,
    /// The clash fold of a standing column grown by a contribution.
    pub clash_fold: AnswerCounts,
    /// Whether an input keys as itself at a slot.
    pub self_key: AnswerCounts,
}

impl<V> Default for TyMemo<V> {
    fn default() -> Self {
        Self(HashMap::default())
    }
}

impl<V: Copy> TyMemo<V> {
    pub fn get(&self, ty: &Ty) -> Option<V> {
        self.0.get(ty).copied()
    }

    pub fn remember(&mut self, ty: Ty, value: V) {
        self.0.insert(ty, value);
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }
}

impl Types {
    /// The type the mapper whose memo is `table` makes of `ty`. A mapping that
    /// is still unfinished — it names a recursive construction in flight — is
    /// not remembered.
    pub(super) fn memoized(
        &mut self,
        mapper: Mapper,
        table: fn(&mut Types) -> &mut TyMemo<Ty>,
        ty: Ty,
        compute: impl FnOnce(&mut Types) -> Ty,
    ) -> Ty {
        if let Some(answer) = table(self).get(&ty) {
            return answer;
        }
        let (answer, settled) = self.map_type(|| mapper, ty, compute);
        if settled {
            table(self).remember(ty, answer);
        }
        answer
    }
}
