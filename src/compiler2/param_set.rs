//! A set of a function's parameter positions: the slots a call cycle supplies,
//! the parameters an executable only reads.
//!
//! A function takes at most [`MAX_ARITY`] parameters (the compiler refuses a
//! wider one where it is written), so the set holds a bit for every position
//! a parameter can have, and a position past that is a compiler fault.

use fz_types::MAX_ARITY;

const WORDS: usize = MAX_ARITY.div_ceil(u64::BITS as usize);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParamSet([u64; WORDS]);

impl ParamSet {
    /// Every position a parameter can have.
    pub const ALL: Self = Self([u64::MAX; WORDS]);

    pub fn from_positions(positions: impl IntoIterator<Item = usize>) -> Self {
        positions.into_iter().fold(Self::default(), Self::with)
    }

    pub fn with(mut self, position: usize) -> Self {
        let (word, bit) = Self::place(position);
        self.0[word] |= bit;
        self
    }

    pub fn contains(self, position: usize) -> bool {
        let (word, bit) = Self::place(position);
        self.0[word] & bit != 0
    }

    pub fn is_empty(self) -> bool {
        self.0.iter().all(|word| *word == 0)
    }

    /// The positions in the set, lowest first.
    pub fn positions(self) -> impl Iterator<Item = usize> {
        (0..MAX_ARITY).filter(move |position| self.contains(*position))
    }

    fn place(position: usize) -> (usize, u64) {
        assert!(
            position < MAX_ARITY,
            "parameter position {position} is past the {MAX_ARITY} a function takes"
        );
        let bits = u64::BITS as usize;
        (position / bits, 1 << (position % bits))
    }
}

#[cfg(test)]
#[path = "param_set_test.rs"]
mod param_set_test;
