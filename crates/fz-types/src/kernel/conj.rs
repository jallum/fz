//! One conjunctive clause inside a DNF: `⋀ pos  ∧  ⋀ (¬neg)`.

/// Which of a clause's signatures a walk reaches. A negative signature is
/// subtracted, so what a walk does to a type it holds is reversed there: a
/// walk that only widens must leave the negatives as they are.
#[derive(Clone, Copy)]
pub(crate) enum Signs {
    All,
    Positive,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(any(test, feature = "test-support"), derive(Debug))]
pub(crate) struct Conj<T> {
    pub(crate) pos: Vec<T>,
    pub(crate) neg: Vec<T>,
}

impl<T> Conj<T> {
    /// The "true" clause — empty conjunction. As a singleton DNF it represents
    /// the saturated kind (every tuple, every list, every function).
    pub const fn top() -> Self {
        Self {
            pos: Vec::new(),
            neg: Vec::new(),
        }
    }

    /// Whether this clause constrains nothing, so it denotes its whole kind.
    pub(crate) fn is_top(&self) -> bool {
        self.pos.is_empty() && self.neg.is_empty()
    }

    /// Every signature the clause holds, positive then negative.
    pub(crate) fn sigs(&self) -> impl Iterator<Item = &T> {
        self.pos.iter().chain(self.neg.iter())
    }

    /// The signatures of the clause that `signs` selects, positive then negative.
    pub(crate) fn sigs_mut_of(&mut self, signs: Signs) -> impl Iterator<Item = &mut T> {
        let negatives = match signs {
            Signs::All => &mut self.neg[..],
            Signs::Positive => &mut [],
        };
        self.pos.iter_mut().chain(negatives)
    }

    /// How many signatures the clause holds, positive then negative.
    pub(crate) fn sig_count(&self) -> usize {
        self.pos.len() + self.neg.len()
    }

    /// The `i`th signature in the order `pos` then `neg`.
    pub(crate) fn sig(&self, i: usize) -> &T {
        match self.pos.get(i) {
            Some(sig) => sig,
            None => &self.neg[i - self.pos.len()],
        }
    }

    pub(crate) fn sig_mut(&mut self, i: usize) -> &mut T {
        let pos_len = self.pos.len();
        if i < pos_len {
            &mut self.pos[i]
        } else {
            &mut self.neg[i - pos_len]
        }
    }
}
impl<T: Clone> Conj<T> {
    pub(crate) fn pos_of(t: T) -> Self {
        Self {
            pos: vec![t],
            neg: vec![],
        }
    }
}
