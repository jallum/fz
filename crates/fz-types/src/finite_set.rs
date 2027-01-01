//! A finite-or-cofinite set over `T`: `cofinite=false` means "exactly these
//! values"; `cofinite=true` means "every value of `T` EXCEPT these". `(false,
//! {})` is empty; `(true, {})` is the full universe of `T`.
//!
//! Shared by the type lattice (singleton-type precision for atoms and the
//! atom-shaped nominal axes: opaques, brands, vars) and the runtime type
//! predicate (observed value-membership sets: ints, floats, atoms, list
//! shapes, tuple arities, named structs). Both call sites need exactly the
//! same finite-or-cofinite algebra, so this container serves both rather than
//! each side re-deriving its own copy of the same truth tables.

use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FiniteSet<T> {
    pub values: BTreeSet<T>,
    pub cofinite: bool,
}

impl<T> Default for FiniteSet<T> {
    fn default() -> Self {
        Self {
            values: BTreeSet::new(),
            cofinite: false,
        }
    }
}

impl<T: Ord> FiniteSet<T> {
    pub fn none() -> Self {
        Self::default()
    }

    pub fn any() -> Self {
        Self {
            values: BTreeSet::new(),
            cofinite: true,
        }
    }

    pub fn lit(value: T) -> Self {
        Self::finite([value])
    }

    pub fn finite(values: impl IntoIterator<Item = T>) -> Self {
        Self {
            values: values.into_iter().collect(),
            cofinite: false,
        }
    }

    pub fn cofinite(values: impl IntoIterator<Item = T>) -> Self {
        Self {
            values: values.into_iter().collect(),
            cofinite: true,
        }
    }

    pub fn is_none(&self) -> bool {
        !self.cofinite && self.values.is_empty()
    }

    pub fn is_any(&self) -> bool {
        self.cofinite && self.values.is_empty()
    }

    pub fn contains(&self, value: &T) -> bool {
        self.values.contains(value) != self.cofinite
    }

    pub fn finite_len(&self) -> Option<usize> {
        (!self.cofinite).then_some(self.values.len())
    }
}

impl<T: Ord + Clone> FiniteSet<T> {
    /// The set's elements, if it is finite (not cofinite). `None` for a
    /// cofinite set — its complement is not enumerable from this side.
    pub fn finite_elems(&self) -> Option<impl Iterator<Item = T> + '_> {
        (!self.cofinite).then(|| self.values.iter().cloned())
    }

    pub fn union(&self, other: &Self) -> Self {
        match (self.cofinite, other.cofinite) {
            (false, false) => Self::finite(self.values.union(&other.values).cloned()),
            (true, false) => Self::cofinite(self.values.difference(&other.values).cloned()),
            (false, true) => Self::cofinite(other.values.difference(&self.values).cloned()),
            (true, true) => Self::cofinite(self.values.intersection(&other.values).cloned()),
        }
    }

    pub fn intersect(&self, other: &Self) -> Self {
        match (self.cofinite, other.cofinite) {
            (false, false) => Self::finite(self.values.intersection(&other.values).cloned()),
            (true, false) => Self::finite(other.values.difference(&self.values).cloned()),
            (false, true) => Self::finite(self.values.difference(&other.values).cloned()),
            (true, true) => Self::cofinite(self.values.union(&other.values).cloned()),
        }
    }

    /// What is ours and not `other`'s: `self.intersect(&other.neg())`, without
    /// building the negation.
    pub fn diff(&self, other: &Self) -> Self {
        match (self.cofinite, other.cofinite) {
            (false, false) => Self::finite(self.values.difference(&other.values).cloned()),
            (false, true) => Self::finite(self.values.intersection(&other.values).cloned()),
            (true, false) => Self::cofinite(self.values.union(&other.values).cloned()),
            (true, true) => Self::finite(other.values.difference(&self.values).cloned()),
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            values: self.values.clone(),
            cofinite: !self.cofinite,
        }
    }

    /// Whether every member of `other` is one of ours.
    ///
    /// A finite set is never reported as containing a COFINITE one. On an
    /// infinite element domain that is exact; on a finite one (`ListShape`) a
    /// finite set that happens to enumerate the whole domain is missed, and
    /// the answer is `false` where `true` would have been sound.
    /// `RuntimeTypePredicate::contained_in` uses it to prefer one of two arms
    /// that may both be tested next, and to find an arm whose every value an
    /// earlier one takes. A missed containment leaves two arms where one would
    /// do, each still given only values it holds -- and the relation stays TRANSITIVE, because a link this
    /// case refuses is never part of a chain. `Descr::diff` uses it on the
    /// brand slot, whose domain is infinite (brand names, plus the unbranded
    /// case that no finite set can name), so there the answer is exact.
    pub fn contains_all(&self, other: &Self) -> bool {
        match (self.cofinite, other.cofinite) {
            (false, false) => other.values.is_subset(&self.values),
            (false, true) => false,
            (true, false) => other.values.iter().all(|value| !self.values.contains(value)),
            (true, true) => self.values.is_subset(&other.values),
        }
    }

    pub fn overlaps(&self, other: &Self) -> bool {
        match (self.cofinite, other.cofinite) {
            (false, false) => self.values.iter().any(|value| other.values.contains(value)),
            (false, true) => self.values.iter().any(|value| !other.values.contains(value)),
            (true, false) => other.values.iter().any(|value| !self.values.contains(value)),
            (true, true) => true,
        }
    }
}

#[cfg(test)]
#[path = "finite_set_test.rs"]
mod finite_set_test;
