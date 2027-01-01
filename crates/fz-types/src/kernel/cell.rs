//! The signature of a non-empty list, and the only code that can write one.
//!
//! The fields are private to this module, so a cell is always what one of its
//! constructors makes, and changing a cell means building another.

use super::{Ty, Types};

/// The non-empty lists of a list signature, in one of two forms.
///
/// A SUMMARY cell ([`Self::summary`]) has no `tail`. It is every non-empty
/// list whose first cell lies in `head`, whose cells all lie in `elem`, and
/// whose terminator -- the value after its last cell -- lies in `last`. The
/// first cell is a cell, so `head ⊆ elem`.
///
/// An EXACT cell ([`Self::exact`]) is every pair of a first cell in `head` and
/// a rest in `tail`. Its `elem` and `last` are copies, kept so that a reader
/// of a list's elements or terminator need not follow the tail. [`Self::exact`]
/// derives them from `head` and `tail`; [`Self::with_copies_as_written`] stores
/// whatever its caller computed, which can differ.
///
/// In a summary, `head == elem` is the homogeneous list Elixir's `list_descr`
/// describes, and is how every constructor spells a list that says nothing
/// more about its first cell. A list that does -- `[1, "x"]` has head `int`
/// and elements `int | binary` -- carries the narrower `head`.
///
/// A proper list ends in `[]`, so `list(T)` is `last = []`. An improper list
/// such as `[1 | 2]` ends in a value that is not a list. A non-empty list
/// never terminates a list (its cells would be the outer list's cells), so
/// only `last`'s non-list part and its `[]` count: a terminator means what
/// [`Types::terminator`] keeps of it. The constructors of list types fold the
/// rest into `elem`, as Elixir's `list_descr` does.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(any(test, feature = "test-support"), derive(Debug))]
pub(crate) struct ConsSig {
    tail: Option<Ty>,
    head: Ty,
    elem: Ty,
    last: Ty,
}

impl ConsSig {
    pub(super) fn summary(head: Ty, elem: Ty, last: Ty) -> Self {
        Self {
            tail: None,
            head,
            elem,
            last,
        }
    }

    /// A summary whose first cell is no narrower than its cells.
    pub(super) fn homogeneous(elem: Ty, last: Ty) -> Self {
        Self::summary(elem, elem, last)
    }

    pub(super) fn exact(types: &mut Types, head: Ty, tail: Ty) -> Self {
        let (elem, last) = types.fold_tail(head, tail);
        Self {
            tail: Some(tail),
            head,
            elem,
            last,
        }
    }

    pub(super) fn refresh_exact(types: &mut Types, cell: Self) -> Self {
        let tail = cell.tail.expect("only exact cells have summaries derived from a tail");
        let prior = Some((cell.elem, cell.last));
        let (elem, last) = types.fold_tail_read_by(cell.head, tail, prior, &mut |_, tail| tail);
        Self { elem, last, ..cell }
    }

    /// Scaffolding: stores the four fields as given, for the writers whose
    /// copies are not what head and tail give. Deleted by fz-naf.10.11.16.
    pub(super) fn with_copies_as_written(tail: Option<Ty>, head: Ty, elem: Ty, last: Ty) -> Self {
        Self { tail, head, elem, last }
    }

    pub(super) fn head(self) -> Ty {
        self.head
    }

    /// What follows the first cell, where the cell is exact.
    pub(super) fn tail(self) -> Option<Ty> {
        self.tail
    }

    pub(super) fn elem(self) -> Ty {
        self.elem
    }

    pub(super) fn last(self) -> Ty {
        self.last
    }
}

#[cfg(test)]
#[path = "cell_test.rs"]
mod cell_test;
