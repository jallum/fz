//! One split of a product minus a union of products, read two ways.
//!
//! `∏t \ ⋃∏n` is a disjoint union of inhabited rectangles. The walk below
//! produces them and hands each to a [`Pieces`] visitor, so a question about
//! the difference is a choice of visitor: emptiness stops at the first piece,
//! a field projection joins one coordinate of every piece. A nonempty list is
//! the pair (head, tail), so its tail is the same projection at arity two.
//!
//! A coordinate is anything that can be empty, disjoint from another, met,
//! subtracted and joined: a descriptor for tuples and lists, a map key's
//! entry (see `map_line`) for maps.

mod equality;

use std::ops::{ControlFlow, Range};

use super::conj::Conj;
use super::descr::Descr;
use super::emptiness::{Factor, Met};
use super::sigs::{ConsSig, ListSig, TupleSig};
use super::{Ty, TyCtx};

/// One axis of a rectangle: a set of values with the operations the walk needs.
pub(super) trait Coordinate: Sized {
    /// The join's unit: no value at all.
    fn nothing() -> Self;
    fn is_empty(&self, cx: TyCtx<'_>) -> bool;
    fn is_disjoint(&self, cx: TyCtx<'_>, other: &Self) -> bool;
    fn meet(&self, other: &Self) -> Self;
    fn minus(&self, other: &Self) -> Self;
    fn join(&self, cx: TyCtx<'_>, other: &Self) -> Self;

    /// Which counter a step of an emptiness walk over this coordinate is on.
    fn count_emptiness_step(cx: TyCtx<'_>);
    /// Which counter a step of a projection walk over this coordinate is on.
    fn count_projection_step(cx: TyCtx<'_>);
}

impl Coordinate for Descr {
    fn nothing() -> Self {
        Descr::none()
    }

    fn is_empty(&self, cx: TyCtx<'_>) -> bool {
        Descr::is_empty(self, cx)
    }

    fn is_disjoint(&self, cx: TyCtx<'_>, other: &Self) -> bool {
        Descr::is_disjoint(self, cx, other)
    }

    fn meet(&self, other: &Self) -> Self {
        self.intersect(other)
    }

    fn minus(&self, other: &Self) -> Self {
        self.diff(other)
    }

    fn join(&self, cx: TyCtx<'_>, other: &Self) -> Self {
        self.union(cx, other)
    }

    fn count_emptiness_step(cx: TyCtx<'_>) {
        #[cfg(any(test, feature = "test-support"))]
        cx.count_tuple_emptiness_step();
        let _ = cx;
    }

    fn count_projection_step(cx: TyCtx<'_>) {
        #[cfg(any(test, feature = "test-support"))]
        cx.count_tuple_projection_step();
        let _ = cx;
    }
}

/// What a walk does with the pieces it finds.
pub(super) trait Pieces<C: Coordinate> {
    /// Counted once per call of the walk, recursive calls included.
    fn count_step(cx: TyCtx<'_>);

    /// One piece of the difference: a rectangle whose every coordinate is
    /// inhabited. `product` is the rectangle the walk started from, which no
    /// piece exceeds on any coordinate. `Break` ends the walk.
    fn piece(&mut self, product: &[&C], piece: &[&C]) -> ControlFlow<()>;
}

/// Visit the pieces of `∏t \ ⋃∏n`, which are disjoint and together are exactly
/// that difference.
///
/// `t` must have every coordinate inhabited, and every entry of `n` the arity
/// of `t`; a mismatched arity subtracts nothing and belongs to the caller's
/// filter. Each split below keeps the first condition true by construction: a
/// meet is inhabited because the negation is not disjoint from the product on
/// any coordinate, the untouched coordinates are the product's own, and a cut
/// that leaves nothing is skipped where it is made. So no coordinate is tested
/// for emptiness twice, and a branch whose cut is empty costs no step.
pub(super) fn inhabited_pieces<'d, C: Coordinate + 'd, V: Pieces<C>>(
    cx: TyCtx<'_>,
    t: &[&C],
    n: &[impl AsRef<[&'d C]>],
    visitor: &mut V,
) -> ControlFlow<()> {
    split(cx, t, t, n, visitor)
}

fn split<'d, C: Coordinate + 'd, V: Pieces<C>>(
    cx: TyCtx<'_>,
    product: &[&C],
    t: &[&C],
    n: &[impl AsRef<[&'d C]>],
    visitor: &mut V,
) -> ControlFlow<()> {
    V::count_step(cx);
    let Some((head, rest)) = n.split_first() else {
        return visitor.piece(product, t);
    };
    let head = head.as_ref();
    // A negation disjoint from the product on any coordinate subtracts
    // nothing: drop it instead of splitting on it.
    if head.iter().zip(t).any(|(h, ti)| ti.is_disjoint(cx, h)) {
        return split(cx, product, t, rest, visitor);
    }
    // Coordinates before `i` are met with the negation, `i` is cut by it, and
    // the rest are the product's own. Each coordinate's meet is the same for
    // every later `i`, so it is computed once and kept.
    let mut met: Vec<C> = Vec::with_capacity(t.len());
    for i in 0..t.len() {
        let cut = t[i].minus(head[i]);
        if !cut.is_empty(cx) {
            let piece: Vec<&C> = met.iter().chain([&cut]).chain(t[i + 1..].iter().copied()).collect();
            split(cx, product, &piece, rest, visitor)?;
        }
        if i + 1 < t.len() {
            met.push(t[i].meet(head[i]));
        }
    }
    ControlFlow::Continue(())
}

/// The pieces of one tuple clause of the given arity: the meet of its positive
/// signatures minus its negative signatures of that arity. A clause with no
/// positive is every tuple of `arity` minus its negatives. A clause whose
/// positives disagree on arity, or whose coordinates are empty, has no pieces.
pub(super) fn clause_pieces<V: Pieces<Descr>>(
    cx: TyCtx<'_>,
    clause: &Conj<TupleSig>,
    arity: usize,
    visitor: &mut V,
) -> ControlFlow<()> {
    if clause.pos.iter().any(|p| p.elems.len() != arity) {
        return ControlFlow::Continue(());
    }
    if clause
        .pos
        .iter()
        .chain(&clause.neg)
        .any(|sig| sig.elems.len() == arity && !sig.equal.is_empty())
    {
        return equality::visit(cx, clause, arity, visitor);
    }
    let negs: Vec<Vec<&Descr>> = clause
        .neg
        .iter()
        .filter(|n| n.elems.len() == arity)
        .map(|n| n.elems.iter().map(|ty| cx.descr(ty)).collect())
        .collect();
    let Some((first, rest)) = clause.pos.split_first() else {
        let top = Descr::any();
        return inhabited_pieces(cx, &vec![&top; arity], &negs, visitor);
    };
    // One positive signature leaves its coordinates as the interned types they
    // are, and an interned type other than none is inhabited: its clauses were
    // all kept because none was empty. So a coordinate is empty exactly when it
    // is none, with no walk below it -- unless it is a node of a recursive
    // equation still being solved (`TyCtx::coordinate_empty`). A meet of several
    // positives is a fresh descriptor, which only a walk can judge.
    if rest.is_empty() {
        if first.elems.iter().any(|ty| cx.coordinate_empty(ty)) {
            return ControlFlow::Continue(());
        }
        let t: Vec<&Descr> = first.elems.iter().map(|ty| cx.descr(ty)).collect();
        return inhabited_pieces(cx, &t, &negs, visitor);
    }
    let met: Vec<Descr> = rest.iter().fold(
        first.elems.iter().map(|ty| cx.descr(ty).clone()).collect(),
        |met: Vec<Descr>, p| {
            met.iter()
                .zip(&p.elems)
                .map(|(m, e)| m.intersect(cx.descr(e)))
                .collect()
        },
    );
    let t: Vec<&Descr> = met.iter().collect();
    if t.iter().any(|d| d.is_empty(cx)) {
        return ControlFlow::Continue(());
    }
    inhabited_pieces(cx, &t, &negs, visitor)
}

/// The visitor that joins chosen coordinates of every piece.
///
/// A coordinate can never exceed the product's own, so once the join reaches
/// it the coordinate is saturated; the walk ends when every chosen coordinate
/// is.
pub(super) struct Projection<'a, C> {
    cx: TyCtx<'a>,
    wanted: Vec<usize>,
    joined: Vec<C>,
    saturated: Vec<bool>,
}

impl<'a, C: Coordinate> Projection<'a, C> {
    pub(super) fn new(cx: TyCtx<'a>, wanted: Vec<usize>) -> Self {
        let n = wanted.len();
        Self {
            cx,
            wanted,
            joined: (0..n).map(|_| C::nothing()).collect(),
            saturated: vec![false; n],
        }
    }

    /// The join of each chosen coordinate over the pieces seen.
    pub(super) fn into_joined(self) -> Vec<C> {
        self.joined
    }
}

impl<C: Coordinate> Pieces<C> for Projection<'_, C> {
    fn count_step(cx: TyCtx<'_>) {
        C::count_projection_step(cx);
    }

    fn piece(&mut self, product: &[&C], piece: &[&C]) -> ControlFlow<()> {
        for (slot, &i) in self.wanted.iter().enumerate() {
            if self.saturated[slot] {
                continue;
            }
            self.joined[slot] = self.joined[slot].join(self.cx, piece[i]);
            self.saturated[slot] = product[i].minus(&self.joined[slot]).is_empty(self.cx);
        }
        if self.saturated.iter().all(|s| *s) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    }
}

/// What each coordinate in `wanted` holds across `d`'s tuple clauses, or `None`
/// when no clause is a tuple of a shape that has them.
///
/// With `arity` named, only tuples of that arity are read, and every
/// coordinate of `wanted` is below it. Without one, a clause reads at its own
/// arity, and contributes the coordinates of `wanted` that it has. A clause
/// with no positive holds tuples of every arity, and arities beyond its
/// negatives leave every coordinate unconstrained: that is `any`.
pub(super) fn tuple_fields(cx: TyCtx<'_>, d: &Descr, arity: Option<usize>, wanted: Range<usize>) -> Option<Vec<Descr>> {
    let mut fields = vec![Descr::none(); wanted.len()];
    let mut found = false;
    for clause in &d.tuples {
        let Some(clause_arity) = arity.or_else(|| clause.pos.first().map(|p| p.elems.len())) else {
            fields.fill(Descr::any());
            return Some(fields);
        };
        let held = wanted.start..wanted.end.min(clause_arity);
        if held.is_empty() || clause.pos.iter().any(|p| p.elems.len() != clause_arity) {
            continue;
        }
        let mut projection = Projection::new(cx, held.clone().collect());
        let _ = clause_pieces(cx, clause, clause_arity, &mut projection);
        for (i, joined) in held.zip(projection.into_joined()) {
            let slot = &mut fields[i - wanted.start];
            *slot = slot.union(cx, &joined);
        }
        found = true;
    }
    found.then_some(fields)
}

/// Removing a list's first cell leaves its terminator or more cells, all in `elem`.
pub(super) fn cell_tails(cx: TyCtx<'_>, cons: ConsSig) -> Descr {
    if let Some(tail) = cons.tail {
        return cx.descr(&tail).clone();
    }
    summary_tails(cx, cons.elem, cons.last)
}

/// What follows the first cell of a list whose cells lie in `elem` and which
/// ends in `last`.
pub(super) fn summary_tails(cx: TyCtx<'_>, elem: Ty, last: Ty) -> Descr {
    Descr::non_empty_list_of(elem, last).union(cx, cx.descr(&last))
}

const HEAD: usize = 0;
const TAIL: usize = 1;

/// The pieces of the nonempty lists in one clause. Each cell is a pair of
/// head and tail, subject to the clause's positive and negative signatures.
pub(super) fn list_clause_pieces<V: Pieces<Descr>>(
    cx: TyCtx<'_>,
    clause: &Conj<ListSig>,
    visitor: &mut V,
) -> ControlFlow<()> {
    let cuts: Vec<_> = clause
        .neg
        .iter()
        .filter_map(|sig| sig.cons)
        .map(|cons| (cx.descr(&cons.head), cell_tails(cx, cons)))
        .collect();
    let cuts: Vec<[&Descr; 2]> = cuts.iter().map(|(heads, tails)| [*heads, tails]).collect();
    if let [sig] = clause.pos.as_slice()
        && let Some(cons) = sig.cons
        && let Some(tail) = cons.tail
    {
        if cx.coordinate_empty(&cons.head) || cx.coordinate_empty(&tail) {
            return ControlFlow::Continue(());
        }
        return inhabited_pieces(cx, &[cx.descr(&cons.head), cx.descr(&tail)], &cuts, visitor);
    }
    if clause.pos.iter().any(|positive| positive.cons.is_none()) {
        return ControlFlow::Continue(());
    }
    let cells = || clause.pos.iter().filter_map(|positive| positive.cons);
    let heads = Met::of(cx, cells().map(|cell| Factor::Type(cell.head)).collect());
    let tails = Met::of(cx, cells().map(Factor::tails_of).collect());
    let (heads, tails) = (heads.descr(cx), tails.descr(cx));
    if heads.is_empty(cx) || tails.is_empty(cx) {
        return ControlFlow::Continue(());
    }
    inhabited_pieces(cx, &[heads, tails], &cuts, visitor)
}

fn list_clause_coordinate(cx: TyCtx<'_>, clause: &Conj<ListSig>, coordinate: usize) -> Descr {
    let mut projection = Projection::new(cx, vec![coordinate]);
    let _ = list_clause_pieces(cx, clause, &mut projection);
    projection.into_joined().remove(0)
}

/// What a list clause's nonempty lists end in. A clause with no negative
/// signature ends in the meet of its positives' `last`. Otherwise the ending is
/// read off the tail coordinate of the pair.
fn list_clause_ending(cx: TyCtx<'_>, clause: &Conj<ListSig>) -> Descr {
    Endings { cx, passed: Vec::new() }.of_clause(clause)
}

/// A walk to the end of a list clause, tail by tail. The endings are joined
/// over every clause the walk passes, so a clause it comes to again has no
/// ending left to add: a cell over its own type is passed once.
struct Endings<'a> {
    cx: TyCtx<'a>,
    passed: Vec<Conj<ListSig>>,
}

impl Endings<'_> {
    fn of_clause(&mut self, clause: &Conj<ListSig>) -> Descr {
        if clause.neg.iter().all(|sig| sig.cons.is_none()) {
            return meet_of_lasts(self.cx, clause).unwrap_or_else(Descr::none);
        }
        if self.passed.contains(clause) {
            return Descr::none();
        }
        self.passed.push(clause.clone());
        let tail = list_clause_coordinate(self.cx, clause, TAIL);
        self.of_tail(&tail)
    }

    /// What the values of a tail end in: a value that is no non-empty list
    /// ends in itself, and a non-empty list ends where its own clause does.
    fn of_tail(&mut self, tail: &Descr) -> Descr {
        let non_lists = tail.intersect(&Descr::any_terminator());
        tail.lists.iter().fold(non_lists, |ends, clause| {
            let nested = self.of_nested_clause(clause);
            ends.union(self.cx, &nested)
        })
    }

    /// A tail's non-empty lists that state no exact tail are homogeneous
    /// (`cell_tails` builds them so), and subtracting a signature that covers
    /// every one of a clause's first cells and cells removes every list that
    /// ends in what it ends in. A signature that does not can be avoided by a
    /// cell outside it, so it leaves every ending in place.
    fn of_nested_clause(&mut self, clause: &Conj<ListSig>) -> Descr {
        if clause.has_exact_tail() {
            return self.of_clause(clause);
        }
        let cx = self.cx;
        let Some(mut ends) = meet_of_lasts(cx, clause) else {
            return Descr::none();
        };
        let heads = clause
            .pos
            .iter()
            .filter_map(|sig| sig.cons)
            .map(|cons| cx.descr(&cons.head));
        let cells = clause
            .pos
            .iter()
            .filter_map(|sig| sig.cons)
            .map(|cons| cx.descr(&cons.elem));
        let heads = heads.fold(Descr::any(), |met, head| met.intersect(head));
        let cells = cells.fold(Descr::any(), |met, cell| met.intersect(cell));
        for cons in clause.neg.iter().filter_map(|sig| sig.cons) {
            let covers = heads.diff(cx.descr(&cons.head)).is_empty(cx) && cells.diff(cx.descr(&cons.elem)).is_empty(cx);
            if covers {
                ends = ends.diff(cx.descr(&cons.last));
            }
        }
        ends
    }
}

fn meet_of_lasts(cx: TyCtx<'_>, clause: &Conj<ListSig>) -> Option<Descr> {
    let mut ends = Descr::any_terminator();
    for positive in &clause.pos {
        ends = ends.intersect(cx.descr(&positive.cons?.last));
    }
    Some(ends)
}

fn join_list_clauses(cx: TyCtx<'_>, d: &Descr, read: impl Fn(&Conj<ListSig>) -> Descr) -> Option<Descr> {
    if d.lists.is_empty() {
        return None;
    }
    Some(
        d.lists
            .iter()
            .fold(Descr::none(), |joined, clause| joined.union(cx, &read(clause))),
    )
}

/// The first cells of `d`'s non-empty lists, or `None` when `d` has no list axis.
pub(super) fn list_heads(cx: TyCtx<'_>, d: &Descr) -> Option<Descr> {
    join_list_clauses(cx, d, |clause| list_clause_coordinate(cx, clause, HEAD))
}

/// What follows the first cell of `d`'s non-empty lists, or `None` when `d` has
/// no list axis.
pub(super) fn list_tails(cx: TyCtx<'_>, d: &Descr) -> Option<Descr> {
    join_list_clauses(cx, d, |clause| list_clause_coordinate(cx, clause, TAIL))
}

/// What `d`'s non-empty lists end in, or `None` when `d` has no list axis.
pub(super) fn list_endings(cx: TyCtx<'_>, d: &Descr) -> Option<Descr> {
    join_list_clauses(cx, d, |clause| list_clause_ending(cx, clause))
}

#[cfg(test)]
#[path = "split_test.rs"]
mod split_test;
