//! Per-axis emptiness algorithms for the interned descriptor kernel.

use crate::types::ClosureTarget;
use std::borrow::Cow;
use std::ops::ControlFlow;

use super::conj::Conj;
use super::descr::Descr;
use super::sigs::{ArrowSig, ClosureLit, ConsSig, ListSig, ResourceSig, TupleSig};
use super::split::{Coordinate, Pieces, clause_pieces, inhabited_pieces, summary_tails};
use super::{Coord, Ty, TyCtx};
use std::rc::Rc;

pub(crate) fn tuple_clause_empty(cx: TyCtx<'_>, c: &Conj<TupleSig>) -> bool {
    let Some(first) = c.pos.first() else {
        return false;
    };
    if let Some((a, b)) = two_plain_tuples(c) {
        return a
            .elems
            .iter()
            .zip(&b.elems)
            .any(|(x, y)| cx.descr(x).is_disjoint(cx, cx.descr(y)));
    }
    clause_pieces(cx, c, first.elems.len(), &mut FirstPiece).is_continue()
}

/// Is the product `∏t` minus the union of the products `∏n` empty?
///
/// Exact, and stated over DESCRIPTORS rather than interned coordinates, so a
/// caller can decide `∏t ⊆ ⋃∏n` for rectangles it built but never interned.
/// Every entry of `n` must have the same arity as `t`; a mismatched arity
/// subtracts nothing and belongs to the caller's filter.
pub(super) fn phi_tuple<'d>(cx: TyCtx<'_>, t: &[&Descr], n: &[impl AsRef<[&'d Descr]>]) -> bool {
    // One empty coordinate empties the whole product -- no negation needed.
    if t.iter().any(|d| d.is_empty(cx)) {
        return true;
    }
    if let [only] = n {
        return t.iter().zip(only.as_ref()).all(|(a, b)| a == b || a.is_subtype(cx, b));
    }
    inhabited_pieces(cx, t, n, &mut FirstPiece).is_continue()
}

/// The visitor that asks only whether any piece exists.
pub(super) struct FirstPiece;

impl<C: Coordinate> Pieces<C> for FirstPiece {
    fn count_step(cx: TyCtx<'_>) {
        C::count_emptiness_step(cx);
    }

    fn piece(&mut self, _product: &[&C], _piece: &[&C]) -> ControlFlow<()> {
        ControlFlow::Break(())
    }
}

/// The positive fold's evidence about one coordinate of the NONEMPTY fragment
/// of a list-clause intersection ("unknown is not none"): before any sig is
/// folded the coordinate is unconstrained -- a distinct state from proven
/// empty. `Empty` absorbs everything folded after it.
#[derive(Clone)]
enum Evidence {
    Unconstrained,
    Empty,
    /// The meet of `types`, a sorted set of interned types.
    Inhabited {
        met: Met,
        types: Vec<Factor>,
    },
}

/// The meet of a set of factors: the type itself when the set is one type,
/// else the meet `Meets` keeps for the set.
#[derive(Clone)]
pub(super) enum Met {
    One(Ty),
    Kept(Rc<Descr>),
}

/// One factor of a meet: an interned type, or what follows the first cell of
/// a summary cell, which is a function of its elements and terminator.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub(super) enum Factor {
    Type(Ty),
    SummaryTails { elem: Ty, last: Ty },
}

impl Factor {
    /// What follows a cell's first cell.
    pub(super) fn tails_of(cell: ConsSig) -> Self {
        match cell.tail {
            Some(tail) => Self::Type(tail),
            None => Self::SummaryTails {
                elem: cell.elem,
                last: cell.last,
            },
        }
    }

    fn descr(self, cx: TyCtx<'_>) -> Cow<'_, Descr> {
        match self {
            Self::Type(ty) => Cow::Borrowed(cx.descr(&ty)),
            Self::SummaryTails { elem, last } => Cow::Owned(summary_tails(cx, elem, last)),
        }
    }

    fn types(self) -> impl Iterator<Item = Ty> {
        let (first, second) = match self {
            Self::Type(ty) => (ty, None),
            Self::SummaryTails { elem, last } => (elem, Some(last)),
        };
        std::iter::once(first).chain(second)
    }
}

impl Met {
    /// The meet of `factors`, built once for each set of them.
    pub(super) fn of(cx: TyCtx<'_>, mut factors: Vec<Factor>) -> Self {
        factors.sort_unstable();
        factors.dedup();
        if let [Factor::Type(ty)] = factors.as_slice() {
            return Self::One(*ty);
        }
        Self::Kept(cx.meets.met(cx, &factors, || {
            factors
                .iter()
                .map(|factor| factor.descr(cx))
                .reduce(|met, factor| Cow::Owned(met.intersect(&factor)))
                .map_or_else(Descr::any, Cow::into_owned)
        }))
    }

    pub(super) fn descr<'s>(&'s self, cx: TyCtx<'s>) -> &'s Descr {
        match self {
            Self::One(ty) => cx.descr(ty),
            Self::Kept(d) => d,
        }
    }

    fn coord(&self) -> Coord {
        match self {
            Self::One(ty) => Coord::Interned(*ty),
            Self::Kept(d) => Coord::Shared(Rc::clone(d)),
        }
    }
}

impl Evidence {
    /// Fold one positive sig's constraint on this coordinate. Every
    /// transition is a plain set intersection, so inhabited evidence degrades
    /// to `Empty` only on a genuine set fact.
    fn meet(self, cx: TyCtx<'_>, ty: Ty) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Unconstrained => Self::inhabited(cx, Met::One(ty), vec![Factor::Type(ty)]),
            Self::Inhabited { met, mut types } => {
                let Err(at) = types.binary_search(&Factor::Type(ty)) else {
                    return Self::Inhabited { met, types };
                };
                types.insert(at, Factor::Type(ty));
                let met = cx.meets.met(cx, &types, || met.descr(cx).intersect(cx.descr(&ty)));
                Self::inhabited(cx, Met::Kept(met), types)
            }
        }
    }

    /// The meet of two coordinates' evidence: the meet of the union of their
    /// sets.
    fn meet_with(&self, cx: TyCtx<'_>, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, _) | (_, Self::Empty) => Self::Empty,
            (Self::Unconstrained, Self::Unconstrained) => Self::Unconstrained,
            (Self::Unconstrained, known) | (known, Self::Unconstrained) => known.clone(),
            (
                Self::Inhabited { met, types },
                Self::Inhabited {
                    met: theirs,
                    types: their_types,
                },
            ) => {
                let mut union: Vec<Factor> = types.iter().chain(their_types).copied().collect();
                union.sort_unstable();
                union.dedup();
                let met = cx.meets.met(cx, &union, || met.descr(cx).intersect(theirs.descr(cx)));
                Self::inhabited(cx, Met::Kept(met), union)
            }
        }
    }

    fn inhabited(cx: TyCtx<'_>, met: Met, types: Vec<Factor>) -> Self {
        if met.descr(cx).is_empty(cx) {
            Self::Empty
        } else {
            Self::Inhabited { met, types }
        }
    }

    /// The coordinate's descriptor, `top` when nothing constrained it, and
    /// `None` meaning ONLY "proven empty".
    fn fragment(&self, top: impl FnOnce() -> Descr) -> Option<Coord> {
        match self {
            Self::Unconstrained => Some(Coord::Built(Box::new(top()))),
            Self::Empty => None,
            Self::Inhabited { met, .. } => Some(met.coord()),
        }
    }
}

/// The meets of sets of factors that list clauses' positive cells ask for.
/// A meet is a function of its set, so each is built once and kept for as
/// long as what its types denote stays the same (`TyCtx::types_lifetime`):
/// for good when every type is finished, until the settle ends when one is a
/// node being settled, and not at all while a cluster is being committed.
#[derive(Default)]
pub(super) struct Meets {
    lasting: super::RefCell<super::HashMap<Vec<Factor>, Rc<Descr>>>,
    settling: super::RefCell<super::HashMap<Vec<Factor>, Rc<Descr>>>,
    /// How many meets were built to be kept, and for which sets.
    #[cfg(test)]
    pub(super) builds: std::cell::Cell<usize>,
    #[cfg(test)]
    pub(super) sets_built: super::RefCell<super::HashSet<Vec<Factor>>>,
}

impl Meets {
    fn met(&self, cx: TyCtx<'_>, types: &[Factor], build: impl FnOnce() -> Descr) -> Rc<Descr> {
        let table = match cx.types_lifetime(types.iter().flat_map(|factor| factor.types())) {
            super::recursive::AnswerLifetime::Lasting => &self.lasting,
            super::recursive::AnswerLifetime::Settle => &self.settling,
            super::recursive::AnswerLifetime::Root => {
                return Rc::new(build());
            }
        };
        if let Some(met) = table.borrow().get(types) {
            return Rc::clone(met);
        }
        #[cfg(test)]
        self.count_build(types);
        let met = Rc::new(build());
        table.borrow_mut().insert(types.to_vec(), Rc::clone(&met));
        met
    }

    #[cfg(test)]
    fn count_build(&self, types: &[Factor]) {
        self.builds.set(self.builds.get() + 1);
        self.sets_built.borrow_mut().insert(types.to_vec());
    }

    /// The node ids of a settle are being taken back: forget their meets.
    pub(super) fn end_settle(&mut self) {
        self.settling.get_mut().clear();
    }

    /// How many meets over a settle's nodes are held.
    #[cfg(test)]
    pub(super) fn settling_held(&self) -> usize {
        self.settling.borrow().len()
    }
}

/// What a list clause DENOTES, read off its factors once.
///
/// A `ListSig` denotes `[]` (when `empty`) together with every non-empty list
/// whose first cell lies in `head`, whose cells all lie in `elem` and whose
/// terminator lies in `last`, so a whole clause says only two things: does it
/// hold `[]`, and which non-empty lists does it keep. Everything that reads a
/// list clause -- emptiness here, the normal form the persistence boundary
/// writes, the canonical rendering -- reads it through this one answer, so
/// none of them can disagree about what a clause means.
pub(crate) struct ListDenotation {
    pub(crate) holds_empty: bool,
    /// The non-empty lists the clause keeps, absent when it keeps none.
    pub(crate) non_empty: Option<NonEmptyLists>,
}

/// Every non-empty list whose first cell lies in `head`, whose cells lie in
/// `elem` and which ends in `last`, except those that lie in one of `minus`.
///
/// `head` is `None` when the first cell ranges over all of `elem`, which is
/// the homogeneous list and the one spelling of it.
///
/// A subtraction whose cells cover `elem` and whose first cell covers `head`
/// has already been taken out of `last`: removing every such list that ends in
/// `N` is ending somewhere outside `N`. What is left in `minus` are the
/// subtractions over a smaller element or a smaller head, each met with the
/// fragment, which is exact and is what makes a subtraction that removes
/// nothing recognizable.
pub(crate) struct NonEmptyLists {
    pub(crate) head: Option<Descr>,
    pub(crate) elem: Descr,
    pub(crate) last: Descr,
    pub(crate) minus: Vec<ConsCut>,
}

/// One subtraction from a list clause's non-empty fragment: every non-empty
/// list whose first cell lies in `head` (`None`: anywhere in `elem`), whose
/// cells lie in `elem` and which ends in `last`.
#[derive(PartialEq)]
pub(crate) struct ConsCut {
    pub(crate) head: Option<Descr>,
    pub(crate) elem: Descr,
    pub(crate) last: Descr,
}

/// Whether a list clause holds `[]`, read off the `empty` flags alone.
///
/// `[]` is in every positive that carries the flag and in no negative that
/// does, which is the whole rule: it touches no element, so it is the same
/// answer before and after a substitution, and the axis merge across a clause
/// set may ask it without a `TyCtx`.
pub(super) fn clause_holds_empty(c: &Conj<ListSig>) -> bool {
    c.pos.iter().all(|p| p.empty) && !c.neg.iter().any(|n| n.empty)
}

/// The non-empty fragment the positives keep before any subtraction: the
/// meet of their heads, of their elements and of their terminators.
struct Fragment<'a> {
    /// `None` when the first cell ranges over all of `elem`.
    head: Option<Coord>,
    elem: Coord,
    last: Cow<'a, Descr>,
}

impl Fragment<'_> {
    /// The set the first cell ranges over.
    fn head_or_elem<'s>(&'s self, cx: TyCtx<'s>) -> &'s Descr {
        self.head
            .as_ref()
            .map_or_else(|| self.elem.descr(cx), |head| head.descr(cx))
    }
}

/// The fragment of a clause's positives, `None` when it is empty, which a
/// positive that holds only `[]` forces.
fn positive_fragment<'a>(cx: TyCtx<'a>, c: &Conj<ListSig>) -> Option<Fragment<'a>> {
    let mut head = Evidence::Unconstrained;
    let mut elem = Evidence::Unconstrained;
    let mut last = Evidence::Unconstrained;
    for p in &c.pos {
        let cons = p.cons?;
        if cons.head != cons.elem {
            head = head.meet(cx, cons.head);
        }
        elem = elem.meet(cx, cons.elem);
        last = last.meet(cx, cons.last);
    }
    let elem_met = elem.fragment(Descr::any)?;
    let last = last.fragment(Descr::any_terminator)?.into_cow(cx);
    let head = match head {
        Evidence::Unconstrained => None,
        // One positive already keeps its first cell inside its cells, so the
        // meet with them would only restate it -- and would read a type
        // variable in both as two atoms with nothing in common.
        narrowed if c.pos.len() == 1 => {
            let head = narrowed.fragment(Descr::any)?;
            if head.descr(cx).is_empty(cx) {
                return None;
            }
            Some(head)
        }
        narrowed => {
            let met = narrowed.meet_with(cx, &elem).fragment(Descr::any)?;
            (!elem_met.descr(cx).diff(met.descr(cx)).is_empty(cx)).then_some(met)
        }
    };
    Some(Fragment {
        head,
        elem: elem_met,
        last,
    })
}

/// Raw differences are pure in their operands once both ids are permanent.
#[derive(Default)]
pub(super) struct ElementDifferences {
    by_operands: super::RefCell<super::HashMap<(Ty, Ty), Rc<Descr>>>,
    #[cfg(test)]
    pub(super) builds: std::cell::Cell<usize>,
}

impl ElementDifferences {
    /// Emptiness depends on the current recursive proof, even on a cache hit.
    pub(super) fn is_empty(&self, cx: TyCtx<'_>, elem: &Coord, cut: Ty) -> bool {
        let build = || {
            #[cfg(test)]
            self.builds.set(self.builds.get() + 1);
            elem.descr(cx).diff(cx.descr(&cut))
        };
        let Coord::Interned(source) = *elem else {
            return build().is_empty(cx);
        };
        if cx.attrs(&source).unsettled() || cx.attrs(&cut).unsettled() || !cx.recursion.committing.is_empty() {
            return build().is_empty(cx);
        }
        let difference = Rc::clone(
            self.by_operands
                .borrow_mut()
                .entry((source, cut))
                .or_insert_with(|| Rc::new(build())),
        );
        difference.is_empty(cx)
    }
}

/// How much of a fragment a subtraction takes out.
enum CutReach {
    /// Every list of the fragment whose terminator lies in the cut's `last`.
    Covers,
    /// The cut covers every cell but only some first cells, so it removes a
    /// rectangle of (first cell, terminator) pairs.
    Rectangle,
    /// The cut leaves some cell of `elem` outside it, which a list can hold, so
    /// it removes only lists that keep to the cut's cells.
    Smaller,
}

fn cut_reach(cx: TyCtx<'_>, fragment: &Fragment<'_>, cut: ConsSig) -> CutReach {
    if !cx.element_differences.is_empty(cx, &fragment.elem, cut.elem) {
        return CutReach::Smaller;
    }
    let covers_head = (fragment.head.is_none() && cut.head == cut.elem)
        || fragment.head_or_elem(cx).diff(cx.descr(&cut.head)).is_empty(cx);
    if covers_head {
        CutReach::Covers
    } else {
        CutReach::Rectangle
    }
}

/// The terminators left once every subtraction that covers the fragment has
/// taken its own out, or `None` when no list is left.
///
/// A list escapes a subtraction over a smaller element by holding one cell
/// outside it, and one list can hold such a cell for every such subtraction at
/// once, so those never empty the fragment. A subtraction that covers every
/// cell but only some first cells removes a rectangle of (first cell,
/// terminator) pairs; those rectangles, with the terminators the covering
/// subtractions left, are the whole of the emptiness question, and it is the
/// rectangle-union question [`phi_tuple`] answers for tuples.
fn surviving_terminators<'f>(
    cx: TyCtx<'_>,
    cuts: &[(ConsSig, CutReach)],
    fragment: &'f Fragment<'_>,
) -> Option<Cow<'f, Descr>> {
    let mut last = Cow::Borrowed(&*fragment.last);
    let mut rectangles: Vec<[&Descr; 2]> = Vec::new();
    for (cut, reach) in cuts {
        match reach {
            CutReach::Covers => last = Cow::Owned(last.diff(cx.descr(&cut.last))),
            CutReach::Rectangle => rectangles.push([cx.descr(&cut.head), cx.descr(&cut.last)]),
            CutReach::Smaller => {}
        }
    }
    if last.is_empty(cx) {
        return None;
    }
    let survives = rectangles.is_empty() || !phi_tuple(cx, &[fragment.head_or_elem(cx), &*last], &rectangles);
    survives.then_some(last)
}

/// Each subtraction of a clause with how much of the fragment it takes.
fn reaches(cx: TyCtx<'_>, c: &Conj<ListSig>, fragment: &Fragment<'_>) -> Vec<(ConsSig, CutReach)> {
    c.neg
        .iter()
        .filter_map(|n| n.cons)
        .map(|cut| (cut, cut_reach(cx, fragment, cut)))
        .collect()
}

/// `None` when the clause denotes nothing.
pub(crate) fn list_denotation(cx: TyCtx<'_>, c: &Conj<ListSig>) -> Option<ListDenotation> {
    let holds_empty = clause_holds_empty(c);
    let just_empty = || {
        holds_empty.then_some(ListDenotation {
            holds_empty: true,
            non_empty: None,
        })
    };
    let Some(mut fragment) = positive_fragment(cx, c) else {
        return just_empty();
    };
    let mut cuts = reaches(cx, c, &fragment);
    let Some(last) = surviving_terminators(cx, &cuts, &fragment).map(Cow::into_owned) else {
        return just_empty();
    };
    fragment.last = Cow::Owned(last);
    if cuts.iter().any(|(_, reach)| matches!(reach, CutReach::Rectangle)) {
        absorb_whole_cuts(cx, &mut fragment, &cuts);
        cuts = reaches(cx, c, &fragment);
    }
    let mut minus: Vec<ConsCut> = Vec::new();
    for (n, reach) in cuts {
        if matches!(reach, CutReach::Covers) {
            continue;
        }
        let cut_elem = fragment.elem.descr(cx).intersect(cx.descr(&n.elem));
        if cut_elem.is_empty(cx) {
            continue;
        }
        let cut_last = fragment.last.intersect(cx.descr(&n.last));
        if cut_last.is_empty(cx) {
            continue;
        }
        let Some(cut_head) = cut_head(cx, &fragment, n, &cut_elem) else {
            continue;
        };
        let cut = ConsCut {
            head: cut_head,
            elem: cut_elem,
            last: cut_last,
        };
        if !minus.contains(&cut) {
            minus.push(cut);
        }
    }
    let Fragment { head, elem, last } = fragment;
    Some(ListDenotation {
        holds_empty,
        non_empty: Some(NonEmptyLists {
            head: head.map(|head| head.into_cow(cx).into_owned()),
            elem: elem.into_cow(cx).into_owned(),
            last: last.into_owned(),
            minus,
        }),
    })
}

/// Fold into the fragment every subtraction that takes a whole side of it.
///
/// A subtraction that covers every cell and every first cell takes its
/// terminators out of `last`. One that covers every cell and every
/// terminator takes its first cells out of `head`. Either leaves a fragment
/// that is again one rectangle, so it is written as one rather than as a
/// subtraction, and one set has one spelling. Taking one side can make
/// another subtraction cover a whole side, so this runs until none does.
fn absorb_whole_cuts(cx: TyCtx<'_>, fragment: &mut Fragment<'_>, cuts: &[(ConsSig, CutReach)]) {
    loop {
        let mut moved = false;
        for (cut, _) in cuts {
            match cut_reach(cx, fragment, *cut) {
                CutReach::Covers => {
                    let rest = fragment.last.diff(cx.descr(&cut.last));
                    if !fragment.last.is_subtype(cx, &rest) {
                        fragment.last = Cow::Owned(rest);
                        moved = true;
                    }
                }
                CutReach::Rectangle
                    if fragment.last.diff(cx.descr(&cut.last)).is_empty(cx)
                        && !fragment.head_or_elem(cx).is_disjoint(cx, cx.descr(&cut.head)) =>
                {
                    let rest = fragment.head_or_elem(cx).diff(cx.descr(&cut.head));
                    fragment.head = Some(Coord::Built(Box::new(rest)));
                    moved = true;
                }
                CutReach::Rectangle | CutReach::Smaller => {}
            }
        }
        if !moved {
            return;
        }
    }
}

/// The first cells a subtraction takes out of the fragment: `Some(None)` when
/// it takes them from all of `cut_elem`, and `None` when it takes none.
fn cut_head(cx: TyCtx<'_>, fragment: &Fragment<'_>, cut: ConsSig, cut_elem: &Descr) -> Option<Option<Descr>> {
    if fragment.head.is_none() && cut.head == cut.elem {
        return Some(None);
    }
    let met = fragment.head_or_elem(cx).intersect(cx.descr(&cut.head));
    if met.is_empty(cx) {
        return None;
    }
    Some((!cut_elem.diff(&met).is_empty(cx)).then_some(met))
}

/// Whether a list clause denotes nothing: it holds no `[]` and no non-empty
/// list. This is [`list_denotation`] being absent, decided without building
/// the denotation's subtractions.
/// A clause that is the meet of two tuples of one arity and nothing else: no
/// negation of that arity and no equality between coordinates. Such a meet is
/// empty exactly when the two disagree on some coordinate, which each
/// coordinate's own disjointness decides without the meet being built.
fn two_plain_tuples(c: &Conj<TupleSig>) -> Option<(&TupleSig, &TupleSig)> {
    let [a, b] = c.pos.as_slice() else {
        return None;
    };
    let arity = a.elems.len();
    let plain = b.elems.len() == arity
        && a.equal.is_empty()
        && b.equal.is_empty()
        && !c.neg.iter().any(|n| n.elems.len() == arity);
    plain.then_some((a, b))
}

/// A clause that is the meet of two non-empty lists, each a first cell on a
/// known tail, and nothing else. `[h1 | t1] ∧ [h2 | t2]` is `[h1 ∧ h2 | t1 ∧ t2]`,
/// so it is empty exactly when the heads or the tails are disjoint.
fn two_exact_cells(c: &Conj<ListSig>) -> Option<(ConsSig, ConsSig)> {
    let [a, b] = c.pos.as_slice() else {
        return None;
    };
    if !c.neg.is_empty() || a.empty || b.empty {
        return None;
    }
    let (a, b) = (a.cons?, b.cons?);
    (a.tail.is_some() && b.tail.is_some()).then_some((a, b))
}

pub(crate) fn list_clause_empty(cx: TyCtx<'_>, c: &Conj<ListSig>) -> bool {
    !clause_holds_empty(c) && keeps_no_non_empty_list(cx, c)
}

/// Whether a list clause holds no list but, at most, `[]`.
pub(super) fn keeps_no_non_empty_list(cx: TyCtx<'_>, c: &Conj<ListSig>) -> bool {
    if c.has_exact_tail() {
        if let Some((a, b)) = two_exact_cells(c) {
            return cx.descr(&a.head).is_disjoint(cx, cx.descr(&b.head))
                || super::split::cell_tails(cx, a).is_disjoint(cx, &super::split::cell_tails(cx, b));
        }
        return super::split::list_clause_pieces(cx, c, &mut FirstPiece).is_continue();
    }
    let Some(fragment) = positive_fragment(cx, c) else {
        return true;
    };
    surviving_terminators(cx, &reaches(cx, c, &fragment), &fragment).is_none()
}

pub(crate) fn resource_clause_empty(cx: TyCtx<'_>, c: &Conj<ResourceSig>) -> bool {
    let mut payload = match c.pos.first() {
        Some(first) => Cow::Borrowed(cx.descr(&first.payload)),
        None => Cow::Owned(Descr::any()),
    };
    for p in c.pos.iter().skip(1) {
        payload = Cow::Owned(payload.intersect(cx.descr(&p.payload)));
    }
    if !c.pos.is_empty() && payload.is_empty(cx) {
        return true;
    }
    if c.neg.is_empty() {
        return false;
    }
    c.neg.iter().any(|n| payload.diff(cx.descr(&n.payload)).is_empty(cx))
}

fn arrow_input(sig: &ArrowSig) -> Descr {
    Descr::tuple_of(sig.args.clone())
}

/// Whether two closure literals can name ONE value: the same brand, or either
/// one anonymous — an anonymous literal is every brand at once.
fn closure_brands_meet(a: Option<ClosureTarget>, b: Option<ClosureTarget>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a == b,
        _ => true,
    }
}

/// Whether every brand `pos` names, `neg` names too. An anonymous `neg`
/// subtracts every brand; a branded `neg` subtracts only its own, and never
/// covers an anonymous `pos`, which names every other brand as well.
fn closure_brand_inside(pos: Option<ClosureTarget>, neg: Option<ClosureTarget>) -> bool {
    match (pos, neg) {
        (_, None) => true,
        (Some(pos), Some(neg)) => pos == neg,
        (None, Some(_)) => false,
    }
}

pub(crate) fn func_clause_empty(cx: TyCtx<'_>, c: &Conj<ArrowSig>) -> bool {
    if cx.exact_arrow_evidence {
        // Distinct signatures are independent evidence. The conjunction contradicts
        // itself only if the same predicate is both required and excluded.
        return c.pos.iter().any(|arrow| c.neg.contains(arrow));
    }
    let p = &c.pos;
    let n = &c.neg;

    // A function takes one number of arguments, so arrows of different
    // arities share no function.
    let arity = p.first().map(|sig| sig.args.len());
    if p.iter().any(|sig| Some(sig.args.len()) != arity) {
        return true;
    }

    let pos_lits: Vec<&ClosureLit> = p.iter().filter_map(|s| s.lit.as_ref()).collect();
    // A closure holds exactly one value per capture slot, so a literal whose
    // capture TYPE is empty denotes nothing -- however it got that way. An
    // anonymous literal is every brand at once, so it MERGES with a branded
    // one instead of staying distinct from it, and the merged literal's
    // capture is the two captures' intersection; one brand at two capture
    // types merges the same way. Asking each literal about its own captures
    // covers both, where the pairwise loop below can only see pairs that
    // survived the merge.
    if pos_lits
        .iter()
        .any(|lit| lit.captures.iter().any(|c| cx.descr(c).is_empty(cx)))
    {
        return true;
    }
    for i in 0..pos_lits.len() {
        for j in (i + 1)..pos_lits.len() {
            if !closure_brands_meet(pos_lits[i].fn_id, pos_lits[j].fn_id)
                || pos_lits[i].captures.len() != pos_lits[j].captures.len()
            {
                return true;
            }
            for (a, b) in pos_lits[i].captures.iter().zip(&pos_lits[j].captures) {
                if cx.descr(a).intersect(cx.descr(b)).is_empty(cx) {
                    return true;
                }
            }
        }
    }

    'next_neg_lit: for negj in n {
        let Some(neg_lit) = &negj.lit else {
            continue;
        };
        let mut found_matching_pos = false;
        for posi in p {
            let Some(pos_lit) = &posi.lit else {
                continue;
            };
            if !closure_brand_inside(pos_lit.fn_id, neg_lit.fn_id) || pos_lit.captures.len() != neg_lit.captures.len() {
                continue;
            }
            found_matching_pos = true;
            // The clause is empty only when the positive capture space is
            // fully covered by the negated capture space: P \ N = empty iff
            // P ⊆ N.
            let pos_subset_of_neg = pos_lit
                .captures
                .iter()
                .zip(&neg_lit.captures)
                .all(|(pc, nc)| cx.descr(pc).diff(cx.descr(nc)).is_empty(cx));
            if pos_subset_of_neg {
                return true;
            }
        }
        if found_matching_pos {
            continue 'next_neg_lit;
        }
    }

    // An arrow takes away functions of its own arity only, so a clause that
    // states no arity keeps the functions of every other one.
    let Some(arity) = arity else {
        return false;
    };
    let mut plain_negs = n
        .iter()
        .filter(|negj| negj.lit.is_none() && negj.args.len() == arity)
        .peekable();
    if plain_negs.peek().is_none() {
        return false;
    }
    let n_pos = p.len();
    let pos_inputs: Vec<Descr> = p.iter().map(arrow_input).collect();
    'next_neg: for negj in plain_negs {
        let s = arrow_input(negj);
        let v = cx.descr(&negj.ret);
        for mask in 0u32..(1u32 << n_pos) {
            let mut union_in = Descr::none();
            let mut inter_out = Descr::any();
            for (i, pi) in p.iter().enumerate().take(n_pos) {
                if (mask >> i) & 1 == 1 {
                    union_in = union_in.union(cx, &pos_inputs[i]);
                } else {
                    inter_out = inter_out.intersect(cx.descr(&pi.ret));
                }
            }
            if s.diff(&union_in).is_empty(cx) {
                continue;
            }
            if inter_out.diff(v).is_empty(cx) {
                continue;
            }
            continue 'next_neg;
        }
        return true;
    }
    false
}

#[cfg(test)]
#[path = "emptiness_test.rs"]
mod emptiness_test;
