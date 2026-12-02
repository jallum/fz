//! Per-axis emptiness algorithms for the interned descriptor kernel.

use crate::types::ClosureTarget;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

use super::conj::Conj;
use super::descr::Descr;
use super::sigs::{ArrowSig, ClosureLit, ConsSig, ListSig, MapDomain, MapField, MapSig, ResourceSig, TupleSig};
use super::split::{Pieces, clause_pieces, inhabited_pieces};
use super::{Coord, MapKey, Ty, TyCtx};
use std::rc::Rc;

pub(crate) fn tuple_clause_empty(cx: TyCtx<'_>, c: &Conj<TupleSig>) -> bool {
    let Some(first) = c.pos.first() else {
        return false;
    };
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
struct FirstPiece;

impl Pieces for FirstPiece {
    fn count_step(cx: TyCtx<'_>) {
        #[cfg(any(test, feature = "test-support"))]
        cx.count_tuple_emptiness_step();
        let _ = cx;
    }

    fn piece(&mut self, _product: &[&Descr], _piece: &[&Descr]) -> ControlFlow<()> {
        ControlFlow::Break(())
    }
}

/// The positive fold's evidence about one coordinate of the NONEMPTY fragment
/// of a list-clause intersection ("unknown is not none"): before any sig is
/// folded the coordinate is unconstrained -- a distinct state from proven
/// empty. `Empty` absorbs everything folded after it.
enum Evidence {
    Unconstrained,
    Empty,
    Inhabited(Coord),
}

impl Evidence {
    /// Fold one positive sig's constraint on this coordinate. Every
    /// transition is a plain set intersection, so inhabited evidence degrades
    /// to `Empty` only on a genuine set fact.
    fn meet(self, cx: TyCtx<'_>, ty: Ty) -> Self {
        let next = match self {
            Self::Empty => return Self::Empty,
            Self::Unconstrained => Coord::Interned(ty),
            Self::Inhabited(prev) => Coord::Built(Box::new(prev.descr(cx).intersect(cx.descr(&ty)))),
        };
        if next.descr(cx).is_empty(cx) {
            Self::Empty
        } else {
            Self::Inhabited(next)
        }
    }

    /// The coordinate's descriptor, `top` when nothing constrained it, and
    /// `None` meaning ONLY "proven empty".
    fn fragment(self, top: impl FnOnce() -> Descr) -> Option<Coord> {
        match self {
            Self::Unconstrained => Some(Coord::Built(Box::new(top()))),
            Self::Empty => None,
            Self::Inhabited(d) => Some(d),
        }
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
    head: Option<Cow<'a, Descr>>,
    elem: Coord,
    last: Cow<'a, Descr>,
}

impl Fragment<'_> {
    /// The set the first cell ranges over.
    fn head_or_elem<'s>(&'s self, cx: TyCtx<'s>) -> &'s Descr {
        self.head.as_deref().unwrap_or_else(|| self.elem.descr(cx))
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
    let elem = elem.fragment(Descr::any)?;
    let last = last.fragment(Descr::any_terminator)?.into_cow(cx);
    let head = match head {
        Evidence::Unconstrained => None,
        // One positive already keeps its first cell inside its cells, so the
        // meet with them would only restate it -- and would read a type
        // variable in both as two atoms with nothing in common.
        narrowed if c.pos.len() == 1 => {
            let head = narrowed.fragment(Descr::any)?.into_cow(cx);
            if head.is_empty(cx) {
                return None;
            }
            Some(head)
        }
        narrowed => {
            let met: Cow<'a, Descr> = Cow::Owned(narrowed.fragment(Descr::any)?.descr(cx).intersect(elem.descr(cx)));
            if met.is_empty(cx) {
                return None;
            }
            (!elem.descr(cx).diff(&met).is_empty(cx)).then_some(met)
        }
    };
    Some(Fragment { head, elem, last })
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
            head: head.map(Cow::into_owned),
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
                    fragment.head = Some(Cow::Owned(rest));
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
pub(crate) fn list_clause_empty(cx: TyCtx<'_>, c: &Conj<ListSig>) -> bool {
    if clause_holds_empty(c) {
        return false;
    }
    if c.has_exact_tail() {
        return super::split::list_clause_heads(cx, c).is_empty(cx);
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

/// A map clause: the maps every positive signature admits and no negative
/// signature does.
///
/// Following Elixir's `map_line_empty?`, a negative removes from the line
/// exactly what it constrains: at each key either signature names, the line
/// keeps what the negative does not hold there, and the clause is empty when
/// every such remainder is empty against the negatives still to come. A
/// negative whose domain admits less than the line's somewhere removes
/// nothing a key of that kind could not escape: the kinds are infinite, so a
/// fresh key of that kind exists whose value the negative rejects, and the
/// line keeps a map holding it.
pub(crate) fn map_clause_empty(cx: TyCtx<'_>, c: &Conj<MapSig>) -> bool {
    let Some((first, rest)) = c.pos.split_first() else {
        return false;
    };
    if c.neg.is_empty() && rest.is_empty() {
        return first
            .fields
            .values()
            .any(|field| !field.optional && cx.descr(&field.ty).is_empty(cx));
    }
    let mut line = MapLine::of(cx, first);
    for sig in rest {
        line.meet(cx, sig);
    }
    line.has_empty_required_field(cx) || map_line_empty(cx, &line, &c.neg)
}

/// The meet of a clause's positive signatures, as descriptors.
#[derive(Clone)]
struct MapLine {
    fields: BTreeMap<MapKey, LineField>,
    domains: Vec<Descr>,
}

#[derive(Clone)]
struct LineField {
    ty: Descr,
    optional: bool,
}

impl LineField {
    fn of(cx: TyCtx<'_>, field: MapField) -> Self {
        Self {
            ty: cx.descr(&field.ty).clone(),
            optional: field.optional,
        }
    }
}

impl MapLine {
    fn of(cx: TyCtx<'_>, sig: &MapSig) -> Self {
        Self {
            fields: sig
                .fields
                .iter()
                .map(|(key, field)| (key.clone(), LineField::of(cx, *field)))
                .collect(),
            domains: sig.domains.tys().map(|ty| cx.descr(&ty).clone()).collect(),
        }
    }

    fn field_at(&self, key: &MapKey) -> LineField {
        self.fields.get(key).cloned().unwrap_or_else(|| LineField {
            ty: self.domains[MapDomain::of_key(key) as usize].clone(),
            optional: true,
        })
    }

    fn meet(&mut self, cx: TyCtx<'_>, sig: &MapSig) {
        let keys: BTreeSet<MapKey> = self.fields.keys().chain(sig.fields.keys()).cloned().collect();
        for key in keys {
            let ours = self.field_at(&key);
            let theirs = LineField::of(cx, sig.field_at(&key));
            self.fields.insert(
                key,
                LineField {
                    ty: ours.ty.intersect(&theirs.ty),
                    optional: ours.optional && theirs.optional,
                },
            );
        }
        for (domain, ty) in sig.domains.iter() {
            let slot = &mut self.domains[domain as usize];
            *slot = slot.intersect(cx.descr(&ty));
        }
    }

    fn has_empty_required_field(&self, cx: TyCtx<'_>) -> bool {
        self.fields
            .values()
            .any(|field| !field.optional && field.ty.is_empty(cx))
    }

    /// Whether every key kind the line allows, the negative allows too.
    fn domains_within(&self, cx: TyCtx<'_>, negative: &MapSig) -> bool {
        negative
            .domains
            .iter()
            .all(|(domain, ty)| self.domains[domain as usize].is_subtype(cx, cx.descr(&ty)))
    }
}

fn map_line_empty(cx: TyCtx<'_>, line: &MapLine, negatives: &[MapSig]) -> bool {
    let Some((negative, rest)) = negatives.split_first() else {
        return false;
    };
    if !line.domains_within(cx, negative) {
        return map_line_empty(cx, line, rest);
    }
    let keys: BTreeSet<&MapKey> = line.fields.keys().chain(negative.fields.keys()).collect();
    keys.into_iter().all(|key| {
        let ours = line.field_at(key);
        let theirs = negative.field_at(key);
        let remainder = LineField {
            ty: ours.ty.diff(cx.descr(&theirs.ty)),
            optional: ours.optional && !theirs.optional,
        };
        if !remainder.optional && remainder.ty.is_empty(cx) {
            return true;
        }
        let mut next = line.clone();
        next.fields.insert(key.clone(), remainder);
        map_line_empty(cx, &next, rest)
    })
}

#[cfg(test)]
#[path = "emptiness_test.rs"]
mod emptiness_test;
