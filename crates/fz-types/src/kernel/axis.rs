//! The rewrites that make one DNF axis a function of the set it denotes.
//!
//! An axis denotes the UNION of its clauses, and three rewrites follow from
//! that alone:
//!
//! - a clause that denotes nothing is the union's identity and is dropped
//!   (`A ∨ ∅ = A`);
//! - a clause the union of the others already covers adds nothing and is
//!   dropped (`A ⊆ B₁ ∨ … ∨ Bₙ ⇒ A ∨ B₁ ∨ … ∨ Bₙ = B₁ ∨ … ∨ Bₙ`), exact
//!   duplicates being the degenerate case;
//! - an axis whose clauses between them cover the axis IS that axis's top, and
//!   collapses to it, written as the ONE clause with no factors at all. The
//!   lattice reaches a top through ordinary clauses —
//!   `empty_list() ∨ non_empty_list(any, terminator)` is every list, `{any, any} ∨
//!   ¬{any, any}` is every tuple — and without this the one set takes one
//!   identity per spelling the arena happens to mint.
//!
//! Each rewrites a descriptor to a semantically EQUAL one, so emptiness and
//! subtyping answers are unchanged; only the clause list shrinks. Equal under
//! the relation the CALCULATOR answers with, which is the only relation there
//! is. An axis rule that reasons about a clause as a plain set of values can
//! outrun the kernel's own containment — see the resource rule below for the
//! case where it does — and a rule that outruns it drops clauses the union
//! they are folded into does not contain.
//!
//! The tuple axis has a fourth, because a union of products can be CARVED
//! into products more than one way and neither carving's clauses contain the
//! other's: `Types::carve_tuple_rects` rewrites both carvings to one. It is the only
//! rewrite here that can grow a clause rather than remove one, and the only
//! one that mints a type.
//!
//! # One spelling of the top
//!
//! The top of every axis is the clause with no factors, [`Conj::top`] — the
//! spelling `Descr::any()` already writes on all five axes. Nothing else is a
//! spelling of it: an axis written as the one list sig that admits `[]` and
//! cells of any element ending in any terminator, and an axis written
//! `[Conj::top()]`, denote one set, and two descriptors that denote one set
//! take two ids. So a single plain clause that IS the axis top is rewritten
//! to the contentless clause here, at the same boundary, and
//! `t.any_list()` and `[] ∨ non_empty_list(any, terminator)` land on it. The
//! list axis's top is every list, improper ones included: `t.list(any)` is
//! the proper lists only, a strictly smaller set that keeps its own clause.
//!
//! What that costs is that a reader projecting a positive sig off a list or
//! resource clause has to read a contentless clause as the widest sig —
//! every list, `resource(any)` — rather than as "no list at all". `as_pure_list`
//! and `pure_resource` do; `list_element_type` and `resource_payload_type`
//! already did; `format` renders the axis top as the widest type a user could
//! write.
//!
//! # Whether an axis is its top
//!
//! One rule, [`axis_is_top`], for all five axes. A clause with no factors
//! constrains nothing, so an axis carrying one is its top outright. Otherwise
//! the axis is asked what its clauses' positive sigs say
//! ([`AxisView::plain_top`]), and only what that cannot settle reaches the
//! exact calculator question.
//!
//! The split falls where it does because a clause carrying a NEGATIVE factor
//! carves a set no sig comparison can read. A finite union of positive-only
//! tuple clauses is never every tuple — a positive `TupleSig` fixes an arity,
//! and arity is unbounded — and a finite union of positive-only map clauses is
//! never every map, for the same reason about struct tags. But `{any, any} ∨
//! ¬{any, any}` IS every tuple, and `%{k: any} ∨ ¬%{k: any}` is every map, so
//! "this axis has no top to reach" would be false. Lists and resources answer
//! their positive-only case exactly, reading the verdict off the kernel's own
//! clause-emptiness rule rather than off set reasoning, and go to the
//! calculator for the rest.
//!
//! What those two rules ask of a child — "is this every value" — is a question
//! about the DENOTATION, and `Descr::is_full` is its one implementation. A
//! structural reading would answer no for an `any` written some other way,
//! which the unabsorbed callable axis makes reachable (`f ∨ ¬f` is every
//! callable in two clauses), and `[x]` and `[any]` would take two ids and two
//! canonical forms for one set of lists.
//!
//! `Types::intern` is the authority: it applies them at the persistence
//! boundary, so an interned descriptor arrives already rewritten and identity
//! is assigned to the rewritten form. [`TyCanon`](super::canon) is the second
//! caller, for the one descriptor it still builds ITSELF — a list clause's
//! intersected element fragment is a `Descr` that never reaches the interner,
//! and rendering one unrewritten would report two carvings of a type as two
//! types. One function each way, so the boundary and the rendering cannot
//! drift apart.
//!
//! Absorption reaches the tuple, list, resource and map axes. The callable
//! axis is excluded, on three measured facts about the shapes that axis
//! holds: an arrow carries MORE than the set it denotes, and each surplus
//! has a reader that takes it back out.
//!
//! A LIT-FREE arrow is how the compiler writes a record down. `ActivationKey`
//! keeps a specialization's canonical inputs and result as one arrow's params
//! and result and reads them back with `Types::arrow_params`, and a resolved
//! `@spec` is decomposed by `arrow_params`/`arrow_result` the same way. The
//! kernel meanwhile calls `(any, int) -> any` EVERY function of two arguments
//! — an arrow whose result is every value constrains nothing a function of
//! its arity could fail, which `emptiness::func_clause_empty` decides outright
//! — so a rule that wrote a clause as the set it denotes would replace any
//! such arrow with its arity's top, `(none, none) -> any`. `arrow_params` then
//! answers a row of `none` where the inputs were, and a declared signature is
//! gone. An activation key escapes only because its
//! result slot is the unknown `r0` and not `any`; a declared callable
//! parameter does not, and the target fixtures hold those by the dozen.
//! `axis_test` pins the collapse against the params the same arrow still
//! hands back.
//!
//! A LIT-BEARING arrow's `args` and `ret` are evidence `func_clause_empty`
//! does not read, so two specializations of one lambda are mutually subtypes
//! and a rule reading the denotation alone would merge them — stated once, and
//! pinned against the planner that reads them, by `semantic`'s
//! `activation_input_rows_keep_arrows_that_differ_only_where_subtyping_is_blind`.
//! Input row coverage retains literal shapes and their positions as described
//! in [`super::Types::row_column_dominates`]. Absorption within the callable
//! axis itself must preserve the signatures which later consumers read.
//!
//! A closure literal's CAPTURE LAYOUT is the third, and here the kernel
//! ENDORSES the containment rather than refusing it: the capture-subset rule
//! in `func_clause_empty` makes `closure[f]([mailbox]) ⊆ closure[f]([any])`,
//! so absorbing the narrower clause into the wider one would be exact — and
//! would still erase an environment, because `Types::callable_clauses` hands
//! transport the captures of every clause it finds, narrower ones included.
//! Absorb the axis and
//! `transport_relation_incremental_test::a_nested_source_union_retains_both_environments_of_the_same_function`
//! fails: one source union stops naming the same lambda with a `[mailbox]`
//! environment beside its `[any]` one.
//!
//! That axis keeps its exact-duplicate dedupe instead. Dropping what denotes
//! nothing is safe there and reaches all five. This is the one statement of
//! that exclusion; every other site points here.

use std::collections::{BTreeMap, BTreeSet};

use super::TyCtx;
use super::conj::Conj;
use super::descr::Descr;
use super::dnf::is_dnf_top;
use super::emptiness::{self, ListDenotation, NonEmptyLists};
use super::map_line;
use super::sigs::{ArrowSig, ConsSig, ListSig, MapDomain, MapSig, ResourceSig, TupleSig};
use super::{Coord, Ty};

/// Install one axis's clauses into an otherwise contentless descriptor. The
/// axis's containment questions are then asked of the shared type calculator
/// rather than of a per-axis rule.
pub(super) type InstallAxis<T> = fn(&mut Descr, Vec<Conj<T>>);

/// One axis, named once: how to put a clause list into a descriptor and how to
/// read it back out. Every caller here works through a view rather than
/// spelling the field, so an axis is one name rather than a closure per site.
pub(super) struct AxisView<T: 'static> {
    pub(super) install: InstallAxis<T>,
    /// `wider ⊇ narrower` for two clauses OF THIS AXIS, by sufficient
    /// conditions only: `false` means "not proven", never "proven not". It
    /// reads the clauses' own interned children, so it asks the memoized
    /// calculator and costs a cache hit.
    pub(super) clause_covers: fn(&Conj<T>, &Conj<T>, IsSubtype<'_>) -> bool,
    /// What this axis can say about one clause against the surviving siblings
    /// without descriptor arithmetic. `Unproven` is the only answer that costs
    /// the exact union question.
    pub(super) coverage: CoverageRule<T>,
    /// What this axis can say about "do these clauses cover the whole axis"
    /// from their positive sigs alone. Asked only where every clause is one
    /// positive sig and nothing else; anything carrying a negative factor goes
    /// straight to the calculator, so this rule never has to reason about a
    /// carved-out set.
    pub(super) plain_top: PlainTopRule<T>,
}

/// `narrower ⊆ wider` for two interned types. Injected so every answer comes
/// from `Types`' comparison cache, and it is the ONLY question this module
/// asks of the calculator.
pub(super) type IsSubtype<'a> = &'a dyn Fn(&Ty, &Ty) -> bool;

/// One axis's structural reading of "is this clause inside its siblings".
pub(super) type CoverageRule<T> = fn(TyCtx<'_>, &Conj<T>, &[&Conj<T>], IsSubtype<'_>) -> Coverage;

/// One axis's reading of its own saturation, from the positive sigs of clauses
/// that carry nothing else.
pub(super) type PlainTopRule<T> = fn(TyCtx<'_>, &[&T]) -> Coverage;

/// What an axis can prove structurally about a containment — of one clause in
/// its siblings, or of the whole axis in its clauses. The same three answers
/// serve both, because both end at the same exact question.
///
/// Both verdicts are PROOFS; an axis that is merely unable to see a way for the
/// containment to hold answers `Unproven` and lets the calculator decide. The
/// difference matters: a `NotCovered` that was only a failure to see would hand
/// one set two identities.
pub(super) enum Coverage {
    /// Proven contained.
    Covered,
    /// Proven NOT contained, so the exact question would only say so again.
    NotCovered,
    /// Neither, so the exact question has to be asked.
    Unproven,
}

/// The union operand here is a DESCRIPTOR, never an interned type: a question
/// must not mint an id, so the siblings' coordinates are folded with
/// `Descr::union` and only the containment itself goes through the
/// calculator's cache.
///
/// A clause is inside a union of products only if each of its POSITIONS is
/// inside the union of the same position over the siblings — a product is not
/// the product of its projections, but it is contained in one, so this
/// direction is sound as a filter.
///
/// Every same-arity sibling contributes, overlapping or not. Restricting the
/// fold to siblings that actually overlap makes the filter sharper, but
/// deciding overlap costs a disjointness question per sibling and coordinate,
/// and that measured well above what the sharper filter saves. A superset
/// union still proves NOT covered, which is the only verdict this filter is
/// for.
fn positionwise_gate(cx: TyCtx<'_>, clause: &[Ty], mut siblings: Vec<&TupleSig>) -> Coverage {
    siblings.retain(|sig| sig.elems.len() == clause.len());
    // Pairwise containment has already ruled out every sibling on its own.
    if siblings.len() < 2 {
        return Coverage::NotCovered;
    }
    for (position, ours) in clause.iter().enumerate() {
        if siblings.iter().any(|sibling| sibling.elems[position] == *ours) {
            continue;
        }
        let reachable = siblings.iter().fold(Descr::none(), |acc, sibling| {
            acc.union(cx, cx.descr(&sibling.elems[position]))
        });
        if !cx.descr(ours).is_subtype(cx, &reachable) {
            return Coverage::NotCovered;
        }
    }
    Coverage::Unproven
}

/// Every clause of `wider` is a factor of `narrower`, so `narrower` is a
/// conjunction of at least as many constraints. Axis-independent, and what
/// makes an exact duplicate cover its twin.
fn factors_are_superset<T: PartialEq>(wider: &Conj<T>, narrower: &Conj<T>) -> bool {
    wider.pos.iter().all(|p| narrower.pos.contains(p)) && wider.neg.iter().all(|n| narrower.neg.contains(n))
}

/// The one positive sig of a clause that carries nothing else. Every
/// structural rule here reads this shape and nothing more: a clause with a
/// negative factor describes a carved-out set that no sig comparison can see.
fn plain_sig<T>(clause: &Conj<T>) -> Option<&T> {
    match (clause.pos.as_slice(), clause.neg.as_slice()) {
        ([sig], []) => Some(sig),
        _ => None,
    }
}

/// Whether `a`'s first cell lies in `b`'s. Two lists whose first cells range
/// over all their cells are ordered by their cells alone, so no question is
/// put for them.
fn heads_within(a: ConsSig, b: ConsSig, subtype: &dyn Fn(&Ty, &Ty) -> bool) -> bool {
    (a.head == a.elem && b.head == b.elem) || subtype(&a.head, &b.head)
}

/// The one positive list sig of a clause that carries nothing else and keeps
/// non-empty lists.
pub(super) fn plain_cons(clause: &Conj<ListSig>) -> Option<ListSig> {
    plain_sig(clause).filter(|sig| sig.cons.is_some()).cloned()
}

/// Every clause's one positive sig, or `None` as soon as a clause carries
/// anything else.
pub(super) fn plain_sigs<'a, T>(clauses: impl IntoIterator<Item = &'a Conj<T>>) -> Option<Vec<&'a T>> {
    clauses.into_iter().map(plain_sig).collect()
}

pub(super) const TUPLES: AxisView<TupleSig> = AxisView {
    install: |d, clauses| d.tuples = clauses,
    // Products of non-empty sets compare coordinatewise: `∏Aᵢ ⊆ ∏Bᵢ` exactly
    // when every `Aᵢ ⊆ Bᵢ`, which is exact given an interned clause never
    // carries an empty coordinate.
    clause_covers: |wider, narrower, sub| {
        factors_are_superset(wider, narrower)
            || match (plain_sig(narrower), plain_sig(wider)) {
                (Some(a), Some(b)) => {
                    b.equal.is_empty()
                        && a.elems.len() == b.elems.len()
                        && a.elems.iter().zip(b.elems.iter()).all(|(x, y)| sub(x, y))
                }
                _ => false,
            }
    },
    coverage: |cx, clause, siblings, _subtype| {
        let Some(ours) = plain_sig(clause) else {
            return Coverage::Unproven;
        };
        // A clause carrying a negative contributes a shape this filter cannot
        // read, so the exact question decides.
        let Some(theirs) = plain_sigs(siblings.iter().copied()) else {
            return Coverage::Unproven;
        };
        if !ours.equal.is_empty() || theirs.iter().any(|sig| !sig.equal.is_empty()) {
            return Coverage::Unproven;
        }
        positionwise_gate(cx, &ours.elems, theirs)
    },
    // A positive `TupleSig` fixes an arity, so a union of positive-only
    // clauses reaches finitely many arities, and arity is unbounded.
    plain_top: |_, _| Coverage::NotCovered,
};
pub(super) const LISTS: AxisView<ListSig> = AxisView {
    install: |d, clauses| d.lists = clauses,
    // A plain list clause has four exact dimensions: whether it admits `[]`,
    // and its non-empty fragment's first-cell, element and terminator types.
    clause_covers: |wider, narrower, sub| {
        factors_are_superset(wider, narrower)
            || match (plain_sig(narrower), plain_sig(wider)) {
                (Some(a), Some(b)) => {
                    (!a.empty || b.empty)
                        && match (a.cons, b.cons) {
                            (None, _) => true,
                            (Some(_), None) => false,
                            (Some(a), Some(b)) => {
                                b.tail.is_none_or(|tail| a.tail.is_some_and(|ours| sub(&ours, &tail)))
                                    && sub(&a.elem, &b.elem)
                                    && heads_within(a, b, sub)
                                    && sub(&a.last, &b.last)
                            }
                        }
                }
                _ => false,
            }
    },
    // No descriptor arithmetic: a list clause has two independent shapes, and
    // the two may be covered by DIFFERENT siblings, which is what pairwise
    // containment cannot see: `[] ∨ non_empty_list(int)` covers `list(int)`.
    //
    // The non-empty shape has no union-of-elements case -- a list whose
    // elements come from `A ∪ B` is in neither `[A]` nor `[B]` -- so only a
    // sibling whose element already contains ours covers any of it, and with
    // none the shape is not covered. Its first cells and terminators, though,
    // may be split across such siblings (`non_empty_list(int, :a) ∨
    // non_empty_list(int, :b)` covers `non_empty_list(int, :a | :b)`, and two
    // siblings that differ in their first cell cover a list whose first cell
    // is both); one sibling taking all of them is proven here, and a split is
    // left to the exact question.
    coverage: |_, clause, siblings, subtype| {
        let Some(ours) = plain_sig(clause) else {
            return Coverage::Unproven;
        };
        let Some(plain) = plain_sigs(siblings.iter().copied()) else {
            return Coverage::Unproven;
        };
        if clause.has_exact_tail() || siblings.iter().any(|s| s.has_exact_tail()) {
            return Coverage::Unproven;
        }
        if ours.empty && !plain.iter().any(|theirs| theirs.empty) {
            return Coverage::NotCovered;
        }
        let Some(ours) = ours.cons else {
            return Coverage::Covered;
        };
        let wider: Vec<_> = plain
            .iter()
            .filter_map(|theirs| theirs.cons)
            .filter(|theirs| (subtype)(&ours.elem, &theirs.elem))
            .collect();
        if wider
            .iter()
            .any(|theirs| heads_within(ours, *theirs, subtype) && (subtype)(&ours.last, &theirs.last))
        {
            Coverage::Covered
        } else if wider.is_empty() {
            Coverage::NotCovered
        } else {
            Coverage::Unproven
        }
    },
    // A single signature covers every nonempty list only if it accepts every
    // head, later cell and ending. Several signatures can cover the combinations
    // together. If none accepts every later cell, a long enough list can
    // contain a cell outside each signature.
    plain_top: |cx, sigs| {
        if sigs.iter().any(|s| s.cons.is_some_and(|c| c.tail.is_some())) {
            return Coverage::Unproven;
        }
        if !sigs.iter().any(|sig| sig.empty) {
            return Coverage::NotCovered;
        }
        let mut full_elements = sigs
            .iter()
            .filter_map(|sig| sig.cons)
            .filter(|cons| is_full(cx, cons.elem))
            .peekable();
        if full_elements.peek().is_none() {
            return Coverage::NotCovered;
        }
        if full_elements.any(|cons| is_full(cx, cons.head) && ends_anywhere(cx, cons.last)) {
            Coverage::Covered
        } else {
            Coverage::Unproven
        }
    },
};

/// Whether a terminator type admits every value that can end a list.
fn ends_anywhere(cx: TyCtx<'_>, last: Ty) -> bool {
    Descr::any_terminator().diff(cx.descr(&last)).is_empty(cx)
}

/// One list clause written from what it DENOTES.
///
/// A clause that keeps non-empty lists becomes ONE positive sig carrying the
/// fragment's first-cell, element and terminator types and the `[]` flag, plus
/// one negative sig per surviving subtraction, each a bare non-empty fragment.
/// The negatives' own `[]` flags were read into the positive's, so repeating
/// them would be a second spelling of one fact; a clause that keeps no
/// non-empty list is `[]` itself.
///
/// `intern` is injected because the fragment and the subtractions are
/// descriptors that this rewrite computes: giving them identity is the
/// interner's job, and only the boundary is holding it.
pub(super) fn list_clause_of(denotation: ListDenotation, intern: &mut dyn FnMut(Descr) -> Ty) -> Conj<ListSig> {
    let ListDenotation { holds_empty, non_empty } = denotation;
    let Some(NonEmptyLists {
        head,
        elem,
        last,
        minus,
    }) = non_empty
    else {
        return Conj::pos_of(ListSig::empty());
    };
    let elem = intern(elem);
    let positive = ListSig {
        empty: holds_empty,
        cons: Some(ConsSig {
            tail: None,
            head: head.map_or(elem, &mut *intern),
            elem,
            last: intern(last),
        }),
    };
    Conj {
        pos: vec![positive],
        neg: minus
            .into_iter()
            .map(|cut| {
                let elem = intern(cut.elem);
                let head = cut.head.map_or(elem, &mut *intern);
                ListSig::non_empty_headed(head, elem, intern(cut.last))
            })
            .collect(),
    }
}

/// The signatures with an uninhabited coordinate read for what they hold.
///
/// No list has a cell whose first element, elements, tail or ending has no
/// value, so such a cell goes and the signature keeps only its `[]`. A
/// negative that then holds nothing subtracts nothing, and goes too. A
/// positive that holds nothing empties its clause, which
/// [`drop_empty_clauses`] removes.
///
/// `none` is the one interned type that has no value, so no query is needed.
pub(super) fn drop_what_holds_nothing(d: &mut Descr, none: Ty) {
    for sig in d.lists.iter_mut().flat_map(|c| c.pos.iter_mut().chain(&mut c.neg)) {
        sig.cons = sig
            .cons
            .filter(|cons| ![cons.head, cons.elem, cons.last].contains(&none) && cons.tail != Some(none));
    }
    drop_negatives(&mut d.tuples, |sig| sig.elems.contains(&none));
    drop_negatives(&mut d.lists, |sig| !sig.empty && sig.cons.is_none());
    drop_negatives(&mut d.resources, |sig| sig.payload == none);
    drop_negatives(&mut d.maps, |sig| {
        sig.fields.values().any(|field| !field.optional && field.ty == none)
    });
    drop_negatives(&mut d.funcs, |sig| {
        sig.lit.as_ref().is_some_and(|lit| lit.captures.contains(&none))
    });
}

fn drop_negatives<T>(clauses: &mut [Conj<T>], holds_nothing: impl Fn(&T) -> bool) {
    for clause in clauses {
        clause.neg.retain(|sig| !holds_nothing(sig));
    }
}

/// Take a subtracted `[]` out of a clause, and write the clause as `[]` when
/// that is all it holds. Says whether it is.
///
/// A clause that holds `[]` and has a positive with no cells holds no other
/// list, whatever it subtracts: the flags alone decide, so a type variable in
/// a subtracted cell changes nothing. Any other clause is asked whether what
/// it meets and subtracts leaves a cell. That compares elements, so a clause
/// that names a type variable waits for the substitution.
pub(super) fn write_as_empty_list(
    cx: TyCtx<'_>,
    clause: &mut Conj<ListSig>,
    names_a_variable: impl Fn(&Conj<ListSig>) -> bool,
) -> bool {
    subtract_empty_list(clause);
    let only_empty = emptiness::clause_holds_empty(clause)
        && (clause.pos.iter().any(|sig| sig.cons.is_none())
            || (needs_element_arithmetic(clause)
                && !names_a_variable(clause)
                && emptiness::keeps_no_non_empty_list(cx, clause)));
    if only_empty {
        *clause = Conj::pos_of(ListSig::empty());
    }
    only_empty
}

/// A subtracted `[]` read off the `[]` flags of what it is subtracted from.
fn subtract_empty_list(clause: &mut Conj<ListSig>) {
    if clause.pos.is_empty() || !clause.neg.iter().any(ListSig::is_exact_empty) {
        return;
    }
    for sig in &mut clause.pos {
        sig.empty = false;
    }
    clause.neg.retain(|sig| !sig.is_exact_empty());
}

/// Whether reading a list clause's denotation has to MEET or SUBTRACT
/// element types rather than only read the `[]` flags.
///
/// That arithmetic is what a type variable makes unsafe to bake in. The
/// kernel reads a variable as an atom disjoint from everything else, so
/// `list(α) ∧ list(int)` has no non-empty fragment and `non_empty_list(α)
/// ∧ ¬non_empty_list(int)` subtracts nothing -- both true of the clause as
/// it stands, neither true once `α` is substituted. The `[]` bookkeeping
/// carries no such risk: it reads flags the substitution never touches.
pub(super) fn needs_element_arithmetic(c: &Conj<ListSig>) -> bool {
    c.pos.len() > 1 || c.neg.iter().any(|n| n.cons.is_some())
}

/// The callable axis with every vacuous arrow in its one written form.
///
/// An arrow with an uninhabited parameter constrains no call, so as a
/// positive member it is every function of its arity and says nothing
/// else. Beside another positive of the same arity it adds nothing and is
/// dropped; alone it is written with every parameter `none` and the
/// result `any`. Closure literals are specific functions and stay.
///
/// `is_empty_ty` is injected for the reason [`drop_empty_clauses`] states.
pub(super) fn write_vacuous_arrows(
    clauses: &mut [Conj<ArrowSig>],
    any: Ty,
    none: Ty,
    is_empty_ty: &dyn Fn(&Ty) -> bool,
) {
    for clause in clauses {
        let vacuous: Vec<bool> = clause
            .pos
            .iter()
            .map(|sig| sig.lit.is_none() && sig.args.iter().any(is_empty_ty))
            .collect();
        if !vacuous.contains(&true) {
            continue;
        }
        let mut stated: BTreeSet<usize> = clause
            .pos
            .iter()
            .zip(&vacuous)
            .filter(|(_, vacuous)| !**vacuous)
            .map(|(sig, _)| sig.args.len())
            .collect();
        let mut vacuous = vacuous.into_iter();
        clause.pos.retain_mut(|sig| {
            if !vacuous.next().expect("one flag per positive") {
                return true;
            }
            if !stated.insert(sig.args.len()) {
                return false;
            }
            sig.args.fill(none);
            sig.ret = any;
            true
        });
    }
}

/// `[] ∨ non_empty(T) = list(T)`, decided from the clause SET.
///
/// The axis is a union, so which clause a member joined first may not decide
/// what the union is. `[]` is held by the axis as soon as ONE clause holds it,
/// and every clause that keeps only non-empty lists may then hold it too --
/// widening adds exactly the one list that was already there. Writing `[]`
/// into every such clause rather than leaving it in a clause of its own is
/// what makes the form reachable from either end of a fold: a fold that
/// merged `[]` away early still carries it in the clause it merged into, and
/// the next member widens against that.
///
/// A clause in the list normal form carries no negative that could hold `[]`,
/// so reading the flags is exact. A clause the boundary left alone (its
/// elements carry type variables) may, and one is neither widened nor read as
/// holding `[]`.
pub(super) fn merge_empty_list_clause(clauses: &mut Vec<Conj<ListSig>>) {
    fn just_empty(c: &Conj<ListSig>) -> bool {
        plain_sig(c).is_some_and(ListSig::is_exact_empty)
    }
    // Not `plain_sig`: a clause carrying a residual subtraction still keeps
    // only non-empty lists, and widening its positive is the same one step.
    fn keeps_only_non_empty(c: &Conj<ListSig>) -> bool {
        matches!(c.pos.as_slice(), [sig] if sig.is_exact_non_empty()) && !c.neg.iter().any(|n| n.empty)
    }
    if !clauses.iter().any(emptiness::clause_holds_empty) {
        return;
    }
    for c in clauses.iter_mut().filter(|c| keeps_only_non_empty(c)) {
        c.pos[0].allow_empty();
    }
    // The bare `[]` clause is what the widened clauses now carry, so it is
    // left only when no other clause holds `[]` to carry it.
    if clauses
        .iter()
        .any(|c| !just_empty(c) && emptiness::clause_holds_empty(c))
    {
        clauses.retain(|c| !just_empty(c));
    }
}

pub(super) const RESOURCES: AxisView<ResourceSig> = AxisView {
    install: |d, clauses| d.resources = clauses,
    // A resource wraps one payload, and the kernel meets two resources by
    // meeting their payloads, so containment is the payload's.
    clause_covers: |wider, narrower, sub| {
        factors_are_superset(wider, narrower)
            || match (plain_sig(narrower), plain_sig(wider)) {
                (Some(a), Some(b)) => sub(&a.payload, &b.payload),
                _ => false,
            }
    },
    // EXACT, and no descriptor arithmetic — but exact under the KERNEL's
    // relation, which is narrower than reading a resource as a set of
    // payloads. `emptiness::resource_clause_empty` decides a resource clause
    // carrying negatives by asking whether a SINGLE negative swallows the
    // payload, never whether their union does, so under the calculator's own
    // containment `resource(C)` is inside a union of plain resource clauses
    // exactly when ONE of them contains it — the same reasoning the list rule
    // uses for its non-empty shape. `clause_covers` has already asked that and
    // answered no, so there is nothing left for the union to add.
    coverage: |_, clause, siblings, _| {
        if plain_sig(clause).is_none() || plain_sigs(siblings.iter().copied()).is_none() {
            return Coverage::Unproven;
        }
        Coverage::NotCovered
    },
    // EXACT, by the same reading of the kernel as the list rule. `top` minus a
    // union of plain resource clauses is the one clause negating them all, and
    // `emptiness::resource_clause_empty` calls that empty exactly when a
    // SINGLE negated payload swallows `any` — so the axis is its top exactly
    // when ONE clause's payload is every value, and two clauses partitioning
    // the payloads between them are not every resource.
    //
    // "Every value" is `Descr::is_full`, for the reason the list rule states.
    plain_top: |cx, sigs| {
        if sigs.iter().any(|sig| is_full(cx, sig.payload)) {
            Coverage::Covered
        } else {
            Coverage::NotCovered
        }
    },
};
pub(super) const MAPS: AxisView<MapSig> = AxisView {
    install: |d, clauses| d.maps = clauses,
    // A map clause constrains each key it names and each kind of key it does
    // not, so the clause that constrains MORE is the narrower one: at every key
    // and every domain its types are inside the wider one's, and a key the
    // wider one may leave out is not required of it.
    clause_covers: |wider, narrower, sub| {
        factors_are_superset(wider, narrower)
            || match (plain_sig(narrower), plain_sig(wider)) {
                (Some(a), Some(b)) => map_sig_within(a, b, sub),
                _ => false,
            }
    },
    // Key by key and kind by kind, over what the clause constrains. A map
    // clause is OPEN: a sibling that does not name one of our keys holds its
    // kind's domain there, which is `any` unless the sibling says otherwise,
    // and reaches every value of it. A value of ours that no sibling holds at
    // some key (or at a fresh key of some kind) is a map no sibling admits.
    // Siblings under a different tag cannot contribute at all.
    coverage: |cx, clause, siblings, _subtype| {
        let Some(ours) = plain_sig(clause) else {
            return Coverage::Unproven;
        };
        let Some(theirs) = plain_sigs(siblings.iter().copied()) else {
            return Coverage::Unproven;
        };
        for (key, ours) in &ours.fields {
            let reachable = theirs.iter().fold(Descr::none(), |acc, theirs| {
                acc.union(cx, cx.descr(&theirs.field_at(key).ty))
            });
            if !cx.descr(&ours.ty).is_subtype(cx, &reachable) {
                return Coverage::NotCovered;
            }
        }
        for (domain, ours) in ours.domains.iter() {
            let reachable = theirs.iter().fold(Descr::none(), |acc, theirs| {
                acc.union(cx, cx.descr(&theirs.domains[domain]))
            });
            if !cx.descr(&ours).is_subtype(cx, &reachable) {
                return Coverage::NotCovered;
            }
        }
        if theirs.len() == 1 {
            return Coverage::NotCovered;
        }
        Coverage::Unproven
    },
    // A clause that names no field and leaves every domain `any` is every map.
    // A clause that requires a field never holds the empty map, so no union of
    // such clauses reaches it. A clause that only limits optional pairs may
    // join with others to cover the axis, and the calculator decides.
    plain_top: |cx, sigs| {
        if sigs
            .iter()
            .any(|sig| sig.fields.is_empty() && sig.domains.tys().all(|ty| is_full(cx, ty)))
        {
            Coverage::Covered
        } else if sigs.iter().all(|sig| sig.fields.values().any(|field| !field.optional)) {
            Coverage::NotCovered
        } else {
            Coverage::Unproven
        }
    },
};

/// `a ⊆ b` for two inhabited map signatures: at every key either names and
/// every domain, what `a` holds is inside what `b` holds, and `a` requires
/// every key `b` does. Exact, because a key or a fresh key of a kind that
/// breaks any of these is a map `a` admits and `b` does not.
fn map_sig_within(a: &MapSig, b: &MapSig, sub: IsSubtype<'_>) -> bool {
    a.fields.keys().chain(b.fields.keys()).all(|key| {
        let (ours, theirs) = (a.field_at(key), b.field_at(key));
        sub(&ours.ty, &theirs.ty) && (theirs.optional || !ours.optional)
    }) && MapDomain::ALL
        .iter()
        .all(|domain| sub(&a.domains[*domain], &b.domains[*domain]))
}

/// Whether a clause's child denotes every value, asked of the one
/// implementation of that question ([`Descr::is_full`]). A structural answer
/// alone would report `[x]` and `[any]` as two types wherever `x` is `any`
/// written some other way — which the callable axis, left unabsorbed here,
/// makes reachable.
fn is_full(cx: TyCtx<'_>, ty: Ty) -> bool {
    cx.descr(&ty).is_full(cx)
}

/// The callable axis, absorbed only where a RENDERING asks for it — where
/// nothing reads the arrow back, so none of the three surpluses the module
/// doc names can be lost. Intern leaves this axis alone, so its clause rule
/// is the axis-independent one and every real question goes to the
/// calculator.
pub(super) const FUNCS: AxisView<super::sigs::ArrowSig> = AxisView {
    install: |d, clauses| d.funcs = clauses,
    clause_covers: |wider, narrower, _| factors_are_superset(wider, narrower),
    coverage: |_, _, _, _| Coverage::Unproven,
    // A positive arrow fixes an arity, so only a clause carrying a negative
    // can reach the whole axis (`f ∨ ¬f`), and no reading of the sigs says
    // when: that question goes to the calculator.
    plain_top: |_, _| Coverage::Unproven,
};

/// `A ∨ ∅ = A` on every axis.
///
/// `is_empty_ty` is injected so a caller holding a memo answers coordinate
/// emptiness through it; without one the same algorithm runs uncached. It is
/// consulted only on the plain single-positive tuple product — overwhelmingly
/// the common shape, and the one where a coordinate decides the clause on its
/// own.
pub(super) fn drop_empty_clauses(cx: TyCtx<'_>, d: &mut Descr, is_empty_ty: &dyn Fn(&Ty) -> bool) {
    d.tuples.retain(|clause| !tuple_clause_empty(cx, clause, is_empty_ty));
    retain_inhabited(cx, &mut d.lists, emptiness::list_clause_empty);
    retain_inhabited(cx, &mut d.resources, emptiness::resource_clause_empty);
    retain_inhabited(cx, &mut d.funcs, emptiness::func_clause_empty);
    retain_inhabited(cx, &mut d.maps, map_line::map_clause_empty);
}

fn tuple_clause_empty(cx: TyCtx<'_>, c: &Conj<TupleSig>, is_empty_ty: &dyn Fn(&Ty) -> bool) -> bool {
    match plain_sig(c) {
        Some(product) if product.equal.is_empty() => product.elems.iter().any(is_empty_ty),
        _ => emptiness::tuple_clause_empty(cx, c),
    }
}

fn retain_inhabited<T>(cx: TyCtx<'_>, clauses: &mut Vec<Conj<T>>, clause_empty: fn(TyCtx<'_>, &Conj<T>) -> bool) {
    clauses.retain(|clause| !clause_empty(cx, clause));
}

/// Collapse the axis to its top when its clauses cover it, and otherwise drop
/// what the survivors already cover.
///
/// The top is asked about FIRST, because an axis that IS its top has no walk
/// worth running — every clause in it is covered by the one clause that
/// replaces them all — and because the axis's widest sig and the contentless
/// clause cover each other, so leaving that pair to the walk would let
/// position choose between two spellings of one set.
pub(super) fn absorb_axis<T: Clone + 'static>(
    cx: TyCtx<'_>,
    clauses: &mut Vec<Conj<T>>,
    subtype: IsSubtype<'_>,
    covers: Covers<'_>,
    view: &AxisView<T>,
) {
    if clauses.is_empty() || is_dnf_top(clauses) {
        return;
    }
    if axis_is_top(cx, clauses, covers, view) {
        *clauses = vec![Conj::top()];
        return;
    }
    let before = clauses.len();
    drop_covered_clauses(cx, clauses, subtype, covers, view);
    // Dropping does not change what the axis denotes, but it can remove the
    // clause whose shape a structural top rule could not read, so a drop is
    // the only reason to ask again.
    if clauses.len() < before && axis_is_top(cx, clauses, covers, view) {
        *clauses = vec![Conj::top()];
    }
}

/// Whether these clauses between them denote the whole axis.
///
/// A clause with no factors constrains nothing, so an axis carrying one is its
/// top however many clauses sit beside it — that answer belongs to no axis and
/// is settled here. Otherwise the axis reads its clauses' positive sigs, and
/// only what it cannot settle reaches the exact question. A clause carrying a
/// negative factor is never readable that way, so it goes straight there.
pub(super) fn axis_is_top<T: Clone + 'static>(
    cx: TyCtx<'_>,
    clauses: &[Conj<T>],
    covers: Covers<'_>,
    view: &AxisView<T>,
) -> bool {
    if clauses.iter().any(Conj::is_top) {
        return true;
    }
    let structural = match plain_sigs(clauses) {
        Some(sigs) => (view.plain_top)(cx, &sigs),
        None => Coverage::Unproven,
    };
    match structural {
        Coverage::Covered => true,
        Coverage::NotCovered => false,
        Coverage::Unproven => axis_covers_its_top(covers, clauses, view.install),
    }
}

/// `wider ⊇ narrower` for two one-axis descriptors. Injected so the caller
/// answers through its memo; the relation itself is `Descr::is_subtype`.
pub(super) type Covers<'a> = &'a dyn Fn(&Descr, &Descr) -> bool;

/// Survivorship is threaded through the walk rather than decided pairwise
/// afterwards, which is what leaves exact duplicates with one survivor: the
/// first copy is covered by the second and goes, and the second is then
/// covered by nothing.
///
/// Clauses are visited in index order. At `Types::intern` that is the
/// canonical clause order the sort just imposed, so which of a MUTUALLY
/// covering pair lives is a function of the descriptor and not of the
/// schedule that built it. That order is canonical within one arena; on the
/// callable axis, which only the renderer absorbs, two arenas agree only as
/// far as their `ClosureTarget` mint orders do.
///
/// [`TyCanon`](super::canon) also runs this on descriptors it synthesized
/// itself, whose clause lists carry the order its folds produced; there a
/// mutually covering pair — two carvings of one set, each outside the other's
/// containment rule — is decided by position. The one such pair that is
/// reachable by construction, the axis's widest sig beside the contentless
/// clause, never reaches here: [`absorb_axis`] asks about the top first and
/// replaces the whole axis with its one spelling.
fn drop_covered_clauses<T: Clone + 'static>(
    cx: TyCtx<'_>,
    clauses: &mut Vec<Conj<T>>,
    subtype: IsSubtype<'_>,
    covers: Covers<'_>,
    view: &AxisView<T>,
) {
    if clauses.len() < 2 {
        return;
    }
    let mut keep = vec![true; clauses.len()];
    for index in 0..clauses.len() {
        keep[index] = !clause_is_covered(cx, subtype, covers, clauses, &keep, index, view);
    }
    let mut verdicts = keep.into_iter();
    clauses.retain(|_| verdicts.next().unwrap_or(true));
}

/// Whether the clause at `index` denotes nothing the surviving others do not,
/// asked in the order that keeps the work proportional to what can change.
///
/// A SINGLE sibling containing it settles the question on its own, and that
/// containment reads the clauses' own interned children, so it is a cache hit.
/// It is only a sufficient condition, so when no sibling contains the clause
/// the axis is asked what its structure says: a clause outside the union of
/// the siblings' same positions is outside the union, and a list or resource
/// axis decides outright. Only what neither settles reaches the exact union
/// question — descriptor arithmetic, and the only place this rule pays for it.
pub(super) fn clause_is_covered<T: Clone + 'static>(
    cx: TyCtx<'_>,
    subtype: IsSubtype<'_>,
    covers: Covers<'_>,
    clauses: &[Conj<T>],
    keep: &[bool],
    index: usize,
    view: &AxisView<T>,
) -> bool {
    let borrowed: Vec<&Conj<T>> = clauses
        .iter()
        .enumerate()
        .filter(|(other, _)| *other != index && keep[*other])
        .map(|(_, clause)| clause)
        .collect();
    if borrowed.is_empty() {
        return false;
    }
    if borrowed
        .iter()
        .any(|sibling| (view.clause_covers)(sibling, &clauses[index], subtype))
    {
        return true;
    }
    match (view.coverage)(cx, &clauses[index], &borrowed, subtype) {
        Coverage::Covered => true,
        Coverage::NotCovered => false,
        Coverage::Unproven => covers(
            &axis_of(borrowed.into_iter().cloned().collect(), view.install),
            &axis_of(vec![clauses[index].clone()], view.install),
        ),
    }
}

/// Whether the clauses between them denote the whole axis, asked of the
/// calculator: the exact question, for what no axis could read structurally.
fn axis_covers_its_top<T: Clone>(covers: Covers<'_>, clauses: &[Conj<T>], install: InstallAxis<T>) -> bool {
    covers(
        &axis_of(clauses.to_vec(), install),
        &axis_of(vec![Conj::top()], install),
    )
}

fn axis_of<T>(clauses: Vec<Conj<T>>, install: InstallAxis<T>) -> Descr {
    let mut d = Descr::unbranded();
    install(&mut d, clauses);
    d
}

// ----------------------------------------------------------------------
// Tuple carving
// ----------------------------------------------------------------------

impl Coord {
    /// Whether both are seen to be one type. Two spellings of one type are not
    /// seen to be until each has its id.
    fn same_as(&self, other: &Self, cx: TyCtx<'_>) -> bool {
        match (self, other) {
            (Self::Interned(a), Self::Interned(b)) => a == b,
            _ => self.descr(cx) == other.descr(cx),
        }
    }
}

/// A plain single-positive tuple clause, read as the product of its
/// coordinates.
pub(super) type Rect = Vec<Coord>;

pub(super) fn plain_tuple(clause: &Conj<TupleSig>) -> Option<&[Ty]> {
    match (clause.pos.as_slice(), clause.neg.as_slice()) {
        ([sig], []) if sig.equal.is_empty() => Some(&sig.elems),
        _ => None,
    }
}

pub(super) fn tuple_rectangle(elems: Vec<Ty>) -> Conj<TupleSig> {
    Conj::pos_of(TupleSig::rectangle(elems))
}

/// One union of rectangles, carved the same way whichever decomposition
/// arrived.
///
/// A tuple axis stores a union of products, and one set of tuples can be cut
/// into products more than one way. Neither carving's clauses contain the
/// other's, so no clause-by-clause rule reaches it; these two rewrites do, and
/// both preserve the denoted set exactly:
///
/// - FUSION, exact: two rectangles that agree on every coordinate but one are
///   the single rectangle over the union of that coordinate,
///   `{A,C} ∨ {B,C} = {A∨B, C}`. It is what turns a tagged union's width
///   growth into depth growth.
/// - WIDENING: replace coordinate `k` of one rectangle with the union of
///   coordinate `k` over its same-arity siblings, and keep the step only while
///   the grown rectangle is still inside the axis union. A rectangle only
///   grows, and never past the union, so the union is invariant and the result
///   does not depend on the order the steps are taken in.
///
/// Fusion runs to fixpoint first because it strictly reduces the rectangle
/// count. Widening then runs once over that sibling set, and one pass is its
/// fixpoint. Only a fusion hands widening a new problem, so widening runs
/// again only when its own growth enabled one.
pub(super) fn fuse_tuple_rects(cx: TyCtx<'_>, mut rects: Vec<Rect>) -> Vec<Rect> {
    if rects.len() < 2 {
        return rects;
    }
    fuse_tuple_coordinates(cx, &mut rects);
    while widen_to_axis_union(cx, &mut rects) && fuse_tuple_coordinates(cx, &mut rects) {}
    rects
}

fn fuse_tuple_coordinates(cx: TyCtx<'_>, rects: &mut Vec<Rect>) -> bool {
    fuse_one_coordinate_unions(
        rects,
        |left, right| left.same_as(right, cx),
        |left, right| {
            let descr = Box::new(left.descr(cx).union(cx, right.descr(cx)));
            Some(match (left, right) {
                (Coord::Interned(left), Coord::Interned(right)) => Coord::TupleUnion {
                    descr,
                    left: *left,
                    right: *right,
                },
                _ => Coord::Built(descr),
            })
        },
    )
}

/// Whether two rectangles differ in exactly one field, and so are one.
pub(super) fn a_pair_is_fusible(rects: &[Vec<Ty>]) -> bool {
    next_fusible_pair(rects, Ty::eq, |&left, _| Some(left)).is_some()
}

/// `{A,C} ∨ {B,C} = {A∨B, C}`, to fixpoint. Reports whether anything merged.
pub(super) fn fuse_one_coordinate_unions<C>(
    rects: &mut Vec<Vec<C>>,
    same: impl Fn(&C, &C) -> bool,
    mut join: impl FnMut(&C, &C) -> Option<C>,
) -> bool {
    let mut fused = false;
    while let Some((left, right, coord, joined)) = next_fusible_pair(rects, &same, &mut join) {
        rects[left][coord] = joined;
        rects.remove(right);
        fused = true;
    }
    fused
}

/// The first pair agreeing on every coordinate but one where a union is known.
/// The axis absorber owns rectangles that agree on every coordinate.
fn next_fusible_pair<C>(
    rects: &[Vec<C>],
    same: impl Fn(&C, &C) -> bool,
    mut join: impl FnMut(&C, &C) -> Option<C>,
) -> Option<(usize, usize, usize, C)> {
    for left in 0..rects.len() {
        for right in (left + 1)..rects.len() {
            if rects[left].len() != rects[right].len() {
                continue;
            }
            let mut differing = (0..rects[left].len()).filter(|&k| !same(&rects[left][k], &rects[right][k]));
            if let (Some(coord), None) = (differing.next(), differing.next())
                && let Some(joined) = join(&rects[left][coord], &rects[right][coord])
            {
                return Some((left, right, coord, joined));
            }
        }
    }
    None
}

/// Grow coordinates to the axis union while the rectangle stays inside it.
/// Reports whether anything grew.
///
/// One pass over the rectangles and their coordinates asks every step once.
/// A step asks whether a strip, its own rectangle with one coordinate
/// replaced by what the sibling union adds to it, lies inside the axis union.
/// A kept step grows a rectangle and leaves both unions the sets they were. A
/// strip of the grown rectangle holds the strip it held before, so a step
/// refused earlier in the pass is still refused, and the pass goes on from
/// where it was.
///
/// A coordinate's union over its same-arity siblings is the same for every
/// rectangle of that arity, and one step changes one coordinate of one
/// rectangle, so each union is folded once and only the changed coordinate's
/// is folded again.
fn widen_to_axis_union(cx: TyCtx<'_>, rects: &mut [Rect]) -> bool {
    let mut unions = SiblingUnions::new();
    let mut widened = false;
    let mut from = (0, 0);
    while let Some((index, coord, grown)) = next_widening(cx, rects, &mut unions, from) {
        rects[index][coord] = Coord::Built(Box::new(grown));
        from = (index, coord + 1);
        widened = true;
    }
    widened
}

/// The union of one coordinate over every rectangle of one arity, by
/// `(arity, coordinate)`, for the coordinates asked about so far.
type SiblingUnions = BTreeMap<(usize, usize), Descr>;

/// The first rectangle and coordinate at or after `from`, in rectangle then
/// coordinate order, whose union over its siblings is larger than it is and
/// still lies inside the axis, with that union. The union is taken out of
/// `unions`, because the step is about to change that coordinate.
fn next_widening(
    cx: TyCtx<'_>,
    rects: &[Rect],
    unions: &mut SiblingUnions,
    from: (usize, usize),
) -> Option<(usize, usize, Descr)> {
    let rows: Vec<Vec<&Descr>> = rects
        .iter()
        .map(|rect| rect.iter().map(|coord| coord.descr(cx)).collect())
        .collect();
    for (index, row) in rows.iter().enumerate().skip(from.0) {
        let arity = row.len();
        let peers: Vec<_> = rows
            .iter()
            .map(Vec::as_slice)
            .filter(|other| other.len() == arity)
            .collect();
        if peers.len() < 2 {
            continue;
        }
        let first = if index == from.0 { from.1 } else { 0 };
        for coord in first..arity {
            let candidate = unions.entry((arity, coord)).or_insert_with(|| {
                peers
                    .iter()
                    .fold(Descr::none(), |acc, sibling| acc.union(cx, sibling[coord]))
            });
            if *candidate == *row[coord] {
                continue;
            }
            if widening_is_covered(cx, row, coord, candidate, &peers) {
                return unions.remove(&(arity, coord)).map(|grown| (index, coord, grown));
            }
        }
    }
    None
}

fn widening_is_covered(cx: TyCtx<'_>, row: &[&Descr], coord: usize, candidate: &Descr, peers: &[&[&Descr]]) -> bool {
    let mut trial = row.to_vec();
    if candidate.brands == row[coord].brands {
        // Subtraction is exact on this brand set. Only other rows can
        // cover a value in the new strip.
        let added = candidate.diff(row[coord]);
        trial[coord] = &added;
        let siblings: Vec<_> = peers.iter().copied().filter(|peer| !std::ptr::eq(*peer, row)).collect();
        return emptiness::phi_tuple(cx, &trial, &siblings);
    }
    trial[coord] = candidate;
    emptiness::phi_tuple(cx, &trial, peers)
}

#[cfg(test)]
#[path = "axis_test.rs"]
mod axis_test;
