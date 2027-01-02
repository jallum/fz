//! Recursive types: a type that names itself where it repeats.
//!
//! `T = nil | {int, T, T}` is a binary tree of ints. It is stored as an
//! ordinary [`Ty`] whose descriptor names `T` itself as a child, so every
//! walker that reads a descriptor reads a recursive type the way it reads any
//! other, and only a walker that follows children to the bottom has to know
//! that the bottom can be where it started.
//!
//! # Meaning
//!
//! A value is finite, so a recursive type denotes the LEAST solution of its
//! equations: the values built by unfolding them a finite number of times.
//! `X = {int, X}` has no way out and denotes nothing; it commits as `none`.
//!
//! # Writing one
//!
//! [`Types::recursive`] hands the caller one binder variable per equation.
//! The caller builds each right-hand side as an ordinary type that mentions the
//! binders, and the commit solves the system. Until then a binder is a type
//! variable like any other, so building the bodies needs no new machinery.
//!
//! # One meaning, one id
//!
//! The commit puts the equation graph in a normal form before it hands out
//! ids: it inlines a binder that stands alone in a union (`X = X | A` is
//! `X = A`), drops what is empty, absorbs clauses another clause covers, and
//! merges nodes that unfold alike (partition refinement). Each strongly
//! connected group of what remains is one cluster, keyed by its bodies with
//! the members renamed to canonical variables in an order computed from the
//! bodies themselves. The same equations, written in any order and with any
//! redundant clause, reach the same key and so the same ids.
//!
//! The rewrites that need ids to read (tuple fusion, list clauses) run once the
//! members of a cluster have some. If they change what a member says, the
//! members are read as equations again: two that now say the same become one,
//! which can make the members naming them equal in turn; one that left the
//! cycle is an ordinary type, and a system solved before gives the types it
//! gave then. Only a system no type has yet is indexed.
//!
//! A member's descriptor is indexed like any other, so writing out one
//! unfolding (`nil | {int, T, T}`) interns to `T` itself.
//!
//! A list needs no binder. `T = [] | [h | T]`, with `h` outside the cluster,
//! is every proper list over `h`, and commits as `list(h)` itself.
//!
//! # Deciding questions about one
//!
//! Emptiness and containment walk children, and below a recursive type a walk
//! can come back to a question it is already deciding. Such a question is
//! assumed to hold (`Recursion::assume`): a counterexample is a finite value,
//! so it is found at finite depth without the assumption.
//! A completed answer of either verdict can be reused while the questions
//! it assumed are open. It waits on the deepest of them. If that question
//! closes true, the answer inherits its remaining assumptions. If it closes
//! false, the answer expires. An answer with no assumptions stands until
//! the root question finishes.
//!
//! A set operation on recursive operands can likewise arrive back at itself.
//! The operation in flight answers its own re-entry with a fresh binder, and
//! the result that mentions the binder is committed as a recursive type
//! (`Types::recursive_operation`). An operation that finishes inside it and
//! names it answers with a binder too, so it is computed once.
//!
//! # The residual
//!
//! Normalization steps that fuse tuple rectangles or do list arithmetic treat
//! a member as an opaque coordinate, so a spelling that only those steps
//! would recognise can still get a second id for one meaning.

use crate::ClosureTarget;
use std::borrow::Cow;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::hash::BuildHasher;
use std::rc::Rc;

use crate::fast_hash::{HashMap, HashSet};

use super::attrs::{self, TyAttrs};
use super::axis;
use super::cell::ConsSig;
use super::descr::Descr;
use super::order::ClauseOrder;
use super::{BinaryTypeOperation, Ty, TyCtx, TypeVarId, Types};

/// The tag of a binder variable: a placeholder for a member of a recursive
/// type while its equations are written or solved. Below the structural
/// address tag, and above every closure-surface variable.
pub(super) const BINDER_TAG: u32 = 0x4000_0000;
/// The binders that name the members of a cluster in its key, numbered in the
/// cluster's canonical order.
const CANON_TAG: u32 = BINDER_TAG | 0x2000_0000;
/// Child ids from here up name a node of the equation graph being solved, not
/// an interned type. The arena never reaches them.
const NODE_BASE: u32 = 0xF000_0000;

/// The recursive types a world knows, and the questions being decided about
/// them.
#[derive(Default)]
pub(super) struct Recursion {
    #[cfg(test)]
    refinements: usize,
    /// Whether any recursive type exists or is being solved. Until one does,
    /// no question pays for the cycle check.
    active: bool,
    members: HashMap<Ty, Member>,
    clusters: Vec<Cluster>,
    /// The types each solved system of equations came to. A system is entered
    /// under its members' normal forms, and under the spelling it arrived in.
    by_key: HashMap<Vec<Descr>, Vec<Ty>>,
    questions: RefCell<Questions>,
    next_binder: u32,
    /// The outermost construction in flight over recursive types and every
    /// construction begun since that is not settled, in mint order.
    constructions: Vec<Construction>,
    /// The members of the cluster whose descriptors are being put in normal
    /// form: ids already handed out and not yet indexed.
    pub(super) committing: Vec<Ty>,
}

/// A construction whose answer, for now, is its binder.
struct Construction {
    key: Open,
    binder: TypeVarId,
    /// What the binder stands for, once the construction has finished. Its
    /// body names a construction begun before it, so it is not settled.
    body: Option<Ty>,
    /// Whether the key names finished types only. The solver gives a node's id
    /// to another node once it is done with it, and a committing cluster's
    /// descriptors are not final, so a key over either can come to name
    /// another construction once this one has finished.
    lasting: bool,
}

#[derive(Clone, Copy)]
struct Member {
    cluster: usize,
    index: usize,
}

struct Cluster {
    /// Each member's descriptor with the members renamed to canonical
    /// binders, in canonical order.
    key: Vec<Descr>,
}

/// A construction over recursive types that can arrive back at itself: a set
/// operation, or the interning of a descriptor whose normalization interns
/// its coordinates.
#[derive(Clone, PartialEq)]
pub(super) enum Open {
    Operation(BinaryTypeOperation),
    Intern(Box<Descr>),
    Map(Mapper, Ty),
}

impl Open {
    fn names_finished_types(&self, cx: TyCtx<'_>) -> bool {
        let lifetime = match self {
            Self::Operation(operation) => cx.types_lifetime(operation.operands().into_iter()),
            Self::Intern(d) => cx.answer_lifetime(d),
            Self::Map(_, ty) => cx.types_lifetime(std::iter::once(*ty)),
        };
        lifetime == AnswerLifetime::Lasting
    }
}

/// A reading of a type as a type. One that maps a type by mapping its
/// children arrives, on a recursive type, back at the member it is mapping,
/// and the in-flight protocol makes the result a recursive type too.
#[derive(Clone, PartialEq)]
pub(super) enum Mapper {
    ValueLane,
    StructuralSurface,
    RuntimeReading,
    ForgetListHeads,
    ForgetSummaryHeads,
    WidenLiterals,
    EraseClosureIdentity,
    CanonicalClosureSurface,
    /// Under the lambdas whose captures the type sits inside.
    FoldSelfNestedClosures(Vec<ClosureTarget>),
    Instantiate(super::Sigma<Ty>),
    /// A variable's address is its first occurrence, so a member met again
    /// below itself is addressed as it was the first time.
    Address(super::addressed::AddressOwner),
    RuntimeEnvelope(
        super::RuntimeEnvelopePolarity,
        super::RuntimeEnvelopePurpose,
        super::Sigma<Ty>,
    ),
}

enum Standing {
    /// Re-entry assumes this frame holds.
    Open(usize),
    /// The answer holds throughout this root proof.
    Decided(bool),
    /// Reuse carries these outstanding assumptions into the caller.
    Conditional(bool, Assumptions),
}

/// Open depths in increasing order. The deepest assumption settles first.
#[derive(Default)]
struct Assumptions(Vec<usize>);

impl Assumptions {
    fn include(&mut self, depth: usize) {
        if let Err(index) = self.0.binary_search(&depth) {
            self.0.insert(index, depth);
        }
    }

    fn inherit(&mut self, other: &Self) {
        for &depth in &other.0 {
            self.include(depth);
        }
    }
}

#[derive(Default)]
struct ProofFrame {
    assumptions: Assumptions,
    /// Answers waiting on this frame as their deepest open assumption.
    dependents: Vec<QuestionId>,
}

/// How long a decided answer stays true: as long as what its descriptors
/// name keeps denoting the same set. Ordered from longest to shortest, so the
/// answer to a question about two descriptors holds for the shorter of theirs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum AnswerLifetime {
    /// Every part is finished: what it denotes never changes.
    Lasting,
    /// A part is a node of the equations being settled. Settling rewrites a
    /// node only into the same set, and the node's id is taken back when the
    /// settle ends.
    Settle,
    /// A part is a member being committed. Normal form rewrites a member only
    /// into the same set, and members that merge are one set, so the answer
    /// holds while the commit lasts.
    Commit,
    /// The answer is not to outlive its root question.
    Root,
}

/// The questions asked since the root question began, and the answers that
/// outlive it.
#[derive(Default)]
struct Questions {
    keys: hashbrown::HashTable<QuestionId>,
    hasher: crate::fast_hash::RandomState,
    entries: Vec<QuestionEntry>,
    frames: Vec<ProofFrame>,
    /// Decided answers about finished descriptors, kept past their root.
    lasting: hashbrown::HashTable<KeptAnswer>,
    /// Decided answers about the nodes of the equations being settled or the
    /// members being committed, kept past their root until that ends.
    settling: hashbrown::HashTable<KeptAnswer>,
    /// Every descriptor a kept answer is about, held once however many
    /// answers are about it.
    operands: HashSet<Rc<Descr>>,
    /// How many questions have been asked, answered or not.
    #[cfg(test)]
    asked: u64,
    #[cfg(test)]
    owned_keys: usize,
    /// Whether decided answers are not kept: the questions of a fresh decision
    /// that checks a kept answer.
    #[cfg(test)]
    forgetful: bool,
    /// Whether every unconditional cache hit is checked against a fresh decision.
    #[cfg(test)]
    checking: bool,
    /// How many kept answers were checked, and how many of those differed.
    #[cfg(test)]
    checked: (u64, u64),
    #[cfg(test)]
    settle_answers: SettleAnswers,
}

/// What became of the answers about a settle's nodes.
#[cfg(test)]
#[derive(Clone, Copy, Default, Debug)]
pub(super) struct SettleAnswers {
    /// Decided answers kept past their root for the rest of the settle.
    pub(super) kept: u64,
    /// Answers about the nodes discarded because an assumption they rested
    /// on closed false. When a root ends no frame is open, so every answer
    /// that is not decided is one of these.
    pub(super) discarded: u64,
    /// Questions answered by a kept answer instead of being decided again.
    pub(super) reused: u64,
}

/// Structural intersections append factors in traversal order. A proof can
/// return to the same meet in a different order before it is interned.
/// Only the local key needs a total order: unfinished nodes can name each
/// other, so following their descriptors for storage order would recurse.
fn proof_operand(d: &Descr) -> Cow<'_, Descr> {
    if d.tuples.is_sorted() && d.tuples.iter().all(|c| c.pos.is_sorted() && c.neg.is_sorted()) {
        return Cow::Borrowed(d);
    }
    let mut key = d.clone();
    for c in &mut key.tuples {
        c.pos.sort_unstable();
        c.neg.sort_unstable();
    }
    key.tuples.sort_unstable();
    Cow::Owned(key)
}

impl Questions {
    /// Reuse a standing answer or open the question at its root-local slot.
    /// A caller inherits the outstanding assumptions of the answer it uses.
    /// `lifetime` says how long a decided answer to the question stays true;
    /// it is asked only of a question met for the first time.
    fn ask(&mut self, question: Question<&Descr>, lifetime: impl FnOnce() -> AnswerLifetime) -> Reply {
        #[cfg(test)]
        {
            self.asked += 1;
        }
        let key = question.map(proof_operand);
        let question = key.borrowed();
        let hash = self.hasher.hash_one(question);
        let keeps = !self.forgetful();
        let open = self
            .keys
            .find(hash, |id| self.entries[id.0].key.borrowed() == question)
            .copied();
        let id = match open {
            Some(id) => id,
            None => {
                if keeps && let Some(verdict) = self.kept(hash, question) {
                    return Reply::Kept(verdict);
                }
                #[cfg(test)]
                {
                    self.owned_keys += 1;
                }
                let entries = &mut self.entries;
                let id = QuestionId(entries.len());
                entries.push(QuestionEntry {
                    hash,
                    key: key.map(Cow::into_owned),
                    standing: None,
                    lifetime: if keeps { lifetime() } else { AnswerLifetime::Root },
                });
                self.keys.insert_unique(hash, id, |id| entries[id.0].hash);
                id
            }
        };
        match &self.entries[id.0].standing {
            Some(Standing::Open(depth)) => {
                self.frames.last_mut().unwrap().assumptions.include(*depth);
                Reply::Assumed
            }
            Some(Standing::Conditional(verdict, assumptions)) => {
                self.frames.last_mut().unwrap().assumptions.inherit(assumptions);
                Reply::Conditional(*verdict)
            }
            Some(Standing::Decided(verdict)) => Reply::Kept(*verdict),
            None => {
                self.entries[id.0].standing = Some(Standing::Open(self.frames.len()));
                self.frames.push(ProofFrame::default());
                Reply::Begin(id)
            }
        }
    }

    fn close(&mut self, id: QuestionId, verdict: bool) {
        let ProofFrame {
            mut assumptions,
            dependents,
        } = self.frames.pop().unwrap();
        let depth = self.frames.len();
        if assumptions.0.last() == Some(&depth) {
            assumptions.0.pop();
        }
        if let Some(parent) = self.frames.last_mut() {
            parent.assumptions.inherit(&assumptions);
        }
        for waiting in dependents {
            let Some(Standing::Conditional(answer, mut pending)) = self.entries[waiting.0].standing.take() else {
                unreachable!("only conditional answers wait on a frame");
            };
            if verdict {
                debug_assert_eq!(pending.0.last(), Some(&depth));
                pending.0.pop();
                pending.inherit(&assumptions);
                self.keep(waiting, answer, pending);
            }
        }
        if self.forgetful() {
            self.entries[id.0].standing = None;
        } else {
            self.keep(id, verdict, assumptions);
        }
        if self.frames.is_empty() {
            self.end_root();
        }
    }

    /// The root proof is over. Its decided answers are kept for their
    /// lifetime; every other answer is forgotten with it.
    fn end_root(&mut self) {
        let Self {
            keys,
            entries,
            lasting,
            settling,
            operands,
            #[cfg(test)]
            settle_answers,
            ..
        } = self;
        keys.clear();
        for entry in entries.drain(..) {
            let Some(Standing::Decided(verdict)) = entry.standing else {
                #[cfg(test)]
                if entry.lifetime == AnswerLifetime::Settle {
                    settle_answers.discarded += 1;
                }
                continue;
            };
            #[cfg(test)]
            if entry.lifetime == AnswerLifetime::Settle {
                settle_answers.kept += 1;
            }
            let kept = match entry.lifetime {
                AnswerLifetime::Lasting => &mut *lasting,
                AnswerLifetime::Settle | AnswerLifetime::Commit => &mut *settling,
                AnswerLifetime::Root => continue,
            };
            let answer = KeptAnswer {
                hash: entry.hash,
                key: entry.key.map(|descr| held_once(operands, descr)),
                verdict,
            };
            kept.insert_unique(entry.hash, answer, |answer| answer.hash);
        }
    }

    /// The answer kept past its root for `question`, if any.
    fn kept(&mut self, hash: u64, question: Question<&Descr>) -> Option<bool> {
        let same = |answer: &KeptAnswer| answer.key.borrowed() == question;
        if let Some(answer) = self.lasting.find(hash, same) {
            return Some(answer.verdict);
        }
        let verdict = self.settling.find(hash, same)?.verdict;
        #[cfg(test)]
        {
            self.settle_answers.reused += 1;
        }
        Some(verdict)
    }

    /// The settle is over and its node ids are about to be taken back: every
    /// answer about them goes, with the descriptors only they held.
    fn end_settle(&mut self) {
        debug_assert!(self.frames.is_empty(), "a settle ends between root questions");
        self.settling.clear();
        self.operands.retain(|held| Rc::strong_count(held) > 1);
    }

    fn keep(&mut self, id: QuestionId, verdict: bool, assumptions: Assumptions) {
        self.entries[id.0].standing = Some(match assumptions.0.last() {
            Some(&depth) => {
                self.frames[depth].dependents.push(id);
                Standing::Conditional(verdict, assumptions)
            }
            None => Standing::Decided(verdict),
        });
    }

    fn forgetful(&self) -> bool {
        #[cfg(test)]
        return self.forgetful;
        #[cfg(not(test))]
        false
    }
}

/// What the proof does with a question at this point in the walk.
enum Reply {
    /// It is open: the walk came back to it, so it holds by assumption.
    Assumed,
    /// Its proof has no outstanding assumptions.
    Kept(bool),
    /// The caller inherited the assumptions supporting this answer.
    Conditional(bool),
    /// Decide the question and close this slot with the result.
    Begin(QuestionId),
}

struct QuestionEntry {
    hash: u64,
    key: Question<Descr>,
    standing: Option<Standing>,
    /// How long a decided answer stays true.
    lifetime: AnswerLifetime,
}

struct KeptAnswer {
    hash: u64,
    key: Question<Rc<Descr>>,
    verdict: bool,
}

/// The one held copy of `descr`.
fn held_once(operands: &mut HashSet<Rc<Descr>>, descr: Descr) -> Rc<Descr> {
    if let Some(held) = operands.get(&descr) {
        return Rc::clone(held);
    }
    let held = Rc::new(descr);
    operands.insert(Rc::clone(&held));
    held
}

#[derive(Clone, Copy)]
struct QuestionId(usize);

/// A structural question, borrowed for lookup and owned once per root proof.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Question<D> {
    Empty(D),
    Subtype(D, D),
    Disjoint(D, D),
}

impl<D> Question<D> {
    fn map<E>(self, mut operand: impl FnMut(D) -> E) -> Question<E> {
        match self {
            Self::Empty(a) => Question::Empty(operand(a)),
            Self::Subtype(a, b) => Question::Subtype(operand(a), operand(b)),
            Self::Disjoint(a, b) => Question::Disjoint(operand(a), operand(b)),
        }
    }
}

impl<D: std::borrow::Borrow<Descr>> Question<D> {
    fn borrowed(&self) -> Question<&Descr> {
        match self {
            Self::Empty(a) => Question::Empty(a.borrow()),
            Self::Subtype(a, b) => Question::Subtype(a.borrow(), b.borrow()),
            Self::Disjoint(a, b) => Question::Disjoint(a.borrow(), b.borrow()),
        }
    }
}

impl Recursion {
    /// The cluster key and position of a member of a recursive type.
    pub(super) fn member_key(&self, ty: Ty) -> Option<(&[Descr], usize)> {
        self.members
            .get(&ty)
            .map(|m| (self.clusters[m.cluster].key.as_slice(), m.index))
    }

    pub(super) fn is_member(&self, ty: Ty) -> bool {
        self.members.contains_key(&ty)
    }

    pub(super) fn active(&self) -> bool {
        self.active
    }

    /// Whether a construction over recursive types is in flight.
    pub(super) fn construction_in_flight(&self) -> bool {
        !self.constructions.is_empty()
    }

    /// The binder that answers `key`, where that construction is in flight or
    /// has finished inside one that is.
    fn standing_answer(&self, key: &Open) -> Option<TypeVarId> {
        self.constructions
            .iter()
            .find(|construction| (construction.body.is_none() || construction.lasting) && construction.key == *key)
            .map(|construction| construction.binder)
    }

    fn construction(&self, binder: TypeVarId) -> Option<&Construction> {
        let at = self
            .constructions
            .binary_search_by_key(&binder, |construction| construction.binder)
            .ok()?;
        Some(&self.constructions[at])
    }

    /// The settle or the commit is over: forget what was kept about its nodes
    /// or its members.
    pub(super) fn end_settle(&self) {
        self.questions.borrow_mut().end_settle();
    }

    /// Decide `question`, assuming it holds wherever deciding it arrives back
    /// at it. An answer is kept until the outermost question closes. An answer
    /// that rests on no assumption is then kept for its `lifetime`: for as
    /// long as finished descriptors exist, or until the settle whose nodes it
    /// names ends.
    pub(super) fn assume(
        &self,
        question: Question<&Descr>,
        lifetime: impl FnOnce() -> AnswerLifetime,
        decide: impl FnOnce() -> bool,
    ) -> bool {
        let reply = self.questions.borrow_mut().ask(question, lifetime);
        match reply {
            Reply::Assumed => true,
            Reply::Conditional(verdict) => verdict,
            Reply::Kept(verdict) => {
                #[cfg(test)]
                if self.questions.borrow().checking {
                    return self.confirmed(question, verdict, decide);
                }
                verdict
            }
            Reply::Begin(id) => {
                let verdict = decide();
                self.questions.borrow_mut().close(id, verdict);
                verdict
            }
        }
    }
}

#[cfg(test)]
impl Recursion {
    /// A kept answer, once decided again with nothing kept and nothing
    /// assumed, and whether the two agree. Returns the kept answer.
    fn confirmed(&self, question: Question<&Descr>, kept: bool, decide: impl FnOnce() -> bool) -> bool {
        let fresh = Questions {
            forgetful: true,
            ..Questions::default()
        };
        let outer = std::mem::replace(&mut *self.questions.borrow_mut(), fresh);
        let again = self.assume(question, || AnswerLifetime::Root, decide);
        let fresh = std::mem::replace(&mut *self.questions.borrow_mut(), outer);
        let mut questions = self.questions.borrow_mut();
        let _ = fresh;
        questions.checked.0 += 1;
        questions.checked.1 += u64::from(again != kept);
        kept
    }

    /// From now on, every unconditional hit is decided again with nothing kept and
    /// nothing assumed, and the two compared.
    pub(super) fn check_kept_answers(&self) {
        self.questions.borrow_mut().checking = true;
    }

    /// What became of the answers about settles' nodes since the world began.
    pub(super) fn settle_answers(&self) -> SettleAnswers {
        self.questions.borrow().settle_answers
    }

    /// How many answers about a settle's nodes are still held.
    pub(super) fn settle_answers_held(&self) -> usize {
        self.questions.borrow().settling.len()
    }

    /// How many questions have been asked since the world began.
    pub(super) fn questions_asked(&self) -> u64 {
        self.questions.borrow().asked
    }

    /// How many kept answers were decided again, and how many of those
    /// differed from the kept one.
    pub(super) fn kept_answers_checked(&self) -> (u64, u64) {
        self.questions.borrow().checked
    }
}

impl TyCtx<'_> {
    /// Whether deciding a question about `d` can arrive back at itself.
    pub(super) fn reaches_recursion(&self, d: &Descr) -> bool {
        self.recursion.active() && d.children().any(|(child, _)| self.attrs(&child).recursive())
    }

    /// Whether the interned coordinate `t` is empty. An interned type other
    /// than `none` is inhabited, except a node of an equation still being
    /// solved, which only a walk can judge.
    pub(super) fn coordinate_empty(&self, t: &Ty) -> bool {
        let d = self.descr(t);
        if self.attrs(t).unsettled() {
            return d.is_empty(*self);
        }
        d.looks_empty()
    }
}

/// Recursive equations opened by [`Types::recursive_equations`]: one binder
/// per equation, each standing for that equation's solution while its
/// right-hand side is built. [`Types::solve_recursive`] consumes them.
pub struct RecursiveEquations {
    ids: Vec<TypeVarId>,
    binders: Vec<Ty>,
}

impl RecursiveEquations {
    pub fn binders(&self) -> &[Ty] {
        &self.binders
    }
}

impl Types {
    /// Whether `ty` is a member of a recursive type. A walk that follows a
    /// path stops here: the member is its own fixpoint, so it stands whole at
    /// the path where the walk entered it.
    pub(super) fn is_recursive_member(&self, ty: &Ty) -> bool {
        self.interner.recursion.is_member(*ty)
    }

    /// The recursive types `count` equations define. `write` receives one
    /// binder per equation and returns each right-hand side, built as an
    /// ordinary type that mentions the binders.
    pub fn recursive(&mut self, count: usize, write: impl FnOnce(&mut Types, &[Ty]) -> Vec<Ty>) -> Vec<Ty> {
        let equations = self.recursive_equations(count);
        let bodies = write(self, equations.binders());
        self.solve_recursive(equations, &bodies)
    }

    /// Opens `count` recursive equations, for a caller that builds their
    /// right-hand sides somewhere `recursive`'s closure cannot reach.
    pub fn recursive_equations(&mut self, count: usize) -> RecursiveEquations {
        let ids: Vec<TypeVarId> = (0..count).map(|_| self.mint_binder()).collect();
        let binders = ids.iter().map(|id| self.type_var(*id)).collect();
        RecursiveEquations { ids, binders }
    }

    /// The recursive types the opened `equations` define, given one
    /// right-hand side per binder.
    pub fn solve_recursive(&mut self, equations: RecursiveEquations, bodies: &[Ty]) -> Vec<Ty> {
        assert_eq!(
            bodies.len(),
            equations.ids.len(),
            "one right-hand side per recursive equation"
        );
        self.solve_equations(&equations.ids, bodies)
    }

    pub(super) fn mint_binder(&mut self) -> TypeVarId {
        let recursion = &mut self.interner.recursion;
        let id = recursion.next_binder;
        assert!(id < CANON_TAG - BINDER_TAG, "recursive binders exhausted");
        recursion.next_binder += 1;
        TypeVarId(BINDER_TAG | id)
    }

    /// Run a construction over recursive types. Arriving back at one in
    /// flight answers it with that construction's binder; the result that
    /// mentions the binder is the binder's right-hand side. Returns the
    /// result and whether it may be remembered: a result that still names a
    /// construction in flight stands for something unfinished. Until the
    /// construction it names settles, its own binder answers it, so it is
    /// computed once.
    pub(super) fn recursive_operation(&mut self, key: Open, compute: impl FnOnce(&mut Self) -> Ty) -> (Ty, bool) {
        if let Some(binder) = self.interner.recursion.standing_answer(&key) {
            return (self.type_var(binder), false);
        }
        let binder = self.mint_binder();
        let lasting = key.names_finished_types(self.ctx());
        let at = self.interner.recursion.constructions.len();
        self.interner.recursion.constructions.push(Construction {
            key,
            binder,
            body: None,
            lasting,
        });
        let result = compute(self);
        let mentioned = self.mentioned_constructions(result);
        if mentioned.is_empty() {
            self.interner.recursion.constructions.truncate(at);
            return (result, true);
        }
        self.interner.recursion.constructions[at].body = Some(result);
        if mentioned
            .iter()
            .any(|id| *id != binder && self.construction_body(*id).is_none())
        {
            return (self.type_var(binder), false);
        }
        let mut binders = mentioned;
        binders.insert(binder);
        let binders: Vec<TypeVarId> = binders.into_iter().collect();
        let bodies: Vec<Ty> = binders
            .iter()
            .map(|id| self.construction_body(*id).expect("a finished construction's body"))
            .collect();
        self.interner.recursion.constructions.truncate(at);
        let solved = self.solve_equations(&binders, &bodies);
        let own = binders
            .iter()
            .position(|id| *id == binder)
            .expect("the construction's own binder");
        (solved[own], true)
    }

    fn construction_body(&self, binder: TypeVarId) -> Option<Ty> {
        self.interner.recursion.construction(binder)?.body
    }

    /// `ty` mapped by `mapper`, through the in-flight protocol when `ty`
    /// reaches a recursive type. Returns the result and whether it may be
    /// remembered.
    /// `mapper` is called only for such a type, so a reading keyed by what it
    /// carries copies that only where it is needed.
    pub(super) fn map_type(
        &mut self,
        mapper: impl FnOnce() -> Mapper,
        ty: Ty,
        compute: impl FnOnce(&mut Self) -> Ty,
    ) -> (Ty, bool) {
        if !self.ctx().attrs(&ty).recursive() {
            return (compute(self), true);
        }
        self.recursive_operation(Open::Map(mapper(), ty), compute)
    }

    /// Every construction's binder `result` mentions, through the bodies of
    /// the finished constructions it names, in mint order.
    fn mentioned_constructions(&self, result: Ty) -> std::collections::BTreeSet<TypeVarId> {
        let mut found = std::collections::BTreeSet::new();
        let mut unread = vec![result];
        while let Some(ty) = unread.pop() {
            if !self.has_vars(&ty) {
                continue;
            }
            for id in self.free_var_ids(&ty) {
                let Some(construction) = self.interner.recursion.construction(id) else {
                    continue;
                };
                if found.insert(id) {
                    unread.extend(construction.body);
                }
            }
        }
        found
    }

    /// Solve the equations `binders[i] = bodies[i]` and commit the solution.
    pub(super) fn solve_equations(&mut self, binders: &[TypeVarId], bodies: &[Ty]) -> Vec<Ty> {
        self.interner.recursion.active = true;
        let graph = self.equation_graph(binders, bodies);
        let graph = self.settle(graph);
        let (classes, shapes) = self.refine(&graph);
        let resolved = self.resolve_classes(&graph, &classes, shapes);
        (0..binders.len()).map(|i| resolved[classes[i]]).collect()
    }

    /// The equations as a graph over descriptors. Node `i < binders.len()` is
    /// binder `i`; every other node is a child type that mentions a binder.
    /// A child naming node `n` is written `NODE_BASE + n`.
    fn equation_graph(&mut self, binders: &[TypeVarId], bodies: &[Ty]) -> Vec<Descr> {
        let solving: HashSet<TypeVarId> = binders.iter().copied().collect();
        let mentions =
            |types: &Types, ty: &Ty| types.has_vars(ty) && types.free_var_ids(ty).iter().any(|id| solving.contains(id));
        let mut nodes: Vec<Descr> = Vec::new();
        for body in bodies {
            let node = self.unfold_folded(body, binders, bodies);
            nodes.push(node);
        }
        let mut node_of: HashMap<Ty, usize> = HashMap::default();
        for (i, binder) in binders.iter().enumerate() {
            let var = self
                .interner
                .lookup_existing(&Descr::var(*binder))
                .expect("a binder handed out is interned");
            node_of.insert(var, i);
        }
        let mut next = 0;
        while next < nodes.len() {
            let children: Vec<Ty> = nodes[next].children().map(|(child, _)| child).collect();
            for child in children {
                if mentions(self, &child) && !node_of.contains_key(&child) {
                    node_of.insert(child, nodes.len());
                    let node = self.unfold_folded(&child, binders, bodies);
                    nodes.push(node);
                }
            }
            next += 1;
        }
        for node in &mut nodes {
            node.map_children(&mut |child, _| match node_of.get(&child) {
                Some(n) => Ty(NODE_BASE + *n as u32),
                None => child,
            });
        }
        nodes
    }

    /// [`Self::unfold`] with each list cell's elements and terminator folded
    /// through the tails it leads to, binders included, as `Types::cons` folds
    /// a tail that is not a binder: `[] | cons(int, X)` where `X` is itself
    /// reads `[int]`. A cell's cells are its own whatever its clause
    /// intersects it with or subtracts from it, so every positive cell folds.
    fn unfold_folded(&mut self, ty: &Ty, binders: &[TypeVarId], bodies: &[Ty]) -> Descr {
        let mut d = self.unfold(ty, binders, bodies);
        for at in 0..d.lists.len() {
            for sig in 0..d.lists[at].pos.len() {
                let Some(cons) = d.lists[at].pos[sig].cons else {
                    continue;
                };
                let (elem, last) = self.fold_tail_read_by(cons.elem(), cons.last(), None, &mut |types, tail| {
                    types.read_binder_tail(tail, binders, bodies)
                });
                if self.is_empty(&elem) || self.is_empty(&last) {
                    continue;
                }
                d.lists[at].pos[sig].cons = Some(ConsSig::with_copies_as_written(cons.tail(), cons.head(), elem, last));
            }
        }
        d
    }

    /// `tail` with the binders that stand alone in it replaced by their
    /// right-hand sides, so its lists can be read without interning the
    /// unfolded tail. An ordinary tail can be read by its existing ID.
    fn read_binder_tail(&self, tail: Ty, binders: &[TypeVarId], bodies: &[Ty]) -> Option<Descr> {
        let names_binder = self.has_vars(&tail) && self.free_var_ids(&tail).iter().any(|id| binders.contains(id));
        names_binder.then(|| self.unfold(&tail, binders, bodies))
    }

    /// `ty`'s descriptor with every binder that stands alone in it replaced by
    /// that binder's right-hand side. A binder that reaches itself this way
    /// adds nothing: the least solution of `X = X | A` is `A`.
    fn unfold(&self, ty: &Ty, binders: &[TypeVarId], bodies: &[Ty]) -> Descr {
        let mut reached: Vec<usize> = Vec::new();
        let mut pending = vec![*ty];
        let mut out = Descr::none();
        while let Some(at) = pending.pop() {
            let mut d = self.descr(&at).clone();
            let named = strip_binders(&mut d, binders);
            out = out.union(self.ctx(), &d);
            for i in named {
                if !reached.contains(&i) {
                    reached.push(i);
                    pending.push(bodies[i]);
                }
            }
        }
        out
    }

    /// The graph with what is empty removed and what is covered absorbed.
    /// The nodes are placed in the arena unindexed for the walk, so emptiness
    /// and containment read the cycles, and are taken out again before
    /// anything else is interned.
    /// Nodes move into the temporary arena and back into the graph buffer.
    /// Clause normalization reads the still-visible node while preparing its replacement.
    fn settle(&mut self, mut graph: Vec<Descr>) -> Vec<Descr> {
        let base = self.interner.arena.len() as u32;
        let to_arena = |child: Ty| {
            if child.0 >= NODE_BASE {
                Ty(child.0 - NODE_BASE + base)
            } else {
                child
            }
        };
        let end = base + graph.len() as u32;
        for mut d in graph.drain(..) {
            d.map_children(&mut |child, _| to_arena(child));
            let attrs = node_attrs(&self.interner.attrs, &d, base);
            self.interner.push_unindexed(d, attrs);
        }
        let nodes = (base..end).map(Ty);
        let empty: Vec<bool> = nodes
            .clone()
            .map(|ty| {
                let cx = self.ctx();
                cx.descr(&ty).is_empty(cx)
            })
            .collect();
        let none = self.core.none;
        for (d, is_empty) in self.interner.arena[base as usize..].iter_mut().zip(&empty) {
            if *is_empty {
                *d = Descr::none();
                continue;
            }
            d.map_children(&mut |child, _| {
                let node = child.0.checked_sub(base).filter(|n| (*n as usize) < empty.len());
                match node {
                    Some(n) if empty[n as usize] => none,
                    _ => child,
                }
            });
        }
        for ty in nodes {
            let d = self.settled_node(ty);
            self.interner.arena[ty.0 as usize] = d;
        }
        for mut d in self.interner.arena.drain(base as usize..) {
            d.map_children(&mut |child, _| {
                if child.0 >= base {
                    Ty(child.0 - base + NODE_BASE)
                } else {
                    child
                }
            });
            graph.push(d);
        }
        self.interner.truncate(base as usize);
        graph
    }

    /// One node with its empty clauses dropped and its covered clauses
    /// absorbed.
    fn settled_node(&self, ty: Ty) -> Descr {
        let cx = self.ctx();
        let none = self.core.none;
        let mut d = cx.descr(&ty).clone();
        axis::drop_empty_clauses(cx, &mut d, &|coordinate| *coordinate == none);
        axis::merge_empty_list_clause(&mut d.lists);
        let subtype = &|narrower: &Ty, wider: &Ty| cx.descr(narrower).is_subtype(cx, cx.descr(wider));
        let covers = &|wider: &Descr, narrower: &Descr| narrower.is_subtype(cx, wider);
        axis::absorb_axis(cx, &mut d.tuples, subtype, covers, &axis::TUPLES);
        axis::absorb_axis(cx, &mut d.lists, subtype, covers, &axis::LISTS);
        axis::absorb_axis(cx, &mut d.resources, subtype, covers, &axis::RESOURCES);
        axis::absorb_axis(cx, &mut d.maps, subtype, covers, &axis::MAPS);
        if d.looks_empty() {
            return Descr::none();
        }
        d
    }

    /// Partition refinement: the coarsest partition of `nodes` in which two
    /// nodes share a class only when their descriptors agree once every node
    /// they name is replaced by its class. Classes are numbered by sorting
    /// their descriptors, so the numbering depends on what the nodes say and
    /// not on the order they were given in. Returns each node's class and
    /// each node's descriptor in class terms.
    fn refine(&mut self, nodes: &[Descr]) -> (Vec<usize>, Vec<Descr>) {
        #[cfg(test)]
        {
            self.interner.recursion.refinements += 1;
        }
        let mut classes = vec![0; nodes.len()];
        let mut count = usize::from(!nodes.is_empty());
        loop {
            let names: Vec<Ty> = (0..count as u32)
                .map(|c| self.type_var(TypeVarId(CANON_TAG | c)))
                .collect();
            let shapes: Vec<Descr> = nodes
                .iter()
                .map(|node| {
                    let mut d = node.clone();
                    d.map_children(&mut |child, _| {
                        if child.0 >= NODE_BASE {
                            names[classes[(child.0 - NODE_BASE) as usize]]
                        } else {
                            child
                        }
                    });
                    self.clause_order().sort_axes(&mut d);
                    d
                })
                .collect();
            let order = self.clause_order();
            let mut ranked: Vec<usize> = (0..nodes.len()).collect();
            ranked.sort_by(|&a, &b| {
                classes[a]
                    .cmp(&classes[b])
                    .then_with(|| order.cmp_descr(&shapes[a], &shapes[b]))
            });
            let mut next = vec![0; nodes.len()];
            let mut rank = 0;
            for (at, node) in ranked.iter().enumerate() {
                if at > 0 {
                    let before = ranked[at - 1];
                    if classes[before] != classes[*node] || shapes[before] != shapes[*node] {
                        rank += 1;
                    }
                }
                next[*node] = rank;
            }
            let next_count = if nodes.is_empty() { 0 } else { rank + 1 };
            let stable = next_count == count;
            classes = next;
            count = next_count;
            if stable {
                return (classes, shapes);
            }
        }
    }

    /// The type each class denotes. Classes are resolved one strongly
    /// connected group at a time, sinks first: a group with no cycle is an
    /// ordinary type over types already resolved, and a group with one is a
    /// cluster.
    fn resolve_classes(&mut self, graph: &[Descr], classes: &[usize], shapes: Vec<Descr>) -> Vec<Ty> {
        let partition = Partition::of(graph, classes);
        let count = partition.count();
        if partition.is_one_cycle() {
            return self.intern_partition(classes, shapes, count);
        }
        let Partition {
            representative,
            edges,
            groups,
        } = partition;
        drop(shapes);
        let mut resolved: Vec<Option<Ty>> = vec![None; count];
        for group in groups {
            let cyclic = group.len() > 1 || edges[group[0]].contains(&group[0]);
            let rewrite = |child: Ty, resolved: &[Option<Ty>], local: &dyn Fn(usize) -> Option<usize>| {
                if child.0 < NODE_BASE {
                    return child;
                }
                let class = classes[(child.0 - NODE_BASE) as usize];
                match local(class) {
                    Some(at) => Ty(NODE_BASE + at as u32),
                    None => resolved[class].expect("a group's successors are resolved first"),
                }
            };
            if !cyclic {
                let class = group[0];
                let mut d = graph[representative[class]].clone();
                d.map_children(&mut |child, _| rewrite(child, &resolved, &|_| None));
                resolved[class] = Some(self.intern(d));
                continue;
            }
            let local = |class: usize| group.iter().position(|c| *c == class);
            let members: Vec<Descr> = group
                .iter()
                .map(|class| {
                    let mut d = graph[representative[*class]].clone();
                    d.map_children(&mut |child, _| rewrite(child, &resolved, &local));
                    d
                })
                .collect();
            let tys = self.commit_cluster(&members);
            for (at, class) in group.iter().enumerate() {
                resolved[*class] = Some(tys[at]);
            }
        }
        resolved
            .into_iter()
            .map(|ty| ty.expect("every class resolved"))
            .collect()
    }

    /// The ids of one cluster, `members` naming each other as nodes. The
    /// members are put in canonical order first, so an isomorphic cluster
    /// built before is found by its key.
    fn commit_cluster(&mut self, members: &[Descr]) -> Vec<Ty> {
        let (order, shapes) = self.refine(members);
        let count = order.iter().copied().max().map_or(0, |c| c + 1);
        let ids = self.intern_partition(&order, shapes, count);
        order.iter().map(|class| ids[*class]).collect()
    }

    /// Intern a complete cluster in its canonical class order.
    fn intern_partition(&mut self, classes: &[usize], shapes: Vec<Descr>, count: usize) -> Vec<Ty> {
        let key = partition_key(classes, shapes, count);
        match self.solved(&key) {
            Some(members) => members,
            None => self.add_cluster(key),
        }
    }

    /// The types a system of equations already names.
    fn solved(&mut self, key: &[Descr]) -> Option<Vec<Ty>> {
        if let Some(list) = self.list_equation(key) {
            return Some(vec![list]);
        }
        if let Some(members) = self.interner.recursion.by_key.get(key) {
            return Some(members.clone());
        }
        let members = self.reuse_named_solution(key)?;
        self.interner.recursion.by_key.insert(key.to_vec(), members.clone());
        Some(members)
    }

    /// Refine this cycle together with the finished recursive types it names.
    /// When each equation and a finished type unfold to the same partition
    /// class, the finished types already solve the system.
    fn reuse_named_solution(&mut self, key: &[Descr]) -> Option<Vec<Ty>> {
        let mut finished = Vec::new();
        let mut seen = HashSet::default();
        let mut pending: Vec<_> = key.iter().flat_map(|d| d.children().map(|(child, _)| child)).collect();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) || !self.ctx().attrs(&ty).recursive() {
                continue;
            }
            let descr = self.descr(&ty);
            if self.interner.lookup_existing(descr) == Some(ty) {
                finished.push(ty);
                pending.extend(descr.children().map(|(child, _)| child));
            }
        }
        if finished.is_empty() {
            return None;
        }
        finished.sort_unstable();
        let names = (0..key.len() as u32).map(|at| {
            self.interner
                .lookup_existing(&Descr::var(TypeVarId(CANON_TAG | at)))
                .expect("a partition's names have been interned")
        });
        let nodes: HashMap<Ty, Ty> = names
            .chain(finished.iter().copied())
            .zip((NODE_BASE..).map(Ty))
            .collect();
        let graph: Vec<_> = key
            .iter()
            .chain(finished.iter().map(|ty| self.descr(ty)))
            .map(|d| {
                let mut d = d.clone();
                d.map_children(&mut |child, _| nodes.get(&child).copied().unwrap_or(child));
                d
            })
            .collect();
        let (classes, _) = self.refine(&graph);
        let by_class: HashMap<_, _> = classes[key.len()..].iter().copied().zip(finished).rev().collect();
        classes[..key.len()]
            .iter()
            .map(|class| by_class.get(class).copied())
            .collect()
    }

    /// A cluster of one member that is `[] | [h | itself]`, with `h` a type
    /// outside the cluster, is every proper list over `h`: the list type,
    /// which names no binder.
    fn list_equation(&mut self, key: &[Descr]) -> Option<Ty> {
        let [member] = key else {
            return None;
        };
        let [clause] = member.lists.as_slice() else {
            return None;
        };
        let ([sig], []) = (clause.pos.as_slice(), clause.neg.as_slice()) else {
            return None;
        };
        let cons = sig.cons.filter(|_| sig.empty && member.lists_alone())?;
        let itself = self.type_var(TypeVarId(CANON_TAG));
        (cons.tail() == Some(itself) && cons.head() != itself).then(|| self.list(cons.head()))
    }

    /// The types of a new cluster. Its members are placed so that normal form
    /// can read the cycles through them, and are indexed only when what they
    /// say in normal form is a system no type has yet.
    fn add_cluster(&mut self, key: Vec<Descr>) -> Vec<Ty> {
        let names: HashMap<Ty, usize> = (0..key.len() as u32)
            .map(|c| (self.type_var(TypeVarId(CANON_TAG | c)), c as usize))
            .collect();
        let base = self.interner.arena.len() as u32;
        let ids: Vec<Ty> = (0..key.len() as u32).map(|at| Ty(base + at)).collect();
        let cluster = self.interner.recursion.clusters.len();
        for (index, id) in ids.iter().enumerate() {
            self.interner.recursion.members.insert(*id, Member { cluster, index });
        }
        let descrs: Vec<Descr> = key
            .iter()
            .map(|shape| {
                let mut d = shape.clone();
                d.map_children(&mut |child, _| names.get(&child).map_or(child, |at| ids[*at]));
                d
            })
            .collect();
        self.interner.recursion.clusters.push(Cluster { key: key.clone() });
        for d in &descrs {
            self.interner
                .push_unindexed(d.clone(), TyAttrs::default().with_recursion(false));
        }
        self.normalize_members(&ids, &ids);
        let as_written = ids.iter().zip(&descrs).all(|(id, d)| self.descr(id) == d);
        let merged = (!as_written).then(|| self.merge_members(&ids));
        self.interner.recursion.end_settle();
        self.assert_cycles_stay_in_cluster(&ids, base);
        let members = match merged {
            Some(merged) => self.solve_normal_forms(&key, merged),
            None => {
                self.index_members(&ids);
                ids
            }
        };
        self.interner.recursion.by_key.insert(key, members.clone());
        members
    }

    /// Makes finished members visible to the interner.
    fn index_members(&mut self, ids: &[Ty]) {
        self.settle_member_attrs(ids);
        for id in ids {
            self.interner.index_existing(*id);
        }
    }

    /// Placed members in normal form, merged until no two say the same. One
    /// merge can make the members that named the pair equal in turn, so those,
    /// and only those, are put in normal form again: the others say what they
    /// said.
    fn merge_members(&mut self, ids: &[Ty]) -> MergedMembers {
        let mut kept = ids.to_vec();
        let mut stands_for: Vec<Ty> = ids.to_vec();
        loop {
            let mut into = self.members_with_one_descriptor(&kept);
            if into.is_empty() {
                let graph = self.members_as_nodes(&kept);
                let (classes, shapes) = self.refine(&graph);
                let partition = Partition::of(&graph, &classes);
                if partition.count() == kept.len() {
                    return MergedMembers {
                        kept,
                        stands_for,
                        graph,
                        classes,
                        shapes,
                        partition,
                    };
                }
                into = kept
                    .iter()
                    .zip(&classes)
                    .map(|(id, class)| (*id, kept[partition.representative[*class]]))
                    .filter(|(id, first)| id != first)
                    .collect();
            }
            kept.retain(|id| !into.contains_key(id));
            for id in &mut stands_for {
                *id = into.get(id).copied().unwrap_or(*id);
            }
            let renamed: Vec<Ty> = kept
                .iter()
                .copied()
                .filter(|id| self.descr(id).children().any(|(child, _)| into.contains_key(&child)))
                .collect();
            for id in &renamed {
                self.interner.arena[id.0 as usize]
                    .map_children(&mut |child, _| into.get(&child).copied().unwrap_or(child));
            }
            self.normalize_members(&kept, &renamed);
        }
    }

    /// Each member whose descriptor an earlier member has too, with that member.
    fn members_with_one_descriptor(&self, ids: &[Ty]) -> HashMap<Ty, Ty> {
        let mut first: HashMap<&Descr, Ty> = HashMap::default();
        ids.iter()
            .filter_map(|id| {
                let said = *first.entry(self.descr(id)).or_insert(*id);
                (said != *id).then_some((*id, said))
            })
            .collect()
    }

    /// The members' descriptors with each member written as a graph node.
    fn members_as_nodes(&self, ids: &[Ty]) -> Vec<Descr> {
        let nodes: HashMap<Ty, Ty> = ids.iter().copied().zip((NODE_BASE..).map(Ty)).collect();
        ids.iter()
            .map(|id| {
                let mut d = self.descr(id).clone();
                d.map_children(&mut |child, _| nodes.get(&child).copied().unwrap_or(child));
                d
            })
            .collect()
    }

    /// The types of placed members whose normal forms are not the equations
    /// `key` they arrived as. Normal form can take a member off the cycle, or
    /// give a system that is already solved; the placed ids then name nothing.
    /// Otherwise they are a new cluster, entered under its normal forms.
    fn solve_normal_forms(&mut self, key: &[Descr], merged: MergedMembers) -> Vec<Ty> {
        let MergedMembers {
            kept,
            stands_for,
            graph,
            classes,
            shapes,
            partition,
        } = merged;
        let by_class = if !partition.is_one_cycle() {
            self.resolve_classes(&graph, &classes, shapes)
        } else {
            let normal = partition_key(&classes, shapes, kept.len());
            match self.solved(&normal) {
                Some(solved) => solved,
                None => {
                    let members: Vec<Ty> = partition.representative.iter().map(|at| kept[*at]).collect();
                    if kept.len() < key.len() {
                        self.regroup_members(&members, &normal);
                    }
                    self.index_members(&members);
                    self.interner.recursion.by_key.insert(normal, members.clone());
                    members
                }
            }
        };
        let solved: HashMap<Ty, Ty> = kept
            .iter()
            .zip(&classes)
            .map(|(id, class)| (*id, by_class[*class]))
            .collect();
        stands_for.iter().map(|id| solved[id]).collect()
    }

    /// Makes `members` a cluster of their own, in the order of its key, and
    /// puts their clauses in the order that gives them.
    fn regroup_members(&mut self, members: &[Ty], key: &[Descr]) {
        let cluster = self.interner.recursion.clusters.len();
        self.interner.recursion.clusters.push(Cluster { key: key.to_vec() });
        for (index, id) in members.iter().enumerate() {
            self.interner.recursion.members.insert(*id, Member { cluster, index });
        }
        for id in members {
            let mut d = self.descr(id).clone();
            self.clause_order().sort_axes(&mut d);
            self.interner.arena[id.0 as usize] = d;
        }
    }

    /// Puts the descriptors of `changed` in normal form while `members` count
    /// as committing: normalising must not intern a type that names one.
    fn normalize_members(&mut self, members: &[Ty], changed: &[Ty]) {
        let outer = std::mem::replace(&mut self.interner.recursion.committing, members.to_vec());
        for id in changed {
            let d = self.descr(id).clone();
            let d = self.normal_form(d);
            self.interner.arena[id.0 as usize] = d;
        }
        self.interner.recursion.committing = outer;
    }

    /// No type built while the members were normalised may sit on a cycle
    /// through them: walkers stop at members, so a cycle through any other
    /// type is never guarded. Types below `base` predate the members and
    /// cannot reach them.
    fn assert_cycles_stay_in_cluster(&self, ids: &[Ty], base: u32) {
        for member in ids {
            let mut seen = HashSet::default();
            let mut stack: Vec<Ty> = self.outside_children(member, ids);
            while let Some(ty) = stack.pop() {
                if ty.0 < base || ty.0 >= NODE_BASE || !seen.insert(ty) {
                    continue;
                }
                if let Some(back) = self
                    .descr(&ty)
                    .children()
                    .map(|(child, _)| child)
                    .find(|c| ids.contains(c))
                {
                    panic!(
                        "a recursive type's member {} reaches itself through {}, which is not a member and names {}",
                        self.display(member),
                        self.display(&ty),
                        self.display(&back),
                    );
                }
                stack.extend(self.outside_children(&ty, ids));
            }
        }
    }

    fn outside_children(&self, ty: &Ty, members: &[Ty]) -> Vec<Ty> {
        self.descr(ty)
            .children()
            .map(|(child, _)| child)
            .filter(|child| !members.contains(child))
            .collect()
    }

    /// Members name each other, so their attributes are the least fixpoint of
    /// the ordinary rule over the cluster.
    fn settle_member_attrs(&mut self, ids: &[Ty]) {
        loop {
            let next: Vec<TyAttrs> = ids
                .iter()
                .map(|id| {
                    let attrs = &self.interner.attrs;
                    attrs::attrs_from(self.descr(id), |child| attrs[child.0 as usize]).with_recursion(false)
                })
                .collect();
            let mut changed = false;
            for (id, attrs) in ids.iter().zip(next) {
                let slot = &mut self.interner.attrs[id.0 as usize];
                changed |= *slot != attrs;
                *slot = attrs;
            }
            if !changed {
                return;
            }
        }
    }
}

/// The members of a cluster once no two say the same.
struct MergedMembers {
    kept: Vec<Ty>,
    /// For each member placed, the kept member that says what it says.
    stands_for: Vec<Ty>,
    /// The kept members as equations, and their partition: one class each.
    graph: Vec<Descr>,
    classes: Vec<usize>,
    shapes: Vec<Descr>,
    partition: Partition,
}

/// The classes of an equation graph, read as a graph of their own.
struct Partition {
    /// The first node of each class.
    representative: Vec<usize>,
    /// The classes each class names.
    edges: Vec<Vec<usize>>,
    /// The strongly connected groups of classes, sinks first.
    groups: Vec<Vec<usize>>,
}

impl Partition {
    fn of(graph: &[Descr], classes: &[usize]) -> Self {
        let count = classes.iter().copied().max().map_or(0, |c| c + 1);
        let mut representative = vec![usize::MAX; count];
        for (node, class) in classes.iter().enumerate().rev() {
            representative[*class] = node;
        }
        let edges: Vec<Vec<usize>> = representative
            .iter()
            .map(|node| {
                graph[*node]
                    .children()
                    .filter(|(child, _)| child.0 >= NODE_BASE)
                    .map(|(child, _)| classes[(child.0 - NODE_BASE) as usize])
                    .collect()
            })
            .collect();
        let groups = strongly_connected(&edges);
        Self {
            representative,
            edges,
            groups,
        }
    }

    fn count(&self) -> usize {
        self.representative.len()
    }

    /// Whether every class reaches every class, itself included.
    fn is_one_cycle(&self) -> bool {
        matches!(self.groups.as_slice(), [group] if group.len() > 1 || self.edges[group[0]].contains(&group[0]))
    }
}

/// What each class of a partition says, in class order.
fn partition_key(classes: &[usize], shapes: Vec<Descr>, count: usize) -> Vec<Descr> {
    let mut key: Vec<Option<Descr>> = vec![None; count];
    for (&class, shape) in classes.iter().zip(shapes) {
        key[class].get_or_insert(shape);
    }
    key.into_iter().map(|d| d.expect("every class has a member")).collect()
}

/// Remove the binders being solved from `d`'s variable axis, returning which.
fn strip_binders(d: &mut Descr, binders: &[TypeVarId]) -> Vec<usize> {
    assert!(
        !d.vars.cofinite || d.vars.values.is_empty(),
        "a recursive equation cannot negate its own binder"
    );
    let named: Vec<usize> = binders
        .iter()
        .enumerate()
        .filter(|(_, b)| d.vars.values.contains(b))
        .map(|(i, _)| i)
        .collect();
    d.vars.values.retain(|id| !binders.contains(id));
    named
}

/// The attributes of an unsettled node: its own facts, with every node it
/// names counted as recursive.
fn node_attrs(attrs: &[TyAttrs], d: &Descr, base: u32) -> TyAttrs {
    attrs::attrs_from(d, |child| {
        if child.0 >= base {
            TyAttrs::default().with_recursion(true)
        } else {
            attrs[child.0 as usize]
        }
    })
    .with_recursion(true)
}

/// The strongly connected components of `edges`, sinks first (Tarjan).
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Walk<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        next: usize,
        groups: Vec<Vec<usize>>,
    }
    impl Walk<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on_stack[v] = true;
            for at in 0..self.edges[v].len() {
                let w = self.edges[v][at];
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(seen) if self.on_stack[w] => self.low[v] = self.low[v].min(seen),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let mut group = Vec::new();
                loop {
                    let w = self.stack.pop().expect("v is on the stack");
                    self.on_stack[w] = false;
                    group.push(w);
                    if w == v {
                        break;
                    }
                }
                group.sort_unstable();
                self.groups.push(group);
            }
        }
    }
    let n = edges.len();
    let mut walk = Walk {
        edges,
        index: vec![None; n],
        low: vec![0; n],
        stack: Vec::new(),
        on_stack: vec![false; n],
        next: 0,
        groups: Vec::new(),
    };
    for v in 0..n {
        if walk.index[v].is_none() {
            walk.visit(v);
        }
    }
    walk.groups
}

/// Two members of different clusters compare by their cluster keys, two of
/// one cluster by position. Clusters are built from types that already exist,
/// so the keys of the clusters a key names are older, and the comparison
/// terminates.
pub(super) fn cmp_members(order: &ClauseOrder<'_>, a: (&[Descr], usize), b: (&[Descr], usize)) -> Ordering {
    let (a_key, a_at) = a;
    let (b_key, b_at) = b;
    a_key
        .len()
        .cmp(&b_key.len())
        .then_with(|| {
            a_key
                .iter()
                .zip(b_key)
                .map(|(x, y)| order.cmp_descr(x, y))
                .find(|o| *o != Ordering::Equal)
                .unwrap_or(Ordering::Equal)
        })
        .then_with(|| a_at.cmp(&b_at))
}

#[cfg(test)]
#[path = "recursive_test.rs"]
mod recursive_test;

#[cfg(test)]
#[path = "settle_questions_test.rs"]
mod settle_questions_test;
