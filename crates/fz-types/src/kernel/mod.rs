//! Interned set-theoretic type implementation.
//!
//! Its `Descr` is private here, and every structural child is a `Ty` allocated
//! by the owning `Types` instance.

mod addressed;
mod arrow_match;
mod attrs;
mod axis;
mod bits;
mod canon;
mod capacity;
mod cell;
mod children;
mod clash;
mod closure_surface_var;
mod conj;
mod descr;
mod dnf;
mod emptiness;
mod format;
#[cfg(test)]
mod format_test;
mod map_line;
mod memo;
mod order;
mod recursive;
mod sharing;
mod sigs;
mod split;

use crate::fast_hash::RandomState;
use crate::fast_hash::{HashMap, HashSet};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::BuildHasher;
use std::rc::Rc;
use std::sync::Arc;

use hashbrown::HashTable;

use crate::DispatchDemand;
use crate::finite_set::FiniteSet;

use crate::predicate::{
    BitstringAlignment, CallableShape, CallableShapes, ConsQuestion, ListShape, ListShapes, RuntimeTypePredicate,
    TupleShapes,
};

use crate::types::{ClosureTypes as SharedClosureTypes, RenderTypes as SharedRenderTypes, Types as SharedTypes};
use bits::BasicBits;
use cell::ConsSig;
use children::ChildRole;
use memo::TyMemo;

pub use crate::types::{
    BuiltinOpaque, CallableClause, CallableValueKind, ClosureLitInfo, ClosureTarget, MapKey, MapReading, Sigma,
    TypeVarId,
};

pub use arrow_match::ArrowMatch;

pub use canon::TyCanon;
pub use clash::{ClashFold, ClashKind};
pub use recursive::RecursiveEquations;

use addressed::AddrStep;
pub use closure_surface_var::MAX_ARITY;
#[cfg(any(test, feature = "test-support"))]
pub use closure_surface_var::{ClosureSurfacePos, decode_closure_surface_var};
use closure_surface_var::{closure_ret_var_id, closure_var_id};
use conj::Conj;
use descr::Descr;
use descr::OpaqueTag;
use dnf::dnf_intersect_with;
use fz_runtime::module_name::ModuleName;
use fz_runtime::module_name::{RESOURCE_PAYLOAD_FIELD, STRUCT_MODULE_FIELD};
use map_line::{Slot, SlotKey};
pub use sigs::MapDomain;
use sigs::{ArrowSig, ClosureLit, ListSig, MapDomains, MapField, MapSig, MergeSig, PosMeet, ResourceSig, TupleSig};

/// Current resolved identity for a protocol-domain contract obligation.
///
/// Protocol domains are type markers, not source provenance or implementer
/// sets. The marker is the opaque tag minted for `Protocol.t(...)` in resolved
/// `Ty` values; contract enforcement uses this key only to tell whether an
/// arrow still needs protocol-domain validation before it can participate in
/// structural `spec/violation` checks.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProtocolDomainObligation {
    protocol: ModuleName,
}

impl ProtocolDomainObligation {
    pub fn from_protocol(protocol: ModuleName) -> Self {
        Self { protocol }
    }
}

/// The key of one entry in a map type: a literal that names a field, or a kind
/// of key whose every member the entry's value types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MapTypeKey {
    Literal(MapKey),
    Domain(MapDomain),
}

/// One `key => value` entry of a map type as written.
#[derive(Clone, Debug)]
pub struct MapTypeEntry {
    pub key: MapTypeKey,
    pub optional: bool,
    pub value: Ty,
}

/// The key a read names in a map type: one atom or integer the type may
/// name as a field, or only a type of key (a binary, a float, a pinned
/// variable's type, a value nobody knows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyAt {
    Exact(MapKey),
    OfType(Ty),
}

/// A part of a tuple or a map that is read by name: a tuple's place, or the
/// value under a map's key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    Place(usize),
    Key(MapKey),
}

/// What a map key type reaches: the atoms it names outright, and the kinds of
/// key it covers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MapKeyKinds {
    pub atoms: Vec<MapKey>,
    pub domains: Vec<MapDomain>,
}

impl MapKeyKinds {
    /// The kinds a key of no fixed kind may be: every one.
    pub fn every() -> Self {
        MapKeyKinds {
            atoms: Vec::new(),
            domains: MapDomain::ALL.to_vec(),
        }
    }

    /// Whether a key of these kinds may be `key`.
    fn reaches(&self, key: &MapKey) -> bool {
        self.atoms.contains(key) || self.domains.contains(&MapDomain::of_key(key))
    }

    /// The domains of `sig` a key of these kinds may be held in: each kind it
    /// covers, and the atom domain when a named atom it may be is not a field
    /// of `sig`, which then holds that atom.
    fn domains_written_in(&self, sig: &MapSig) -> Vec<MapDomain> {
        let mut written = self.domains.clone();
        if self.atoms.iter().any(|atom| !sig.fields.contains_key(atom)) && !written.contains(&MapDomain::Atom) {
            written.push(MapDomain::Atom);
        }
        written
    }

    /// Whether `sig` limits a slot a key of these kinds may be in.
    fn limited_by(&self, cx: TyCtx<'_>, sig: &MapSig) -> bool {
        sig.fields.keys().any(|key| self.reaches(key))
            || self
                .domains_written_in(sig)
                .into_iter()
                .any(|domain| !cx.descr(&sig.domains[domain]).is_full(cx))
    }
}

/// One closure-literal arrow as [`Types::lit_arrow_shapes`] reports it:
/// `(brand, captures, args, ret)`, the brand `None` for an anonymous literal.
pub(crate) type LitArrowShape = (Option<ClosureTarget>, Vec<Ty>, Vec<Ty>, Ty);

/// How far a runtime test reads a type: below its shapes, or, at a back edge
/// of a recursive type, its shapes alone. An axis with no clauses has nothing
/// below it, so both readings of it are one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Below,
    Shapes,
}

/// How far demand reached a position an addressed convergence class is
/// taken at. Each reach keeps more of the value than the one before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ClassReach {
    /// Nothing asks about the value: it is freight, and its structure
    /// collapses to its class.
    Freight,
    /// Some body on the forwarding chain asks about the value, so a ground
    /// element is the key's meaning rather than freight.
    Demanded,
    /// The return is built from the value, so the key keeps what the return
    /// carries out, a callable's identity included.
    Returned,
}

/// What a collapse of an activation arrow is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyCollapse {
    /// A recursive body's key: undemanded structure widens to its convergence
    /// class, undemanded literals widen to their kind, and every collapse is
    /// bounded so the ascent settles: a callable becomes its addressed surface
    /// and a returned position its class.
    Recursive,
    /// A non-recursive body's key: undemanded structure widens to its
    /// convergence class and undemanded literals to their kind, as in a
    /// recursive key. With no ascent to settle, nothing needs bounding: a
    /// callable keeps its shape and a returned position stays as the evidence
    /// stated it.
    NonRecursive,
}

/// The three masks an activation key is read off, and the one body fact that
/// decides how brands are read (`InputDemand`, `BodyKeying`).
pub struct KeyDemand<'a> {
    pub local: &'a [DispatchDemand],
    pub forwarded: &'a [DispatchDemand],
    pub returned: &'a [DispatchDemand],
    pub consumes_callable_identity: bool,
}

/// The demand masks one activation key was derived under, with the key.
/// Together with the evidence arrow and the keying answer they are everything
/// a key is a function of: equal queries have equal keys, so the key is
/// derived once per query and shared by every reader.
struct KeyedDemand {
    local: Vec<DispatchDemand>,
    forwarded: Vec<DispatchDemand>,
    returned: Vec<DispatchDemand>,
    key: Ty,
}

impl KeyedDemand {
    fn answers(&self, demand: &KeyDemand<'_>) -> bool {
        self.local == demand.local && self.forwarded == demand.forwarded && self.returned == demand.returned
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Ty(u32);

impl Ty {
    /// The raw interned handle, valid only within the `Types` instance that
    /// minted it (see `ModuleId`/`FunctionId`/`RootId::as_u32`). Telemetry
    /// projections render this instead of `Types::display` — display is
    /// measured non-injective and would conflate distinct types that happen
    /// to render the same.
    pub fn as_u32(self) -> u32 {
        self.0
    }
}

pub struct Types {
    interner: TypeInterner,
    /// The ids of every fixed core type, interned when the store is built.
    ///
    /// These descriptors have no operand and are already normal forms, so
    /// their ids are stable for the life of the store. Holding them makes each
    /// fixed constructor a handle read: no descriptor is rebuilt, hashed, or
    /// searched merely to rediscover a core type the arena already owns.
    core: CoreTypes,
    comparisons: RefCell<ComparisonCache>,
    binary_type_operations: BinaryTypeOperationResults,
    /// Memoized `value_lane_repr`: the transport-lane representative of a type.
    /// A derived fact about each type, computed once rather than on every lane.
    value_lane_reprs: TyMemo<Ty>,
    /// Memoized `structural_surface`: each type read with its protocol-domain
    /// markers as `any`.
    structural_surfaces: TyMemo<Ty>,
    /// Memoized `runtime_reading`: each type with its brands erased.
    runtime_readings: TyMemo<Ty>,
    /// Memoized `runtime_type_test_envelope`, and the same envelope of every
    /// part a positive test reads: each type as a runtime test sees it.
    type_test_envelopes: TyMemo<Ty>,
    list_head_forgettings: TyMemo<Ty>,
    input_list_head_forgettings: TyMemo<Ty>,
    /// Memoized `widen_literals`: each type with its finite atom sets widened.
    literal_widenings: TyMemo<Ty>,
    /// Memoized `lane_union`: the lane form of each type, where it has one.
    lane_unions: HashMap<Ty, Option<Rc<LaneUnion>>>,
    /// Memoized `fold_self_nested_closures`: each type read under the lambdas
    /// whose captures it sits inside.
    self_nested_closure_folds: HashMap<(Ty, Vec<ClosureTarget>), Ty>,
    /// Memoized `activation_key_arrow`: the dispatch key each query derives.
    activation_key_arrows: HashMap<(Ty, bool, bool), Vec<KeyedDemand>>,
    /// The type each spelling that reaches a recursive type normalized to.
    /// See `intern_reaching_recursion`.
    recursive_normal_forms: HashMap<Descr, Ty>,
    /// Memoized `address_inputs`: each input vector addressed among itself.
    addressed_inputs: HashMap<Box<[Ty]>, Box<[Ty]>>,
    /// Interned structural addresses (`a0`, `a1_0`, `r0`, ...). Keyed by the
    /// address path so the same address always yields the same `TypeVarId`,
    /// making the addressed arrow canonical by construction. See `addressed`.
    address_vars: HashMap<Vec<addressed::AddrStep>, TypeVarId>,
    /// The reverse of `address_vars`: the path behind each address id, indexed
    /// by the id's dense slot (its tag bit masked off). Lets display render an
    /// address structurally (`a1_0`, `r0`) instead of as a bare `αN`.
    address_paths: Vec<Vec<addressed::AddrStep>>,
    /// The interned variable of each address, indexed like `address_paths`
    /// and set the first time the address is asked for as a type.
    address_tys: Vec<Option<Ty>>,
    /// The stable label of every callable a closure literal can name. A raw
    /// `ClosureTarget` is a mint-order index, so it cannot decide canonical clause order
    /// (`order`); the owner names each callable as it mints the id.
    callable_origins: order::CallableOrigins,
    /// Clash folds that fired since the last drain. `Types::clash_fold` knows
    /// the path and the ancestor but not the site or the function, so
    /// `World::take_clash_folds` is the drain that adds them and
    /// `ExecutionContext::complete_job` the reporter.
    clash_folds: Vec<clash::ClashFold>,
}

/// The operand-free types every [`Types`] world knows from birth.
///
/// This is not an alternate interner. Each field is the one `Ty` the ordinary
/// interner assigned to its already-normal descriptor at world construction.
/// Keeping these handles is the direct, zero-work route for fixed constructors;
/// operand-dependent constructors remain at the sole [`Types::intern`] boundary.
struct CoreTypes {
    any: Ty,
    none: Ty,
    nil: Ty,
    bool_t: Ty,
    int: Ty,
    float: Ty,
    atom: Ty,
    empty_list: Ty,
    terminator: Ty,
    str_t: Ty,
    bitstring: Ty,
    map_top: Ty,
    /// Every map that names no module; settled once the store can intern it.
    plain_map: Ty,
    tuple_top: Ty,
    pid: Ty,
    reference: Ty,
    c_pointer: Ty,
    destination: Ty,
}

impl Default for Types {
    fn default() -> Self {
        Self::with_constants()
    }
}

#[derive(Default)]
struct TypeInterner {
    /// The one stored copy of every interned descriptor, by id.
    arena: Vec<Descr>,
    /// The attributes of each `arena` entry, settled when it was interned.
    attrs: Vec<attrs::TyAttrs>,
    /// The ids of `arena`, found by the hash of the descriptor each names and
    /// confirmed by comparing against `arena`. The seed belongs to this
    /// interner alone and the table is never iterated, so no order is
    /// observable.
    index: HashTable<Ty>,
    hasher: RandomState,
    /// The recursive types among `arena`, and the questions being decided
    /// about them.
    recursion: recursive::Recursion,
    element_differences: emptiness::ElementDifferences,
    meets: emptiness::Meets,
    #[cfg(any(test, feature = "test-support"))]
    work: InterningWork,
}

/// Test-only accounting for the sole type persistence boundary.
///
/// A no-op type operation must return its existing [`Ty`] before it reaches
/// this boundary. The counters deliberately measure boundary work, rather than
/// wall time, so the contract holds across machines and build profiles.
#[cfg(any(test, feature = "test-support"))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterningWorkStats {
    pub identity_shortcuts: usize,
    pub raw_index_probes: usize,
    pub normalizations: usize,
    pub canonical_index_probes: usize,
    pub inserted: usize,
    /// Calls of the tuple emptiness walk (`phi_tuple`), recursive ones included.
    pub tuple_emptiness_steps: usize,
    /// Calls of the same walk made to project a coordinate rather than to
    /// decide emptiness, recursive ones included.
    pub tuple_projection_steps: usize,
    /// Calls of the walk deciding whether a map clause is empty, recursive
    /// ones included.
    pub map_emptiness_steps: usize,
    /// Calls of the walk projecting a key of a map clause, recursive ones
    /// included.
    pub map_projection_steps: usize,
}

#[cfg(any(test, feature = "test-support"))]
#[derive(Default)]
struct InterningWork {
    identity_shortcuts: usize,
    raw_index_probes: usize,
    normalizations: usize,
    canonical_index_probes: usize,
    inserted: usize,
    /// Counted through a shared `TyCtx`, which only borrows the interner.
    tuple_emptiness_steps: std::cell::Cell<usize>,
    tuple_projection_steps: std::cell::Cell<usize>,
    map_emptiness_steps: std::cell::Cell<usize>,
    map_projection_steps: std::cell::Cell<usize>,
    descr_reads: std::cell::Cell<usize>,
}

#[derive(Default)]
struct ComparisonCache {
    outcomes: HashMap<ComparisonKey, ComparisonOutcome>,
    #[cfg(any(test, feature = "test-support"))]
    hits: usize,
    #[cfg(any(test, feature = "test-support"))]
    misses: usize,
    #[cfg(any(test, feature = "test-support"))]
    semantic_order_hits: usize,
    #[cfg(any(test, feature = "test-support"))]
    semantic_order_misses: usize,
}

/// Results of pure binary operations over immutable type handles.
///
/// A result enters only after the ordinary operation has produced an interned
/// `Ty`. The table is therefore not an alternate descriptor index or
/// normalization authority: its keys are two `u32` handles and an operation
/// tag, and its values are identities the interner already owns.
#[derive(Default)]
struct BinaryTypeOperationResults {
    results: HashMap<BinaryTypeOperation, Ty>,
    #[cfg(test)]
    work: BinaryTypeOperationStats,
}

/// The operand order belongs to the operation's current exact result unless
/// the operation explicitly normalizes it at the call site. In particular,
/// `difference` is directional, and `intersect` currently preserves its
/// directional survivor where distinct ids are mutually subtype.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum BinaryTypeOperation {
    Union(Ty, Ty),
    Intersect(Ty, Ty),
    Difference(Ty, Ty),
    RefineWiden(Ty, Ty),
}

impl BinaryTypeOperation {
    fn union(a: Ty, b: Ty) -> Self {
        Self::Union(a.min(b), a.max(b))
    }

    fn operands(self) -> [Ty; 2] {
        let (Self::Union(a, b) | Self::Intersect(a, b) | Self::Difference(a, b) | Self::RefineWiden(a, b)) = self;
        [a, b]
    }

    fn has_recursive_operand(self, cx: TyCtx<'_>) -> bool {
        self.operands().iter().any(|operand| cx.attrs(operand).recursive())
    }
}

/// Test-only work accounting for the immutable binary-operation result table.
///
/// The production table stores only canonical answers. These counts make its
/// reuse observable without charging telemetry or wall-clock noise to a test.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BinaryTypeOperationStats {
    pub union: BinaryTypeOperationCount,
    pub intersect: BinaryTypeOperationCount,
    pub difference: BinaryTypeOperationCount,
    pub refine_widen: BinaryTypeOperationCount,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BinaryTypeOperationCount {
    pub hits: usize,
    pub misses: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ComparisonKey {
    Subtype(Ty, Ty),
    Disjoint(Ty, Ty),
    ValueDisjoint(Ty, Ty),
    Equivalent(Ty, Ty),
    /// `Types::row_column_dominates`. NOT symmetric: the two positions mean
    /// different things, so this key is never built through `symmetric_key`.
    RowColumnDominates(Ty, Ty),
    ActivationArrowOrder(Ty, Ty),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ComparisonOutcome {
    Predicate(bool),
    Order(std::cmp::Ordering),
}

#[cfg(any(test, feature = "test-support"))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ComparisonCacheStats {
    pub entries: usize,
    pub hits: usize,
    pub misses: usize,
    pub semantic_order_entries: usize,
    pub semantic_order_hits: usize,
    pub semantic_order_misses: usize,
}

/// A coordinate retains its type id until a structural operation changes it.
enum Coord {
    Interned(Ty),
    Built(Box<Descr>),
    /// A descriptor kept for reuse, such as the meet of a set of types.
    Shared(Rc<Descr>),
    TupleUnion {
        descr: Box<Descr>,
        left: Ty,
        right: Ty,
    },
}

impl Coord {
    fn descr<'a>(&'a self, cx: TyCtx<'a>) -> &'a Descr {
        match self {
            Self::Interned(ty) => cx.descr(ty),
            Self::Built(d) | Self::TupleUnion { descr: d, .. } => d,
            Self::Shared(d) => d,
        }
    }

    fn into_cow(self, cx: TyCtx<'_>) -> Cow<'_, Descr> {
        match self {
            Self::Interned(ty) => Cow::Borrowed(cx.descr(&ty)),
            Self::Built(d) | Self::TupleUnion { descr: d, .. } => Cow::Owned(*d),
            Self::Shared(d) => Cow::Owned(Rc::unwrap_or_clone(d)),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct TyCtx<'a> {
    /// Row coverage also asks which complete signatures occur at each input position.
    exact_arrow_evidence: bool,
    arena: &'a [Descr],
    attrs: &'a [attrs::TyAttrs],
    /// The address reverse table (path per address id), so display can render a
    /// structural address as `a1_0`/`r0`. Empty for the interner-internal ctx,
    /// which only resolves descriptors and never renders.
    addresses: &'a [Vec<addressed::AddrStep>],
    recursion: &'a recursive::Recursion,
    element_differences: &'a emptiness::ElementDifferences,
    meets: &'a emptiness::Meets,
    #[cfg(any(test, feature = "test-support"))]
    tuple_emptiness_steps: &'a std::cell::Cell<usize>,
    #[cfg(any(test, feature = "test-support"))]
    tuple_projection_steps: &'a std::cell::Cell<usize>,
    #[cfg(any(test, feature = "test-support"))]
    map_emptiness_steps: &'a std::cell::Cell<usize>,
    #[cfg(any(test, feature = "test-support"))]
    map_projection_steps: &'a std::cell::Cell<usize>,
    #[cfg(any(test, feature = "test-support"))]
    descr_reads: &'a std::cell::Cell<usize>,
}

impl<'a> TyCtx<'a> {
    /// How long an answer about `d` stays true. Every part is finished when
    /// no cluster is being committed and no child is a node of an equation
    /// still being solved: what such a descriptor denotes no longer changes.
    fn answer_lifetime(&self, d: &Descr) -> recursive::AnswerLifetime {
        self.types_lifetime(d.children().map(|(child, _)| child))
    }

    /// How long a fact about `types` stays true. The descriptors of a cluster
    /// being committed are respelled until the commit ends, and a node of a
    /// settle is taken back when the settle ends.
    fn types_lifetime(&self, mut types: impl Iterator<Item = Ty>) -> recursive::AnswerLifetime {
        if !self.recursion.committing.is_empty() {
            recursive::AnswerLifetime::Commit
        } else if types.any(|ty| self.attrs(&ty).unsettled()) {
            recursive::AnswerLifetime::Settle
        } else {
            recursive::AnswerLifetime::Lasting
        }
    }

    #[cfg(any(test, feature = "test-support"))]
    fn count_tuple_emptiness_step(&self) {
        self.tuple_emptiness_steps.set(self.tuple_emptiness_steps.get() + 1);
    }

    #[cfg(any(test, feature = "test-support"))]
    fn count_tuple_projection_step(&self) {
        self.tuple_projection_steps.set(self.tuple_projection_steps.get() + 1);
    }

    #[cfg(any(test, feature = "test-support"))]
    fn count_map_emptiness_step(&self) {
        self.map_emptiness_steps.set(self.map_emptiness_steps.get() + 1);
    }

    #[cfg(any(test, feature = "test-support"))]
    fn count_map_projection_step(&self) {
        self.map_projection_steps.set(self.map_projection_steps.get() + 1);
    }

    /// The facts about `t` settled when it was interned.
    fn attrs(&self, t: &Ty) -> attrs::TyAttrs {
        self.attrs[t.0 as usize]
    }

    fn descr(&self, t: &Ty) -> &'a Descr {
        #[cfg(any(test, feature = "test-support"))]
        self.descr_reads.set(self.descr_reads.get() + 1);
        self.arena
            .get(t.0 as usize)
            .unwrap_or_else(|| panic!("unknown interned type id {}", t.0))
    }

    /// Render one type variable: a structural address (`a0`, `a1_0`, `r0`) when
    /// its id carries the address tag, else a free var `αN` (fz-hwn.27.13).
    fn render_var(&self, id: TypeVarId) -> String {
        match addressed::address_path(self.addresses, id) {
            Some(path) => addressed::format_address(path),
            None => id.to_string(),
        }
    }
}

impl TypeInterner {
    #[inline]
    fn identity_shortcut(&mut self) {
        #[cfg(any(test, feature = "test-support"))]
        {
            self.work.identity_shortcuts += 1;
        }
    }

    fn intern(&mut self, d: Descr) -> Ty {
        #[cfg(any(test, feature = "test-support"))]
        {
            self.work.canonical_index_probes += 1;
        }
        let hash = self.hasher.hash_one(&d);
        if let Some(ty) = self.find(hash, &d) {
            return ty;
        }
        #[cfg(debug_assertions)]
        self.debug_assert_dnf_axes_hygienic(&d);
        let raw = self.arena.len();
        assert!(u32::try_from(raw).is_ok(), "type interner exhausted ids");
        let ty = Ty(raw as u32);
        self.attrs.push(attrs::attrs_of(&self.attrs, &d));
        self.arena.push(d);
        let (arena, hasher) = (&self.arena, &self.hasher);
        self.index
            .insert_unique(hash, ty, |ty| hasher.hash_one(&arena[ty.0 as usize]));
        #[cfg(any(test, feature = "test-support"))]
        {
            self.work.inserted += 1;
        }
        ty
    }

    /// The id already given to this exact descriptor, if it has one.
    ///
    /// A descriptor the index holds was normalized on its way in, and
    /// normalization is a pure function of the descriptor — every step reads
    /// the descriptor's own bytes and the immutable descriptors of the ids it
    /// names, and nothing else (`super::order` states the one rule that makes
    /// this true of clause order). So the normal form it was given then is the
    /// normal form it would be given now, and the id can be returned without
    /// re-deriving it.
    fn lookup(&mut self, d: &Descr) -> Option<Ty> {
        #[cfg(any(test, feature = "test-support"))]
        {
            self.work.raw_index_probes += 1;
        }
        self.find(self.hasher.hash_one(d), d)
    }

    /// The id of this exact descriptor, if it was interned, without counting
    /// a probe.
    fn lookup_existing(&self, d: &Descr) -> Option<Ty> {
        self.find(self.hasher.hash_one(d), d)
    }

    /// Store `d` without indexing it: a node of a recursive equation being
    /// solved, or a member of a cluster whose descriptor is still being put in
    /// normal form.
    fn push_unindexed(&mut self, d: Descr, attrs: attrs::TyAttrs) -> Ty {
        let ty = Ty(u32::try_from(self.arena.len()).expect("type interner exhausted ids"));
        self.arena.push(d);
        self.attrs.push(attrs);
        ty
    }

    /// Take back every id from `len` up. Only unindexed nodes are ever taken
    /// back, and nothing outside the equation being solved names them.
    /// Whatever was kept about those ids is forgotten with them, before an id
    /// can name another type.
    fn truncate(&mut self, len: usize) {
        self.recursion.end_settle();
        self.meets.end_settle();
        self.arena.truncate(len);
        self.attrs.truncate(len);
    }

    /// Index a member pushed by `push_unindexed`, now that its descriptor is
    /// final.
    fn index_existing(&mut self, ty: Ty) {
        let d = &self.arena[ty.0 as usize];
        let hash = self.hasher.hash_one(d);
        assert!(
            self.find(hash, d).is_none(),
            "a recursive type's member has the descriptor of another type"
        );
        let (arena, hasher) = (&self.arena, &self.hasher);
        self.index
            .insert_unique(hash, ty, |ty| hasher.hash_one(&arena[ty.0 as usize]));
    }

    fn find(&self, hash: u64, d: &Descr) -> Option<Ty> {
        self.index.find(hash, |ty| &self.arena[ty.0 as usize] == d).copied()
    }

    fn normalized(&mut self) {
        #[cfg(any(test, feature = "test-support"))]
        {
            self.work.normalizations += 1;
        }
    }

    fn ctx(&self) -> TyCtx<'_> {
        #[cfg(any(test, feature = "test-support"))]
        return self.ctx_over(&self.work);
        #[cfg(not(any(test, feature = "test-support")))]
        return self.ctx_over();
    }

    /// A context whose walks count their work into `work`.
    fn ctx_over<'s>(&'s self, #[cfg(any(test, feature = "test-support"))] work: &'s InterningWork) -> TyCtx<'s> {
        TyCtx {
            arena: &self.arena,
            exact_arrow_evidence: false,
            attrs: &self.attrs,
            addresses: &[],
            recursion: &self.recursion,
            element_differences: &self.element_differences,
            meets: &self.meets,
            #[cfg(any(test, feature = "test-support"))]
            tuple_emptiness_steps: &work.tuple_emptiness_steps,
            #[cfg(any(test, feature = "test-support"))]
            tuple_projection_steps: &work.tuple_projection_steps,
            #[cfg(any(test, feature = "test-support"))]
            map_emptiness_steps: &work.map_emptiness_steps,
            #[cfg(any(test, feature = "test-support"))]
            map_projection_steps: &work.map_projection_steps,
            #[cfg(any(test, feature = "test-support"))]
            descr_reads: &work.descr_reads,
        }
    }

    fn descr(&self, t: &Ty) -> &Descr {
        self.ctx().descr(t)
    }

    /// The debug half of the interned-DNF invariant: a descriptor that reaches
    /// the index carries no provably-empty clause on any axis, nothing left to
    /// absorb on the four denotational axes, and no exact duplicate on the
    /// callable axis. This runs on an index MISS, so it costs one sweep per
    /// distinct descriptor. Its walks count into counters nobody reads, so
    /// the work a test observes is the same in debug and release builds.
    #[cfg(debug_assertions)]
    fn debug_assert_dnf_axes_hygienic(&self, d: &Descr) {
        #[cfg(any(test, feature = "test-support"))]
        let unobserved = InterningWork::default();
        #[cfg(any(test, feature = "test-support"))]
        let cx = self.ctx_over(&unobserved);
        #[cfg(not(any(test, feature = "test-support")))]
        let cx = self.ctx();
        debug_assert_no_empty_clauses(cx, &d.tuples, emptiness::tuple_clause_empty, "tuples");
        debug_assert_no_empty_clauses(cx, &d.lists, emptiness::list_clause_empty, "lists");
        debug_assert_no_empty_clauses(cx, &d.resources, emptiness::resource_clause_empty, "resources");
        debug_assert_no_empty_clauses(cx, &d.funcs, emptiness::func_clause_empty, "funcs");
        debug_assert_no_empty_clauses(cx, &d.maps, map_line::map_clause_empty, "maps");
        debug_assert_absorbed(cx, &d.tuples, "tuple", &axis::TUPLES);
        debug_assert_absorbed(cx, &d.lists, "list", &axis::LISTS);
        debug_assert_absorbed(cx, &d.resources, "resource", &axis::RESOURCES);
        debug_assert_absorbed(cx, &d.maps, "map", &axis::MAPS);
        debug_assert_lists_merged(&d.lists);
        debug_assert_no_exact_duplicates(&d.funcs, "funcs");
    }
}

/// The list axis reaches the index already merged: `[]` and a clause of
/// non-empty lists are ONE clause by then. Stated as a fixpoint of the merge
/// itself, which is what makes it a statement about the clause SET and holds
/// for the clauses the boundary left alone as well.
#[cfg(debug_assertions)]
fn debug_assert_lists_merged(clauses: &[Conj<ListSig>]) {
    let mut merged = clauses.to_vec();
    axis::merge_empty_list_clause(&mut merged);
    debug_assert!(
        merged == clauses,
        "interned list axis still has an empty-list clause to merge"
    );
}

/// `A ∨ A = A` on the callable axis, the one axis absorption does not reach
/// ([`axis`] states why).
///
/// The four denotational axes get the stronger coverage rule; this one gets
/// idempotence, which is the rule the ACTIVATION KEY depends on. A key is
/// built by erasing what the key language cannot address — closure brands
/// above all — and erasure runs IN PLACE, so a union that legitimately kept one
/// clause per brand becomes `A ∨ A` the moment the brands go. Without this
/// collapse `funcs = [A, A]` interns as a different `Ty` than `funcs = [A]`,
/// the key stops being a join homomorphism, and a callsite reached down two
/// rows publishes an edge naming neither activation its walk actually read
/// (fz-kdt.80).
///
/// First occurrence wins, so the canonical order the `order` pass just imposed
/// survives this filter — which is the whole reason the two compose. The
/// comparator here stays `PartialEq`, deliberately: it is the very equality the
/// interner index is keyed on, so collapsing exactly these pairs is what makes
/// `A ∨ A` and `A` reach one `Ty`. Anything coarser would fold clauses the index
/// still tells apart.
fn dedupe_exact_clauses<T: PartialEq>(clauses: &mut Vec<Conj<T>>) {
    if clauses.len() < 2 {
        return;
    }
    let mut kept = 0;
    for i in 0..clauses.len() {
        if clauses[..kept].contains(&clauses[i]) {
            continue;
        }
        clauses.swap(kept, i);
        kept += 1;
    }
    clauses.truncate(kept);
}

#[cfg(debug_assertions)]
fn debug_assert_no_empty_clauses<T>(
    cx: TyCtx<'_>,
    clauses: &[Conj<T>],
    clause_empty: fn(TyCtx<'_>, &Conj<T>) -> bool,
    axis: &str,
) {
    for c in clauses {
        debug_assert!(
            !clause_empty(cx, c),
            "interned descr carries a provably-empty clause on the {axis} axis"
        );
    }
}

#[cfg(debug_assertions)]
fn debug_assert_absorbed<T: Clone + PartialEq + 'static>(
    cx: TyCtx<'_>,
    clauses: &[Conj<T>],
    name: &str,
    view: &axis::AxisView<T>,
) {
    if clauses.is_empty() || dnf::is_dnf_top(clauses) {
        return;
    }
    debug_assert!(
        !clauses.iter().any(Conj::is_top),
        "interned descr carries a contentless clause beside others on the {name} axis"
    );
    // Runs on an index MISS only, so it asks both relations directly rather
    // than through the caches the boundary itself goes through.
    let subtype = &|narrower: &Ty, wider: &Ty| cx.descr(narrower).is_subtype(cx, cx.descr(wider));
    let covers = &|wider: &Descr, narrower: &Descr| narrower.is_subtype(cx, wider);
    // An axis its clauses cover is written as the ONE spelling of its top, the
    // contentless clause, which the early return above has already let through.
    // Reaching here saturated means the boundary left a second spelling.
    debug_assert!(
        !axis::axis_is_top(cx, clauses, covers, view),
        "interned descr carries a saturated {name} axis the boundary did not collapse"
    );
    for (index, clause) in clauses.iter().enumerate() {
        let siblings = axis::siblings_of(clauses, index, |_| true);
        debug_assert!(
            !axis::clause_is_covered(cx, subtype, covers, clause, &siblings, view),
            "interned descr carries a covered clause on the {name} axis"
        );
    }
}

#[cfg(debug_assertions)]
fn debug_assert_no_exact_duplicates<T: PartialEq>(clauses: &[Conj<T>], axis: &str) {
    for (i, c) in clauses.iter().enumerate() {
        debug_assert!(
            !clauses[..i].contains(c),
            "interned descr carries a duplicate clause on the {axis} axis"
        );
    }
}

impl Types {
    pub fn new() -> Self {
        Self::default()
    }

    /// Every type the store is born knowing: its operand-free core inventory.
    ///
    /// They go in through the interner directly because each descriptor is
    /// already the normal form `Types::intern` would hand back. `any` has one
    /// contentless clause on every axis; `none` has none. Every other entry has
    /// no operand and exactly one descriptor. None of these descriptors has an
    /// empty clause or ordering left to resolve.
    fn with_constants() -> Self {
        let mut interner = TypeInterner::default();
        let core = CoreTypes {
            any: interner.intern(Descr::any()),
            none: interner.intern(Descr::none()),
            nil: interner.intern(Descr::nil()),
            bool_t: interner.intern(Descr::bool_t()),
            int: interner.intern(Descr::int()),
            float: interner.intern(Descr::float()),
            atom: interner.intern(Descr::atom_top()),
            empty_list: interner.intern(Descr::empty_list()),
            terminator: interner.intern(Descr::any_terminator()),
            str_t: interner.intern(Descr::str_t()),
            bitstring: interner.intern(Descr::bitstring()),
            map_top: interner.intern(Descr::map_top()),
            plain_map: interner.intern(Descr::none()),
            tuple_top: interner.intern(Descr::tuple_top()),
            pid: interner.intern(Descr::builtin_opaque(BuiltinOpaque::Pid)),
            reference: interner.intern(Descr::builtin_opaque(BuiltinOpaque::Ref)),
            c_pointer: interner.intern(Descr::builtin_opaque(BuiltinOpaque::CPointer)),
            destination: interner.intern(Descr::builtin_opaque(BuiltinOpaque::Destination)),
        };
        let mut types = Self {
            interner,
            core,
            comparisons: RefCell::default(),
            binary_type_operations: BinaryTypeOperationResults::default(),
            value_lane_reprs: TyMemo::default(),
            structural_surfaces: TyMemo::default(),
            runtime_readings: TyMemo::default(),
            type_test_envelopes: TyMemo::default(),
            list_head_forgettings: TyMemo::default(),
            input_list_head_forgettings: TyMemo::default(),
            literal_widenings: TyMemo::default(),
            lane_unions: HashMap::default(),
            self_nested_closure_folds: HashMap::default(),
            activation_key_arrows: HashMap::default(),
            recursive_normal_forms: HashMap::default(),
            addressed_inputs: HashMap::default(),
            address_vars: HashMap::default(),
            address_paths: Vec::new(),
            address_tys: Vec::new(),
            callable_origins: order::CallableOrigins::default(),
            clash_folds: Vec::new(),
        };
        types.core.plain_map = types.plain_map_difference();
        types.binary_type_operations = BinaryTypeOperationResults::default();
        types
    }

    pub fn repeat(&mut self, ty: Ty, n: usize) -> Vec<Ty> {
        vec![ty; n]
    }

    pub fn bool_lit(&mut self, value: bool) -> Ty {
        self.atom_lit(if value { "true" } else { "false" })
    }

    pub fn c_pointer(&mut self) -> Ty {
        self.builtin_opaque(BuiltinOpaque::CPointer)
    }

    pub fn pid(&mut self) -> Ty {
        self.builtin_opaque(BuiltinOpaque::Pid)
    }

    pub fn destination(&mut self) -> Ty {
        self.builtin_opaque(BuiltinOpaque::Destination)
    }

    pub fn reference(&mut self) -> Ty {
        self.builtin_opaque(BuiltinOpaque::Ref)
    }

    pub fn key_is_strictly_more_specific(&self, lhs: &[Ty], rhs: &[Ty]) -> bool {
        lhs.len() == rhs.len()
            && lhs
                .iter()
                .zip(rhs.iter())
                .fold((true, false), |(all_le, any_strict), (l, r)| {
                    (all_le && self.is_subtype(l, r), any_strict || !self.is_subtype(r, l))
                })
                == (true, true)
    }

    pub fn as_map_key(&self, a: &Ty) -> Option<MapKey> {
        self.as_int_singleton(a)
            .map(MapKey::Int)
            .or_else(|| self.as_atom_singleton(a).map(MapKey::Atom))
    }

    /// The persistence boundary, in passes that each leave the next one's
    /// precondition intact.
    ///
    /// THE INDEX ANSWERS FIRST. An interned descriptor's normal form is a pure
    /// function of the descriptor: every pass below reads the descriptor's own
    /// bytes and the immutable descriptors of the ids it names, and storage
    /// clause order reads nothing outside them either (`order`'s module doc
    /// carries that rule and why the callable axis is where it had to be won).
    /// A descriptor the index already holds is therefore its own normal form,
    /// and the id it was given is the id the whole pass below would arrive at,
    /// so the lookup returns it and the derivation is skipped. That is the
    /// common case by a wide margin — the overwhelming majority of intern calls
    /// re-present a descriptor the arena already has.
    ///
    /// IDLE NEGATIVES go first. A negative the rest of its clause is already
    /// disjoint from takes nothing away (`A ∧ ¬N = A` when `A ∧ N = ∅`), so it
    /// is dropped on the tuple, resource and map axes: an open map known to be
    /// no struct, less a struct, is that map, since its `__struct__` field
    /// holds no atom. It leads so the clauses it leaves plain reach
    /// the tuple carving below.
    ///
    /// MAP NORMALIZATION states what a clause says of one key in that key's
    /// field ([`Self::normalize_map_axis`]), so `%{a: int | :x} \ %{a: int}`
    /// and `%{a: :x}` are one descriptor.
    ///
    /// TUPLE NORMALIZATION is the one rule that reaches a different
    /// CARVING of one type. A ground tuple difference whose cover differs in
    /// exactly one coordinate is still one rectangle, and the axis's plain
    /// rectangles are then fused and widened to the one union of products both
    /// carvings reach: `{A,C} ∨ {B,C}` is `{A∨B, C}`, so
    /// `{[int], :false} ∨ {[int], :true}` and `{[int], :false | :true}` are one
    /// descriptor before identity is assigned. Fusion mints the coordinate it
    /// merges on, through this same boundary.
    ///
    /// LIST NORMALIZATION comes next, and is the same idea on the list axis. A
    /// list clause says only two things -- does it hold `[]`, and which
    /// non-empty lists does it keep -- so every spelling of one denotation is
    /// rewritten to the one that states them directly: `list(T) ∧ ¬[]` is
    /// `non_empty_list(T)`, a subtraction that removes nothing is not a
    /// constraint, and an axis holding an exact `[]` beside a clause of
    /// non-empty lists is that clause widened. The merge reads the finished
    /// clause SET, never the order the union arrived in, which is what the
    /// union-path normalizer it replaces could not do.
    ///
    /// ORDER follows (fz-kdt.105): every axis goes into canonical clause order, so
    /// a descriptor's clause list is a function of its clause set rather than of
    /// the arrival order that built it. It has to lead the absorption, which
    /// picks the survivor of a mutually-subsuming pair by ARRIVAL — sort
    /// afterwards and the schedule would still be choosing which clause lives.
    ///
    /// The EMPTY-CLAUSE DROP follows, on all five axes: a clause that denotes
    /// nothing is the union identity of its axis, so it goes before anything
    /// reads the clause list. Sweeping every axis is also what keeps the
    /// bottom collapse below cheap: an axis with no empty clause left is empty
    /// exactly when it holds no clause at all, so the collapse's question stops
    /// at the first surviving clause.
    ///
    /// ABSORPTION follows, one rule for every axis whose clauses describe
    /// nothing but the set they denote: a clause the union of its surviving
    /// siblings already covers is dropped, and an axis its clauses between
    /// them cover collapses to that axis's one top spelling, the clause with no
    /// factors. The callable axis is the one exception ([`axis`] states why),
    /// so it gets IDEMPOTENCE alone, exact duplicates collapsed. The coverage
    /// walk and the dedupe only ever remove, and both visit in index order, so
    /// what they leave is still sorted; a saturated axis is REPLACED by that
    /// one clause, and one clause is sorted whatever it is.
    ///
    /// The BOTTOM COLLAPSE closes the pass. The empty set is reachable by many
    /// descriptor shapes — an empty brand slot, empty kind axes under a slot
    /// still at top, a tuple with an empty coordinate — and they all denote
    /// the one set, so they all take the one `none` identity.
    ///
    /// It asks `looks_empty()`, not the recursive emptiness algorithm, and the
    /// empty-clause drop above is what makes that exact: a swept axis holds no
    /// clause that denotes nothing, so "every clause is empty" and "the axis
    /// holds no clause" are the same question. Reading the descriptor
    /// structurally also means the check never descends through interned
    /// children, so it can neither mint the id it is about to reject nor
    /// descend into one.
    ///
    /// One pass suffices because the composition is idempotent: re-interning an
    /// already-interned descriptor finds its tuple axis already at the carving
    /// fixpoint, sorts an already-sorted list to itself, finds
    /// no empty or subsumed clause left to drop on any axis, no exact duplicate
    /// left to collapse, and answers `none` for `none`, so it hashes to the
    /// descriptor already in the index. Idempotence is also what makes the
    /// lookup above an optimization rather than a second rule: running the pass
    /// on an indexed descriptor would return it unchanged.
    ///
    /// Normalizing a descriptor that names a recursive type can intern its
    /// coordinates, and those can arrive back at this same descriptor; the
    /// recursive protocol answers that re-entry (`Types::recursive_operation`).
    fn intern(&mut self, d: Descr) -> Ty {
        if let Some(ty) = self.interner.lookup(&d) {
            return ty;
        }
        if self.ctx().reaches_recursion(&d) {
            return self.intern_reaching_recursion(d);
        }
        self.normalize_and_insert(d)
    }

    /// Normalizing a descriptor that reaches a recursive type is a recursive
    /// operation, so the type each such spelling came to is kept and a
    /// spelling met again is not normalized again. A spelling that is its own
    /// normal form needs no entry: the index finds it.
    ///
    /// A spelling is a key only where its normal form depends on it alone.
    /// Inside a construction in flight the answer can be that construction's
    /// binder. The solver gives a node's id to another node once it is done
    /// with it, and a committing cluster's descriptors are not final.
    fn intern_reaching_recursion(&mut self, d: Descr) -> Ty {
        let keyed = self.normal_form_depends_on_spelling_alone(&d);
        if keyed && let Some(&ty) = self.recursive_normal_forms.get(&d) {
            return ty;
        }
        let spelling = keyed.then(|| d.clone());
        let open = recursive::Open::Intern(Box::new(d.clone()));
        let (ty, _) = self.recursive_operation(open, |types| types.normalize_and_insert(d));
        if let Some(spelling) = spelling
            && *self.descr(&ty) != spelling
        {
            self.recursive_normal_forms.insert(spelling, ty);
        }
        ty
    }

    fn normal_form_depends_on_spelling_alone(&self, d: &Descr) -> bool {
        let cx = self.ctx();
        !cx.recursion.construction_in_flight() && cx.answer_lifetime(d) == recursive::AnswerLifetime::Lasting
    }

    fn normalize_and_insert(&mut self, d: Descr) -> Ty {
        let d = self.normal_form(d);
        self.interner.intern(d)
    }

    /// The one normal form every stored descriptor is in. See `intern`.
    fn normal_form(&mut self, mut d: Descr) -> Descr {
        self.interner.normalized();
        self.drop_idle_negatives(&mut d);
        self.normalize_tuple_axis(&mut d);
        self.normalize_map_axis(&mut d);
        self.normalize_list_clauses(&mut d);
        self.normalize_func_clauses(&mut d);
        self.order_clauses(&mut d);
        self.drop_empty_clauses(&mut d);
        self.absorb_covered_clauses(&mut d);
        dedupe_exact_clauses(&mut d.funcs);
        if d.looks_empty() {
            d = Descr::none();
        }
        d
    }

    /// Return an input whose operation has proved unchanged before any
    /// descriptor is built. This is deliberately not an interner lookup: the
    /// caller already owns the canonical identity.
    #[inline]
    fn unchanged(&mut self, ty: Ty) -> Ty {
        self.interner.identity_shortcut();
        ty
    }

    /// The callable axis with every vacuous arrow in its one written form.
    ///
    /// An arrow with an uninhabited parameter constrains no call, so as a
    /// positive member it is every function of its arity and says nothing
    /// else. Beside another positive of the same arity it adds nothing and is
    /// dropped; alone it is written with every parameter `none` and the
    /// result `any`. Closure literals are specific functions and stay.
    fn normalize_func_clauses(&mut self, d: &mut Descr) {
        let (any, none) = (self.any(), self.none());
        for clause in &mut d.funcs {
            let vacuous: Vec<bool> = clause
                .pos
                .iter()
                .map(|sig| sig.lit.is_none() && sig.args.iter().any(|a| self.is_empty(a)))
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

    /// Every negative that takes nothing from its clause dropped, by the rule
    /// in [`axis::drop_idle_negatives`]. It runs first, so a clause it leaves
    /// a plain rectangle is carved with its siblings by the tuple axis's
    /// normal form. The list axis reaches the same form through its own normal
    /// form, which rewrites a clause to the lists it denotes. The callable axis
    /// keeps what was written, as it does under absorption.
    fn drop_idle_negatives(&self, d: &mut Descr) {
        let cx = self.ctx();
        let order = self.clause_order();
        order.sort_negatives(&mut d.tuples);
        order.sort_negatives(&mut d.resources);
        order.sort_negatives(&mut d.maps);
        axis::drop_idle_negatives(cx, &mut d.tuples, emptiness::tuple_clause_empty, &|sig| {
            sig.elems.iter().any(|ty| self.has_vars(ty))
        });
        axis::drop_idle_negatives(cx, &mut d.resources, emptiness::resource_clause_empty, &|sig| {
            self.has_vars(&sig.payload)
        });
        axis::drop_idle_negatives(cx, &mut d.maps, map_line::map_clause_empty, &|sig| {
            sig.child_tys().any(|ty| self.has_vars(&ty))
        });
    }

    /// The list axis rewritten to the one normal form in [`axis`], clause by
    /// clause and then across the set.
    fn normalize_list_clauses(&mut self, d: &mut Descr) {
        let clauses = std::mem::take(&mut d.lists);
        d.lists = clauses.into_iter().map(|c| self.list_normal_form(c)).collect();
        axis::merge_empty_list_clause(&mut d.lists);
        self.merge_clauses_that_differ_only_in_head(&mut d.lists);
        self.merge_cells_that_differ_only_in_tail(&mut d.lists);
    }

    /// Union the tails of cells that have the same first cell: one cell over
    /// either tail holds exactly the lists the two held.
    ///
    /// The merged cell says its cells anew, as its head joined with whatever
    /// the joined tail holds. Cells whose head or tails are of a member still
    /// being committed are left as written: that join would be a new type
    /// naming the member.
    fn merge_cells_that_differ_only_in_tail(&mut self, clauses: &mut Vec<Conj<ListSig>>) {
        let mut at = 0;
        while at < clauses.len() {
            let Some((sig, cell, tail)) = Self::plain_cell(&clauses[at]).filter(|(_, cell, _)| {
                // The head is asked about alone: both cells have the same one.
                !self.coordinate_names_committing(cell.head(), cell.head())
            }) else {
                at += 1;
                continue;
            };
            let twin = (at + 1..clauses.len()).find_map(|next| {
                let (other, other_cell, other_tail) = Self::plain_cell(&clauses[next])?;
                let same_head = other_cell.head() == cell.head();
                (same_head && !self.coordinate_names_committing(tail, other_tail)).then_some((
                    next,
                    other.empty,
                    other_tail,
                ))
            });
            let Some((next, other_empty, other_tail)) = twin else {
                at += 1;
                continue;
            };
            let either = self.union(tail, other_tail);
            let merged = ListSig {
                empty: sig.empty || other_empty,
                cons: Some(ConsSig::exact(self, cell.head(), either)),
            };
            clauses.remove(next);
            clauses[at] = self.list_normal_form(Conj::pos_of(merged));
        }
    }

    /// The one positive cell a clause is, with its tail, when it is no more
    /// than that.
    fn plain_cell(clause: &Conj<ListSig>) -> Option<(ListSig, ConsSig, Ty)> {
        let sig = axis::plain_cons(clause)?;
        let cell = sig.cons?;
        Some((sig, cell, cell.tail()?))
    }

    /// Union the heads of cells that allow exactly the same tails. For summary
    /// lists those tails are determined by the elements and terminator. For
    /// positional cells the tail itself is interned, and the elements of the
    /// merged cell are the union of both element summaries.
    fn merge_clauses_that_differ_only_in_head(&mut self, clauses: &mut Vec<Conj<ListSig>>) {
        let mut at = 0;
        while at < clauses.len() {
            let Some(mut sig) = axis::plain_cons(&clauses[at]) else {
                at += 1;
                continue;
            };
            let mut next = at + 1;
            while next < clauses.len() {
                let Some(other) = axis::plain_cons(&clauses[next]).filter(|other| {
                    other.empty == sig.empty
                        && other.cons.zip(sig.cons).is_some_and(|(o, s)| {
                            let same_elements = o.elem() == s.elem();
                            let positional = o.tail().is_some();
                            o.tail() == s.tail()
                                && o.last() == s.last()
                                && (same_elements
                                    || (positional && !self.coordinate_names_committing(o.elem(), s.elem())))
                                && !self.coordinate_names_committing(o.head(), s.head())
                        })
                }) else {
                    next += 1;
                    continue;
                };
                let (own, theirs) = (
                    sig.cons.expect("a merged clause has cells"),
                    other.cons.expect("so has its twin"),
                );
                let head = self.union(own.head(), theirs.head());
                let elem = self.union(own.elem(), theirs.elem());
                sig.cons = Some(ConsSig::with_copies_as_written(own.tail(), head, elem, own.last()));
                clauses.remove(next);
                clauses[at] = Conj::pos_of(sig.clone());
            }
            at += 1;
        }
    }

    fn coordinate_names_committing(&self, a: Ty, b: Ty) -> bool {
        [a, b]
            .into_iter()
            .any(|ty| self.is_committing(ty) || self.names_committing(self.descr(&ty)))
    }

    /// One list clause rewritten to what it denotes.
    ///
    /// A clause that denotes nothing is left exactly as it is: the
    /// empty-clause drop below removes it, and rewriting what is about to go
    /// is work for nobody.
    fn list_normal_form(&mut self, mut c: Conj<ListSig>) -> Conj<ListSig> {
        self.read_cell_over_its_own_list(&mut c);
        if c.has_exact_tail() {
            if !c.pos.is_empty() && c.neg.iter().any(ListSig::is_exact_empty) {
                for sig in &mut c.pos {
                    sig.empty = false;
                }
                c.neg.retain(|sig| !sig.is_exact_empty());
            }
            return self.factor_exact_cell_difference(c);
        }
        // A clause that constrains nothing is the axis top, and `is_dnf_top`
        // reads it structurally, so it keeps its empty conjunction.
        if c.is_top() {
            return c;
        }
        // One positive sig over an inhabited element already states both
        // facts, and so does a lone `[]`. The element is interned, so the
        // bottom collapse has already given it the one empty shape and reading
        // the descriptor answers exactly, without a query.
        if let ([sig], []) = (c.pos.as_slice(), c.neg.as_slice())
            && sig
                .cons
                .is_none_or(|cons| !self.descr(&cons.elem()).looks_empty() && !self.descr(&cons.last()).looks_empty())
            && sig.cons.is_none_or(|cons| !self.descr(&cons.head()).looks_empty())
            && !self.terminator_carries_lists(sig)
        {
            return c;
        }
        if Self::needs_element_arithmetic(&c) && self.clause_has_vars(&c) {
            return c;
        }
        let c = if self.terminator_names_committing(&c) {
            c
        } else {
            self.fold_terminators(c)
        };
        let denotation = {
            let cx = self.ctx();
            emptiness::list_denotation(cx, &c)
        };
        match denotation {
            Some(denotation) if !self.denotation_names_committing(&denotation) => {
                axis::list_clause_of(denotation, &mut |d| self.intern(d))
            }
            _ => c,
        }
    }

    /// A cell says its first cell and its tail. A list without a tail says
    /// its first cell, its cells and its terminator, and those decide what
    /// may follow the first cell. A cell whose tail is exactly that is the
    /// list, and is spelled as it.
    ///
    /// Cells of a member still being committed are left as written: what
    /// may follow them would be a new type naming that member.
    fn read_cell_over_its_own_list(&mut self, clause: &mut Conj<ListSig>) {
        let ([sig], []) = (clause.pos.as_mut_slice(), clause.neg.as_slice()) else {
            return;
        };
        let Some(cell) = sig.cons else {
            return;
        };
        let Some(tail) = cell.tail() else {
            return;
        };
        if self.coordinate_names_committing(cell.elem(), cell.last()) {
            return;
        }
        let list = ConsSig::summary(cell.head(), cell.elem(), cell.last());
        if self.cons_tail(list) == tail {
            sig.cons = Some(list);
        }
    }

    /// Subtract exact cells sharing one coordinate. If the other coordinate
    /// is disjoint, the positive pair survives. Its summaries still have to
    /// describe the resolved pair. The empty-list bit is separate.
    fn factor_exact_cell_difference(&mut self, clause: Conj<ListSig>) -> Conj<ListSig> {
        let ([positive], [negative]) = (clause.pos.as_slice(), clause.neg.as_slice()) else {
            return clause;
        };
        let Some((p, n)) = positive.cons.zip(negative.cons) else {
            return clause;
        };
        let Some((pt, nt)) = p.tail().zip(n.tail()) else {
            return clause;
        };
        if (p.head() != n.head() && pt != nt)
            || !self.ctx().recursion.committing.is_empty()
            || [p.head(), n.head(), pt, nt].iter().any(|t| self.has_vars(t))
        {
            return clause;
        }
        let empty = positive.empty && !negative.empty;
        let (kept, excluded) = if pt == nt { (p.head(), n.head()) } else { (pt, nt) };
        let cons = if self.is_empty(&p.head()) || self.is_empty(&pt) {
            None
        } else if self.is_disjoint(&kept, &excluded) {
            Some(ConsSig::refresh_exact(self, p))
        } else {
            let narrowed = self.difference(kept, excluded);
            let (head, tail) = if pt == nt { (narrowed, pt) } else { (p.head(), narrowed) };
            (!self.is_empty(&narrowed)).then(|| ConsSig::exact(self, head, tail))
        };
        Conj::pos_of(ListSig { empty, cons })
    }

    /// Whether a sig's terminator is, or names, a member of the cluster being
    /// committed: splitting it would union the member with its own elements.
    fn terminator_names_committing(&self, c: &Conj<ListSig>) -> bool {
        c.pos
            .iter()
            .chain(&c.neg)
            .filter_map(|sig| sig.cons)
            .any(|cons| self.is_committing(cons.last()) || self.names_committing(self.descr(&cons.last())))
    }

    /// Whether interning what `denotation` spells would build a type that
    /// names a member of the cluster being committed.
    fn denotation_names_committing(&self, denotation: &emptiness::ListDenotation) -> bool {
        let Some(lists) = &denotation.non_empty else {
            return false;
        };
        let cuts = lists
            .minus
            .iter()
            .flat_map(|cut| cut.head.iter().chain([&cut.elem, &cut.last]));
        lists
            .head
            .iter()
            .chain([&lists.elem, &lists.last])
            .chain(cuts)
            .any(|built| self.names_committing(built))
    }

    /// Whether `d` has a member of the cluster being committed as a child.
    /// Such a type is not interned while its member is: until the member is
    /// indexed, the interner could give the member a second id.
    fn names_committing(&self, d: &Descr) -> bool {
        d.children().any(|(child, _)| self.is_committing(child))
    }

    fn is_committing(&self, ty: Ty) -> bool {
        self.interner.recursion.committing.contains(&ty)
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
    fn needs_element_arithmetic(c: &Conj<ListSig>) -> bool {
        c.pos.len() > 1 || c.neg.iter().any(|n| n.cons.is_some())
    }

    fn clause_has_vars(&self, c: &Conj<ListSig>) -> bool {
        c.pos
            .iter()
            .chain(&c.neg)
            .filter_map(|sig| sig.cons)
            .any(|cons| self.has_vars(&cons.head()) || self.has_vars(&cons.elem()) || self.has_vars(&cons.last()))
    }

    /// Whether a sig's terminator still holds lists of its own, as one does
    /// after a substitution writes a list type into a terminator variable.
    fn terminator_carries_lists(&self, sig: &ListSig) -> bool {
        sig.cons.is_some_and(|cons| {
            let lists = &self.descr(&cons.last()).lists;
            !lists.is_empty() && !matches!(lists.as_slice(), [only] if only.pos.len() == 1 && only.neg.is_empty() && only.pos[0].is_exact_empty())
        })
    }

    /// Every sig's terminator split as [`Types::cons`] splits a tail: its
    /// lists' elements join the sig's elements, and only what ends a list
    /// stays a terminator. A sig is spelled this one way whichever route
    /// built it.
    fn fold_terminators(&mut self, mut c: Conj<ListSig>) -> Conj<ListSig> {
        for sig in c.pos.iter_mut().chain(c.neg.iter_mut()) {
            if !self.terminator_carries_lists(sig) {
                continue;
            }
            let cons = sig.cons.expect("a terminator carrying lists belongs to a cons");
            let (elem, last) = self.fold_tail(cons.elem(), cons.last());
            sig.cons = Some(ConsSig::summary(cons.head(), elem, last));
        }
        c
    }

    fn order_clauses(&self, d: &mut Descr) {
        self.clause_order().sort_axes(d);
    }

    fn clause_order(&self) -> order::ClauseOrder<'_> {
        order::ClauseOrder::new(self.ctx())
    }

    fn activation_order(&self) -> order::ClauseOrder<'_> {
        order::ClauseOrder::for_activation(self.ctx(), &self.callable_origins)
    }

    /// Test evidence for the storage-canonical relation. Production consumers
    /// use the operation-specific activation relation below; storage order is
    /// otherwise private to DNF canonicalization.
    #[cfg(any(test, feature = "test-support"))]
    pub fn cmp_ty(&self, a: Ty, b: Ty) -> std::cmp::Ordering {
        self.clause_order().cmp_ty(a, b)
    }

    /// Total typed order for activation-bearing identities. Unlike storage
    /// clause order, callable arrows compare arguments and return before their
    /// literal identity, preserving the established observable precedence
    /// without rendering either type. The interned descriptors and callable
    /// origins are immutable, so one normalized pair has one verdict for this
    /// `Types`/`World` lifetime and the reverse direction reuses its inverse.
    pub fn cmp_activation_ty(&self, a: Ty, b: Ty) -> std::cmp::Ordering {
        if a == b {
            return std::cmp::Ordering::Equal;
        }
        let (low, high, reversed) = if a < b { (a, b, false) } else { (b, a, true) };
        let key = ComparisonKey::ActivationArrowOrder(low, high);
        let normalized = if let Some(outcome) = self.comparisons.borrow_mut().hit(key) {
            outcome.order()
        } else {
            self.assert_activation_origins_registered(low);
            self.assert_activation_origins_registered(high);
            let order = self.activation_order().cmp_ty(low, high);
            self.comparisons.borrow_mut().miss(key, ComparisonOutcome::Order(order));
            order
        };
        if reversed { normalized.reverse() } else { normalized }
    }

    /// Lexicographic [`Types::cmp_activation_ty`], with length breaking prefix ties.
    pub fn cmp_activation_tys(&self, a: &[Ty], b: &[Ty]) -> std::cmp::Ordering {
        for (left, right) in a.iter().zip(b) {
            let order = self.cmp_activation_ty(*left, *right);
            if order != std::cmp::Ordering::Equal {
                return order;
            }
        }
        a.len().cmp(&b.len())
    }

    fn assert_activation_origins_registered(&self, root: Ty) {
        if !self.ctx().attrs(&root).mentions_closure_literal() {
            return;
        }
        self.reachable(root, |ty| {
            let d = self.descr(&ty);
            for sig in d.funcs.iter().flat_map(|conj| conj.sigs()) {
                if let Some(lit) = &sig.lit
                    && let Some(fn_id) = lit.fn_id
                {
                    assert!(
                        self.callable_origins.contains_key(&fn_id),
                        "activation arrow names unregistered callable {}",
                        fn_id.0
                    );
                }
            }
        });
    }

    /// Every type reachable from `root` through any child position, each
    /// visited once: the cost is the number of distinct handles, however large
    /// the tree they unfold to.
    fn reachable(&self, root: Ty, visit: impl FnMut(Ty)) -> HashSet<Ty> {
        self.reachable_from([root], visit)
    }

    /// Every type reachable from any of `roots`, each visited once however
    /// many roots reach it.
    fn reachable_from(&self, roots: impl IntoIterator<Item = Ty>, mut visit: impl FnMut(Ty)) -> HashSet<Ty> {
        let mut seen = HashSet::default();
        let mut pending: Vec<Ty> = roots.into_iter().filter(|root| seen.insert(*root)).collect();
        while let Some(ty) = pending.pop() {
            visit(ty);
            let unseen = self
                .descr(&ty)
                .children()
                .map(|(child, _)| child)
                .filter(|child| seen.insert(*child));
            pending.extend(unseen);
        }
        seen
    }

    /// `A ∨ ∅ = A` on every axis, by the shared rule in [`axis`]. Running it at
    /// intern covers every construction route (union, intersect, difference,
    /// substitution) with one pass, and keeps garbage from accumulating across
    /// fixpoint iterations or doubling `dnf_neg` factors downstream. Tuple
    /// coordinates are asked through the memoized `Types::is_empty`.
    fn drop_empty_clauses(&self, d: &mut Descr) {
        axis::drop_empty_clauses(self.ctx(), d, &|ty| self.is_empty(ty));
    }

    /// The four axes a denotation fully describes, absorbed by the one rule in
    /// [`axis`]. The callable axis is left out, for the reason stated there.
    fn absorb_covered_clauses(&self, d: &mut Descr) {
        self.absorb_one_axis(&mut d.tuples, &axis::TUPLES);
        self.absorb_one_axis(&mut d.lists, &axis::LISTS);
        self.absorb_one_axis(&mut d.resources, &axis::RESOURCES);
        self.absorb_one_axis(&mut d.maps, &axis::MAPS);
    }

    fn absorb_one_axis<T: Clone + 'static>(&self, clauses: &mut Vec<Conj<T>>, view: &axis::AxisView<T>) {
        let cx = self.ctx();
        let subtype = &|narrower: &Ty, wider: &Ty| self.is_subtype(narrower, wider);
        let covers = &|wider: &Descr, narrower: &Descr| narrower.is_subtype(cx, wider);
        axis::absorb_axis(cx, clauses, subtype, covers, view);
    }

    /// The tuple axis's own normal form, in two steps.
    ///
    /// First each clause alone: a ground difference whose cover differs in
    /// exactly one coordinate is still one rectangle, so it is rewritten to
    /// one — which also turns a clause that was carrying a negative into a
    /// plain rectangle the step below can carve.
    ///
    /// Then the axis as a whole: its plain rectangles go through
    /// [`axis::fuse_tuple_rects`], which fuses and widens until one union of
    /// products has one carving. Clauses that are not plain rectangles keep
    /// their form; the clause sort below puts the axis back in canonical order
    /// either way.
    ///
    /// Carving works on descriptors. A coordinate grown by unioning two
    /// interned children keeps their handles so finalization can reuse the
    /// typed union's memo or hand it the descriptor the carving already built.
    ///
    /// While a recursive cluster commits, a carving can reuse recursive
    /// coordinates that already have handles. Other recursive coordinates
    /// keep their original rectangles until the cluster is complete.
    fn normalize_tuple_axis(&mut self, d: &mut Descr) {
        let clauses = std::mem::take(&mut d.tuples);
        let mut complex = Vec::with_capacity(clauses.len());
        let mut plain: Vec<Vec<Ty>> = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let clause = self.normalize_tuple_coordinate_difference(clause);
            if axis::plain_tuple(&clause).is_some() {
                plain.push(
                    clause
                        .pos
                        .into_iter()
                        .next()
                        .expect("a plain tuple has one signature")
                        .elems,
                );
            } else {
                complex.push(clause);
            }
        }
        let rects = plain
            .iter()
            .map(|elems| elems.iter().map(|ty| Coord::Interned(*ty)).collect())
            .collect();
        let mut rects = axis::fuse_tuple_rects(self.ctx(), rects);
        d.tuples = complex;
        if !self.interner.recursion.committing.is_empty() && !self.reuse_recursive_coordinates(&mut rects) {
            d.tuples.extend(plain.into_iter().map(axis::tuple_rectangle));
            return;
        }
        for rect in rects {
            let elems = rect
                .into_iter()
                .map(|coord| match coord {
                    Coord::Interned(ty) => ty,
                    Coord::TupleUnion { descr, left, right } => self.union_with_descr(left, right, |_| *descr),
                    Coord::Built(descr) => self.intern(*descr),
                    Coord::Shared(descr) => self.intern(Rc::unwrap_or_clone(descr)),
                })
                .collect();
            d.tuples.push(axis::tuple_rectangle(elems));
        }
    }

    /// A recursive coordinate can normalize back to a member through another
    /// tuple union even if its immediate children all predate the member.
    /// During commit, use the existing handle or keep the original rectangles.
    fn reuse_recursive_coordinates(&self, rects: &mut [axis::Rect]) -> bool {
        rects.iter_mut().flatten().all(|coord| {
            let (Coord::Built(d) | Coord::TupleUnion { descr: d, .. }) = coord else {
                return true;
            };
            if !self.ctx().reaches_recursion(d) {
                return true;
            }
            if let Some(ty) = self.interner.lookup_existing(d) {
                *coord = Coord::Interned(ty);
                true
            } else {
                false
            }
        })
    }

    /// `P₀ × … × Pₖ × … × Pₙ \ N₀ × … × Nₖ × … × Nₙ` is one rectangle
    /// whenever every coordinate except `k` is contained in its cover:
    ///
    /// `P₀ × … × (Pₖ \ Nₖ) × … × Pₙ`.
    ///
    /// The descriptor kernel represents the left form as one positive and one
    /// negative tuple signature. It is semantically exact but structurally
    /// distinct from the right form, so it must collapse before `Ty` identity
    /// is assigned. More than one differing coordinate needs a union of
    /// rectangles and deliberately stays in its existing DNF form.
    fn normalize_tuple_coordinate_difference(&mut self, clause: Conj<TupleSig>) -> Conj<TupleSig> {
        let ([positive], [negative]) = (clause.pos.as_slice(), clause.neg.as_slice()) else {
            return clause;
        };
        // This changes which side of the enclosing tuple's negative polarity
        // owns a child. Ground coordinates describe the same rectangle either
        // way. A variable does not: `runtime_envelope` deliberately removes a
        // finite negative variable before it descends, so moving it inside the
        // child would also remove the concrete exclusions beside it.
        if positive
            .elems
            .iter()
            .chain(&negative.elems)
            .any(|elem| self.has_vars(elem))
        {
            return clause;
        }
        let cut = self.cut_places(positive, negative);
        let Some([index]) = cut.as_deref() else {
            return clause;
        };

        let mut elems = positive.elems.clone();
        elems[*index] = self.difference(elems[*index], negative.elems[*index]);
        Conj::pos_of(TupleSig::rectangle(elems))
    }

    /// The map axis's normal form: what a clause says about one key is said
    /// by that key's field, which states a type and whether the key may be
    /// absent.
    ///
    /// 1. A negative that cuts its clause at one key is that key's field:
    ///    `%{k: P} \ %{k: N}` is `%{k: P \ N}`, and every map less
    ///    `%{k: any}` is the maps without `k`.
    /// 2. A field that says what its key's kind already says is not written.
    /// 3. Maps without `k` beside the same maps holding `T` there are one
    ///    clause, in which `k` is optional and holds `T`.
    ///
    /// So the maps that miss a question about one key are one clause, and a
    /// run of questions about different keys leaves one clause that names
    /// each of them.
    fn normalize_map_axis(&mut self, d: &mut Descr) {
        for clause in &mut d.maps {
            self.fold_single_key_cuts(clause);
            for sig in &mut clause.pos {
                sig.drop_unlimited_fields();
            }
        }
        fuse_absent_keys(&mut d.maps, MapField::optional(self.core.none));
    }

    /// Variables stay where they are, for the reason
    /// [`normalize_tuple_coordinate_difference`](Self::normalize_tuple_coordinate_difference)
    /// gives.
    fn fold_single_key_cuts(&mut self, clause: &mut Conj<MapSig>) {
        if clause.neg.is_empty() || clause.pos.len() > 1 || clause.sigs().any(|sig| self.map_sig_has_vars(sig)) {
            return;
        }
        let mut held = match clause.pos.pop() {
            Some(positive) => positive,
            None => MapSig::open(BTreeMap::new(), self.core.any),
        };
        for negative in std::mem::take(&mut clause.neg) {
            let cut = self.cut_keys(&held, &negative);
            let Some([key]) = cut.as_deref() else {
                clause.neg.push(negative);
                continue;
            };
            let field = self.field_less(held.field_at(key), negative.field_at(key));
            held.fields.insert(key.clone(), field);
        }
        clause.pos.push(held);
    }

    fn map_sig_has_vars(&self, sig: &MapSig) -> bool {
        sig.child_tys().any(|ty| self.has_vars(&ty))
    }

    /// The keys at which `negative` admits less than `held` holds, when it
    /// admits all of every domain `held` holds.
    fn cut_keys(&self, held: &MapSig, negative: &MapSig) -> Option<Vec<MapKey>> {
        let within_domains = MapDomain::ALL
            .iter()
            .all(|domain| self.is_subtype(&held.domains[*domain], &negative.domains[*domain]));
        if !within_domains {
            return None;
        }
        let keys: BTreeSet<&MapKey> = held.fields.keys().chain(negative.fields.keys()).collect();
        let cut = keys.into_iter().filter(|key| {
            let (ours, theirs) = (held.field_at(key), negative.field_at(key));
            !(self.is_subtype(&ours.ty, &theirs.ty) && (theirs.optional || !ours.optional))
        });
        Some(cut.cloned().collect())
    }

    /// The places at which `negative` admits less than `held` holds, when both
    /// are rectangles of one arity.
    fn cut_places(&self, held: &TupleSig, negative: &TupleSig) -> Option<Vec<usize>> {
        if !held.equal.is_empty() || !negative.equal.is_empty() || held.elems.len() != negative.elems.len() {
            return None;
        }
        let places = held.elems.iter().zip(&negative.elems).enumerate();
        Some(
            places
                .filter_map(|(place, (ours, theirs))| (!self.is_subtype(ours, theirs)).then_some(place))
                .collect(),
        )
    }

    fn ctx(&self) -> TyCtx<'_> {
        TyCtx {
            addresses: &self.address_paths,
            ..self.interner.ctx()
        }
    }

    fn descr(&self, t: &Ty) -> &Descr {
        self.interner.descr(t)
    }

    fn cached_comparison(&self, key: ComparisonKey, compute: impl FnOnce(&Self) -> bool) -> bool {
        if let Some(outcome) = self.comparisons.borrow_mut().hit(key) {
            return outcome.predicate();
        }
        let result = compute(self);
        self.comparisons
            .borrow_mut()
            .miss(key, ComparisonOutcome::Predicate(result));
        result
    }

    fn binary_type_operation(&mut self, key: BinaryTypeOperation, compute: impl FnOnce(&mut Self) -> Ty) -> Ty {
        if let Some(result) = self.binary_type_operations.lookup(key) {
            return result;
        }
        let (result, settled) = if key.has_recursive_operand(self.ctx()) {
            self.recursive_operation(recursive::Open::Operation(key), compute)
        } else {
            (compute(self), true)
        };
        if settled {
            self.binary_type_operations.remember(key, result);
        }
        result
    }

    fn symmetric_key(kind: fn(Ty, Ty) -> ComparisonKey, a: Ty, b: Ty) -> ComparisonKey {
        if a <= b { kind(a, b) } else { kind(b, a) }
    }

    /// The transport-lane representative of `ty`. A `Value` lane is one boxed
    /// reference word, so a list's empty/non-empty refinement, element type
    /// and terminator do not change its representation: every list-shaped
    /// type shares one lane
    /// (the precise type still lives in `value_types` for codegen). Returning
    /// one canonical lane is what lets a clause whose return is a narrower list
    /// (`[int]`) than the function's joined return (`[int] | []`) deliver into
    /// the same lane, so destination-passing folds instead of re-materializing.
    /// Memoized — a derived fact about the type, not recomputed per lane.
    pub fn value_lane_repr(&mut self, ty: Ty) -> Ty {
        self.memoized(
            recursive::Mapper::ValueLane,
            |t| &mut t.value_lane_reprs,
            ty,
            |t| {
                let list_top = t.any_list();
                if !t.is_empty(&ty) && t.is_subtype(&ty, &list_top) {
                    list_top
                } else if t.descr(&ty).is_pure_callable() {
                    // A callable value is one word — a code pointer or a closure ref —
                    // regardless of its signature, identity, or captures. Collapse every
                    // callable to one lane, exactly as lists collapse to every list, so
                    // two representations of the same callable (e.g. an opaque join of
                    // same-signature functions, addressed vs not) never split across
                    // lanes (fz-hwn.27.12). The contract stays out-of-band in boundaries.
                    t.fun_top()
                } else {
                    ty
                }
            },
        )
    }

    /// The type read for the values it admits: every protocol-domain marker
    /// (`Protocol.t(...)`) stands for any value, the same reading the runtime
    /// type predicate gives it. The marker's obligation (the receiver must
    /// implement the protocol) is a separate fact, `protocol_domain_obligations`;
    /// the surface is what a call may be refined against. Memoized.
    pub fn structural_surface(&mut self, ty: Ty) -> Ty {
        self.memoized(
            recursive::Mapper::StructuralSurface,
            |t| &mut t.structural_surfaces,
            ty,
            |t| {
                let descr = structural_surface(t, ty);
                t.intern(descr)
            },
        )
    }

    /// Every type the arena holds, in mint order.
    ///
    /// Comparison-only: the canon faithfulness ratchet sweeps the whole
    /// interned population, and needs the census rather than any particular id.
    #[cfg(any(test, feature = "test-support"))]
    pub fn interned_tys(&self) -> Vec<Ty> {
        (0..self.interner.arena.len() as u32).map(Ty).collect()
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn activation_order_evidence_for_test(&self, left: Ty, right: Ty) -> String {
        format!(
            "left={left:?} right={right:?}; left_descr={:?}; right_descr={:?}; \
             activation=({:?}, {:?}); storage=({:?}, {:?}); address_paths={:?}; callable_origins={:?}",
            self.descr(&left),
            self.descr(&right),
            self.cmp_activation_ty(left, right),
            self.cmp_activation_ty(right, left),
            self.cmp_ty(left, right),
            self.cmp_ty(right, left),
            self.address_paths,
            self.callable_origins,
        )
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn activation_reachable_tys(&self, root: Ty) -> HashSet<Ty> {
        self.reachable(root, |_| {})
    }

    /// The two identity inventories demand-formula evaluation must leave
    /// untouched: interned type descriptors and interned structural addresses.
    #[cfg(any(test, feature = "test-support"))]
    pub fn identity_inventory(&self) -> (usize, usize) {
        (self.interner.arena.len(), self.address_paths.len())
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn interning_work_stats(&self) -> InterningWorkStats {
        let work = &self.interner.work;
        InterningWorkStats {
            identity_shortcuts: work.identity_shortcuts,
            raw_index_probes: work.raw_index_probes,
            normalizations: work.normalizations,
            canonical_index_probes: work.canonical_index_probes,
            inserted: work.inserted,
            tuple_emptiness_steps: work.tuple_emptiness_steps.get(),
            tuple_projection_steps: work.tuple_projection_steps.get(),
            map_emptiness_steps: work.map_emptiness_steps.get(),
            map_projection_steps: work.map_projection_steps.get(),
        }
    }

    /// Descriptors read through a [`TyCtx`] so far: the cost of any walk over
    /// interned types, however it is written.
    #[cfg(any(test, feature = "test-support"))]
    pub fn descr_reads(&self) -> usize {
        self.interner.work.descr_reads.get()
    }

    #[cfg(test)]
    pub(crate) fn binary_type_operation_stats(&self) -> BinaryTypeOperationStats {
        self.binary_type_operations.work
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn comparison_cache_stats(&self) -> ComparisonCacheStats {
        let cache = self.comparisons.borrow();
        ComparisonCacheStats {
            entries: cache.outcomes.len(),
            hits: cache.hits,
            misses: cache.misses,
            semantic_order_entries: cache
                .outcomes
                .keys()
                .filter(|key| matches!(key, ComparisonKey::ActivationArrowOrder(_, _)))
                .count(),
            semantic_order_hits: cache.semantic_order_hits,
            semantic_order_misses: cache.semantic_order_misses,
        }
    }
}

impl BinaryTypeOperationResults {
    fn lookup(&mut self, key: BinaryTypeOperation) -> Option<Ty> {
        let result = self.results.get(&key).copied();
        #[cfg(test)]
        if result.is_some() {
            self.work.count_for(key).hits += 1;
        }
        result
    }

    fn remember(&mut self, key: BinaryTypeOperation, result: Ty) {
        assert!(
            self.results.insert(key, result).is_none(),
            "an acyclic type operation must not re-enter the same operand pair"
        );
        #[cfg(test)]
        {
            self.work.count_for(key).misses += 1;
        }
    }
}

#[cfg(test)]
impl BinaryTypeOperationStats {
    fn count_for(&mut self, operation: BinaryTypeOperation) -> &mut BinaryTypeOperationCount {
        match operation {
            BinaryTypeOperation::Union(_, _) => &mut self.union,
            BinaryTypeOperation::Intersect(_, _) => &mut self.intersect,
            BinaryTypeOperation::Difference(_, _) => &mut self.difference,
            BinaryTypeOperation::RefineWiden(_, _) => &mut self.refine_widen,
        }
    }
}

impl ComparisonCache {
    fn hit(&mut self, key: ComparisonKey) -> Option<ComparisonOutcome> {
        let result = self.outcomes.get(&key).copied();
        #[cfg(any(test, feature = "test-support"))]
        if result.is_some() {
            if matches!(key, ComparisonKey::ActivationArrowOrder(_, _)) {
                self.semantic_order_hits += 1;
            } else {
                self.hits += 1;
            }
        }
        result
    }

    fn miss(&mut self, key: ComparisonKey, outcome: ComparisonOutcome) {
        #[cfg(any(test, feature = "test-support"))]
        {
            if matches!(key, ComparisonKey::ActivationArrowOrder(_, _)) {
                self.semantic_order_misses += 1;
            } else {
                self.misses += 1;
            }
        }
        assert!(self.outcomes.insert(key, outcome).is_none());
    }
}

impl ComparisonOutcome {
    fn predicate(self) -> bool {
        match self {
            Self::Predicate(result) => result,
            Self::Order(_) => unreachable!("a comparison operation has one outcome type"),
        }
    }

    fn order(self) -> std::cmp::Ordering {
        match self {
            Self::Order(result) => result,
            Self::Predicate(_) => unreachable!("a comparison operation has one outcome type"),
        }
    }
}

impl Types {
    pub fn close_bounds(&mut self, bounds: &BTreeMap<TypeVarId, Ty>, seed: &Sigma<Ty>) -> Sigma<Ty> {
        let mut closed = seed.clone();
        for _ in 0..bounds.len() {
            let mut changed = false;
            for (var, bound) in bounds {
                if seed.contains_key(var) {
                    continue;
                }
                let next = self.instantiate(bound, &closed);
                if self.has_vars(&next) {
                    continue;
                }
                if closed.get(var) != Some(&next) {
                    closed.insert(*var, next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        closed
    }

    pub fn any(&mut self) -> Ty {
        self.core.any
    }

    pub fn none(&mut self) -> Ty {
        self.core.none
    }

    pub fn nil(&mut self) -> Ty {
        self.core.nil
    }

    pub fn bool(&mut self) -> Ty {
        self.core.bool_t
    }

    pub fn int(&mut self) -> Ty {
        self.core.int
    }

    /// Numeric literals are VALUES, not types: the lattice deliberately
    /// cannot express a numeric singleton (Elixir's descr draws the same
    /// line). A literal in type position means its kind.
    pub fn int_lit(&mut self, _n: i64) -> Ty {
        self.int()
    }

    pub fn float(&mut self) -> Ty {
        self.core.float
    }

    /// See `int_lit`: a float literal in type position means `float()`.
    pub fn float_lit(&mut self, _f: f64) -> Ty {
        self.float()
    }

    pub fn atom(&mut self) -> Ty {
        self.core.atom
    }

    pub fn atom_lit(&mut self, name: &str) -> Ty {
        self.intern(Descr::atom_lit(name))
    }

    pub fn type_var(&mut self, id: TypeVarId) -> Ty {
        self.intern(Descr::var(id))
    }

    pub fn resource(&mut self, payload: Ty) -> Ty {
        if payload == self.core.none {
            return self.core.none;
        }
        self.intern(Descr::resource_of(payload))
    }

    pub fn arrow(&mut self, args: &[Ty], ret: Ty) -> Ty {
        self.arrow_owned(args.to_vec(), ret)
    }

    /// As [`arrow`](Self::arrow), for a caller that owns the parameter vector:
    /// it becomes the arrow's args without a second copy.
    pub fn arrow_owned(&mut self, args: Vec<Ty>, ret: Ty) -> Ty {
        self.intern(Descr::arrow(args, ret))
    }

    /// Project the parameter (input) side of an arrow type immutably. This is
    /// the read path for `ActivationKey::inputs`: the key stores its canonical
    /// inputs as the params of an interned arrow, and consumers recover them
    /// here without needing `&mut` on the interner.
    pub fn arrow_params(&self, arrow: &Ty) -> &[Ty] {
        self.descr(arrow).pure_arrow().map_or(&[], |sig| &sig.args)
    }

    /// The parameter at `slot` of a pure arrow; `slot` must be below its arity.
    pub fn arrow_param(&self, arrow: &Ty, slot: usize) -> Ty {
        self.descr(arrow)
            .pure_arrow()
            .expect("arrow_param reads a pure arrow")
            .args[slot]
    }

    /// Arity of an arrow's parameter side without cloning — the read path for
    /// `ActivationKey::input_len` at the many call sites that need only the
    /// input count.
    pub fn arrow_arity(&self, arrow: &Ty) -> usize {
        self.descr(arrow).pure_arrow().map_or(0, |sig| sig.args.len())
    }

    /// Project the result side of an arrow immutably. `None` when `arrow` is not
    /// a pure arrow. Pairs with `arrow_params` to decompose an interned arrow back
    /// into its (params, result) — the read path for `ResolvedSpec` after the
    /// resolver addresses a spec scope whole (fz-hwn.27.14).
    pub fn arrow_result(&self, arrow: &Ty) -> Option<Ty> {
        self.descr(arrow).pure_arrow().map(|sig| sig.ret)
    }

    pub fn tuple(&mut self, elems: &[Ty]) -> Ty {
        let mut fields = Vec::with_capacity(elems.len());
        for &elem in elems {
            if elem == self.core.none {
                return self.core.none;
            }
            fields.push(elem);
        }
        self.intern(Descr::tuple_of(fields))
    }

    /// A tuple whose linked zero-based fields contain the same runtime value.
    ///
    /// Links may be supplied in either direction and imply transitive equality.
    ///
    /// # Panics
    ///
    /// Panics if a link names a field outside the tuple.
    pub fn tuple_with_equal_fields(&mut self, elems: &[Ty], links: &[(usize, usize)]) -> Ty {
        if links.is_empty() {
            return self.tuple(elems);
        }
        let sig = TupleSig::with_equal_fields(elems.to_vec(), links.iter().copied());
        self.intern(Descr::tuple_sig(sig))
    }

    pub fn empty_list(&mut self) -> Ty {
        self.core.empty_list
    }

    /// Every proper list over `elem`, `[]` included.
    pub fn list(&mut self, elem: Ty) -> Ty {
        if elem == self.core.none {
            return self.core.empty_list;
        }
        self.intern(Descr::list_of(elem, self.core.empty_list))
    }

    /// Every non-empty proper list over `elem`.
    pub fn non_empty_list(&mut self, elem: Ty) -> Ty {
        if elem == self.core.none {
            return self.core.none;
        }
        self.intern(Descr::non_empty_list_of(elem, self.core.empty_list))
    }

    /// The type of `[head | tail]`: a non-empty list whose first cell is
    /// `head`, whose cells are `head` and the elements of `tail`'s lists, and
    /// which ends in what `tail`'s lists end in or in `tail` itself where it
    /// is not a list. This is Elixir's `non_empty_list(head, tail)` with the
    /// first cell kept apart from the rest, and every list type with a
    /// terminator is built through it. A tail with no elements of its own
    /// leaves `head` the whole of `elem`, which is the homogeneous list.
    pub fn cons(&mut self, head: Ty, tail: Ty) -> Ty {
        let (elem, last) = self.fold_tail(head, tail);
        if (head != elem && self.is_empty(&head)) || self.is_empty(&elem) || self.is_empty(&last) {
            return self.core.none;
        }
        self.intern(Descr::non_empty_list_headed(head, elem, last))
    }

    /// The pair made by prepending one value to a known tail.
    pub fn cons_cell(&mut self, head: Ty, tail: Ty) -> Ty {
        if self.is_empty(&head) || self.is_empty(&tail) {
            return self.core.none;
        }
        let mut d = Descr::unbranded();
        d.lists.push(Conj::pos_of(ListSig {
            empty: false,
            cons: Some(ConsSig::exact(self, head, tail)),
        }));
        self.intern(d)
    }

    fn cons_tail(&mut self, cons: ConsSig) -> Ty {
        match cons.tail() {
            Some(tail) => tail,
            None => {
                let cx = self.ctx();
                let d = split::cell_tails(cx, cons);
                self.intern(d)
            }
        }
    }

    /// `[] | cons(elem, tail)`: every list over `elem` ending in `tail`, and
    /// `[]`. Elixir's `maybe_improper_list(elem, tail)` is this with `[]`
    /// added to `tail`. Its first cell lies in `elem`.
    pub fn possibly_empty_cons(&mut self, elem: Ty, tail: Ty) -> Ty {
        let (cells, last) = self.fold_tail(elem, tail);
        if (elem != cells && self.is_empty(&elem)) || self.is_empty(&cells) || self.is_empty(&last) {
            return self.core.empty_list;
        }
        self.intern(Descr::list_headed(elem, cells, last))
    }

    /// Every list that can be a cons's tail or `[]`, proper or not: the list
    /// axis's top. It is what a run-time list test -- which reads one cell --
    /// can prove of a value.
    pub fn any_list(&mut self) -> Ty {
        let any = self.core.any;
        let terminator = self.core.terminator;
        self.possibly_empty_cons(any, terminator)
    }

    /// `tail` split into what it adds to a list's elements and what it ends
    /// the list in: the elements and terminators of its lists, and its own
    /// non-list part, closed over every tail the terminators lead to. A tail
    /// already in this form leads nowhere further; one that is a node of an
    /// equation graph can lead back to itself, and the walk visits each tail
    /// once.
    fn fold_tail(&mut self, elem: Ty, tail: Ty) -> (Ty, Ty) {
        self.fold_tail_read_by(elem, tail, None, &mut |_, _| None)
    }

    /// [`Self::fold_tail`] where each tail is read through `read`: the type
    /// whose lists and terminator stand for it. A binder that is still a
    /// variable can be read directly from its equation descriptor.
    fn fold_tail_read_by(
        &mut self,
        elem: Ty,
        tail: Ty,
        prior: Option<(Ty, Ty)>,
        read: &mut dyn FnMut(&Self, Ty) -> Option<Descr>,
    ) -> (Ty, Ty) {
        let mut elems = vec![elem];
        let mut ends = Vec::new();
        let mut seen: Vec<Ty> = Vec::new();
        let mut todo = vec![tail];
        while let Some(t) = todo.pop() {
            if seen.contains(&t) {
                continue;
            }
            seen.push(t);
            let equation = read(self, t);
            let cx = self.ctx();
            let d = equation.as_ref().unwrap_or_else(|| cx.descr(&t));
            if d.lists.is_empty() {
                ends.push(equation.map_or(t, |d| self.intern(d)));
                continue;
            }
            let tail_elem = list_element_type(cx, d);
            let tail_last = split::list_endings(cx, d);
            elems.push(self.intern(tail_elem));
            ends.push(match equation {
                Some(d) => self.intern(Self::terminator_descr(d)),
                None => self.terminator(t),
            });
            todo.push(self.intern(tail_last));
        }
        let join = |types: &mut Self, mut tys: Vec<Ty>, prior: Option<Ty>| {
            tys.sort_unstable();
            tys.dedup();
            if let Some(prior) = prior.filter(|prior| types.fold_summary_matches(&tys, *prior)) {
                return prior;
            }
            tys.into_iter().fold(types.core.none, |acc, ty| types.union(acc, ty))
        };
        let (prior_elem, prior_last) = prior.unzip();
        (join(self, elems, prior_elem), join(self, ends, prior_last))
    }

    /// Reuse a folded summary when its value set already equals the current
    /// pieces. A raw union can prove this for a common brand slot. Arrows and
    /// open coordinates retain the usual union path for their evidence.
    fn fold_summary_matches(&self, pieces: &[Ty], stored: Ty) -> bool {
        let cx = self.ctx();
        let stored_descr = cx.descr(&stored);
        let exact = |ty: Ty| {
            let attrs = cx.attrs(&ty);
            !attrs.has_vars()
                && !attrs.unsettled()
                && !attrs.has_arrow_signature()
                && cx.descr(&ty).brands == stored_descr.brands
        };
        let inhabited = || pieces.iter().copied().filter(|ty| *ty != self.core.none);
        if !exact(stored) || !inhabited().all(exact) {
            return false;
        }
        let folded = inhabited().fold(Descr::none(), |folded, ty| folded.union(cx, cx.descr(&ty)));
        folded.is_subtype(cx, stored_descr) && stored_descr.is_subtype(cx, &folded)
    }

    /// Every value that can end a list: everything but a non-empty list.
    #[cfg(test)]
    pub(crate) fn any_terminator(&self) -> Ty {
        self.core.terminator
    }

    /// The part of `ty` that can end a list: all of it but its non-empty
    /// lists.
    pub fn terminator(&mut self, ty: Ty) -> Ty {
        let d = self.descr(&ty);
        let lists_end = match d.lists.as_slice() {
            [] => true,
            [only] => only.pos.len() == 1 && only.neg.is_empty() && only.pos[0].is_exact_empty(),
            _ => false,
        };
        if lists_end {
            return ty;
        }
        self.intern(Self::terminator_descr(d.clone()))
    }

    fn terminator_descr(mut d: Descr) -> Descr {
        let holds_empty = d.lists.iter().any(emptiness::clause_holds_empty);
        d.lists = if holds_empty {
            vec![Conj::pos_of(ListSig::empty())]
        } else {
            Vec::new()
        };
        d
    }

    pub fn map(&mut self, fields: &[(MapKey, Ty)]) -> Ty {
        let Some(final_fields) = self.final_required_fields(fields) else {
            return self.core.none;
        };
        let sig = MapSig::open(final_fields, self.core.any);
        self.intern(Descr::map_sig(sig))
    }

    /// The map type its entries write, as `%{required(k) => v, optional(k) => v}`
    /// does. A literal key names a field, required unless the entry says
    /// otherwise. A domain entry sets the value type of every key of that kind
    /// the fields do not name. A domain is never required, so the empty map
    /// belongs to it.
    ///
    /// Entries are read in order, as a literal writes them. A required entry
    /// writes its key, so it replaces what the key held. An optional entry may
    /// or may not write its key, so the key then holds either value, and is
    /// still required if it was. Several entries for one domain join the same
    /// way.
    ///
    /// A map that writes at least one kind of key holds only keys of the kinds
    /// it writes: every other domain is `none`, so a key of another kind is
    /// never present. One that writes only named fields writes no kind, and
    /// every domain stays `any`, so it holds other keys too.
    pub fn map_of_entries(&mut self, entries: &[MapTypeEntry]) -> Ty {
        self.map_over(entries, self.core.any)
    }

    /// The map with these entries whose every other key holds `other_keys`.
    fn map_over(&mut self, entries: &[MapTypeEntry], other_keys: Ty) -> Ty {
        let none = self.core.none;
        let mut sig = MapSig {
            fields: BTreeMap::new(),
            domains: MapDomains::all(other_keys),
        };
        let mut written = BTreeSet::new();
        for entry in entries {
            match &entry.key {
                MapTypeKey::Literal(key) => {
                    let field = match sig.fields.get(key) {
                        Some(earlier) if entry.optional => MapField {
                            ty: self.union(earlier.ty, entry.value),
                            optional: earlier.optional,
                        },
                        _ => MapField {
                            ty: entry.value,
                            optional: entry.optional,
                        },
                    };
                    sig.fields.insert(key.clone(), field);
                }
                MapTypeKey::Domain(domain) => {
                    sig.domains[*domain] = if written.insert(*domain) {
                        entry.value
                    } else {
                        self.union(sig.domains[*domain], entry.value)
                    };
                }
            }
        }
        if !written.is_empty() {
            for domain in MapDomain::ALL {
                if !written.contains(&domain) {
                    sig.domains[domain] = none;
                }
            }
        }
        if sig.fields.values().any(|field| !field.optional && field.ty == none) {
            return none;
        }
        self.intern(Descr::map_sig(sig))
    }

    /// What a map key of type `key` can be: the atoms it names when it is a
    /// finite set of them, and the kinds of key it reaches otherwise. `None`
    /// when a part of the type is no kind of key: a type variable, or a
    /// protocol marker.
    pub fn map_key_kinds(&self, key: &Ty) -> Option<MapKeyKinds> {
        let descr = self.descr(key);
        if !descr.vars.is_none() {
            return None;
        }
        let mut kinds = MapKeyKinds::default();
        let mut reach = |present: bool, domain: MapDomain| {
            if present {
                kinds.domains.push(domain);
            }
        };
        reach(descr.basic.contains_all(BasicBits::INT), MapDomain::Integer);
        reach(descr.basic.contains_all(BasicBits::FLOAT), MapDomain::Float);
        reach(descr.basic.contains_all(BasicBits::BINARY), MapDomain::Binary);
        reach(
            descr.basic.contains_all(BasicBits::BITSTRING_NO_BINARY),
            MapDomain::BitstringNoBinary,
        );
        reach(!descr.tuples.is_empty(), MapDomain::Tuple);
        reach(!descr.lists.is_empty(), MapDomain::List);
        reach(!descr.resources.is_empty(), MapDomain::Resource);
        reach(!descr.funcs.is_empty(), MapDomain::Fun);
        reach(!descr.maps.is_empty(), MapDomain::Map);
        match descr.atoms.cofinite {
            true => reach(true, MapDomain::Atom),
            false => kinds
                .atoms
                .extend(descr.atoms.values.iter().map(|name| MapKey::Atom(name.clone()))),
        }
        if descr.opaques.cofinite {
            kinds
                .domains
                .extend([MapDomain::Pid, MapDomain::Reference, MapDomain::CPointer]);
        } else {
            for tag in &descr.opaques.values {
                match tag {
                    OpaqueTag::Builtin(BuiltinOpaque::Pid) => kinds.domains.push(MapDomain::Pid),
                    OpaqueTag::Builtin(BuiltinOpaque::Ref) => kinds.domains.push(MapDomain::Reference),
                    OpaqueTag::Builtin(BuiltinOpaque::CPointer) => kinds.domains.push(MapDomain::CPointer),
                    OpaqueTag::Builtin(BuiltinOpaque::Destination) => return None,
                    OpaqueTag::ProtocolDomain(_) | OpaqueTag::ProtocolTarget(_) => return None,
                }
            }
        }
        kinds.domains.sort();
        kinds.domains.dedup();
        Some(kinds)
    }

    pub fn str_t(&mut self) -> Ty {
        self.core.str_t
    }

    /// Every bitstring: the binaries and the bitstrings that are not binaries.
    pub fn bitstring(&mut self) -> Ty {
        self.core.bitstring
    }

    /// The bitstrings that are not binaries.
    pub fn bitstring_no_binary(&mut self) -> Ty {
        self.intern(Descr::bitstring_no_binary())
    }

    /// The type of a bitstring built to `bit_len` bits: a binary when that is a
    /// whole number of bytes, a bitstring that is not a binary when it is not,
    /// and any bitstring when the length is not known.
    pub fn bitstring_of_len(&mut self, bit_len: Option<u64>) -> Ty {
        match bit_len {
            Some(bits) if bits.is_multiple_of(8) => self.core.str_t,
            Some(_) => self.bitstring_no_binary(),
            None => self.core.bitstring,
        }
    }

    /// Whether every value of `ty` is a bitstring, and `ty` admits at least
    /// one.
    pub fn is_bitstring(&self, ty: &Ty) -> bool {
        !self.is_empty(ty) && self.is_subtype(ty, &self.core.bitstring)
    }

    /// Whether a type admits maps, admits nonmaps, and is dynamic, respectively.
    /// A type mentioning variables is treated as dynamic.
    pub fn map_reach(&self, ty: &Ty) -> (bool, bool, bool) {
        if self.is_empty(ty) {
            return (false, false, false);
        }
        if self.has_vars(ty) {
            return (true, true, true);
        }
        // The interner and recursive solver drop uninhabited clauses.
        let descr = self.descr(ty);
        let maps = !descr.maps.is_empty();
        let others = !descr.admits_only_maps();
        (maps, others, descr.is_full(self.ctx()))
    }

    pub fn map_top(&self) -> Ty {
        self.core.map_top
    }

    pub fn tuple_top(&mut self) -> Ty {
        self.core.tuple_top
    }

    /// Every value a run-time test can tell apart from another: `any` without
    /// the type variables and the generic opaques, which name no kind of
    /// value, and without the C pointer, which is held as the integer it is.
    /// What `any` keeps is a test that cannot refuse a kind, so the type left
    /// when a kind is taken out of `any` is not one a run-time test can ask.
    pub fn runtime_value_top(&mut self) -> Ty {
        let pid_and_ref = [BuiltinOpaque::Pid, BuiltinOpaque::Ref].map(OpaqueTag::Builtin);
        self.intern(Descr {
            opaques: FiniteSet::finite(pid_and_ref),
            vars: FiniteSet::none(),
            ..Descr::any()
        })
    }

    /// The type of every value `a` leaves out, when a run-time test can ask
    /// it exactly; `None` when `a` names something the test cannot tell
    /// apart, such as a type variable, and the complement would pass what `a`
    /// holds.
    pub fn runtime_complement(&mut self, a: Ty) -> Option<Ty> {
        let untellable = |descr: &Descr| runtime_type_predicate_widens_non_structs(descr) || holds_c_pointer(descr);
        if self.ctx().attrs(&a).has_tuple_equality() || untellable(self.descr(&a)) {
            return None;
        }
        let top = self.runtime_value_top();
        let complement = self.difference(top, a);
        (!untellable(self.descr(&complement))).then_some(complement)
    }

    /// Every function, of every arity.
    pub fn fun_top(&mut self) -> Ty {
        self.intern(Descr::fun_top())
    }

    /// Every function that takes `arity` arguments, whatever it returns. A
    /// function is an arrow whatever its parameters are, so the arrow that
    /// takes nothing and returns anything holds them all.
    pub fn fun_of_arity(&mut self, arity: usize) -> Ty {
        let none = self.core.none;
        let any = self.core.any;
        self.arrow_owned(vec![none; arity], any)
    }

    /// Whether every value of `a` is a tuple, of any arity (including `{}`). A
    /// type that merely contains tuples, such as `any`, is not one.
    pub fn is_tuple_type(&self, a: &Ty) -> bool {
        self.is_subtype(a, &self.core.tuple_top) && !self.is_empty(a)
    }

    pub fn mint_brand(&mut self, inner: Ty, name: &str) -> Ty {
        let mut d = self.descr(&inner).clone();
        d.brands = FiniteSet::lit(name.to_string());
        self.intern(d)
    }

    pub fn builtin_opaque(&mut self, builtin: BuiltinOpaque) -> Ty {
        match builtin {
            BuiltinOpaque::Pid => self.core.pid,
            BuiltinOpaque::Ref => self.core.reference,
            BuiltinOpaque::CPointer => self.core.c_pointer,
            BuiltinOpaque::Destination => self.core.destination,
        }
    }

    /// The pure nominal tag minted for `Protocol.t(...)`: no inner structure,
    /// disjoint from every structural value including its own bare
    /// representation. The domain marker is the sole source-reachable
    /// producer of the `opaques` axis; see [`Self::mint_brand`] for what a
    /// user `refines`/`opaque` `@type` mints instead.
    pub fn protocol_domain_of(&mut self, protocol: ModuleName) -> Ty {
        self.intern(Descr {
            opaques: FiniteSet::lit(OpaqueTag::ProtocolDomain(protocol)),
            ..Descr::unbranded()
        })
    }

    pub fn nominal_protocol_target(&mut self, name: ModuleName) -> Ty {
        self.intern(Descr {
            opaques: FiniteSet::lit(OpaqueTag::ProtocolTarget(name)),
            ..Descr::unbranded()
        })
    }

    /// The struct `name` with `fields`: the maps whose `__struct__` is the
    /// module's atom and that have each field.
    pub fn struct_map(&mut self, name: &ModuleName, fields: &[(MapKey, Ty)]) -> Ty {
        self.struct_map_over(name, fields, self.core.any)
    }

    /// The struct `name` holding exactly `fields` and `__struct__`: a map
    /// with any other key is not this struct.
    pub fn closed_struct_map(&mut self, name: &ModuleName, fields: &[(MapKey, Ty)]) -> Ty {
        self.struct_map_over(name, fields, self.core.none)
    }

    fn struct_map_over(&mut self, name: &ModuleName, fields: &[(MapKey, Ty)], other_keys: Ty) -> Ty {
        let Some(mut final_fields) = self.final_required_fields(fields) else {
            return self.core.none;
        };
        let module = self.atom_lit(&name.atom_name());
        final_fields.insert(struct_module_key(), MapField::required(module));
        let sig = MapSig {
            fields: final_fields,
            domains: MapDomains::all(other_keys),
        };
        self.intern(Descr::map_sig(sig))
    }

    /// The map a literal with these entries builds. One that writes no
    /// `__struct__` entry names no module.
    #[cfg(any(test, feature = "test-support"))]
    pub fn map_literal(&mut self, fields: &[(MapKey, Ty)]) -> Ty {
        let entries: Vec<MapTypeEntry> = fields
            .iter()
            .map(|(key, value)| MapTypeEntry {
                key: MapTypeKey::Literal(key.clone()),
                optional: false,
                value: *value,
            })
            .collect();
        self.map_literal_of_entries(&entries)
    }

    /// The map a literal builds: it holds the keys the literal writes and no
    /// other. A literal key is a required field. A key known only by type
    /// makes every kind of key it may be hold its value as a domain, joined
    /// where several share a kind; such entries are written `optional`, as the
    /// literal does not say which of its kinds the key is.
    pub fn map_literal_of_entries(&mut self, entries: &[MapTypeEntry]) -> Ty {
        let record = self.map_over(entries, self.core.none);
        let names_a_module = entries
            .iter()
            .any(|entry| matches!(&entry.key, MapTypeKey::Literal(key) if is_struct_module_key(key)));
        if names_a_module {
            return record;
        }
        let plain = self.plain_map();
        self.intersect(record, plain)
    }

    /// Every map that names no module. A map whose `__struct__` is an atom
    /// belongs to that module, whatever else it holds.
    pub fn plain_map(&self) -> Ty {
        self.core.plain_map
    }

    /// Every map whose `__struct__` is one of the atoms `modules` holds,
    /// whatever else it holds: the values a module's own functions can be
    /// handed as that module's structs.
    pub fn maps_naming(&mut self, modules: Ty) -> Ty {
        self.map(&[(struct_module_key(), modules)])
    }

    fn plain_map_difference(&mut self) -> Ty {
        let atom = self.atom();
        let named = self.maps_naming(atom);
        let every = self.map_top();
        self.difference(every, named)
    }

    fn final_required_fields(&self, fields: &[(MapKey, Ty)]) -> Option<BTreeMap<MapKey, MapField>> {
        let none = self.core.none;
        let mut final_fields = BTreeMap::new();
        let mut empty_required_fields = 0;
        for (key, value) in fields {
            if final_fields
                .insert(key.clone(), MapField::required(*value))
                .is_some_and(|replaced| replaced.ty == none)
            {
                empty_required_fields -= 1;
            }
            if *value == none {
                empty_required_fields += 1;
            }
        }
        (empty_required_fields == 0).then_some(final_fields)
    }

    /// The type of the first cell of `a`'s non-empty lists: the head
    /// coordinate of the pair a list is, after every subtraction. `none` when
    /// no member of `a` is a non-empty list.
    pub fn list_head_type(&mut self, a: &Ty) -> Ty {
        let projected = {
            let cx = self.ctx();
            split::list_heads(cx, cx.descr(a))
        };
        self.intern(projected)
    }

    /// The type of every cell of `a`'s non-empty lists. `none` when no member
    /// of `a` is a non-empty list.
    pub fn list_element_type(&mut self, a: &Ty) -> Ty {
        if let Some(elem) = sole_list_element(self.descr(a)) {
            return elem;
        }
        let projected = {
            let cx = self.ctx();
            list_element_type(cx, cx.descr(a))
        };
        self.intern(projected)
    }

    /// What `a`'s non-empty lists end in: `[]` for proper lists, read off the
    /// tail coordinate of the pair after every subtraction. `none` when no
    /// member of `a` is a non-empty list.
    pub fn list_terminator_type(&mut self, a: &Ty) -> Ty {
        let projected = {
            let cx = self.ctx();
            split::list_endings(cx, cx.descr(a))
        };
        self.intern(projected)
    }

    /// The tail of a cell of `a`: the rest of the list, or its terminator.
    /// For a proper `list(T)` that is `list(T)`. `none` when no member of `a`
    /// is a non-empty list.
    pub fn list_tail_type(&mut self, a: &Ty) -> Ty {
        if let [clause] = self.descr(a).lists.as_slice()
            && let Some(tail) = axis::plain_cons(clause).and_then(|sig| sig.cons?.tail())
        {
            return tail;
        }
        let tails = {
            let cx = self.ctx();
            split::list_tails(cx, cx.descr(a))
        };
        self.intern(tails)
    }

    /// A proper list with a signed exclusion along an explicitly bounded positional spine.
    pub fn has_signed_bounded_spine(&self, ty: Ty) -> bool {
        let attrs = self.ctx().attrs(&ty);
        attrs.has_bounded_spine() && !attrs.has_finite_spine()
    }

    /// A constructed proper list, including a finite choice of constructed suffixes.
    pub fn has_finite_spine(&self, ty: Ty) -> bool {
        self.ctx().attrs(&ty).has_finite_spine()
    }

    /// A nonempty list whose positive clauses each supply an explicit finite spine.
    /// An exclusion can remove lists from those spines without making them longer.
    pub fn has_bounded_nonempty_spine(&self, ty: Ty) -> bool {
        let cx = self.ctx();
        let descr = cx.descr(&ty);
        !descr.lists.is_empty()
            && descr.is_pure_list_family()
            && descr.lists.iter().all(|clause| {
                let [sig] = clause.pos.as_slice() else {
                    return false;
                };
                !sig.empty
                    && sig
                        .cons
                        .and_then(|cons| cons.tail())
                        .is_some_and(|tail| cx.attrs(&tail).has_finite_spine())
            })
    }

    /// One explicit proper-list spine without a choice of suffix.
    pub fn has_single_spine(&self, ty: Ty) -> bool {
        self.ctx().attrs(&ty).has_single_spine()
    }

    /// Whether a list clause distinguishes a particular constructed suffix.
    pub fn has_constructed_prefix(&self, a: &Ty) -> bool {
        self.descr(a).lists.iter().any(Conj::has_exact_tail)
    }

    pub fn has_list_shape(&self, a: &Ty) -> bool {
        !self.descr(a).lists.is_empty()
    }

    /// Whether some member of `a` is a resource.
    pub fn has_resource_shape(&self, a: &Ty) -> bool {
        !self.descr(a).resources.is_empty()
    }

    /// What the resources of `a` carry. `none` when no member of `a` is a
    /// resource.
    pub fn resource_payload_type(&mut self, a: &Ty) -> Ty {
        let d = {
            let cx = self.ctx();
            resource_payload_type(cx, cx.descr(a))
        };
        self.intern(d)
    }

    pub fn tuple_projections(&mut self, a: &Ty, arity: usize) -> Vec<Ty> {
        if let Some(elems) = sole_tuple_elems(self.descr(a), arity) {
            return elems;
        }
        let fields = {
            let cx = self.ctx();
            split::tuple_fields(cx, cx.descr(a), Some(arity), 0..arity)
        };
        fields.into_iter().map(|d| self.intern(d)).collect()
    }

    /// What field `index` holds in the tuples of `a`: the union over its
    /// surviving values, none when `a` has no tuple with that field.
    pub fn tuple_field_type(&mut self, a: &Ty, index: usize) -> Ty {
        let field = {
            let cx = self.ctx();
            split::tuple_fields(cx, cx.descr(a), None, index..index + 1)
        };
        let field = field.into_iter().next().expect("one field asked, one answered");
        self.intern(field)
    }

    /// The type of some field of `a`: the union of `tuple_field_type` over
    /// every index a tuple of `a` has, `any` when a clause of `a` is every
    /// tuple but some.
    pub fn tuple_any_field_type(&mut self, a: &Ty) -> Ty {
        let widest = self.max_tuple_arity(a).max(1);
        let fields = {
            let cx = self.ctx();
            split::tuple_fields(cx, cx.descr(a), None, 0..widest)
        };
        let cx = self.ctx();
        let any_field = fields
            .into_iter()
            .fold(Descr::none(), |out, field| out.union(cx, &field));
        self.intern(any_field)
    }

    pub fn max_tuple_arity(&self, a: &Ty) -> usize {
        self.descr(a).max_tuple_arity()
    }

    pub fn refine_map_field(&mut self, a: &Ty, key: &MapKey, v: &Ty) -> Ty {
        let Some(d) = self.descr(a).refine_map_field(self.ctx(), key, *v, self.core.any) else {
            return self.unchanged(*a);
        };
        self.intern(d)
    }

    /// The type of the value the maps of `map` hold at `key` when the key is
    /// present: never widened by `nil` for absence, which is the reader's to
    /// add when `can_miss`. A key given as a type reads every slot a key of
    /// that type may be: the named fields it can equal, joined with the
    /// domains of the kinds it reaches. A union joins over its members, a
    /// map that leaves the key unconstrained holds `any`, and a resource
    /// answers its payload for the atom `value`. `none` when no member can
    /// hold the key. A key whose type names no kind of key (a type variable,
    /// `any`) may be any value, so it reads every slot.
    pub fn value_at(&mut self, map: &Ty, key: &KeyAt) -> Ty {
        let held = match key {
            KeyAt::Exact(key) => {
                let cx = self.ctx();
                value_at_exact(cx, map, key)
            }
            KeyAt::OfType(key) => {
                let kinds = self.map_key_kinds(key).unwrap_or_else(MapKeyKinds::every);
                let cx = self.ctx();
                map_line::held_under_kinds(cx, map, &kinds)
            }
        };
        self.intern(held)
    }

    /// What the maps of `map` can hold, one `(key type, value type)` per slot:
    /// each named key with its field's type (a key that must be absent holds
    /// nothing), and each kind of key the type writes with that kind's type.
    /// A map that writes every kind of key holds one slot for all of them: any
    /// key, with the union of the kinds' value types, so a map that writes no
    /// kind of key (every kind holds `any`) holds anything under any key. A
    /// union lists the slots of each member; a member that is no single
    /// signature holds anything under any key. Empty when no member is a map.
    pub fn map_entries(&mut self, map: &Ty) -> Vec<(Ty, Ty)> {
        let clauses: Vec<Vec<Slot>> = map_line::slots(self.ctx(), map);
        let mut entries: Vec<(Ty, Ty)> = Vec::new();
        for slot in clauses.into_iter().flatten() {
            let key = self.slot_key_ty(&slot.key);
            let value = self.intern(slot.ty);
            if !entries.contains(&(key, value)) {
                entries.push((key, value));
            }
        }
        entries
    }

    /// The list `reading` names over what `map` can hold: the keys' union,
    /// the values' union, or the union of the `{key, value}` pairs, which
    /// keeps each key with its own value. `none` when no member of the type is
    /// a map: a reading of something that is no map raises.
    pub fn read_map(&mut self, map: &Ty, reading: MapReading) -> Ty {
        if self.descr(map).maps.is_empty() {
            return self.core.none;
        }
        let entries = self.map_entries(map);
        let mut held = self.core.none;
        for (key, value) in entries {
            let part = match reading {
                MapReading::Keys => key,
                MapReading::Values => value,
                MapReading::Entries => self.tuple(&[key, value]),
            };
            held = self.union(held, part);
        }
        self.list(held)
    }

    /// The type of the keys a slot holds: a named key's own atom, the integers
    /// for an integer key, the kind's type for a kind, every key for all kinds.
    fn slot_key_ty(&mut self, key: &SlotKey) -> Ty {
        match key {
            SlotKey::Field(MapKey::Atom(name)) => self.atom_lit(name),
            SlotKey::Field(MapKey::Int(n)) => self.int_lit(*n),
            SlotKey::Kind(domain) => self.domain_ty(*domain),
            SlotKey::EveryKey => self.core.any,
        }
    }

    fn domain_ty(&mut self, domain: MapDomain) -> Ty {
        match domain {
            MapDomain::Atom => self.atom(),
            MapDomain::Binary => self.str_t(),
            MapDomain::BitstringNoBinary => self.bitstring_no_binary(),
            MapDomain::Integer => self.int(),
            MapDomain::Float => self.float(),
            MapDomain::Pid => self.pid(),
            MapDomain::Reference => self.reference(),
            MapDomain::CPointer => self.c_pointer(),
            MapDomain::Fun => self.fun_top(),
            MapDomain::Tuple => self.tuple_top(),
            MapDomain::Map => self.map_top(),
            MapDomain::List => self.any_list(),
            MapDomain::Resource => {
                let any = self.core.any;
                self.resource(any)
            }
        }
    }

    /// Whether a read of `key` in `map` may find nothing: some map the type
    /// describes does not require the key, or a resource is asked for a key
    /// other than its payload. A key known only by its type may always be
    /// absent. A value that is no map and no resource answers no read at all,
    /// so it has nothing to miss.
    pub fn can_miss(&self, map: &Ty, key: &KeyAt) -> bool {
        match key {
            KeyAt::OfType(_) => true,
            KeyAt::Exact(key) => can_miss_exact(self.ctx(), map, key),
        }
    }

    /// `map` with `key` holding `value`, as `%{map | key => value}` writes
    /// it; only the maps among `map` write at all. An exact key is that field, replaced or, when `adds`, added; where
    /// the key must already be there, a map that cannot hold it writes
    /// nothing. A key known only by its type widens every slot it may be
    /// ([`Types::widen_map_at_key_type`]); one that is no kind of key leaves
    /// only that the result is a map.
    pub fn write_map(&mut self, map: &Ty, key: &KeyAt, value: &Ty, adds: bool) -> Ty {
        let maps = self.map_top();
        let map = &self.intersect(*map, maps);
        let field = match key {
            KeyAt::Exact(field) => field,
            KeyAt::OfType(key) => {
                return self
                    .widen_map_at_key_type(map, key, value)
                    .unwrap_or_else(|| self.map_top());
            }
        };
        let holding = if adds {
            *map
        } else {
            let any = self.core.any;
            let holds_the_key = self.map(&[(field.clone(), any)]);
            self.intersect(*map, holds_the_key)
        };
        self.refine_map_field(&holding, field, value)
    }

    /// `a` after an update that writes `value` under a key of type `key`,
    /// when the type names no single key: every slot the key may be gains
    /// `value` beside what it held. An exclusion that limits such a slot no
    /// longer holds of the result, so it goes. The result is a map whatever `a`
    /// holds besides. `None` when the key is no kind of key.
    pub fn widen_map_at_key_type(&mut self, a: &Ty, key: &Ty, value: &Ty) -> Option<Ty> {
        let kinds = self.map_key_kinds(key)?;
        let mut widened = self.descr(a).clone();
        for conj in &mut widened.maps {
            for sig in &mut conj.pos {
                for (named, field) in &mut sig.fields {
                    if kinds.reaches(named) {
                        field.ty = self.union(field.ty, *value);
                    }
                }
                for domain in kinds.domains_written_in(sig) {
                    sig.domains[domain] = self.union(sig.domains[domain], *value);
                }
            }
            let cx = self.ctx();
            conj.neg.retain(|sig| !kinds.limited_by(cx, sig));
        }
        let widened = self.intern(widened);
        let maps = self.map_top();
        Some(self.intersect(widened, maps))
    }

    /// The module every value of `a` names under `__struct__`, when there
    /// is exactly one. Whether that module declares a struct is the world's
    /// to say.
    pub fn sole_struct(&self, a: &Ty) -> Option<ModuleName> {
        match self.listed_structs(a)?.as_slice() {
            [only] => Some(only.clone()),
            _ => None,
        }
    }

    /// The modules the values of `a` name under `__struct__`, each once in
    /// the order first met, when every value of `a` is a map that names one.
    /// The empty type lists none.
    pub fn listed_structs(&self, a: &Ty) -> Option<Vec<ModuleName>> {
        let cx = self.ctx();
        let descr = self.descr(a);
        if !descr.admits_only_maps() {
            return None;
        }
        let mut listed = Vec::new();
        for conj in &descr.maps {
            let module = conj_struct(cx, conj)?;
            if !listed.contains(&module) {
                listed.push(module);
            }
        }
        Some(listed)
    }

    pub fn map_known_keys(&self, a: &Ty) -> Vec<MapKey> {
        map_known_keys(self.descr(a))
    }

    /// Every slot the maps of `a` hold a type in: each key a map names, and each
    /// kind of key. A type with no map in it has none.
    pub fn map_known_slots(&self, a: &Ty) -> Vec<MapTypeKey> {
        if self.descr(a).maps.is_empty() {
            return Vec::new();
        }
        let keys = map_known_keys(self.descr(a)).into_iter().map(MapTypeKey::Literal);
        keys.chain(MapDomain::ALL.into_iter().map(MapTypeKey::Domain)).collect()
    }

    /// The type the maps of `a` hold in `slot`, as the signature wrote it: an
    /// optional field's own type, without the `nil` a read of it may answer.
    /// `none` when no member of `a` is a map.
    pub fn map_slot_ty(&mut self, a: &Ty, slot: &MapTypeKey) -> Ty {
        let held = {
            let cx = self.ctx();
            map_line::slot_type(cx, a, slot)
        };
        self.intern(held)
    }

    pub fn refine_widen(&mut self, a: &Ty, b: &Ty) -> Ty {
        if a == b {
            return self.unchanged(*a);
        }
        self.binary_type_operation(BinaryTypeOperation::RefineWiden(*a, *b), |types| {
            refine_widen_uncached(types, *a, *b)
        })
    }

    /// Whether `a` at `slot` is its own key whatever demand says of it, so a
    /// key made only of such inputs is taken without deriving demand. A
    /// ground record is: it collapses only where demand finds it unread, and
    /// learning that costs a demand derivation along the forwarding chain,
    /// which outweighs the activations the collapse saves.
    pub fn probe_keys_as_itself(&mut self, a: &Ty, slot: usize) -> bool {
        let path = [AddrStep::Param(slot as u16)];
        !self.ctx().attrs(a).has_exact_tail()
            && !self.has_vars(a)
            && self.convergence_class_at(a, &path, ClassReach::Freight, KeyCollapse::Recursive) == *a
            && self.convergence_class_at(a, &path, ClassReach::Demanded, KeyCollapse::Recursive) == *a
            && self.erase_closure_identity(a) == *a
            && self.widen_literals(a) == *a
    }

    /// The unaddressed class of `a`: structure with every element erased, so
    /// two values of one shape share a class whatever they hold. A list's
    /// class is `list(any)` when its members all end in `[]` and the any-list
    /// otherwise; the terminator is not kept, because a class here names no
    /// element and so has nothing to pair a terminator with. An addressed key
    /// (`convergence_class_at`) keeps its element and therefore its
    /// terminator, through `list_class`.
    pub fn convergence_class(&mut self, a: &Ty) -> Ty {
        if self.is_recursive_member(a) {
            return *a;
        }
        let any = self.any();
        let terminator = self.core.terminator;
        let descr = self.descr(a);
        if descr.as_pure_list(any, terminator).is_some() {
            // Every proper list is one class, and every list that may be
            // improper is the other: a class never claims a terminator its
            // members do not have.
            let ends = self.list_terminator_type(a);
            let empty_list = self.core.empty_list;
            if self.is_subtype(&ends, &empty_list) {
                self.list(any)
            } else {
                self.any_list()
            }
        } else if let Some(tuple) = descr.pure_tuple() {
            let mut tuple = tuple.clone();
            for elem in &mut tuple.elems {
                *elem = self.convergence_class(elem);
            }
            self.intern(Descr::tuple_sig(tuple))
        } else if let Some(resource) = descr.pure_resource(any) {
            let payload = self.convergence_class(&resource.payload);
            self.resource(payload)
        } else if descr.is_pure_callable() {
            self.fun_top()
        } else if let Some(record) = descr.sole_record() {
            let mut sig = record.sig.clone();
            let excluded = record.excluded.to_vec();
            for value in sig.child_tys_mut() {
                *value = self.convergence_class(value);
            }
            self.intern(Descr::record_excluding(sig, excluded))
        } else {
            *a
        }
    }

    /// The ADDRESSED convergence class of `ty` at structural address `path`: the
    /// same family collapse as [`convergence_class`], but a pure list's element
    /// and a pure callable become a RESOLVABLE address var at their structural
    /// address (`P_e`, `P`) rather than the `any`/`fun_top` fallback
    /// (fz-f98.14.10.2). Breadth is still one address per position, so the
    /// interner folds same-shape arrows to one key exactly as `list(any)` did and
    /// fz-y6w termination holds. Depth is bounded by the type that arrives, for
    /// every family: a type that repeats itself has already folded at the slot
    /// where it grew (`Types::clash_fold`), so this function carries no depth
    /// cap of its own.
    ///
    /// `reach` says how far demand reached this position. Past freight, the
    /// value is one some body asks about, so its own structure decides which
    /// callee activation -- and therefore which return -- this key names, and
    /// a ground element is the key's meaning. At a returned position a pure
    /// callable is kept too, literals widened: the return carries that
    /// callable out, so a key that dropped its identity would publish one
    /// return for every callable that reached it.
    ///
    /// A non-recursive key keeps every callable that way. The address var
    /// bounds a recursive ascent, and a non-recursive body has none; there it
    /// would only join the evidence of every caller sharing the key, so a
    /// callable captured into a closure the body builds would be typed by
    /// every caller's arguments at once.
    fn convergence_class_at(&mut self, a: &Ty, path: &[AddrStep], reach: ClassReach, collapse: KeyCollapse) -> Ty {
        if self.ctx().attrs(a).path_free() || self.is_recursive_member(a) {
            return *a;
        }
        let descr = self.descr(a);
        if descr.is_pure_list_family() {
            let mut child = path.to_vec();
            child.push(AddrStep::Elem);
            // A class reads the list as a whole: every cell, the first
            // included, so the first cell's type is not kept apart.
            let elem = if reach > ClassReach::Freight {
                let elem = self.list_element_type(a);
                self.convergence_class_at(&elem, &child, reach, collapse)
            } else {
                self.address_var(&child)
            };
            self.list_class(elem, elem, a)
        } else if descr.is_pure_callable() && (reach == ClassReach::Returned || collapse == KeyCollapse::NonRecursive) {
            self.widen_literals(a)
        } else if descr.is_pure_callable() {
            // A clause-less `fun_top` is the unresolvable fallback; the address
            // var keeps the slot resolvable (`has_vars` true) so the indirect
            // reducer still narrows at its call.
            self.address_var(path)
        } else if let Some(tuple) = descr.pure_tuple() {
            let mut tuple = tuple.clone();
            for (j, elem) in tuple.elems.iter_mut().enumerate() {
                let mut child = path.to_vec();
                child.push(AddrStep::Field(j as u16));
                *elem = self.convergence_class_at(elem, &child, reach, collapse);
            }
            self.intern(Descr::tuple_sig(tuple))
        } else if let Some(resource) = descr.pure_resource(self.core.any) {
            let payload = resource.payload;
            let mut child = path.to_vec();
            child.push(AddrStep::Payload);
            let payload = self.convergence_class_at(&payload, &child, reach, collapse);
            self.resource(payload)
        } else if let Some(record) = descr.sole_record() {
            let mut sig = record.sig.clone();
            let excluded = record.excluded.to_vec();
            for (j, value) in sig.child_tys_mut().enumerate() {
                let mut child = path.to_vec();
                child.push(AddrStep::MapField(j as u16));
                *value = self.convergence_class_at(value, &child, reach, collapse);
            }
            self.intern(Descr::record_excluding(sig, excluded))
        } else if reach > ClassReach::Freight && self.has_open_vars(a) {
            // A kept leaf that still carries an open variable (not a closure's own
            // arrow variables) is replaced by the canonical address var for its
            // position, never kept verbatim: the
            // collapsed arrow must be canonically ADDRESSED so re-addressing it
            // through `address_inputs` is the identity (fz-hwn.27,
            // fz-go4.18.3.2.1). Ground leaves are the key's meaning and survive.
            self.address_var(path)
        } else {
            *a
        }
    }

    /// Derive a recursive activation's KEY from its precise evidence arrow by
    /// widening every UNDEMANDED subtree to its convergence class, so the
    /// recursive ascent settles (fz-y6w bounded specialization). The mask is
    /// `InputDemand::forwarded_dispatch`: what this body asks about a slot,
    /// joined with what every callee it forwards the slot to asks (fz-kdt.183).
    /// Demand is type-shaped: a tuple tag can remain precise while its payload
    /// collapses.
    ///
    /// `list(int)` and `list(any)` share one recursive key only where the list
    /// is FREIGHT -- nothing on the forwarding chain reads it. A list some body
    /// downstream splits into head and tail keeps its element, because the
    /// element decides which callee activation is reached and therefore what
    /// this activation publishes as its return. A `Whole` slot has no collapse
    /// at all, and forwarding can hand a `Whole` up from a callee that tests a
    /// literal; fz-y6w's termination argument does not cover a slot with no
    /// collapse.
    ///
    /// This is ONE whole-arrow operation on the interned arrow (fz-hwn.27.7) — it
    /// replaces a per-input `convergence_class` pre-pass run before the inputs
    /// were addressed. The two agree because `convergence_class` only collapses
    /// pure lists (`list(τ) -> list(any)`), which is invariant under the
    /// variable-addressing `from_inputs` applies. The arrow remains the PRECISE
    /// evidence surface (carried by `ActivationInputs`); the collapse is a derived
    /// dispatch key, and key != evidence is intentional.
    fn collapse_arrow(
        &mut self,
        arrow: Ty,
        mask: &[DispatchDemand],
        returned: &[DispatchDemand],
        collapse: KeyCollapse,
    ) -> Ty {
        let Some(sig) = self.descr(&arrow).pure_arrow() else {
            return arrow;
        };
        let params = sig.args.clone();
        let ret = sig.ret;
        let collapsed = params
            .iter()
            .enumerate()
            .map(|(slot, param)| {
                let demand = mask.get(slot).unwrap_or(&DispatchDemand::Whole);
                let result = returned.get(slot).unwrap_or(&DispatchDemand::Ignore);
                let path = [AddrStep::Param(slot as u16)];
                self.convergence_collapse_ty(*param, demand, result, &path, collapse)
            })
            .collect::<Vec<_>>();
        if collapsed == params {
            return arrow;
        }
        self.arrow(&collapsed, ret)
    }

    /// The dispatch KEY of an activation: its precise evidence arrow with
    /// every identity no use can tell apart erased, by ONE per-slot function
    /// on both paths.
    ///
    /// Either body takes the structural collapse: slots nothing demands widen
    /// to their convergence class. A recursive body's collapse is bounded
    /// everywhere so the ascent settles (fz-y6w). A non-recursive body has no
    /// ascent, so it keeps what only the bound would erase: a callable's shape
    /// and a returned position as the evidence stated it.
    ///
    /// Identity comes in two kinds, and each is read from the mask that asks
    /// its question:
    ///
    /// - a literal atom is erased from every slot the FORWARDED demand does not
    ///   keep -- what this body asks of the slot joined with what every callee
    ///   it forwards the slot to asks -- because a callee that tells two atoms
    ///   apart makes them two meanings of this body;
    /// - a closure BRAND is erased from every slot the LOCAL demand ignores and
    ///   the body does not return, in
    ///   a body that only TRANSPORTS callables (fz-6gb, fz-kdt.127): the
    ///   question is "does a clause of THIS body test this slot", and a body
    ///   that merely hands a callable to a callee that tests it still cannot
    ///   tell two same-shape lambdas apart itself (fz-kdt.183). The capture
    ///   types survive, so a forwarder handed one lambda at two capture types
    ///   keys one body per type and its callees stay grounded, and a body that
    ///   consumes callable identity keeps its brands: its specializations buy
    ///   direct dispatch. Unlike the structural collapse, brand erasure makes
    ///   no slot an address var: it is value-language throughout, so nothing
    ///   key-shaped can leak into evidence.
    ///
    /// A position the body RETURNS keeps its literals and its callables'
    /// brands whatever else is said of it: an activation publishes one
    /// return, so two callers that reach one key read one joined return, and
    /// a returned atom or lambda the key erased is a position on which two
    /// callers' answers blend.
    pub fn activation_key_arrow(&mut self, arrow: Ty, recursive: bool, demand: &KeyDemand<'_>) -> Ty {
        let query = (arrow, recursive, demand.consumes_callable_identity);
        if let Some(keyed) = self
            .activation_key_arrows
            .get(&query)
            .and_then(|keyed| keyed.iter().find(|keyed| keyed.answers(demand)))
        {
            return keyed.key;
        }
        let key = self.derive_activation_key_arrow(arrow, recursive, demand);
        self.activation_key_arrows.entry(query).or_default().push(KeyedDemand {
            local: demand.local.to_vec(),
            forwarded: demand.forwarded.to_vec(),
            returned: demand.returned.to_vec(),
            key,
        });
        key
    }

    fn derive_activation_key_arrow(&mut self, arrow: Ty, recursive: bool, demand: &KeyDemand<'_>) -> Ty {
        let keyed = self.derive_activation_key_arrow_uncanonical(arrow, recursive, demand);
        self.canonical_closure_surface_params(keyed)
    }

    fn derive_activation_key_arrow_uncanonical(&mut self, arrow: Ty, recursive: bool, demand: &KeyDemand<'_>) -> Ty {
        // The fold reads each closure's lambda, so it runs before anything
        // below erases brands, and on every slot: a callable that is only
        // called is read whole, and still must not nest without bound.
        let arrow = self.fold_arrow_params(arrow);
        if recursive {
            return self.collapse_arrow(arrow, demand.forwarded, demand.returned, KeyCollapse::Recursive);
        }
        let collapsed = self.collapse_arrow(arrow, demand.forwarded, demand.returned, KeyCollapse::NonRecursive);
        if demand.consumes_callable_identity {
            return collapsed;
        }
        let Some(sig) = self.descr(&collapsed).pure_arrow() else {
            return collapsed;
        };
        let params = sig.args.clone();
        let ret = sig.ret;
        let erased = params
            .iter()
            .enumerate()
            .map(|(slot, param)| {
                if reads_closure_identity(demand, slot) {
                    *param
                } else {
                    self.erase_closure_identity(param)
                }
            })
            .collect::<Vec<_>>();
        if erased == params {
            return collapsed;
        }
        self.arrow(&erased, ret)
    }

    /// A closure whose function is known is keyed by that literal: the
    /// parameter types it was viewed through stay in the activation's
    /// evidence, so one activation reached through two surfaces has one key.
    fn canonical_closure_surface_params(&mut self, arrow: Ty) -> Ty {
        let Some(sig) = self.descr(&arrow).pure_arrow() else {
            return arrow;
        };
        let params = sig.args.clone();
        let ret = sig.ret;
        let canon = params
            .iter()
            .map(|param| canonical_closure_surface(self, *param))
            .collect::<Vec<_>>();
        if canon == params {
            return arrow;
        }
        self.arrow(&canon, ret)
    }

    fn fold_arrow_params(&mut self, arrow: Ty) -> Ty {
        let Some(sig) = self.descr(&arrow).pure_arrow() else {
            return arrow;
        };
        let mut params = sig.args.clone();
        let ret = sig.ret;
        if !self.fold_self_nested_closures_in_inputs(&mut params) {
            return arrow;
        }
        self.arrow(&params, ret)
    }

    /// Fold every input of an activation: the one place an activation's key
    /// and the evidence rows contributed under it both ask how a closure
    /// nested inside itself reads. Answers whether any input changed.
    pub fn fold_self_nested_closures_in_inputs(&mut self, inputs: &mut [Ty]) -> bool {
        let mut changed = false;
        for input in inputs {
            let folded = self.fold_self_nested_closures(input);
            changed |= folded != *input;
            *input = folded;
        }
        changed
    }

    /// The captures of a closure of `target`, each read as its key reads it:
    /// folded under the closure's own lambda, so a closure of `target` inside
    /// a capture is the callable top, exactly as the same closure's type folds.
    pub fn fold_closure_captures(&mut self, target: ClosureTarget, captures: &mut [Ty]) {
        let enclosing = [target];
        for capture in captures {
            *capture = self.fold_self_nested_closures_under(capture, &enclosing);
        }
    }

    /// A constructed stack can recur through its suffix alone. Dispatch
    /// reads the head and element summary, which can be acyclic even when
    /// the input evidence contains a cycle.
    fn recursive_list_summary_for_key(&mut self, ty: Ty) -> Ty {
        if !self.is_recursive_member(&ty) || !self.has_constructed_prefix(&ty) {
            return ty;
        }
        let mut summary = self.descr(&ty).clone();
        for cell in summary
            .lists
            .iter_mut()
            .flat_map(|c| &mut c.pos)
            .filter_map(|s| s.cons.as_mut())
        {
            *cell = ConsSig::summary(cell.head(), cell.elem(), cell.last());
        }
        self.intern(summary)
    }

    fn convergence_collapse_ty(
        &mut self,
        ty: Ty,
        demand: &DispatchDemand,
        returned: &DispatchDemand,
        path: &[AddrStep],
        collapse: KeyCollapse,
    ) -> Ty {
        let ty = self.recursive_list_summary_for_key(ty);
        if self.is_recursive_member(&ty) {
            return ty;
        }
        // The two axes ask for two collapses and the DISPATCH axis wins where
        // they meet: `Whole` there means a question reads the value itself, so
        // the key keeps it verbatim, which is at least as precise as the class
        // the `returned` axis would keep (fz-kdt.199).
        if !matches!(demand, DispatchDemand::Whole)
            && let Some(collapsed) = self.convergence_collapse_returned(ty, demand, returned, path, collapse)
        {
            return collapsed;
        }
        match demand {
            DispatchDemand::Ignore => {
                // A KEY path collapses an ignored slot to its ADDRESSED
                // convergence class: a pure list becomes `list(<P_e var>)` and,
                // in a recursive key, a pure callable an addressed surface var,
                // so the slot stays RESOLVABLE at its structural address instead of
                // bottoming out at `any`/`fun_top` (fz-f98.14.10.2). Breadth is
                // still var-bounded (one address per position) so fz-y6w
                // termination holds; depth is capped in `convergence_class_at`.
                self.convergence_collapse_ignored_leaf(&ty, path, collapse)
            }
            // Read, but by nothing that tells one literal from another: the
            // slot keeps its structure and loses which atoms it held.
            DispatchDemand::Class => {
                let widened = self.widen_literals(&ty);
                self.forget_list_heads(&widened)
            }
            DispatchDemand::Whole => self.forget_list_heads(&ty),
            DispatchDemand::TupleFields(fields) => {
                self.convergence_collapse_tuple_fields(ty, fields, returned_fields(returned), path, collapse)
            }
            DispatchDemand::ListShape(inner) | DispatchDemand::ListCells(inner) => self
                .convergence_collapse_list_shape(
                    ty,
                    inner,
                    list_reads(demand, returned),
                    returned_element(returned),
                    path,
                    collapse,
                ),
            DispatchDemand::MapValues(values) => {
                self.convergence_collapse_map_values(ty, values, returned_values(returned), path, collapse)
            }
        }
    }

    /// The `returned` axis's own answer at one position, or `None` when the
    /// dispatch axis is the only one that has anything to say here.
    ///
    /// `Whole` on this axis means "the activation's published return IS this
    /// value", and the key keeps its ADDRESSED CONVERGENCE CLASS: list families
    /// normalise to `list(elem)` with the element kept at every depth, and
    /// closure brands still erase to their addressed surface -- the same bounded collapse fz-kdt.183 gives a
    /// demanded list, one axis over. It is deliberately NOT `Whole`'s verbatim
    /// keep, which has no collapse at all and no fz-y6w termination argument
    /// (fz-kdt.200). A list, tuple, map or resource nest at a returned
    /// position recurses on the type that arrives; [`Types::convergence_class_at`]
    /// has no depth bound of its own, because a type that repeats itself has
    /// already folded where it grew (`Types::clash_fold`).
    ///
    /// Where the two axes descend into DIFFERENT kinds at one position -- a
    /// union of a tuple and a list, one axis reading each -- the class keeps
    /// both, which is the same bounded answer and never the verbatim type.
    ///
    /// A non-recursive key keeps a returned position verbatim: there is no
    /// ascent for the class to settle.
    fn convergence_collapse_returned(
        &mut self,
        ty: Ty,
        demand: &DispatchDemand,
        returned: &DispatchDemand,
        path: &[AddrStep],
        collapse: KeyCollapse,
    ) -> Option<Ty> {
        let keep_returned = |types: &mut Self| match collapse {
            KeyCollapse::NonRecursive => types.forget_list_heads(&ty),
            KeyCollapse::Recursive => types.convergence_class_at(&ty, path, ClassReach::Returned, collapse),
        };
        match (demand, returned) {
            (_, DispatchDemand::Ignore) => None,
            // A literal-blind read does not outrank a position the return is
            // built from: the atom is the return's own content.
            (_, DispatchDemand::Whole)
            | (DispatchDemand::TupleFields(_), DispatchDemand::ListShape(_) | DispatchDemand::ListCells(_))
            | (DispatchDemand::ListShape(_) | DispatchDemand::ListCells(_), DispatchDemand::TupleFields(_)) => {
                Some(keep_returned(self))
            }
            (DispatchDemand::Ignore | DispatchDemand::Class, DispatchDemand::TupleFields(fields)) => {
                Some(self.convergence_collapse_tuple_fields(ty, &BTreeMap::new(), Some(fields), path, collapse))
            }
            (
                DispatchDemand::Ignore | DispatchDemand::Class,
                DispatchDemand::ListShape(elem) | DispatchDemand::ListCells(elem),
            ) => Some(self.convergence_collapse_list_shape(
                ty,
                &DispatchDemand::Ignore,
                list_reads(demand, returned),
                Some(elem),
                path,
                collapse,
            )),
            (DispatchDemand::Ignore | DispatchDemand::Class, DispatchDemand::MapValues(values)) => {
                Some(self.convergence_collapse_map_values(ty, &DispatchDemand::Ignore, Some(values), path, collapse))
            }
            (
                DispatchDemand::TupleFields(_)
                | DispatchDemand::ListShape(_)
                | DispatchDemand::ListCells(_)
                | DispatchDemand::MapValues(_)
                | DispatchDemand::Whole,
                _,
            ) => None,
            (_, DispatchDemand::Class) => None,
        }
    }

    fn convergence_collapse_map_values(
        &mut self,
        ty: Ty,
        values_demand: &DispatchDemand,
        returned_values: Option<&DispatchDemand>,
        path: &[AddrStep],
        collapse: KeyCollapse,
    ) -> Ty {
        let mut d = self.descr(&ty).clone();
        if d.maps.is_empty() {
            return self.convergence_collapse_ignored_leaf(&ty, path, collapse);
        }
        let returned = returned_values.unwrap_or(&DispatchDemand::Ignore);
        for conj in &mut d.maps {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                let named = sig.fields.len();
                for (index, (key, field)) in sig.fields.iter_mut().enumerate() {
                    if is_struct_module_key(key) {
                        continue;
                    }
                    let mut child = path.to_vec();
                    child.push(AddrStep::MapField(index as u16));
                    field.ty = self.convergence_collapse_ty(field.ty, values_demand, returned, &child, collapse);
                }
                for (index, value) in sig.domains.tys_mut().enumerate() {
                    let mut child = path.to_vec();
                    child.push(AddrStep::MapField((named + index) as u16));
                    *value = self.convergence_collapse_ty(*value, values_demand, returned, &child, collapse);
                }
            }
        }
        self.intern(d)
    }

    fn convergence_collapse_tuple_fields(
        &mut self,
        ty: Ty,
        fields: &BTreeMap<u32, DispatchDemand>,
        returned_fields: Option<&BTreeMap<u32, DispatchDemand>>,
        path: &[AddrStep],
        collapse: KeyCollapse,
    ) -> Ty {
        let mut d = self.descr(&ty).clone();
        if d.tuples.is_empty() {
            return self.convergence_collapse_ignored_leaf(&ty, path, collapse);
        }
        // Discriminate tuple alternatives by their `Variant(k)` step exactly as
        // the canonical addresser does (`address_remap_children`): when a slot is
        // a union of more than one tuple alternative, each alternative's fields
        // address under `Variant(k)` so the collapsed arrow is CANONICALLY
        // addressed and round-trips through `from_inputs` by construction
        // (fz-hwn.27 — `address_inputs` is the single source of truth). Without
        // this the mint emits `a_..._j` where re-addressing emits `a_..._uk_j`,
        // so `executable_key_for_transport_position` reconstructs a distinct key
        // (fz-go4.18.3.2.1).
        let tuple_alternatives = d
            .tuples
            .iter()
            .map(|conj| conj.pos.len() + conj.neg.len())
            .sum::<usize>();
        let discriminate_tuple_alternatives = tuple_alternatives > 1;
        let mut tuple_alternative = 0_u16;
        for conj in &mut d.tuples {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                let alternative = tuple_alternative;
                tuple_alternative = tuple_alternative.saturating_add(1);
                for (index, elem) in sig.elems.iter_mut().enumerate() {
                    let demand = fields.get(&(index as u32)).unwrap_or(&DispatchDemand::Ignore);
                    let returned = returned_fields
                        .and_then(|returned| returned.get(&(index as u32)))
                        .unwrap_or(&DispatchDemand::Ignore);
                    let mut child = path.to_vec();
                    if discriminate_tuple_alternatives {
                        child.push(AddrStep::Variant(alternative));
                    }
                    child.push(AddrStep::Field(index as u16));
                    *elem = self.convergence_collapse_ty(*elem, demand, returned, &child, collapse);
                }
            }
        }
        self.intern(d)
    }

    fn convergence_collapse_list_shape(
        &mut self,
        ty: Ty,
        elem_demand: &DispatchDemand,
        reads: ListReads,
        returned_elem: Option<&DispatchDemand>,
        path: &[AddrStep],
        collapse: KeyCollapse,
    ) -> Ty {
        if self.descr(&ty).lists.is_empty() {
            return self.convergence_collapse_ignored_leaf(&ty, path, collapse);
        }
        let mut child = path.to_vec();
        child.push(AddrStep::Elem);
        // Demand reached this list's SHAPE, so the element is meaning, not
        // freight -- at every depth, because nothing here can say how far
        // down the forwarding chain that reads it looks. An element the demand
        // names further (`ListShape(Whole)`, a tuple field) is still collapsed
        // by that demand; an element it stops at is KEPT -- its structure,
        // though not its literals when no use of the element can tell them
        // apart.
        let elem = self.list_element_type(&ty);
        let head = self.list_head_type(&ty);
        let returned_elem = returned_elem.unwrap_or(&DispatchDemand::Ignore);
        let nothing_read =
            matches!(elem_demand, DispatchDemand::Ignore) && matches!(returned_elem, DispatchDemand::Ignore);
        // The head is kept apart in the key only where the callee reads the
        // first cell apart from the cells: a callee that walks the cells meets
        // the first cell's type once and the cells' type from then on, so
        // telling the two apart buys one specialised iteration and an
        // activation per list. `head ⊆ elem`, so widening it is sound.
        let head_kept_apart = head != elem && reads == ListReads::FirstCell && !nothing_read;
        let (head, elem) = if nothing_read {
            let kept = self.convergence_class_at(&elem, &child, ClassReach::Demanded, collapse);
            let kept = self.widen_literals(&kept);
            (kept, kept)
        } else if head_kept_apart {
            let mut at_head = path.to_vec();
            at_head.push(AddrStep::Head);
            let first = self.convergence_collapse_ty(head, elem_demand, returned_elem, &at_head, collapse);
            let rest = self.convergence_class_at(&elem, &child, ClassReach::Demanded, collapse);
            let rest = self.widen_literals(&rest);
            (first, self.union(rest, first))
        } else {
            let kept = self.convergence_collapse_ty(elem, elem_demand, returned_elem, &child, collapse);
            (kept, kept)
        };
        self.list_class(head, elem, &ty)
    }

    /// The possibly-empty list over a class's `elem` that ends where `lists`
    /// end: a key contains the evidence it keys, so it keeps an improper
    /// terminator, without the literals no demand reads. A proper list's
    /// class is `list(elem)`. This differs from `convergence_class`, whose
    /// class erases elements and so collapses every improper list to the
    /// any-list: an addressed class keeps a real element, and a terminator
    /// travels with it.
    ///
    /// The class keeps the first cell apart only where it has a type of its
    /// own and neither it nor the cells carry an address variable, which
    /// stands for a different type at each address and so would not meet the
    /// cells' own.
    fn list_class(&mut self, head: Ty, elem: Ty, lists: &Ty) -> Ty {
        let head = if head != elem && (self.has_vars(&head) || self.has_vars(&elem)) {
            elem
        } else {
            head
        };
        let ends = self.list_terminator_type(lists);
        let empty_list = self.core.empty_list;
        let ends = if self.is_subtype(&ends, &empty_list) {
            empty_list
        } else {
            self.widen_literals(&ends)
        };
        if head == elem {
            return if ends == empty_list {
                self.list(elem)
            } else {
                self.possibly_empty_cons(elem, ends)
            };
        }
        self.intern(Descr::list_headed(head, elem, ends))
    }

    /// The collapse for an ignored slot that did not match the demanded shape:
    /// the addressed class, which stays resolvable, without the literals
    /// nothing read.
    ///
    /// A record nothing asks about keys as the map class,
    /// so two structs handed to a body that never reads them share one key.
    /// A record nested in freight structure keeps its fields: only a position
    /// demand reached and found unread collapses this way.
    fn convergence_collapse_ignored_leaf(&mut self, ty: &Ty, path: &[AddrStep], collapse: KeyCollapse) -> Ty {
        if self.descr(ty).sole_record().is_some() {
            return self.map_top();
        }
        let class = self.convergence_class_at(ty, path, ClassReach::Freight, collapse);
        self.widen_literals(&class)
    }

    pub fn union(&mut self, a: Ty, b: Ty) -> Ty {
        self.union_with_descr(a, b, |types| {
            let cx = types.ctx();
            cx.descr(&a).union(cx, cx.descr(&b))
        })
    }

    /// A tuple carving already built this union to compare its rectangles.
    /// Its owned descriptor is needed only if the typed operation misses.
    fn union_with_descr(&mut self, a: Ty, b: Ty, descr: impl FnOnce(&Self) -> Descr) -> Ty {
        if a == b {
            return self.unchanged(a);
        }
        if a == self.core.none {
            return b;
        }
        if b == self.core.none {
            return a;
        }
        let key = BinaryTypeOperation::union(a, b);
        self.binary_type_operation(key, |types| {
            let d = descr(types);
            if let Some(wider) = types.strictly_wider_tuple_operand(a, b, &d) {
                return wider;
            }
            let joined = types.intern(d);
            if joined == a || joined == b || !key.has_recursive_operand(types.ctx()) {
                return joined;
            }
            types.recursive_union_standing_operand(a, b).unwrap_or(joined)
        })
    }

    fn strictly_wider_tuple_operand(&self, a: Ty, b: Ty, union: &Descr) -> Option<Ty> {
        if union.tuples.len() < 2 {
            return None;
        }
        let cx = self.ctx();
        let left = cx.attrs(&a);
        let right = cx.attrs(&b);
        if !left.recursive() && !right.recursive() {
            return None;
        }
        if left.has_open_vars()
            || right.has_open_vars()
            || left.unsettled()
            || right.unsettled()
            || !cx.recursion.committing.is_empty()
        {
            return None;
        }
        if union.tuples == cx.descr(&a).tuples || union.tuples == cx.descr(&b).tuples {
            return None;
        }
        match (self.is_subtype(&a, &b), self.is_subtype(&b, &a)) {
            (true, false) => Some(b),
            (false, true) => Some(a),
            _ => None,
        }
    }

    /// The operand a recursive union answers with when one operand already
    /// holds the other.
    ///
    /// Joining a μ with a type it contains unfolds the μ one level and interns
    /// that unfolding under a new id: the same set, a different id. Every
    /// caller that asks "did the join grow?" compares ids, so it would see
    /// growth on every round. Answering with the standing operand keeps the id.
    ///
    /// Only a recursive operand is asked about. A non-recursive union keeps
    /// every alternative as written, even one another alternative subsumes:
    /// `closure(f, [&g/2]) | closure(f, [any])` is the set `closure(f, [any])`,
    /// but its narrower alternative is a case split transport compiles a call
    /// path for.
    ///
    /// This comparison applies to closed types. Substitution can change
    /// which values an open operand contains.
    ///
    /// The operands are asked about in id order, so two set-equal operands
    /// answer with the earlier id whichever way round the union was called.
    fn recursive_union_standing_operand(&self, a: Ty, b: Ty) -> Option<Ty> {
        if self.has_open_vars(&a) || self.has_open_vars(&b) {
            return None;
        }
        let (earlier, later) = (a.min(b), a.max(b));
        if self.is_subtype(&later, &earlier) {
            return Some(earlier);
        }
        if self.is_subtype(&earlier, &later) {
            return Some(later);
        }
        None
    }

    pub fn intersect(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b {
            return a;
        }
        if a == self.core.none || b == self.core.none {
            return self.core.none;
        }
        self.binary_type_operation(BinaryTypeOperation::Intersect(a, b), |types| {
            if types.is_subtype(&a, &b) {
                return a;
            }
            if types.is_subtype(&b, &a) {
                return b;
            }
            let left = types.descr(&a).clone();
            let right = types.descr(&b).clone();
            let d = intersect_descr(types, &left, &right);
            types.intern(d)
        })
    }

    pub fn difference(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b {
            return self.none();
        }
        if a == self.core.none {
            return self.core.none;
        }
        if b == self.core.none {
            return a;
        }
        self.binary_type_operation(BinaryTypeOperation::Difference(a, b), |types| {
            let d = types.descr(&a).diff(types.descr(&b));
            types.intern(d)
        })
    }

    pub fn projection_alternatives(&mut self, ty: Ty) -> Vec<Ty> {
        let Some(alternatives) = self.descr(&ty).projection_alternatives() else {
            return vec![ty];
        };
        alternatives
            .into_iter()
            .map(|alternative| self.intern(alternative))
            .collect()
    }

    /// The alternatives of `ty`, as a reader of `read` tells them apart: a
    /// cut that spans several of the parts read is one alternative for each
    /// way to miss it. `{k, v}` less `{:a, :x}`, read at both places, is the
    /// pairs whose `k` is not `:a` beside the pairs `{:a, v}` whose `v` is not
    /// `:x`. A cut that also spans a part not read says nothing about the
    /// parts that are, since a value may miss it there, so it stays whole.
    pub fn alternatives_read_at(&mut self, ty: Ty, read: &BTreeSet<Part>) -> Vec<Ty> {
        self.projection_alternatives(ty)
            .into_iter()
            .flat_map(|alternative| self.split_cuts(alternative, read))
            .collect()
    }

    fn split_cuts(&mut self, ty: Ty, read: &BTreeSet<Part>) -> Vec<Ty> {
        let Some(pieces) = self.split_first_cut(ty, read) else {
            return vec![ty];
        };
        let mut split = Vec::with_capacity(pieces.len());
        for piece in pieces {
            let piece = self.intern(piece);
            if !self.is_empty(&piece) {
                split.extend(self.split_cuts(piece, read));
            }
        }
        split
    }

    fn split_first_cut(&mut self, ty: Ty, read: &BTreeSet<Part>) -> Option<Vec<Descr>> {
        if self.has_vars(&ty) {
            return None;
        }
        if let Some((held, cuts)) = self.descr(&ty).cut_tuple() {
            let (held, cuts) = (held.clone(), cuts.to_vec());
            let (at, places) = cuts.iter().enumerate().find_map(|(at, cut)| {
                let places = self.cut_places(&held, cut)?;
                splits(places.iter().map(|place| Part::Place(*place)), read).then_some((at, places))
            })?;
            return Some(self.miss_each_place(held, cuts, at, &places));
        }
        let (held, cuts) = self.descr(&ty).cut_map()?;
        let (held, cuts) = (held.clone(), cuts.to_vec());
        let (at, keys) = cuts.iter().enumerate().find_map(|(at, cut)| {
            let keys = self.cut_keys(&held, cut)?;
            splits(keys.iter().cloned().map(Part::Key), read).then_some((at, keys))
        })?;
        Some(self.miss_each_key(held, cuts, at, &keys))
    }

    fn miss_each_place(
        &mut self,
        mut held: TupleSig,
        mut cuts: Vec<TupleSig>,
        at: usize,
        places: &[usize],
    ) -> Vec<Descr> {
        let cut = cuts.remove(at);
        let mut pieces = Vec::with_capacity(places.len());
        for &place in places {
            let (ours, theirs) = (held.elems[place], cut.elems[place]);
            let mut missed = held.clone();
            missed.elems[place] = self.difference(ours, theirs);
            pieces.push(Descr::of_tuple(missed, cuts.clone()));
            held.elems[place] = self.intersect(ours, theirs);
        }
        pieces
    }

    fn miss_each_key(&mut self, mut held: MapSig, mut cuts: Vec<MapSig>, at: usize, keys: &[MapKey]) -> Vec<Descr> {
        let cut = cuts.remove(at);
        let mut pieces = Vec::with_capacity(keys.len());
        for key in keys {
            let (ours, theirs) = (held.field_at(key), cut.field_at(key));
            let mut missed = held.clone();
            missed.fields.insert(key.clone(), self.field_less(ours, theirs));
            pieces.push(Descr::of_map(missed, cuts.clone()));
            let shared = MapField {
                ty: self.intersect(ours.ty, theirs.ty),
                optional: ours.optional && theirs.optional,
            };
            held.fields.insert(key.clone(), shared);
        }
        pieces
    }

    fn field_less(&mut self, ours: MapField, theirs: MapField) -> MapField {
        MapField {
            ty: self.difference(ours.ty, theirs.ty),
            optional: ours.optional && !theirs.optional,
        }
    }

    /// The functions a union of functions holds, one type each. Any other
    /// type, and a single function, is its own only member.
    pub fn callable_alternatives(&mut self, ty: Ty) -> Vec<Ty> {
        let Some(alternatives) = self.descr(&ty).callable_alternatives() else {
            return vec![ty];
        };
        alternatives
            .into_iter()
            .map(|alternative| self.intern(alternative))
            .collect()
    }

    pub fn is_empty(&self, a: &Ty) -> bool {
        *a == self.core.none
    }

    /// A call with an argument no value inhabits cannot happen: the call site
    /// is dead, answers the empty type and asks its callee for nothing.
    pub fn has_empty_argument(&self, args: &[Ty]) -> bool {
        args.iter().any(|arg| self.is_empty(arg))
    }

    pub fn is_subtype(&self, a: &Ty, b: &Ty) -> bool {
        if a == b {
            return true;
        }
        self.cached_comparison(ComparisonKey::Subtype(*a, *b), |types| {
            let cx = types.ctx();
            let left = types.descr(a);
            let right = types.descr(b);
            if let (Some(x), Some(y)) = (left.pure_tuple(), right.pure_tuple())
                && x.equal.is_empty()
                && y.equal.is_empty()
                && !cx.attrs(a).recursive()
                && !cx.attrs(b).recursive()
                && !cx.attrs(a).has_vars()
                && !cx.attrs(b).has_vars()
            {
                return x.elems.len() == y.elems.len()
                    && x.elems.iter().zip(&y.elems).all(|(l, r)| types.is_subtype(l, r));
            }
            left.is_subtype(cx, right)
        })
    }

    pub fn is_disjoint(&self, a: &Ty, b: &Ty) -> bool {
        if a == b {
            return self.is_empty(a);
        }
        let key = Self::symmetric_key(ComparisonKey::Disjoint, *a, *b);
        self.cached_comparison(key, |types| {
            let cx = types.ctx();
            types.descr(a).intersect(types.descr(b)).is_empty(cx)
        })
    }

    pub fn is_value_disjoint(&mut self, a: &Ty, b: &Ty) -> bool {
        let key = Self::symmetric_key(ComparisonKey::ValueDisjoint, *a, *b);
        if let Some(outcome) = self.comparisons.get_mut().hit(key) {
            return outcome.predicate();
        }
        let left = self.runtime_value_envelope(*a);
        let right = self.runtime_value_envelope(*b);
        let disjoint = self.descr(&left).intersect(self.descr(&right)).is_empty(self.ctx());
        self.comparisons
            .get_mut()
            .miss(key, ComparisonOutcome::Predicate(disjoint));
        disjoint
    }

    pub fn key_var_count(&self, key: &[Ty]) -> usize {
        key.iter().map(|t| self.descr(t).vars.finite_len().unwrap_or(0)).sum()
    }

    /// True when any argument in `key` is open ([`Types::has_open_vars`]). A
    /// key with no open argument names a real runtime dispatch shape; one with
    /// an open argument is an inference template, not a runtime fact.
    pub fn key_has_open_vars(&self, key: &[Ty]) -> bool {
        key.iter().any(|ty| self.has_open_vars(ty))
    }

    /// True when this type is a *value template* — a position whose runtime value
    /// has no concrete representation: a bare type variable, or a tuple one of
    /// whose fields is a bare type variable. Narrower than `has_vars`: a callable
    /// `(a)->a` or a `list(a)` is a representable value (a pointer / a list), so
    /// inner variables do not make the value itself a template. The cheap, sound,
    /// syntactic approximation of meaningful-variable groundness — the
    /// calculator's authority on "can this be a runtime value" (fz-hwn.23).
    pub fn is_value_template(&self, ty: &Ty) -> bool {
        let d = self.descr(ty);
        if pure_var_ids(d).is_some() {
            return true;
        }
        match d.pure_tuple() {
            Some(tuple) => tuple.elems.iter().any(|elem| pure_var_ids(self.descr(elem)).is_some()),
            None => false,
        }
    }

    /// True when any input position of `key` is a value template — the key names
    /// an activation that cannot become a runtime/backend executable because an
    /// argument would carry an unrepresentable bare-variable value.
    pub fn key_is_value_template(&self, key: &[Ty]) -> bool {
        key.iter().any(|ty| self.is_value_template(ty))
    }

    pub fn is_equivalent(&self, a: &Ty, b: &Ty) -> bool {
        if a == b {
            return true;
        }
        let key = Self::symmetric_key(ComparisonKey::Equivalent, *a, *b);
        self.cached_comparison(key, |types| types.is_subtype(a, b) && types.is_subtype(b, a))
    }

    pub fn opaque_singleton(&self, a: &Ty) -> Option<String> {
        self.descr(a).as_opaque_singleton()
    }

    pub fn builtin_opaque_singleton(&self, a: &Ty) -> Option<BuiltinOpaque> {
        self.descr(a).as_builtin_opaque_singleton()
    }

    /// Classifies the resolved protocol-domain markers carried by a contract.
    ///
    /// The obligation identity is the resolved protocol-domain opaque marker
    /// tag (`protocol::<Name>.t`) wrapped as [`ProtocolDomainObligation`].
    /// This walks explicit positive markers in the hard `Ty` surface plus the
    /// contract-bound sidecar; negative descriptor clauses and cofinite
    /// complements describe excluded values, not obligations. It deliberately
    /// does not read source references or protocol implementation registries.
    pub fn protocol_domain_obligations(
        &self,
        roots: impl IntoIterator<Item = Ty>,
        bounds: &BTreeMap<TypeVarId, Ty>,
    ) -> BTreeSet<ProtocolDomainObligation> {
        let mut obligations = BTreeSet::new();
        let mut seen = HashSet::default();
        for root in roots {
            self.collect_protocol_domain_obligations(root, &mut seen, &mut obligations);
        }
        for bound in bounds.values().copied() {
            self.collect_protocol_domain_obligations(bound, &mut seen, &mut obligations);
        }
        obligations
    }

    /// The modules the types reachable from `roots` name under `__struct__`,
    /// to admit or to exclude.
    /// Whether one declares a struct is the world's to say.
    pub fn struct_modules(&self, roots: impl IntoIterator<Item = Ty>) -> BTreeSet<ModuleName> {
        let mut modules = BTreeSet::new();
        self.reachable_from(roots, |ty| {
            let records = self.descr(&ty).maps.iter().flat_map(|conj| conj.sigs());
            let fields = records.filter_map(|sig| sig.fields.get(&struct_module_key()));
            modules.extend(fields.flat_map(|module| atom_modules(self.descr(&module.ty))));
        });
        modules
    }

    fn collect_protocol_domain_obligations(
        &self,
        ty: Ty,
        seen: &mut HashSet<Ty>,
        obligations: &mut BTreeSet<ProtocolDomainObligation>,
    ) {
        if !seen.insert(ty) {
            return;
        }
        let descr = self.descr(&ty);
        if let Some(tags) = descr.opaques.finite_elems() {
            obligations.extend(tags.filter_map(|tag| match tag {
                OpaqueTag::ProtocolDomain(protocol) => Some(ProtocolDomainObligation::from_protocol(protocol)),
                OpaqueTag::Builtin(_) | OpaqueTag::ProtocolTarget(_) => None,
            }));
        }
        for conj in &descr.tuples {
            for sig in &conj.pos {
                for elem in &sig.elems {
                    self.collect_protocol_domain_obligations(*elem, seen, obligations);
                }
            }
        }
        for conj in &descr.lists {
            for sig in &conj.pos {
                if let Some(cons) = sig.cons {
                    self.collect_protocol_domain_obligations(cons.elem(), seen, obligations);
                    self.collect_protocol_domain_obligations(cons.last(), seen, obligations);
                }
            }
        }
        for conj in &descr.resources {
            for sig in &conj.pos {
                self.collect_protocol_domain_obligations(sig.payload, seen, obligations);
            }
        }
        for conj in &descr.funcs {
            for sig in &conj.pos {
                for arg in &sig.args {
                    self.collect_protocol_domain_obligations(*arg, seen, obligations);
                }
                self.collect_protocol_domain_obligations(sig.ret, seen, obligations);
                if let Some(lit) = &sig.lit {
                    for capture in &lit.captures {
                        self.collect_protocol_domain_obligations(*capture, seen, obligations);
                    }
                }
            }
        }
        for conj in &descr.maps {
            for sig in &conj.pos {
                for child in sig.child_tys() {
                    self.collect_protocol_domain_obligations(child, seen, obligations);
                }
            }
        }
    }

    /// Whether two types carry the same brand slot. Their union is then exact
    /// on the brand axis; across two slots it is a hull, `Meters(int) | utf8`
    /// widening to "int or binary, any brand".
    pub fn brands_agree(&self, a: &Ty, b: &Ty) -> bool {
        self.descr(a).brands == self.descr(b).brands
    }

    #[cfg(test)]
    pub fn brand_singleton(&self, a: &Ty) -> Option<String> {
        self.descr(a).as_brand_singleton().map(String::from)
    }

    pub fn is_singleton_lit(&self, a: &Ty) -> bool {
        self.descr(a).is_singleton_literal()
    }

    /// Always `None`: the lattice holds no numeric singletons. Constants
    /// ride the lowering as values (`LoweredMapKey`, dispatch consts).
    pub fn as_int_singleton(&self, _a: &Ty) -> Option<i64> {
        None
    }

    /// See `as_int_singleton`.
    pub fn as_float_singleton(&self, _a: &Ty) -> Option<f64> {
        None
    }

    pub fn as_atom_singleton(&self, a: &Ty) -> Option<String> {
        self.descr(a).as_atom_singleton().map(String::from)
    }

    pub fn runtime_type_predicate(&self, a: &Ty) -> RuntimeTypePredicate {
        self.runtime_type_predicate_along(a, &mut Vec::new())
    }

    /// The test for `a`, reached through the recursive members on `entered`.
    /// A member met again is a back edge, and a finite test reads it by its
    /// shapes alone: the coarse reading every consumer already takes as
    /// admitting whatever lies below it.
    fn runtime_type_predicate_along(&self, a: &Ty, entered: &mut Vec<Ty>) -> RuntimeTypePredicate {
        let member = self.is_recursive_member(a);
        let reading = if member && entered.contains(a) {
            Reading::Shapes
        } else {
            Reading::Below
        };
        if member && reading == Reading::Below {
            entered.push(*a);
        }
        let predicate = self.runtime_type_predicate_reading(a, reading, entered);
        if member && reading == Reading::Below {
            entered.pop();
        }
        predicate
    }

    fn runtime_type_predicate_reading(&self, a: &Ty, reading: Reading, entered: &mut Vec<Ty>) -> RuntimeTypePredicate {
        let descr = self.descr(a);
        // A complement of a concrete shape can retain both untouched
        // universes from `any`. These axes do not admit values of a shape
        // that the concrete axes excluded.
        let ambient = descr.opaques.is_any() && descr.vars.is_any() && !descr.looks_full();
        let widen_opaques = runtime_type_predicate_widens_non_structs(descr);
        let widen_non_structs = !ambient && widen_opaques;
        let (plain_maps, tagged_structs) = runtime_type_predicate_map_modules(self.ctx(), descr);
        let named_structs = runtime_type_predicate_named_structs(descr, tagged_structs);
        RuntimeTypePredicate {
            ints: widen_non_structs || descr.basic.contains_all(BasicBits::INT) || holds_c_pointer(descr),
            floats: widen_non_structs || descr.basic.contains_all(BasicBits::FLOAT),
            atoms: if widen_non_structs {
                FiniteSet::any()
            } else {
                descr.atoms.clone()
            },
            lists: if widen_non_structs {
                ListShapes::any()
            } else if reading == Reading::Shapes && !descr.lists.is_empty() {
                ListShapes::shape_only(runtime_type_predicate_list_shapes(descr))
            } else {
                self.runtime_type_predicate_lists(descr, entered)
            },
            tuples: if widen_non_structs {
                TupleShapes::any()
            } else if reading == Reading::Shapes && !descr.tuples.is_empty() {
                TupleShapes::arity_only(runtime_type_predicate_tuple_arities(self.ctx(), descr))
            } else {
                self.runtime_type_predicate_tuples(descr, entered)
            },
            named_structs,
            // A struct with no name is a tuple, so the unnamed structs pass
            // exactly where every tuple does.
            allow_other_structs: dnf::is_dnf_top(&descr.tuples),
            maps: widen_non_structs || plain_maps,
            bitstrings: if widen_non_structs {
                BitstringAlignment::ANY
            } else {
                BitstringAlignment {
                    whole_bytes: descr.basic.contains_all(BasicBits::BINARY),
                    partial_byte: descr.basic.contains_all(BasicBits::BITSTRING_NO_BINARY),
                }
            },
            callables: if widen_non_structs {
                CallableShapes::any()
            } else if reading == Reading::Shapes && !descr.funcs.is_empty() {
                CallableShapes::of_arities(callable_arities(&descr.funcs, self.core.none, self.core.any))
            } else {
                self.runtime_type_predicate_callables(descr, entered)
            },
            resources: widen_non_structs || !descr.resources.is_empty(),
            opaques: if widen_opaques {
                FiniteSet::any()
            } else {
                runtime_type_predicate_opaques(descr)
            },
        }
    }

    /// The one arity every tuple of `a` has, when the tuple axis of its
    /// runtime predicate names exactly one. Other axes are not consulted.
    pub(crate) fn single_tuple_arity(&self, a: &Ty) -> Option<usize> {
        let descr = self.descr(a);
        if runtime_type_predicate_widens_non_structs(descr) {
            return None;
        }
        let mut single = None;
        for clause in &descr.tuples {
            match tuple_clause_arities(clause) {
                TupleClauseArities::Nothing => {}
                TupleClauseArities::Every => return None,
                TupleClauseArities::One(arity) if single.is_none_or(|seen| seen == arity) => {
                    single = Some(arity);
                }
                TupleClauseArities::One(_) => return None,
            }
        }
        single
    }

    /// The arity of `a` when every value of `a` is a tuple of that one arity
    /// and nothing else, read from the same axes `runtime_type_predicate`
    /// projects without projecting the positions, heads and captures.
    pub fn exact_tuple_arity(&self, a: &Ty) -> Option<usize> {
        let arity = self.single_tuple_arity(a)?;
        let descr = self.descr(a);
        let (plain_maps, tagged_structs) = runtime_type_predicate_map_modules(self.ctx(), descr);
        let only_tuples = !descr.basic.contains_all(BasicBits::INT)
            && !descr.basic.contains_all(BasicBits::FLOAT)
            && descr.basic.intersect(BasicBits::BITSTRING).is_empty()
            && descr.atoms.is_none()
            && runtime_type_predicate_list_shapes(descr).is_none()
            && runtime_type_predicate_named_structs(descr, tagged_structs).is_none()
            && !plain_maps
            && descr.funcs.is_empty()
            && descr.resources.is_empty()
            && runtime_type_predicate_opaques(descr).is_none();
        only_tuples.then_some(arity)
    }

    /// The lane form of a union whose members tell themselves apart by one
    /// atom: tuples whose first field is a literal atom, and bare atoms. A
    /// union qualifies when every member is one of those, no two members share
    /// a tag, and the members come in at least two shapes (a bare atom is a
    /// shape of its own; one tuple size alone is [`Self::exact_tuple_arity`]'s).
    /// Nothing else may be in the type. How many lanes fit is the transport's
    /// question, the same budget a tuple's fields meet.
    ///
    /// A union that holds itself, such as a tree whose nodes hold nodes, has
    /// no lane form: its lanes would nest a copy of themselves in every field
    /// that holds the union, so a call would pass a subtree as loose words.
    /// It travels as one reference to the tuple already built.
    ///
    /// The form is positional: lane 0 holds the tag (the atom itself for a bare
    /// atom) and lane `i` the `i`th field of whichever member is held. A lane's
    /// type is the join over the members that carry that field; a member with
    /// no such field leaves a filler there, which no reader looks at without
    /// the tag first.
    pub fn lane_union(&mut self, a: &Ty) -> Option<Rc<LaneUnion>> {
        if let Some(known) = self.lane_unions.get(a) {
            return known.clone();
        }
        let union = self.compute_lane_union(a).map(Rc::new);
        self.lane_unions.insert(*a, union.clone());
        union
    }

    fn compute_lane_union(&mut self, a: &Ty) -> Option<LaneUnion> {
        if self.exact_tuple_arity(a).is_some() || self.is_recursive_member(a) || !self.holds_only_tuples_and_atoms(a) {
            return None;
        }
        let members = self.tagged_members(a)?;
        let shapes: BTreeSet<usize> = members.iter().map(|(variant, _)| variant.arity).collect();
        if shapes.len() < 2 {
            return None;
        }
        let width = members.iter().map(|(_, fields)| fields.len()).max()?;
        let mut lanes = vec![self.none(); width];
        for (_, fields) in &members {
            for (lane, &field) in lanes.iter_mut().zip(fields) {
                *lane = self.union(*lane, field);
            }
        }
        let mut variants: Vec<LaneVariant> = members.into_iter().map(|(variant, _)| variant).collect();
        variants.sort_by(|left, right| left.tag.cmp(&right.tag));
        Some(LaneUnion {
            variants: variants.into(),
            fields: lanes.into(),
        })
    }

    /// Whether every value of `a` is a tuple or an atom.
    fn holds_only_tuples_and_atoms(&self, a: &Ty) -> bool {
        let descr = self.descr(a);
        let (plain_maps, tagged_structs) = runtime_type_predicate_map_modules(self.ctx(), descr);
        !runtime_type_predicate_widens_non_structs(descr)
            && !holds_c_pointer(descr)
            && !descr.basic.contains_all(BasicBits::INT)
            && !descr.basic.contains_all(BasicBits::FLOAT)
            && descr.basic.intersect(BasicBits::BITSTRING).is_empty()
            && runtime_type_predicate_list_shapes(descr).is_none()
            && runtime_type_predicate_named_structs(descr, tagged_structs).is_none()
            && !plain_maps
            && descr.funcs.is_empty()
            && descr.resources.is_empty()
            && runtime_type_predicate_opaques(descr).is_none()
            && descr.maps.is_empty()
            && descr.lists.is_empty()
    }

    /// Each member of a union of tagged tuples and bare atoms, with the fields
    /// it puts in the lanes (a bare atom puts itself in lane 0); `None` when a
    /// member is no such thing or two members share a tag.
    fn tagged_members(&mut self, a: &Ty) -> Option<Vec<(LaneVariant, Vec<Ty>)>> {
        let descr = self.descr(a);
        let bare = descr.atom_literals()?;
        let mut tuples = Vec::with_capacity(descr.tuples.len());
        for clause in &descr.tuples {
            let [sig] = clause.pos.as_slice() else {
                return None;
            };
            // A subtracted signature of another arity removes nothing from a
            // tuple of this one.
            if !sig.equal.is_empty() || clause.neg.iter().any(|neg| neg.elems.len() == sig.elems.len()) {
                return None;
            }
            tuples.push(sig.elems.clone());
        }
        let mut members = Vec::with_capacity(tuples.len() + bare.len());
        for fields in tuples {
            let tag = self.literal_atom(*fields.first()?)?;
            let arity = fields.len();
            members.push((LaneVariant { tag, arity }, fields));
        }
        for tag in bare {
            let lane = self.atom_lit(&tag);
            members.push((LaneVariant { tag, arity: 0 }, vec![lane]));
        }
        let tags: BTreeSet<&str> = members.iter().map(|(variant, _)| variant.tag.as_str()).collect();
        (tags.len() == members.len()).then_some(members)
    }

    /// The one atom every value of `ty` is, if it is exactly one atom.
    fn literal_atom(&mut self, ty: Ty) -> Option<String> {
        let [name] = self.atom_literals(&ty).try_into().ok()?;
        let lit = self.atom_lit(&name);
        self.is_subtype(&ty, &lit).then_some(name)
    }

    /// The list axis a runtime test can put to a value.
    ///
    /// One cell question per list CLAUSE that admits a cons cell -- its first
    /// cell's own type, which is the cell the test reads, and its tail where
    /// the clause names the tail exactly -- because a
    /// clause is the unit the lattice keeps correlated -- the same reason
    /// [`Self::runtime_type_predicate_tuples`] keeps one shape per clause.
    ///
    /// A clause is head-projectable when it is the axis TOP, which admits every
    /// head, or when it is exactly one positive signature with nothing
    /// subtracted and that signature names an element type. Several positive
    /// signatures are an INTERSECTION of list types and negations are a
    /// DIFFERENCE; neither is one element type, and inventing one would claim
    /// a precision the emitted test could not honour. Those
    /// degrade the whole axis to the shape-only reading, which is what every
    /// clause answered before fz-kdt.107 step 3.
    ///
    /// A shape set with no `NonEmpty` puts no head question at all: `[]` is a
    /// single value and there is no cons cell to read.
    fn runtime_type_predicate_lists(&self, descr: &Descr, entered: &mut Vec<Ty>) -> ListShapes {
        let shapes = runtime_type_predicate_list_shapes(descr);
        if !shapes.contains(&ListShape::NonEmpty) {
            return ListShapes::exact(shapes, Vec::new());
        }
        let mut cells = Vec::with_capacity(descr.lists.len());
        for clause in &descr.lists {
            if clause.is_top() {
                // The axis top is written as the clause with no factors
                // (`types::axis`), so this clause is `[any]` and its head
                // question is the one every value passes.
                cells.push(ConsQuestion::head_only(RuntimeTypePredicate::any()));
                continue;
            }
            if clause.pos.len() != 1 || !clause.neg.is_empty() {
                return ListShapes::shape_only(shapes);
            }
            let Some(cons) = clause.pos[0].cons else {
                // `[]` exactly: the clause admits no cons cell, so it puts no
                // head question and the other clauses' heads still stand.
                continue;
            };
            cells.push(ConsQuestion {
                head: self.runtime_type_predicate_along(&cons.head(), entered),
                tail: cons
                    .tail()
                    .map(|tail| self.runtime_type_predicate_along(&tail, entered)),
            });
        }
        if cells.is_empty() {
            // Every clause admits a cons cell that no element type describes,
            // so there is nothing to ask it. "Any cons cell" is the shape-only
            // reading, and calling it exact would let it claim to CONTAIN
            // sharper axes it does not.
            return ListShapes::shape_only(shapes);
        }
        ListShapes::exact(shapes, cells)
    }

    /// The tuple axis a runtime test can put to a value.
    ///
    /// One shape per tuple CLAUSE, each carrying its positions' own
    /// predicates, because a clause is the unit the lattice keeps correlated:
    /// `{:cont, int} | {:halt, atom}` is two clauses, and joining them
    /// position-wise would admit `{:cont, atom}`, which neither names
    /// (fz-kdt.126).
    ///
    /// A clause is shapeable only when it is exactly one positive signature
    /// with independent fields and nothing subtracted. Several positive
    /// signatures, negations and sibling equalities degrade the whole axis to
    /// the arity-only reading.
    fn runtime_type_predicate_tuples(&self, descr: &Descr, entered: &mut Vec<Ty>) -> TupleShapes {
        let mut shapes = Vec::with_capacity(descr.tuples.len());
        for clause in &descr.tuples {
            if clause.pos.len() != 1 || !clause.neg.is_empty() || !clause.pos[0].equal.is_empty() {
                return TupleShapes::arity_only(runtime_type_predicate_tuple_arities(self.ctx(), descr));
            }
            shapes.push(
                clause.pos[0]
                    .elems
                    .iter()
                    .map(|elem| self.runtime_type_predicate_along(elem, entered))
                    .collect::<Vec<_>>(),
            );
        }
        TupleShapes::exact(shapes)
    }

    /// The callable axis a runtime test can put to a value.
    ///
    /// One shape per closure-literal CLAUSE, each carrying its captures' own
    /// predicates, because a clause is the unit the lattice keeps correlated
    /// -- the same reason [`Self::runtime_type_predicate_tuples`] keeps one
    /// shape per clause. A construction wrapper stamps exactly one such shape
    /// onto every value it mints (fz-kdt.127), which is what makes the capture
    /// positions answerable without ever loading a capture.
    ///
    /// An interned callable clause pins exactly one literal. Equal-target
    /// literals merge at the type boundary; different targets make the clause
    /// empty and the boundary drops it. `callable_identity_literal` refuses
    /// clauses that name no literal or name an anonymous literal.
    fn runtime_type_predicate_callables(&self, descr: &Descr, entered: &mut Vec<Ty>) -> CallableShapes {
        let mut shapes = Vec::with_capacity(descr.funcs.len());
        for clause in &descr.funcs {
            let Some(lit) = callable_identity_literal(clause) else {
                return CallableShapes::of_arities(callable_arities(&descr.funcs, self.core.none, self.core.any));
            };
            shapes.push(CallableShape {
                target: lit
                    .fn_id
                    .expect("callable_identity_literal accepted an anonymous literal"),
                captures: lit
                    .captures
                    .iter()
                    .map(|capture| self.runtime_type_predicate_along(capture, entered))
                    .collect(),
            });
        }
        CallableShapes::exact(shapes)
    }

    pub fn atom_literals(&self, a: &Ty) -> Vec<String> {
        self.descr(a).atom_literals().unwrap_or_default()
    }

    pub fn arrow_join_return(&mut self, a: &Ty) -> Ty {
        let d = {
            let cx = self.ctx();
            arrow_join_return(cx, cx.descr(a))
        };
        self.intern(d)
    }

    #[cfg(test)]
    pub fn tuple_lit_elems(&self, a: &Ty) -> Option<Vec<Ty>> {
        tuple_lit_elems(self.ctx(), self.descr(a))
    }

    /// Whether `a` lies inside one of the interned constants, read straight
    /// from the two stored descriptors.
    fn within_constant(&self, a: &Ty, constant: Ty) -> bool {
        self.descr(a).is_subtype(self.ctx(), self.descr(&constant))
    }

    pub fn is_integer(&self, a: &Ty) -> bool {
        self.within_constant(a, self.core.int)
    }

    pub fn is_floating(&self, a: &Ty) -> bool {
        self.within_constant(a, self.core.float)
    }

    pub fn is_nil(&self, a: &Ty) -> bool {
        self.within_constant(a, self.core.nil)
    }

    #[cfg(test)]
    pub fn is_bool(&self, a: &Ty) -> bool {
        self.within_constant(a, self.core.bool_t)
    }

    pub fn is_atom_type(&self, a: &Ty) -> bool {
        self.within_constant(a, self.core.atom)
    }

    /// True when `a` mentions a type variable anywhere, including the arrow
    /// variables of a closure literal. This is the syntactic question substitution
    /// and addressing ask: is there a variable here to rewrite?
    pub fn has_vars(&self, a: &Ty) -> bool {
        self.ctx().attrs(a).has_vars()
    }

    /// True when `a` mentions a type variable that evidence still has to solve.
    /// The arrow of a closure literal is its own binder: its argument and
    /// result variables stand for whatever the closure is called with, which a
    /// closure carried as a value (a list element, a tuple field, a capture)
    /// never has to settle to be a runtime shape. Variables a closure
    /// captures, and every variable outside a closure literal's arrow, are open.
    pub fn has_open_vars(&self, a: &Ty) -> bool {
        self.ctx().attrs(a).has_open_vars()
    }

    /// True when every value of `a` is a callable and nothing else. A callable
    /// column is the one place a closure's own arrow is the thing a contract
    /// refines, so its binder variables are open there.
    pub fn is_pure_callable(&self, a: &Ty) -> bool {
        self.descr(a).is_pure_callable()
    }

    /// The actual and expected arities when both types consist entirely of
    /// functions and share no possible arity. Arrow variables can describe
    /// the types of arguments or results, but cannot change the arity.
    pub fn disjoint_callable_arities(
        &self,
        actual: &Ty,
        expected: &Ty,
    ) -> Option<(FiniteSet<usize>, FiniteSet<usize>)> {
        if !self.is_pure_callable(actual) || !self.is_pure_callable(expected) {
            return None;
        }
        let actual = callable_arities(&self.descr(actual).funcs, self.core.none, self.core.any);
        let expected = callable_arities(&self.descr(expected).funcs, self.core.none, self.core.any);
        (!actual.overlaps(&expected)).then_some((actual, expected))
    }

    /// True when some value of `a` is known not to be a callable. A type
    /// variable is not known to be anything, so it does not count.
    pub fn admits_non_callable(&self, a: &Ty) -> bool {
        self.descr(a).admits_non_callable()
    }

    /// Every free type-var id reachable from `a`, structural children
    /// included. The identity of the vars, not merely their presence: two
    /// types that mention DIFFERENT vars describe different families however
    /// their denotations compare.
    pub fn free_var_ids(&self, a: &Ty) -> BTreeSet<TypeVarId> {
        let mut ids = BTreeSet::new();
        self.reachable(*a, |ty| ids.extend(self.descr(&ty).vars.values.iter().copied()));
        ids
    }

    /// Every closure-literal arrow reachable from `a`, as
    /// `(fn_id, captures, args, ret)`, sorted and deduped. The brand is `None`
    /// for an anonymous literal, which is one shape like any other: two rows
    /// whose literals differ only in brand are NOT the same shape.
    ///
    /// `args` and `ret` are in here because subtyping leaves them out:
    /// `emptiness::func_clause_empty` decides a negative closure-literal
    /// arrow's `P \ N` from `fn_id` and `captures` alone. This is the
    /// signature evidence that judgement discards.
    ///
    /// The walk is STRUCTURAL, mirroring [`free_var_ids`](Self::free_var_ids):
    /// the same blind spot reaches a lambda wrapped in a tuple, a list, a
    /// resource payload, a map field or another arrow's signature exactly as it
    /// reaches a bare one, so the evidence has to be collected from the same
    /// places. A top-level-only walk would let `{:tag, fn}` rows that differ
    /// only in the nested arrow's signature absorb each other.
    pub fn lit_arrow_shapes(&self, a: &Ty) -> Vec<LitArrowShape> {
        let mut shapes = Vec::new();
        self.reachable(*a, |ty| {
            let literals = self.descr(&ty).funcs.iter().flat_map(|conj| conj.sigs());
            for (sig, lit) in literals.filter_map(|sig| sig.lit.as_ref().map(|lit| (sig, lit))) {
                shapes.push((lit.fn_id, lit.captures.clone(), sig.args.clone(), sig.ret));
            }
        });
        shapes.sort();
        shapes.dedup();
        shapes
    }

    /// Whether one column can absorb another while retaining its compilation evidence.
    /// The covered values must be subtypes, the free variables must agree, and every
    /// literal signature the caller supplied must still be available. Those sets
    /// alone cannot tell which field carried which signature. For inputs containing
    /// arrows, the same containment walk also checks their positions, reading each
    /// complete signature as a separate predicate. A union can then accept multiple
    /// signatures without allowing their positions in a tuple to be exchanged.
    pub fn row_column_dominates(&self, sub: &Ty, dom: &Ty) -> bool {
        if sub == dom {
            return true;
        }
        self.cached_comparison(ComparisonKey::RowColumnDominates(*sub, *dom), |types| {
            if !types.is_subtype(sub, dom) {
                return false;
            }
            let cx = types.ctx();
            let (left, right) = (cx.attrs(sub), cx.attrs(dom));
            if (left.has_vars() || right.has_vars()) && types.free_var_ids(sub) != types.free_var_ids(dom) {
                return false;
            }
            if !(left.has_arrow_signature() || right.has_arrow_signature()) {
                return true;
            }
            if left.mentions_closure_literal() {
                let available = types.lit_arrow_shapes(dom);
                if !types
                    .lit_arrow_shapes(sub)
                    .iter()
                    .all(|shape| available.contains(shape))
                {
                    return false;
                }
            }
            types.descr(sub).is_subtype(
                TyCtx {
                    exact_arrow_evidence: true,
                    ..cx
                },
                types.descr(dom),
            )
        })
    }

    /// The row-level lift of [`Types::row_column_dominates`]: same arity, and
    /// every column of `sub` dominated by the column beside it in `dom`.
    ///
    /// Not memoized -- the columns underneath it are, and a row pair is a
    /// larger, sparser key than the column pairs it decomposes into.
    pub fn row_dominates(&self, sub: &[Ty], dom: &[Ty]) -> bool {
        sub.len() == dom.len()
            && sub
                .iter()
                .zip(dom)
                .all(|(sub, dom)| self.row_column_dominates(sub, dom))
    }

    /// Fuse a narrow row into a wide row at one list coordinate. Every other
    /// narrow coordinate is covered by the wide row. The differing coordinate
    /// can fuse if allowing `[]` makes one type cover the other. With identical
    /// siblings and the same passed-value evidence, it can also fuse lists
    /// with matching element and terminator types.
    /// The fused coordinate is always the union of the original types.
    pub fn fuse_list_rows(&mut self, narrow: &[Ty], wide: &[Ty], same_entry: bool) -> Option<Vec<Ty>> {
        if narrow.len() != wide.len() {
            return None;
        }
        let mut differing =
            (0..narrow.len()).filter(|&column| !self.row_column_dominates(&narrow[column], &wide[column]));
        let column = differing.next()?;
        if differing.next().is_some() {
            return None;
        }
        let (narrow_ty, wide_ty) = (narrow[column], wide[column]);
        let cx = self.ctx();
        if cx.attrs(&narrow_ty).has_arrow_signature()
            || cx.attrs(&wide_ty).has_arrow_signature()
            || self.free_var_ids(&narrow_ty) != self.free_var_ids(&wide_ty)
        {
            return None;
        }
        let same_siblings = narrow[..column] == wide[..column] && narrow[column + 1..] == wide[column + 1..];
        if !(same_entry && same_siblings && self.list_projections_match(narrow_ty, wide_ty)) {
            let narrow_open = self.with_empty_lists(narrow_ty);
            let wide_open = self.with_empty_lists(wide_ty);
            if !(self.is_subtype(&narrow_ty, &wide_open) || self.is_subtype(&wide_ty, &narrow_open)) {
                return None;
            }
        }
        let mut fused = wide.to_vec();
        fused[column] = self.union(narrow_ty, wide_ty);
        Some(fused)
    }

    fn list_projections_match(&mut self, left: Ty, right: Ty) -> bool {
        self.descr(&left).is_pure_list_family()
            && self.descr(&right).is_pure_list_family()
            && self.list_element_type(&left) == self.list_element_type(&right)
            && self.list_terminator_type(&left) == self.list_terminator_type(&right)
    }

    /// Admit `[]` to pure list families at the root or through positive tuple
    /// coordinates. The nonempty lists and tuple exclusions keep their
    /// original alternatives. Recursive members and types containing variables
    /// are returned unchanged, and so is a type with no list anywhere, which
    /// its attributes say without a walk. Each handle is widened once,
    /// however many coordinates share it.
    pub fn with_empty_lists(&mut self, ty: Ty) -> Ty {
        if self.ctx().attrs(&ty).path_free() {
            return ty;
        }
        self.with_empty_lists_sharing(ty, &mut TyMemo::default())
    }

    fn with_empty_lists_sharing(&mut self, ty: Ty, widened: &mut TyMemo<Ty>) -> Ty {
        if let Some(answer) = widened.get(&ty) {
            return answer;
        }
        let answer = self.with_empty_lists_of(ty, widened);
        widened.remember(ty, answer);
        answer
    }

    fn with_empty_lists_of(&mut self, ty: Ty, widened: &mut TyMemo<Ty>) -> Ty {
        if self.ctx().attrs(&ty).path_free() || self.is_recursive_member(&ty) || self.has_vars(&ty) {
            return ty;
        }
        let descr = self.descr(&ty);
        if descr.is_pure_list_family() {
            return self.union(ty, self.core.empty_list);
        }
        if descr.tuples.is_empty() {
            return ty;
        }
        let mut descr = descr.clone();
        for conjunction in &mut descr.tuples {
            for signature in &mut conjunction.pos {
                for elem in signature.elems.iter_mut() {
                    *elem = self.with_empty_lists_sharing(*elem, widened);
                }
            }
        }
        self.intern(descr)
    }

    pub fn runtime_envelope(&mut self, ty: Ty) -> Ty {
        runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::Projection,
            &Sigma::default(),
        )
    }

    fn runtime_value_envelope(&mut self, ty: Ty) -> Ty {
        runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::ValueEquality,
            &Sigma::default(),
        )
    }

    /// A clause's domain over every instantiation of its free type variables:
    /// the union of the type at each instantiation. A free variable is `any`
    /// where it occurs covariantly and `none` under an arrow's parameter, since
    /// the union over every instantiation of `(t) -> nil` is `(none) -> nil`,
    /// the arrow every instantiation's callable fits. Polarity flips under
    /// negations, at every depth through tuples, lists, resources, maps and
    /// arrows.
    ///
    /// A variable with a closed bound in `closed` reads as that bound where it
    /// occurs covariantly.
    pub fn clause_domain_envelope(&mut self, ty: Ty, closed: &Sigma<Ty>) -> Ty {
        runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::ClauseDomain,
            closed,
        )
    }

    /// The static surface from which a runtime test and its projections are
    /// built.
    ///
    /// A plain map keeps recursively enveloped fields because pattern planning
    /// projects and binds those fields statically, even though the emitted
    /// `RuntimeTypePredicate::maps` question itself observes only map kind. A
    /// named struct instead keeps its schema tag and clears positive fields:
    /// its runtime question observes schema identity, while its field/storage
    /// views come from the settled schema and lowered struct operation.
    ///
    /// On the callable axis that is the value's CONSTRUCTION: a closure
    /// value's heap word at `+8` names the construction it was minted from,
    /// and a construction is a function together with the capture types it
    /// closed over, because a construction wrapper is one function at one
    /// capture layout. So the literal `fn_id`s and their captures survive
    /// here, each capture enveloped by this same reading, and the arrow the
    /// literal was typed at is erased -- no value carries it.
    ///
    /// A capture keeps its type but not its literals: `:false` and `:true`
    /// are one capture layout, so a construction closed over either is one
    /// construction here. This is the widening an activation key applies to a
    /// callable it keeps, so a test never asks a capture literal that no key
    /// separates on.
    ///
    /// AT EVERY DEPTH (fz-kdt.119). A tuple position holding a closure is read
    /// by the same one comparison as a top-level one, so `{:tag, #66(int)}`
    /// and `{:tag, #66(float)}` are two observables here exactly as `#66(int)`
    /// and `#66(float)` are, and `{:tag, #66}` and `{:tag, #68}` are two.
    /// Widening a nested callable to `fun_top` instead would reproduce
    /// fz-kdt.125's defect one tuple deep, and leave a depth-0/depth-1 seam
    /// nothing in the runtime justifies.
    pub fn runtime_type_test_envelope(&mut self, ty: Ty) -> Ty {
        runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::Predicate,
            &Sigma::default(),
        )
    }

    /// What a run-time test for `ty` asks. It is the question a plan asks with
    /// [`Self::runtime_type_test_envelope`], read without making that type: a
    /// plan compares the types it tests, and a question asked once does not.
    pub fn runtime_type_question(&mut self, ty: Ty) -> RuntimeTypePredicate {
        let observable = runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::Question,
            &Sigma::default(),
        );
        self.runtime_type_predicate(&observable)
    }

    /// The values `ty` holds, told apart by everything a value carries: two
    /// types that differ only in a closure's arrow read the same.
    pub fn held_values(&mut self, ty: Ty) -> Ty {
        runtime_envelope(
            self,
            ty,
            RuntimeEnvelopePolarity::Positive,
            RuntimeEnvelopePurpose::Held,
            &Sigma::default(),
        )
    }

    pub fn instantiate(&mut self, a: &Ty, sigma: &Sigma<Ty>) -> Ty {
        if sigma.is_empty() || !self.has_vars(a) {
            return self.unchanged(*a);
        }
        self.map_type(
            || recursive::Mapper::Instantiate(sigma.clone()),
            *a,
            |t| {
                let d = instantiate(t, *a, sigma);
                t.intern(d)
            },
        )
        .0
    }

    /// UNIFY `pattern` against `witness`: the two describe the SAME thing, so
    /// every aligned position binds and no polarity applies. This is template
    /// instantiation (a callable clause specialized by a concrete surface), not
    /// constraint solving -- see `Types::collect_constraint_subst` for that.
    pub fn collect_instantiation_subst(&mut self, pattern: &Ty, witness: &Ty, sigma: &mut Sigma<Ty>) {
        let mut walk = SubstWalk::new(BindingSide::Unify, sigma);
        walk.collect(self, *pattern, *witness, BindingSide::Unify);
    }

    /// SOLVE the constraint `witness ⊆ σ(pattern)`, collecting the bindings on
    /// ONE side of it. `side` is the direction of the constraint at the root
    /// (`Lower` for a parameter matched against an argument); `target` selects
    /// which positions record -- `Lower` for the join a variable must contain,
    /// `Upper` for the meet it may not exceed. The direction reverses under an
    /// arrow's PARAMETERS, so a variable reached through an odd number of
    /// parameter descents is an upper bound and one reached through an even
    /// number is a lower bound (fz-kdt.184).
    pub(crate) fn collect_constraint_subst(
        &mut self,
        pattern: &Ty,
        witness: &Ty,
        side: BindingSide,
        target: BindingSide,
        sigma: &mut Sigma<Ty>,
    ) {
        let mut walk = SubstWalk::new(target, sigma);
        walk.collect(self, *pattern, *witness, side);
    }
}

impl Types {
    /// Address activation inputs and bind their unknown result.
    pub fn activation_arrow(&mut self, inputs: &[Ty]) -> Ty {
        debug_assert!(
            !self.has_empty_argument(inputs),
            "an activation cannot be keyed by an input no value inhabits"
        );
        let mut addressed = inputs.to_vec();
        self.address_inputs(&mut addressed);
        // The result slot is the addressed result var `r0` — "return not yet
        // known", an unknown to resolve — NOT `none()` (⊥). `none`, like `any`,
        // must be earned, never a fallback for an unknown (fz-f98.14.10.1).
        let result = self.result_alpha();
        self.arrow_owned(addressed, result)
    }

    /// Share the function interner's typed origin before a literal can name it.
    /// The ID denotes equality in this World; its origin supplies semantic order.
    pub fn define_callable_origin(
        &mut self,
        target: ClosureTarget,
        origin: Arc<fz_runtime::function_denotation::FunctionDenotation>,
    ) {
        if let Some(existing) = self.callable_origins.get(&target) {
            assert_eq!(existing, &origin, "callable origins are immutable once registered");
        } else {
            self.callable_origins.insert(target, origin);
        }
    }

    /// Orders two source functions by their typed origins, never by the order
    /// the interner minted their ids in: the same program names the same
    /// functions whichever order the agenda discovers them.
    pub fn cmp_function(&self, a: ClosureTarget, b: ClosureTarget) -> std::cmp::Ordering {
        if a == b {
            return std::cmp::Ordering::Equal;
        }
        let origin = |function: ClosureTarget| {
            self.callable_origins
                .get(&function)
                .expect("registered source function")
        };
        let order = origin(a).semantic_cmp(origin(b));
        assert_ne!(
            order,
            std::cmp::Ordering::Equal,
            "distinct source functions must have distinct typed origins"
        );
        order
    }

    pub fn callable_source_origin(
        &self,
        function: ClosureTarget,
    ) -> Arc<fz_runtime::function_denotation::FunctionDenotation> {
        Arc::clone(
            self.callable_origins
                .get(&function)
                .expect("registered source function"),
        )
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn define_test_callable(&mut self, target: ClosureTarget, name: &str, arity: usize) {
        self.define_callable_origin(
            target,
            Arc::new(fz_runtime::function_denotation::FunctionDenotation {
                origin: fz_runtime::function_denotation::FunctionOrigin::Named {
                    module: None,
                    name: name.to_string(),
                },
                arity,
            }),
        );
    }

    /// Every callable literal whose owner never registered an origin.
    /// Empty in production — the gate that says so is
    /// `canon_test`'s `every_closure_literal_has_a_registered_origin`.
    #[cfg(any(test, feature = "test-support"))]
    pub fn unregistered_callables(&self) -> BTreeSet<u32> {
        self.interner
            .arena
            .iter()
            .flat_map(|d| d.funcs.iter())
            .flat_map(|c| c.pos.iter().chain(c.neg.iter()))
            .filter_map(|sig| sig.lit.as_ref())
            .filter_map(|lit| lit.fn_id)
            .filter(|fn_id| !self.callable_origins.contains_key(fn_id))
            .map(|fn_id| fn_id.0)
            .collect()
    }

    pub fn fn_ref_lit(&mut self, target: ClosureTarget, n_args: usize) -> Ty {
        let fn_id = target;
        let args: Vec<Ty> = (0..n_args)
            .map(|pos| self.intern(Descr::var(closure_var_id(fn_id, pos))))
            .collect();
        let ret = self.intern(Descr::var(closure_ret_var_id(fn_id)));
        self.intern(Descr {
            funcs: vec![Conj::pos_of(ArrowSig {
                args,
                ret,
                lit: Some(ClosureLit {
                    kind: CallableValueKind::FnRef,
                    fn_id: Some(fn_id),
                    captures: Vec::new(),
                }),
            })],
            ..Descr::unbranded()
        })
    }

    pub fn closure_lit(&mut self, target: ClosureTarget, captures: Vec<Ty>, n_args: usize) -> Ty {
        let fn_id = target;
        let args: Vec<Ty> = (0..n_args)
            .map(|pos| self.intern(Descr::var(closure_var_id(fn_id, pos))))
            .collect();
        let ret = self.intern(Descr::var(closure_ret_var_id(fn_id)));
        self.intern(Descr {
            funcs: vec![Conj::pos_of(ArrowSig {
                args,
                ret,
                lit: Some(ClosureLit {
                    kind: CallableValueKind::Closure,
                    fn_id: Some(fn_id),
                    captures,
                }),
            })],
            ..Descr::unbranded()
        })
    }

    pub fn closure_lit_parts(&self, a: &Ty) -> Option<ClosureLitInfo<Ty>> {
        let lit = self.descr(a).as_closure_lit()?;
        Some(ClosureLitInfo {
            target: lit.fn_id?,
            captures: lit.captures.clone(),
            kind: lit.kind,
        })
    }

    /// What a closure of `a` holds at capture `index`: the union of that
    /// capture over every closure literal `a` may be. A literal minted where
    /// a capture held an int and one minted where it held a float are two
    /// literals of one lambda, and the capture holds either. `None` when `a`
    /// may be a callable that names no closure literal, or one with no such
    /// capture.
    pub fn closure_capture(&mut self, a: &Ty, index: usize) -> Option<Ty> {
        let mut held = self.none();
        for clause in self.callable_clauses(a)? {
            let captured = *clause.closure?.captures.get(index)?;
            held = self.union(held, captured);
        }
        Some(held)
    }

    /// The arrows of `a`'s function axis, each a callable a call through a
    /// value of `a` may reach: a closure literal, or a function no clause
    /// names. A meet folds every pair of arrows of one arity into one arrow
    /// (a surface met with a literal specializes the literal's own arrow), so
    /// no clause is a view of another, and a union is never read as a meet:
    /// in `(integer -> integer) | λ` the arrow is another function the value
    /// may be. An arrow whose parameters are empty is every function of its
    /// arity ([`Types::fun_of_arity`]), so it is a clause like any other.
    pub fn callable_clauses(&self, a: &Ty) -> Option<Vec<CallableClause<Ty>>> {
        callable_clauses(self.descr(a))
    }

    /// Whether every value of `a` is a function: nothing of it is outside the
    /// function axis.
    pub fn holds_only_functions(&self, a: &Ty) -> bool {
        let mut outside_functions = self.descr(a).clone();
        outside_functions.funcs.clear();
        outside_functions.is_empty(self.ctx())
    }

    /// The type with no closure of a lambda inside the captures of a closure
    /// of that same lambda, at any depth a value can sit in. Where one would
    /// be, the callable clause becomes `fun`, the callable top, which holds
    /// every closure of every nesting, so the fold only widens. `fun` is also
    /// ground, so a call through it is a dynamic edge rather than a call that
    /// waits for variables to resolve.
    ///
    /// A program has finitely many lambdas and each may appear once on any path
    /// from the root of a type this returns, so closure nesting is bounded by
    /// the number of lambdas whatever the nesting at run time. Two different
    /// lambdas nest freely. Idempotent. Memoized.
    pub fn fold_self_nested_closures(&mut self, a: &Ty) -> Ty {
        self.fold_self_nested_closures_under(a, &[])
    }

    fn fold_self_nested_closures_under(&mut self, a: &Ty, enclosing: &[ClosureTarget]) -> Ty {
        if !self.ctx().attrs(a).mentions_closure_literal() {
            return *a;
        }
        let key = (*a, enclosing.to_vec());
        if let Some(&cached) = self.self_nested_closure_folds.get(&key) {
            return cached;
        }
        let mapper = || recursive::Mapper::FoldSelfNestedClosures(enclosing.to_vec());
        let (folded, settled) = self.map_type(mapper, *a, |t| {
            let descr = fold_self_nested_closures(t, *a, enclosing);
            if descr == *t.descr(a) { *a } else { t.intern(descr) }
        });
        if settled {
            self.self_nested_closure_folds.insert(key, folded);
        }
        folded
    }

    pub fn erase_closure_identity(&mut self, a: &Ty) -> Ty {
        erase_closure_identity(self, *a)
    }

    /// The type as the runtime reads it: every brand erased, at any depth. A
    /// brand is a typing fact the running program cannot see, so `utf8` reads
    /// as `binary` and `{utf8, int}` as `{binary, int}`; the values that
    /// reach a test are those of this reading. Memoized.
    pub fn runtime_reading(&mut self, a: &Ty) -> Ty {
        self.memoized(
            recursive::Mapper::RuntimeReading,
            |t| &mut t.runtime_readings,
            *a,
            |t| {
                let descr = runtime_reading(t, *a);
                t.intern(descr)
            },
        )
    }

    /// The type with every list's first cell ranging over all its cells, at
    /// any depth a value can sit in. `head ⊆ elem`, so this only widens: the
    /// signatures a clause subtracts keep their heads, and so does what a
    /// callable accepts and returns, so the result holds every value `a` held.
    /// A key that reads a value
    /// whole reads every cell, so it has no use for the first cell's type
    /// apart from the others. Memoized.
    pub fn forget_list_heads(&mut self, a: &Ty) -> Ty {
        let attrs = self.ctx().attrs(a);
        if attrs.path_free()
            || (!attrs.has_forgettable_list_head()
                && !attrs.unsettled()
                && self.interner.recursion.committing.is_empty())
        {
            return *a;
        }
        self.memoized(
            recursive::Mapper::ForgetListHeads,
            |t| &mut t.list_head_forgettings,
            *a,
            |t| {
                let descr = forget_list_heads(t, *a, Types::forget_list_heads);
                t.intern(descr)
            },
        )
    }

    /// Forget summary heads in a body input while retaining each constructed
    /// list prefix, including those carried through another value.
    pub fn forget_summary_heads(&mut self, a: &Ty) -> Ty {
        if !self.ctx().attrs(a).has_exact_tail() {
            return self.forget_list_heads(a);
        }
        if self.has_constructed_prefix(a) {
            return *a;
        }
        self.memoized(
            recursive::Mapper::ForgetSummaryHeads,
            |t| &mut t.input_list_head_forgettings,
            *a,
            |t| {
                let descr = forget_list_heads(t, *a, Types::forget_summary_heads);
                t.intern(descr)
            },
        )
    }

    /// Whether no literal can tell this type from its widening: it names no
    /// specific atom at any depth. This is `widen_literals(a) == a`, answered
    /// without interning.
    pub fn is_literal_blind(&self, a: &Ty) -> bool {
        self.ctx().attrs(a).literal_blind()
    }

    /// The input types of an arrow, when the type is one pure arrow.
    pub fn descr_pure_arrow_args(&self, arrow: &Ty) -> Option<Vec<Ty>> {
        self.descr(arrow).pure_arrow().map(|sig| sig.args.clone())
    }

    /// The type with every identity-bearing literal widened to its kind, at
    /// any depth: each finite atom set (`:a`, `:ok | :error`, `boolean`, `nil`)
    /// becomes `atom`, through tuple fields, list elements, record values,
    /// resource payloads and closure captures. Structure, arity and every
    /// non-literal kind are left exactly as they were, and a callable's own
    /// surface is untouched because it states what the callable accepts rather
    /// than a value that reached it. A subtraction that names a literal is
    /// dropped, so the result holds every value the type held and names no
    /// atom.
    ///
    /// The lattice has no numeric or binary singletons, so atoms are the one
    /// literal family there is to widen. Idempotent, monotone, and it
    /// distributes over union. Memoized.
    pub fn widen_literals(&mut self, a: &Ty) -> Ty {
        self.memoized(
            recursive::Mapper::WidenLiterals,
            |t| &mut t.literal_widenings,
            *a,
            |t| {
                let descr = widen_literals(t, *a);
                let widened = t.intern(descr);
                t.literal_widenings.remember(widened, widened);
                widened
            },
        )
    }
}

impl Types {
    pub fn display(&self, a: &Ty) -> String {
        format::display_ty(self.ctx(), a)
    }
}

impl SharedTypes for Types {
    type Ty = Ty;

    fn any(&mut self) -> Self::Ty {
        Types::any(self)
    }

    fn none(&mut self) -> Self::Ty {
        Types::none(self)
    }

    fn nil(&mut self) -> Self::Ty {
        Types::nil(self)
    }

    fn bool(&mut self) -> Self::Ty {
        Types::bool(self)
    }

    fn int(&mut self) -> Self::Ty {
        Types::int(self)
    }

    fn int_lit(&mut self, n: i64) -> Self::Ty {
        Types::int_lit(self, n)
    }

    fn float(&mut self) -> Self::Ty {
        Types::float(self)
    }

    fn float_lit(&mut self, f: f64) -> Self::Ty {
        Types::float_lit(self, f)
    }

    fn atom(&mut self) -> Self::Ty {
        Types::atom(self)
    }

    fn atom_lit(&mut self, name: &str) -> Self::Ty {
        Types::atom_lit(self, name)
    }

    fn type_var(&mut self, id: TypeVarId) -> Self::Ty {
        Types::type_var(self, id)
    }

    fn resource(&mut self, payload: Self::Ty) -> Self::Ty {
        Types::resource(self, payload)
    }

    fn arrow(&mut self, args: &[Self::Ty], ret: Self::Ty) -> Self::Ty {
        Types::arrow(self, args, ret)
    }

    fn tuple(&mut self, elems: &[Self::Ty]) -> Self::Ty {
        Types::tuple(self, elems)
    }

    fn empty_list(&mut self) -> Self::Ty {
        Types::empty_list(self)
    }

    fn list(&mut self, elem: Self::Ty) -> Self::Ty {
        Types::list(self, elem)
    }

    fn any_list(&mut self) -> Self::Ty {
        Types::any_list(self)
    }

    fn non_empty_list(&mut self, elem: Self::Ty) -> Self::Ty {
        Types::non_empty_list(self, elem)
    }

    fn map(&mut self, fields: &[(MapKey, Self::Ty)]) -> Self::Ty {
        Types::map(self, fields)
    }

    fn str_t(&mut self) -> Self::Ty {
        Types::str_t(self)
    }

    fn bitstring(&mut self) -> Self::Ty {
        Types::bitstring(self)
    }

    fn plain_map(&mut self) -> Self::Ty {
        Types::plain_map(self)
    }

    fn map_top(&mut self) -> Self::Ty {
        Types::map_top(self)
    }

    fn tuple_top(&mut self) -> Self::Ty {
        Types::tuple_top(self)
    }

    fn is_tuple_type(&self, a: &Self::Ty) -> bool {
        Types::is_tuple_type(self, a)
    }

    fn mint_brand(&mut self, inner: Self::Ty, name: &str) -> Self::Ty {
        Types::mint_brand(self, inner, name)
    }

    fn builtin_opaque(&mut self, builtin: BuiltinOpaque) -> Self::Ty {
        Types::builtin_opaque(self, builtin)
    }

    fn list_element_type(&mut self, a: &Self::Ty) -> Self::Ty {
        Types::list_element_type(self, a)
    }

    fn has_list_shape(&self, a: &Self::Ty) -> bool {
        Types::has_list_shape(self, a)
    }

    fn resource_payload_type(&mut self, a: &Self::Ty) -> Self::Ty {
        Types::resource_payload_type(self, a)
    }

    fn tuple_projections(&mut self, a: &Self::Ty, arity: usize) -> Vec<Self::Ty> {
        Types::tuple_projections(self, a, arity)
    }

    fn tuple_field_type(&mut self, a: &Self::Ty, index: usize) -> Self::Ty {
        Types::tuple_field_type(self, a, index)
    }

    fn max_tuple_arity(&self, a: &Self::Ty) -> usize {
        Types::max_tuple_arity(self, a)
    }

    fn refine_map_field(&mut self, a: &Self::Ty, key: &MapKey, v: &Self::Ty) -> Self::Ty {
        Types::refine_map_field(self, a, key, v)
    }

    fn map_known_keys(&self, a: &Self::Ty) -> Vec<MapKey> {
        Types::map_known_keys(self, a)
    }

    fn refine_widen(&mut self, a: &Self::Ty, b: &Self::Ty) -> Self::Ty {
        Types::refine_widen(self, a, b)
    }

    fn convergence_class(&mut self, a: &Self::Ty) -> Self::Ty {
        Types::convergence_class(self, a)
    }

    fn union(&mut self, a: Self::Ty, b: Self::Ty) -> Self::Ty {
        Types::union(self, a, b)
    }

    fn intersect(&mut self, a: Self::Ty, b: Self::Ty) -> Self::Ty {
        Types::intersect(self, a, b)
    }

    fn difference(&mut self, a: Self::Ty, b: Self::Ty) -> Self::Ty {
        Types::difference(self, a, b)
    }

    fn is_empty(&self, a: &Self::Ty) -> bool {
        Types::is_empty(self, a)
    }

    fn is_subtype(&self, a: &Self::Ty, b: &Self::Ty) -> bool {
        Types::is_subtype(self, a, b)
    }

    fn is_disjoint(&self, a: &Self::Ty, b: &Self::Ty) -> bool {
        Types::is_disjoint(self, a, b)
    }

    fn is_value_disjoint(&mut self, a: &Self::Ty, b: &Self::Ty) -> bool {
        Types::is_value_disjoint(self, a, b)
    }

    fn key_var_count(&self, key: &[Self::Ty]) -> usize {
        Types::key_var_count(self, key)
    }

    fn opaque_singleton(&self, a: &Self::Ty) -> Option<String> {
        Types::opaque_singleton(self, a)
    }

    fn builtin_opaque_singleton(&self, a: &Self::Ty) -> Option<BuiltinOpaque> {
        Types::builtin_opaque_singleton(self, a)
    }

    #[cfg(test)]
    fn brand_singleton(&self, a: &Self::Ty) -> Option<String> {
        Types::brand_singleton(self, a)
    }

    fn is_singleton_lit(&self, a: &Self::Ty) -> bool {
        Types::is_singleton_lit(self, a)
    }

    fn as_int_singleton(&self, a: &Self::Ty) -> Option<i64> {
        Types::as_int_singleton(self, a)
    }

    fn as_float_singleton(&self, a: &Self::Ty) -> Option<f64> {
        Types::as_float_singleton(self, a)
    }

    fn as_atom_singleton(&self, a: &Self::Ty) -> Option<String> {
        Types::as_atom_singleton(self, a)
    }

    fn arrow_join_return(&mut self, a: &Self::Ty) -> Self::Ty {
        Types::arrow_join_return(self, a)
    }

    fn arrow_params(&self, a: &Self::Ty) -> &[Self::Ty] {
        Types::arrow_params(self, a)
    }

    #[cfg(test)]
    fn tuple_lit_elems(&self, a: &Self::Ty) -> Option<Vec<Self::Ty>> {
        Types::tuple_lit_elems(self, a)
    }

    fn instantiate(&mut self, a: &Self::Ty, sigma: &Sigma<Self::Ty>) -> Self::Ty {
        Types::instantiate(self, a, sigma)
    }

    fn collect_instantiation_subst(&mut self, pattern: &Self::Ty, witness: &Self::Ty, sigma: &mut Sigma<Self::Ty>) {
        Types::collect_instantiation_subst(self, pattern, witness, sigma)
    }

    fn is_integer(&self, a: &Self::Ty) -> bool {
        Types::is_integer(self, a)
    }

    fn is_floating(&self, a: &Self::Ty) -> bool {
        Types::is_floating(self, a)
    }

    fn is_nil(&self, a: &Self::Ty) -> bool {
        Types::is_nil(self, a)
    }

    #[cfg(test)]
    fn is_bool(&self, a: &Self::Ty) -> bool {
        Types::is_bool(self, a)
    }

    #[cfg(test)]
    fn is_atom_type(&self, a: &Self::Ty) -> bool {
        Types::is_atom_type(self, a)
    }

    fn has_vars(&self, a: &Self::Ty) -> bool {
        Types::has_vars(self, a)
    }
}

impl SharedClosureTypes for Types {
    fn fn_ref_lit(&mut self, target: ClosureTarget, n_args: usize) -> Self::Ty {
        Types::fn_ref_lit(self, target, n_args)
    }

    fn closure_lit(&mut self, target: ClosureTarget, captures: Vec<Self::Ty>, n_args: usize) -> Self::Ty {
        Types::closure_lit(self, target, captures, n_args)
    }

    fn closure_lit_parts(&self, a: &Self::Ty) -> Option<ClosureLitInfo<Self::Ty>> {
        Types::closure_lit_parts(self, a)
    }

    fn callable_clauses(&mut self, a: &Self::Ty) -> Option<Vec<CallableClause<Self::Ty>>> {
        Types::callable_clauses(self, a)
    }

    fn erase_closure_identity(&mut self, a: &Self::Ty) -> Self::Ty {
        Types::erase_closure_identity(self, a)
    }
}

impl SharedRenderTypes for Types {
    fn display(&self, a: &Self::Ty) -> String {
        Types::display(self, a)
    }
}

fn pure_var_ids(d: &Descr) -> Option<impl Iterator<Item = TypeVarId> + '_> {
    let only_vars = d.basic.is_empty()
        && d.atoms.is_none()
        && d.opaques.is_none()
        && d.brands.is_any()
        && d.tuples.is_empty()
        && d.lists.is_empty()
        && d.resources.is_empty()
        && d.funcs.is_empty()
        && d.maps.is_empty();
    let named_some = d.vars.finite_len().is_some_and(|len| len > 0);
    if only_vars && named_some {
        d.vars.finite_elems()
    } else {
        None
    }
}

fn intersect_descr(types: &mut Types, a: &Descr, b: &Descr) -> Descr {
    Descr {
        basic: a.basic.intersect(b.basic),
        atoms: a.atoms.intersect(&b.atoms),
        opaques: a.opaques.intersect(&b.opaques),
        brands: a.brands.intersect(&b.brands),
        vars: a.vars.intersect(&b.vars),
        tuples: intersect_dnf(types, &a.tuples, &b.tuples),
        lists: intersect_dnf(types, &a.lists, &b.lists),
        resources: intersect_dnf(types, &a.resources, &b.resources),
        funcs: intersect_dnf(types, &a.funcs, &b.funcs),
        maps: intersect_dnf(types, &a.maps, &b.maps),
    }
}

fn intersect_dnf<T: MergeSig>(types: &mut Types, a: &[Conj<T>], b: &[Conj<T>]) -> Vec<Conj<T>> {
    dnf_intersect_with(a, b, |c1, c2| intersect_clauses(types, c1, c2))
}

/// `None` means the merged clause is empty by construction (a positive-sig
/// pair proved disjoint): `∅` contributes nothing to a DNF and must not
/// persist — every garbage clause doubles a `dnf_neg` factor.
fn intersect_clauses<T: MergeSig>(types: &mut Types, a: &Conj<T>, b: &Conj<T>) -> Option<Conj<T>> {
    let mut pos = a.pos.clone();
    for new_sig in &b.pos {
        let mut merged = false;
        for slot in pos.iter_mut() {
            match T::intersect_pos(types, slot, new_sig) {
                PosMeet::Merged(narrowed) => {
                    *slot = narrowed;
                    merged = true;
                    break;
                }
                PosMeet::Empty => return None,
                PosMeet::Distinct => {}
            }
        }
        if !merged && !pos.contains(new_sig) {
            pos.push(new_sig.clone());
        }
    }
    let mut neg = a.neg.clone();
    for sig in &b.neg {
        if !neg.contains(sig) {
            neg.push(sig.clone());
        }
    }
    Some(Conj { pos, neg })
}

/// The `returned` axis's per-field demand where it descends into a tuple, and
/// nothing where it does not (fz-kdt.199).
fn returned_fields(returned: &DispatchDemand) -> Option<&BTreeMap<u32, DispatchDemand>> {
    match returned {
        DispatchDemand::TupleFields(fields) => Some(fields),
        _ => None,
    }
}

/// The `returned` axis's element demand where it descends into a list, and
/// nothing where it does not (fz-kdt.199).
/// What a list key's demand reads of the cells: only the first, or all.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ListReads {
    FirstCell,
    Cells,
}

/// The cells are read as soon as either axis walks them.
fn list_reads(demand: &DispatchDemand, returned: &DispatchDemand) -> ListReads {
    let walks = |d: &DispatchDemand| matches!(d, DispatchDemand::ListCells(_));
    if walks(demand) || walks(returned) {
        ListReads::Cells
    } else {
        ListReads::FirstCell
    }
}

fn returned_element(returned: &DispatchDemand) -> Option<&DispatchDemand> {
    match returned {
        DispatchDemand::ListShape(elem) | DispatchDemand::ListCells(elem) => Some(elem),
        _ => None,
    }
}

/// The `returned` axis's per-value demand where it descends into a map or
/// struct, and nothing where it does not.
fn returned_values(returned: &DispatchDemand) -> Option<&DispatchDemand> {
    match returned {
        DispatchDemand::MapValues(values) => Some(values),
        _ => None,
    }
}

/// The element type of a descriptor whose list axis is one clause with one
/// positive signature and an element: that element, already an id. Negatives
/// do not narrow the element of an inhabited homogeneous list clause.
fn sole_list_element(d: &Descr) -> Option<Ty> {
    let [conj] = d.lists.as_slice() else {
        return None;
    };
    let [sig] = conj.pos.as_slice() else {
        return None;
    };
    sig.elem()
}

/// The coordinates of a descriptor whose tuple axis is one clause with one
/// positive signature of this arity and no negative: exactly that signature's
/// elements.
fn sole_tuple_elems(d: &Descr, arity: usize) -> Option<Vec<Ty>> {
    let [conj] = d.tuples.as_slice() else {
        return None;
    };
    if !conj.neg.is_empty() {
        return None;
    }
    let [sig] = conj.pos.as_slice() else {
        return None;
    };
    (sig.elems.len() == arity && sig.equal.is_empty()).then(|| sig.elems.clone())
}

/// The meet of descriptors read where they live: the one descriptor itself
/// when there is a single one, an owned meet only when several are folded.
/// `None` when there are no descriptors, which is no constraint at all.
fn meet_of<'a>(mut descrs: impl Iterator<Item = &'a Descr>) -> Option<Cow<'a, Descr>> {
    let first = descrs.next()?;
    Some(descrs.fold(Cow::Borrowed(first), |met, d| Cow::Owned(met.intersect(d))))
}

/// The element type of a descriptor's list axis, `none` when it has none:
/// within a clause the positives' elements meet, a clause with no positive
/// leaves the element `any`, and the clauses join. Negatives do not narrow it.
fn list_element_type(cx: TyCtx<'_>, d: &Descr) -> Descr {
    let mut joined = Descr::none();
    for conj in &d.lists {
        // A positive that holds only `[]` makes the whole conjunction a
        // subset of `[]`, which has no cell to read.
        let Some(conses) = conj.pos.iter().map(|sig| sig.cons).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let clause = meet_of(conses.iter().map(|cons| cx.descr(&cons.elem())));
        let clause = clause.unwrap_or_else(|| Cow::Owned(Descr::any()));
        joined = joined.union(cx, &clause);
    }
    joined
}

/// Whether a resource clause constrains no payload: it has no positive
/// resource, or it subtracts one.
fn resource_clause_unconstrained(conj: &Conj<ResourceSig>) -> bool {
    !conj.neg.is_empty() || conj.pos.is_empty()
}

/// What the resources of `d` carry: `none` when `d` has no resource.
fn resource_payload_type(cx: TyCtx<'_>, d: &Descr) -> Descr {
    let mut acc = Descr::none();
    for conj in &d.resources {
        if resource_clause_unconstrained(conj) {
            return Descr::any();
        }
        let payload = meet_of(conj.pos.iter().map(|sig| cx.descr(&sig.payload)))
            .expect("a constrained resource clause has a positive");
        acc = acc.union(cx, &payload);
    }
    acc
}

/// What `map` holds at `key` across every axis a field can come from: a map's
/// declared fields, a struct's module under `__struct__`, and — for the atom
/// `value` only — a resource's payload. A resource carries no field but
/// `value`, so any other key skips the resource axis exactly as it would a
/// type with no resource axis at all.
fn value_at_exact(cx: TyCtx<'_>, map: &Ty, key: &MapKey) -> Descr {
    let fields = map_line::entry_at(cx, map, key).map_or_else(Descr::none, |entry| entry.ty.into_owned());
    if reads_resource_payload(key) {
        fields.union(cx, &resource_payload_type(cx, cx.descr(map)))
    } else {
        fields
    }
}

/// Whether some map of `map` lacks `key` as a required field, a resource
/// holding `value` counting as the only holder of it when no map is there.
fn can_miss_exact(cx: TyCtx<'_>, map: &Ty, key: &MapKey) -> bool {
    if cx.descr(map).maps.is_empty() {
        return !cx.descr(map).resources.is_empty() && !reads_resource_payload(key);
    }
    map_line::entry_at(cx, map, key).is_some_and(|entry| entry.absent)
}

fn reads_resource_payload(key: &MapKey) -> bool {
    matches!(key, MapKey::Atom(name) if name == RESOURCE_PAYLOAD_FIELD)
}

/// The module a map conjunction's positive signatures name under
/// `__struct__`, if any does.
fn conj_struct(cx: TyCtx<'_>, conj: &Conj<MapSig>) -> Option<ModuleName> {
    conj.pos.iter().find_map(|sig| sig_struct(cx, sig))
}

/// The module a map signature names: its `__struct__` field is exactly one
/// module's atom.
pub(super) fn sig_struct(cx: TyCtx<'_>, sig: &MapSig) -> Option<ModuleName> {
    let module = cx.descr(&sig.fields.get(&struct_module_key()).filter(|field| !field.optional)?.ty);
    ModuleName::from_atom_name(module.as_atom_singleton()?)
}

/// A pattern that names a module binds only through a witness naming the
/// same one; a pattern naming none reads the fields of any map.
fn witness_is_of_the_patterns_struct(cx: TyCtx<'_>, pattern: &MapSig, witness: &MapSig) -> bool {
    sig_struct(cx, pattern).is_none_or(|module| sig_struct(cx, witness) == Some(module))
}

pub(super) fn is_struct_module_key(key: &MapKey) -> bool {
    matches!(key, MapKey::Atom(name) if name == STRUCT_MODULE_FIELD)
}

fn struct_module_key() -> MapKey {
    MapKey::Atom(STRUCT_MODULE_FIELD.to_string())
}

/// Whether a cut at `parts` is missed in more than one way a reader of `read`
/// sees.
fn splits(parts: impl ExactSizeIterator<Item = Part>, read: &BTreeSet<Part>) -> bool {
    parts.len() > 1 && parts.into_iter().all(|part| read.contains(&part))
}

/// Join each pair of plain clauses that differ at one key only, one of them
/// without the key: the key is optional in the joined clause.
fn fuse_absent_keys(clauses: &mut Vec<Conj<MapSig>>, absent: MapField) {
    while let Some((kept, dropped, joined)) = next_absent_key_pair(clauses, absent) {
        clauses[kept] = Conj::pos_of(joined);
        clauses.remove(dropped);
    }
}

fn next_absent_key_pair(clauses: &[Conj<MapSig>], absent: MapField) -> Option<(usize, usize, MapSig)> {
    (0..clauses.len()).find_map(|left| {
        let ours = axis::plain_sig(&clauses[left])?;
        (left + 1..clauses.len()).find_map(|right| {
            let theirs = axis::plain_sig(&clauses[right])?;
            Some((left, right, ours.joined_at_an_absent_key(theirs, absent)?))
        })
    })
}

fn map_known_keys(d: &Descr) -> Vec<MapKey> {
    let mut keys = BTreeSet::new();
    for conj in &d.maps {
        for sig in &conj.pos {
            keys.extend(sig.fields.keys().cloned());
        }
    }
    keys.into_iter().collect()
}

fn callable_clauses(d: &Descr) -> Option<Vec<CallableClause<Ty>>> {
    if d.funcs.is_empty() || d.funcs.iter().any(|c| !c.neg.is_empty() || c.pos.is_empty()) {
        return None;
    }
    Some(
        d.funcs
            .iter()
            .flat_map(|conj| conj.pos.iter())
            .map(|arrow| CallableClause {
                args: arrow.args.clone(),
                ret: arrow.ret,
                closure: arrow.lit.as_ref().and_then(|lit| {
                    lit.fn_id.map(|fn_id| ClosureLitInfo {
                        target: fn_id,
                        captures: lit.captures.clone(),
                        kind: lit.kind,
                    })
                }),
            })
            .collect(),
    )
}

/// A protocol-domain marker is a positive member of the opaque axis.
fn carries_protocol_domain(descr: &Descr) -> bool {
    !descr.opaques.cofinite
        && descr
            .opaques
            .values
            .iter()
            .any(|tag| matches!(tag, OpaqueTag::ProtocolDomain(_)))
}

fn structural_surface(t: &mut Types, a: Ty) -> Descr {
    let base = t.descr(&a).clone();
    if carries_protocol_domain(&base) {
        return Descr::any();
    }
    map_recursive_inputs_with(t, base, &mut |t, nested| t.structural_surface(nested))
}

/// The opaque kinds a runtime test tells apart: the builtin opaques a type
/// names, each a runtime kind of its own (a pid, a reference).
fn runtime_type_predicate_opaques(descr: &Descr) -> FiniteSet<BuiltinOpaque> {
    descr
        .opaques
        .values
        .iter()
        .filter_map(|tag| match tag {
            OpaqueTag::Builtin(builtin) => Some(*builtin),
            _ => None,
        })
        .fold(FiniteSet::none(), |set, builtin| set.union(&FiniteSet::lit(builtin)))
}

fn runtime_type_predicate_widens_non_structs(descr: &Descr) -> bool {
    descr.opaques.cofinite || carries_protocol_domain(descr) || descr.vars.cofinite || !descr.vars.values.is_empty()
}

/// Whether `descr` holds C pointers. The runtime holds a pointer as an
/// integer word with no kind of its own, so a run-time test admits it as an
/// integer and cannot tell it from one.
fn holds_c_pointer(descr: &Descr) -> bool {
    descr
        .opaques
        .values
        .iter()
        .any(|tag| matches!(tag, OpaqueTag::Builtin(BuiltinOpaque::CPointer)))
}

/// What a run-time test of `descr`'s maps asks. A map names a module when
/// its `__struct__` is an atom, in either layout. The answer is whether a
/// map naming no module passes, and which modules a map may name.
fn runtime_type_predicate_map_modules(cx: TyCtx<'_>, descr: &Descr) -> (bool, FiniteSet<ModuleName>) {
    let mut plain = false;
    let mut structs = FiniteSet::none();
    for clause in &descr.maps {
        let (clause_plain, clause_structs) = clause
            .pos
            .iter()
            .map(|sig| map_module_axes(cx, sig.field_at(&struct_module_key())))
            .fold(
                (true, FiniteSet::any()),
                |(plain, structs), (sig_plain, sig_structs)| (plain && sig_plain, structs.intersect(&sig_structs)),
            );
        plain |= clause_plain;
        structs = structs.union(&clause_structs);
    }
    (plain, structs)
}

/// For what a map holds under `__struct__`: whether the map may name no
/// module, as it does when the key is absent or its value is not an atom, and
/// the modules its atoms name. An admitted atom that names no module, as
/// `Elixir.` with no path does, widens to all; an excluded one takes no module
/// away.
fn map_module_axes(cx: TyCtx<'_>, field: MapField) -> (bool, FiniteSet<ModuleName>) {
    let module = cx.descr(&field.ty);
    let holds_a_non_atom = *module
        != Descr {
            atoms: module.atoms.clone(),
            ..Descr::unbranded()
        };
    let names: BTreeSet<ModuleName> = atom_modules(module).collect();
    let modules = if module.atoms.cofinite {
        FiniteSet::cofinite(names)
    } else if names.len() == module.atoms.values.len() {
        FiniteSet::finite(names)
    } else {
        FiniteSet::any()
    };
    (field.optional || holds_a_non_atom, modules)
}

/// The modules the atoms `descr` lists name, whether it admits or excludes
/// them.
fn atom_modules(descr: &Descr) -> impl Iterator<Item = ModuleName> + '_ {
    descr
        .atoms
        .values
        .iter()
        .filter_map(|atom| ModuleName::from_atom_name(atom))
}

fn runtime_type_predicate_list_shapes(descr: &Descr) -> FiniteSet<ListShape> {
    let mut out = FiniteSet::none();
    for clause in &descr.lists {
        let mut allowed = FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty]);
        for sig in &clause.pos {
            let sig_allowed = if sig.is_exact_empty() {
                FiniteSet::lit(ListShape::Empty)
            } else if sig.is_exact_non_empty() {
                FiniteSet::lit(ListShape::NonEmpty)
            } else {
                FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty])
            };
            allowed = allowed.intersect(&sig_allowed);
        }
        for sig in &clause.neg {
            if sig.is_exact_empty() {
                allowed = runtime_type_predicate_remove(&allowed, &ListShape::Empty);
            } else if negative_swallows_the_fragment(clause, sig) {
                allowed = runtime_type_predicate_remove(&allowed, &ListShape::NonEmpty);
            }
        }
        out = out.union(&allowed);
    }
    out
}

/// Whether a negative takes the clause's WHOLE non-empty fragment away.
///
/// A negative over a smaller element removes only part of it:
/// `non_empty_list(int | :a) & not(non_empty_list(int))` still holds
/// `[1, :a]`. The list normal form leaves no negative that swallows the
/// fragment behind — a clause one swallowed is `[]` or nothing by the time it
/// is stored — so the case left is a clause the boundary left alone, where the
/// negative names the positive's own element.
fn negative_swallows_the_fragment(clause: &Conj<ListSig>, negative: &ListSig) -> bool {
    matches!(clause.pos.as_slice(), [positive] if positive.cons.is_some() && positive.cons == negative.cons)
}

/// The arities one tuple clause admits: none, one, or every arity but those
/// its negatives take whole.
enum TupleClauseArities {
    Nothing,
    One(usize),
    Every,
}

/// A clause is stored only while it holds something, so one that names an arity
/// has tuples of it left whatever its negatives take.
fn tuple_clause_arities(clause: &Conj<TupleSig>) -> TupleClauseArities {
    let mut positives = clause.pos.iter().map(|sig| sig.elems.len());
    let Some(arity) = positives.next() else {
        return TupleClauseArities::Every;
    };
    if positives.any(|other| other != arity) {
        return TupleClauseArities::Nothing;
    }
    TupleClauseArities::One(arity)
}

fn tuple_clause_has_equality(clause: &Conj<TupleSig>) -> bool {
    clause.sigs().any(|sig| !sig.equal.is_empty())
}

/// The arities of the tuples `descr` holds. A test reads the arity and not what
/// was subtracted from it, so an arity goes only when no tuple of it is left.
fn runtime_type_predicate_tuple_arities(cx: TyCtx<'_>, descr: &Descr) -> FiniteSet<usize> {
    descr.tuples.iter().fold(FiniteSet::none(), |out, clause| {
        out.union(&match tuple_clause_arities(clause) {
            TupleClauseArities::Nothing => FiniteSet::none(),
            TupleClauseArities::One(arity) => FiniteSet::lit(arity),
            TupleClauseArities::Every => clause
                .neg
                .iter()
                .map(|sig| sig.elems.len())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .filter(|arity| split::clause_pieces(cx, clause, *arity, &mut emptiness::FirstPiece).is_continue())
                .fold(FiniteSet::any(), |left, arity| {
                    runtime_type_predicate_remove(&left, &arity)
                }),
        })
    })
}

/// Every callable a function axis admits, named the way the runtime tells them
/// apart: by the code each was minted from. `None` when the axis admits
/// callables this side cannot enumerate.
///
/// A clause that pins no closure literal admits any callable at all, and one
/// such clause makes the whole union unrestricted. So `fun` less a literal is
/// unrestricted, and one literal less another is the first.
/// A canonical clause has exactly one literal: same-identity literals merged
/// at the type boundary, while distinct identities made the clause empty and
/// were dropped. If that invariant breaks, the exact reader below fails rather
/// than making a runtime predicate for a state the type interner forbids.
///
/// An ANONYMOUS literal (fz-kdt.127) names no code at all, so it is that same
/// unrestricted answer -- and this is the ONE place that decides it, for the
/// predicate projection and for the envelope alike. It never actually arrives.
/// An anonymous literal is minted in exactly one place,
/// [`Types::activation_key_arrow`], which puts it in the
/// `arrow` of the ACTIVATION KEY of a non-recursive body that consumes no
/// callable identity, and only in the slots the dispatch mask marks
/// `DispatchDemand::Ignore`; a runtime test is asked of a VALUE's type -- a
/// callsite's `CallTargetSummary::surface_inputs`, a lane's carrier -- never of
/// a key. THAT is what makes an erased forwarder key and the construction axis
/// compose: the keying rule holds the two apart, not any projection here. The
/// `debug_assert!` is the gate on the rule; the `?` behind it keeps the sound
/// unrestricted answer if the rule is ever broken.
fn callable_identity_targets(funcs: &[Conj<ArrowSig>]) -> Option<BTreeSet<ClosureTarget>> {
    let mut targets = BTreeSet::new();
    for clause in funcs {
        targets.insert(
            callable_identity_literal(clause)?
                .fn_id
                .expect("callable_identity_literal accepted an anonymous literal"),
        );
    }
    Some(targets)
}

/// How many arguments a function of one of `clauses` takes. A clause's
/// arrows all take the same number, or no function is in it; a clause with no
/// arrow of its own, such as `fun` less some arrow, is open to every arity.
/// A clause that takes away every function of some arity -- the arrow that
/// takes `none` for each argument and returns anything -- holds no function
/// of that arity.
fn callable_arities(clauses: &[Conj<ArrowSig>], none: Ty, any: Ty) -> FiniteSet<usize> {
    clauses
        .iter()
        .map(|clause| {
            let taken = clause
                .pos
                .first()
                .map_or_else(FiniteSet::any, |arrow| FiniteSet::lit(arrow.args.len()));
            let removed = clause
                .neg
                .iter()
                .filter(|arrow| is_every_function_of_its_arity(arrow, none, any))
                .map(|arrow| arrow.args.len());
            taken.diff(&FiniteSet::finite(removed))
        })
        .fold(FiniteSet::none(), |arities, clause| arities.union(&clause))
}

/// Whether `arrow` is the one every function of its arity lies in, as
/// [`any_callable_of_arity`] builds it.
fn is_every_function_of_its_arity(arrow: &ArrowSig, none: Ty, any: Ty) -> bool {
    arrow.lit.is_none() && arrow.ret == any && arrow.args.iter().all(|arg| *arg == none)
}

/// The one runtime-observable literal of an interned callable clause. What the
/// clause subtracts does not change whose value it holds: `f` less `g` is
/// still `f`.
///
/// An anonymous literal is valid only in a non-runtime activation key, so it
/// asks the caller to take the unrestricted predicate path. Several literals
/// mean the interner invariant was violated and must never be recovered into a
/// lossy runtime test.
fn callable_identity_literal(clause: &Conj<ArrowSig>) -> Option<&ClosureLit> {
    let mut literals = clause.pos.iter().filter_map(|sig| sig.lit.as_ref());
    let literal = literals.next()?;
    debug_assert!(
        literal.fn_id.is_some(),
        "an anonymous literal reached a runtime test: it can only have come from an \
         activation key, and a key is never what a test is asked of (fz-kdt.127)"
    );
    literal.fn_id?;
    assert!(
        literals.next().is_none(),
        "Types::intern retained a callable clause with several literal identities"
    );
    Some(literal)
}

fn runtime_type_predicate_named_structs(descr: &Descr, structs: FiniteSet<ModuleName>) -> FiniteSet<ModuleName> {
    let nominal = if descr.opaques.cofinite {
        FiniteSet::none()
    } else {
        FiniteSet::finite(descr.opaques.values.iter().filter_map(|tag| match tag {
            OpaqueTag::ProtocolTarget(module) => Some(module.clone()),
            OpaqueTag::Builtin(_) | OpaqueTag::ProtocolDomain(_) => None,
        }))
    };
    nominal.union(&structs)
}

fn runtime_type_predicate_remove<T>(set: &FiniteSet<T>, value: &T) -> FiniteSet<T>
where
    T: Ord + Clone,
{
    if set.cofinite {
        let mut excluded = set.values.clone();
        excluded.insert(value.clone());
        FiniteSet::cofinite(excluded)
    } else {
        FiniteSet::finite(set.values.iter().filter(|candidate| *candidate != value).cloned())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RuntimeEnvelopePolarity {
    Positive,
    Negative,
}

impl RuntimeEnvelopePolarity {
    fn flipped(self) -> Self {
        match self {
            Self::Positive => Self::Negative,
            Self::Negative => Self::Positive,
        }
    }
}

/// The semantic evidence needed by a projection, or the observable surface
/// from which a runtime type predicate is built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RuntimeEnvelopePurpose {
    /// Preserve callable typing and recursively projectable record fields.
    Projection,
    /// Observe callable construction and struct identity, erasing arrows and
    /// positive struct fields that a type predicate cannot inspect.
    Predicate,
    /// `Predicate` for a question that is not kept: a callable whose function
    /// the type names keeps the arrow beside it, which no predicate reads.
    Question,
    /// The values themselves: `Predicate` with everything a body reads and no
    /// test sees still in the type. Only what no value carries is gone: the
    /// arrow of a callable whose function the type does not name. A callable
    /// it names is that function and its captures whatever arrow stands beside
    /// them, so its arrow is left as it is.
    Held,
    /// The union over every instantiation of a clause's free variables:
    /// behaves like `Projection` and also descends the callable axis, reading
    /// an arrow's parameters at the flipped polarity.
    ClauseDomain,
    /// Upper and lower bounds for strict runtime identity. The value has an
    /// arity and structure. Brands and callable contracts are typing facts.
    ValueEquality,
}

impl RuntimeEnvelopePurpose {
    /// Whether the reading is what a run-time test can see of a type.
    fn is_a_test(self) -> bool {
        matches!(self, Self::Predicate | Self::Question)
    }
}

fn runtime_envelope(
    types: &mut Types,
    ty: Ty,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Ty {
    if matches!(
        purpose,
        RuntimeEnvelopePurpose::Projection | RuntimeEnvelopePurpose::ClauseDomain
    ) && !types.has_vars(&ty)
    {
        return ty;
    }
    if purpose == RuntimeEnvelopePurpose::ValueEquality {
        if !types.ctx().attrs(&ty).has_runtime_metadata() {
            return ty;
        }
    } else if nothing_for_a_test_to_rewrite(types, ty, purpose) || is_envelope_leaf(types.descr(&ty)) {
        return types.unchanged(ty);
    }
    let mapper = || recursive::Mapper::RuntimeEnvelope(polarity, purpose, bounds.clone());
    if purpose.is_a_test() && polarity == RuntimeEnvelopePolarity::Positive {
        return types.memoized(
            mapper(),
            |t| &mut t.type_test_envelopes,
            ty,
            |types| runtime_envelope_of(types, ty, polarity, purpose, bounds),
        );
    }
    types
        .map_type(mapper, ty, |types| {
            runtime_envelope_of(types, ty, polarity, purpose, bounds)
        })
        .0
}

fn runtime_envelope_of(
    types: &mut Types,
    ty: Ty,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Ty {
    let mut descr = types.descr(&ty).clone();
    if purpose == RuntimeEnvelopePurpose::ValueEquality {
        match polarity {
            RuntimeEnvelopePolarity::Positive if !descr.has_known_runtime_kinds() => return types.any(),
            RuntimeEnvelopePolarity::Negative if !descr.brands.is_any() => return types.none(),
            _ => {}
        }
        descr.brands = FiniteSet::any();
        descr.vars = FiniteSet::none();
        if descr.opaques.cofinite {
            descr.opaques = FiniteSet::none();
        } else {
            descr.opaques.values.retain(descr::is_runtime_kind);
        }
    } else if !descr.vars.values.is_empty() {
        match (polarity, descr.vars.cofinite) {
            (RuntimeEnvelopePolarity::Positive, _) => match bound_variables_reading(types, &descr, purpose, bounds) {
                Some(bound) => {
                    descr.vars = FiniteSet::none();
                    let cx = types.ctx();
                    descr = descr.union(cx, &bound);
                }
                None => return types.any(),
            },
            (RuntimeEnvelopePolarity::Negative, true) => return types.none(),
            (RuntimeEnvelopePolarity::Negative, false) => descr.vars = FiniteSet::none(),
        }
    }
    // Only in a positive position: a construction clause drops the arrow and
    // widens each capture by this same reading, so it names at least the
    // callables the clause it replaces named -- the direction a test must err
    // in, and the opposite of the direction a subtracted region may.
    if (purpose.is_a_test() || purpose == RuntimeEnvelopePurpose::Held)
        && polarity == RuntimeEnvelopePolarity::Positive
        && !descr.funcs.is_empty()
    {
        descr.funcs = callable_identity_clauses(types, &descr.funcs, purpose);
    }
    if matches!(
        purpose,
        RuntimeEnvelopePurpose::ClauseDomain | RuntimeEnvelopePurpose::ValueEquality
    ) {
        descr.funcs = descr
            .funcs
            .into_iter()
            .filter_map(|conj| runtime_structural_conj(types, conj, polarity, purpose, bounds, runtime_arrow_sig))
            .collect();
    }
    descr.tuples = descr
        .tuples
        .into_iter()
        .filter_map(|conj| runtime_structural_conj(types, conj, polarity, purpose, bounds, runtime_tuple_sig))
        .collect();
    descr.lists = descr
        .lists
        .into_iter()
        .filter_map(|conj| runtime_structural_conj(types, conj, polarity, purpose, bounds, runtime_list_sig))
        .collect();
    descr.resources = descr
        .resources
        .into_iter()
        .filter_map(|conj| runtime_structural_conj(types, conj, polarity, purpose, bounds, runtime_resource_sig))
        .collect();
    descr.maps = descr
        .maps
        .into_iter()
        .filter_map(|conj| runtime_structural_conj(types, conj, polarity, purpose, bounds, runtime_map_sig))
        .collect();
    types.intern(descr)
}

/// A runtime test rewrites only variables and callables, and a type with no
/// list, callable or variable at any depth has neither: its attributes say
/// it is its own envelope without a walk.
fn nothing_for_a_test_to_rewrite(types: &Types, ty: Ty, purpose: RuntimeEnvelopePurpose) -> bool {
    (purpose.is_a_test() || purpose == RuntimeEnvelopePurpose::Held) && types.ctx().attrs(&ty).path_free()
}

/// A descriptor with no variable and no structural axis: nothing in it is
/// rewritten at any polarity or purpose, so its envelope is itself.
fn is_envelope_leaf(d: &Descr) -> bool {
    d.vars.values.is_empty()
        && d.tuples.is_empty()
        && d.lists.is_empty()
        && d.resources.is_empty()
        && d.funcs.is_empty()
        && d.maps.is_empty()
}

/// The function axis reduced to the one question the runtime can ask of a
/// callable value: which CONSTRUCTION is it?
///
/// One literal per literal and one clause per clause, carrying the identity
/// and the captures -- each capture itself reduced to what a test can see of
/// it, at every depth -- and nothing else: the arrow the literal was typed at
/// is gone, because no value carries it. Where it can name no literal at all
/// the axis widens to `fun_top` rather than claim a precision the test could
/// not honour.
///
/// The CLAUSE SHAPE survives untouched, and that is the point: how a clause
/// projects is decided in exactly one place,
/// [`Types::runtime_type_predicate_callables`], and this function hands it the
/// same interned one-literal clause it would have seen unenveloped. The
/// persistence boundary rejects the impossible several-literal intersection,
/// so this path never invents a coarse fallback or a capture layout.
/// A clause domain reads a variable that has a closed bound as that bound
/// where it occurs covariantly. `None` when any variable of `descr` is
/// unbounded or the purpose is not a clause domain: the position then admits
/// anything.
fn bound_variables_reading(
    types: &mut Types,
    descr: &Descr,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<Descr> {
    if purpose != RuntimeEnvelopePurpose::ClauseDomain || descr.vars.cofinite {
        return None;
    }
    let mut reading = Descr::none();
    for var in &descr.vars.values {
        let bound = *bounds.get(var)?;
        let cx = types.ctx();
        reading = reading.union(cx, types.descr(&bound));
    }
    Some(reading)
}

fn callable_identity_clauses(
    types: &mut Types,
    funcs: &[Conj<ArrowSig>],
    purpose: RuntimeEnvelopePurpose,
) -> Vec<Conj<ArrowSig>> {
    let (ret, none) = (types.any(), types.none());
    if callable_identity_targets(funcs).is_none() {
        let arities = callable_arities(funcs, none, ret);
        return match arities.finite_elems() {
            Some(arities) => arities
                .map(|arity| Conj::pos_of(any_callable_of_arity(arity, none, ret)))
                .collect(),
            None => vec![Conj {
                pos: Vec::new(),
                neg: arities
                    .neg()
                    .finite_elems()
                    .expect("the arities a cofinite set leaves out are finite")
                    .map(|arity| any_callable_of_arity(arity, none, ret))
                    .collect(),
            }],
        };
    }
    let mut clauses = Vec::with_capacity(funcs.len());
    for clause in funcs {
        let mut pos = Vec::with_capacity(clause.pos.len());
        for (sig, lit) in clause
            .pos
            .iter()
            .filter_map(|sig| sig.lit.as_ref().map(|lit| (sig, lit)))
        {
            let captures = lit
                .captures
                .iter()
                .map(|capture| {
                    let enveloped = runtime_envelope(
                        types,
                        *capture,
                        RuntimeEnvelopePolarity::Positive,
                        purpose,
                        &Sigma::default(),
                    );
                    match purpose {
                        RuntimeEnvelopePurpose::Held => enveloped,
                        _ => types.widen_literals(&enveloped),
                    }
                })
                .collect();
            let lit = Some(ClosureLit {
                kind: CallableValueKind::Closure,
                fn_id: lit.fn_id,
                captures,
            });
            pos.push(match purpose {
                RuntimeEnvelopePurpose::Question | RuntimeEnvelopePurpose::Held => ArrowSig { lit, ..sig.clone() },
                _ => ArrowSig {
                    lit,
                    ..any_callable_of_arity(sig.args.len(), none, ret)
                },
            });
        }
        clauses.push(Conj { pos, neg: Vec::new() });
    }
    clauses
}

/// Every function of this arity asks nothing of its arguments and promises
/// nothing of its result.
fn any_callable_of_arity(arity: usize, none: Ty, any: Ty) -> ArrowSig {
    ArrowSig {
        args: vec![none; arity],
        ret: any,
        lit: None,
    }
}

fn runtime_structural_conj<T>(
    types: &mut Types,
    conj: Conj<T>,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
    transform: fn(&mut Types, T, RuntimeEnvelopePolarity, RuntimeEnvelopePurpose, &Sigma<Ty>) -> Option<T>,
) -> Option<Conj<T>> {
    let mut pos = Vec::with_capacity(conj.pos.len());
    for sig in conj.pos {
        pos.push(transform(types, sig, polarity, purpose, bounds)?);
    }
    let neg = conj
        .neg
        .into_iter()
        .filter_map(|sig| transform(types, sig, polarity.flipped(), purpose, bounds))
        .collect();
    Some(Conj { pos, neg })
}

fn runtime_tuple_sig(
    types: &mut Types,
    sig: TupleSig,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<TupleSig> {
    let elems = sig
        .elems
        .into_iter()
        .map(|ty| runtime_envelope(types, ty, polarity, purpose, bounds))
        .collect::<Vec<_>>();
    (!elems.iter().any(|ty| types.is_empty(ty))).then_some(TupleSig {
        elems,
        equal: sig.equal,
    })
}

fn runtime_arrow_sig(
    types: &mut Types,
    sig: ArrowSig,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<ArrowSig> {
    if purpose == RuntimeEnvelopePurpose::ValueEquality {
        let (none, any) = (types.core.none, types.core.any);
        return match polarity {
            RuntimeEnvelopePolarity::Positive => Some(any_callable_of_arity(sig.args.len(), none, any)),
            // A negative constraint can exclude an arity only if the
            // original signature was already unrestricted at that arity.
            RuntimeEnvelopePolarity::Negative => {
                (sig.lit.is_none() && sig.ret == any && sig.args.iter().all(|arg| *arg == none)).then_some(sig)
            }
        };
    }
    let args = sig
        .args
        .iter()
        .map(|ty| runtime_envelope(types, *ty, polarity.flipped(), purpose, bounds))
        .collect();
    let ret = runtime_envelope(types, sig.ret, polarity, purpose, bounds);
    Some(ArrowSig {
        args,
        ret,
        lit: sig.lit,
    })
}

fn runtime_list_sig(
    types: &mut Types,
    sig: ListSig,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<ListSig> {
    let Some(cons) = sig.cons else {
        return Some(sig);
    };
    let elem = runtime_envelope(types, cons.elem(), polarity, purpose, bounds);
    let head = if cons.head() == cons.elem() {
        elem
    } else {
        runtime_envelope(types, cons.head(), polarity, purpose, bounds)
    };
    // A run-time test never reaches a list's terminator: it reads cells, and
    // a cell holds its tail, not what the tail ends in. So a value that
    // passes is known to end anywhere -- except where the type names the tail
    // exactly, which the test reads (`ConsQuestion`), terminator and all.
    let last = if purpose.is_a_test() && polarity == RuntimeEnvelopePolarity::Positive {
        types.core.terminator
    } else {
        runtime_envelope(types, cons.last(), polarity, purpose, bounds)
    };
    if types.is_empty(&head) || types.is_empty(&elem) || types.is_empty(&last) {
        return sig.empty.then(ListSig::empty);
    }
    Some(ListSig {
        empty: sig.empty,
        cons: Some(ConsSig::with_copies_as_written(
            cons.tail()
                .map(|t| runtime_envelope(types, t, polarity, purpose, bounds)),
            head,
            elem,
            last,
        )),
    })
}

fn runtime_resource_sig(
    types: &mut Types,
    sig: ResourceSig,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<ResourceSig> {
    let payload = runtime_envelope(types, sig.payload, polarity, purpose, bounds);
    (!types.is_empty(&payload)).then_some(ResourceSig { payload })
}

fn runtime_map_sig(
    types: &mut Types,
    mut sig: sigs::MapSig,
    polarity: RuntimeEnvelopePolarity,
    purpose: RuntimeEnvelopePurpose,
    bounds: &Sigma<Ty>,
) -> Option<sigs::MapSig> {
    let names_module = sig.fields.contains_key(&struct_module_key());
    let cx = types.ctx();
    let limits_a_kind_of_key = sig.domains.tys().any(|ty| !cx.descr(&ty).is_full(cx));
    match (purpose, names_module, polarity) {
        // A struct question observes the module; the fields' layout is owned
        // by the settled schema and lowered operation, not the question.
        (
            RuntimeEnvelopePurpose::Predicate | RuntimeEnvelopePurpose::Question,
            true,
            RuntimeEnvelopePolarity::Positive,
        ) => {
            let any = types.any();
            sig.fields.retain(|key, _| is_struct_module_key(key));
            Some(sigs::MapSig::open(sig.fields, any))
        }
        // A struct negative naming a field cannot be tested exactly.
        // Dropping it widens in the safe direction; one naming only the
        // module names the whole family.
        (
            RuntimeEnvelopePurpose::Predicate | RuntimeEnvelopePurpose::Question,
            true,
            RuntimeEnvelopePolarity::Negative,
        ) if sig.fields.len() == 1 && !limits_a_kind_of_key => Some(sig),
        (
            RuntimeEnvelopePurpose::Predicate | RuntimeEnvelopePurpose::Question,
            true,
            RuntimeEnvelopePolarity::Negative,
        ) => None,
        // Semantic projection retains every record's field evidence. A map
        // naming no module also retains it in the runtime test surface.
        _ => {
            for field in sig.fields.values_mut() {
                field.ty = runtime_envelope(types, field.ty, polarity, purpose, bounds);
            }
            for ty in sig.domains.tys_mut() {
                *ty = runtime_envelope(types, *ty, polarity, purpose, bounds);
            }
            let required_field_is_empty = sig
                .fields
                .values()
                .any(|field| !field.optional && types.is_empty(&field.ty));
            (!required_field_is_empty).then_some(sig)
        }
    }
}

fn arrow_join_return(cx: TyCtx<'_>, d: &Descr) -> Descr {
    if d.funcs.is_empty() {
        return Descr::any();
    }
    let mut acc = Descr::none();
    for c in &d.funcs {
        if !c.neg.is_empty() || c.pos.is_empty() {
            return Descr::any();
        }
        for sig in &c.pos {
            acc = acc.union(cx, cx.descr(&sig.ret));
        }
    }
    acc
}

#[cfg(test)]
fn tuple_lit_elems(cx: TyCtx<'_>, d: &Descr) -> Option<Vec<Ty>> {
    let elems = d.as_tuple_singleton()?;
    elems.iter().all(|t| is_literal(cx, t)).then(|| elems.to_vec())
}

#[cfg(test)]
fn is_literal(cx: TyCtx<'_>, a: &Ty) -> bool {
    let d = cx.descr(a);
    d.is_singleton_literal()
        || *d == Descr::nil()
        || tuple_lit_elems(cx, d).is_some()
        || d.as_closure_lit()
            .is_some_and(|lit| lit.captures.iter().all(|capture| is_literal(cx, capture)))
}

/// Whether a key keeps the closure brands at input `slot`: a clause of the
/// body tests the slot, or the body returns it. A slot neither reads is
/// freight, and its brands erase.
fn reads_closure_identity(demand: &KeyDemand<'_>, slot: usize) -> bool {
    let tested = !matches!(
        demand.local.get(slot).unwrap_or(&DispatchDemand::Whole),
        DispatchDemand::Ignore
    );
    let returned = !matches!(
        demand.returned.get(slot).unwrap_or(&DispatchDemand::Ignore),
        DispatchDemand::Ignore
    );
    tested || returned
}

// More recursive transforms live in this module so they can thread the owning
// interner explicitly without exposing the private descriptor representation.
/// Erase every closure literal's BRAND and keep its capture TYPES, at every
/// depth (fz-6gb, fz-kdt.127).
///
/// A forwarder key must not fork on WHICH lambda travelled through it -- that
/// is freight, and forking on it drags a private copy of every library
/// function the lambda reaches. It must fork on what that lambda CLOSED OVER:
/// a body keyed at one capture type grounds its callees' capture lanes to that
/// type, so two capture types arriving through one key leave a choice no
/// static key can pin and only a runtime test could answer. Keeping the
/// capture types answers it by the key instead.
///
/// The captures are erased by this same rule, so brands nested inside a
/// captured closure go too and same-typed literals still share one body. A
/// literal with no captures has nothing left to say once its brand is gone, so
/// it erases to the bare arrow it always did.
fn erase_closure_identity(t: &mut Types, a: Ty) -> Ty {
    if !t.ctx().attrs(&a).mentions_closure_literal() {
        return t.unchanged(a);
    }
    t.map_type(
        || recursive::Mapper::EraseClosureIdentity,
        a,
        |t| erase_closure_identity_of(t, a),
    )
    .0
}

/// Every closure literal naming a function read at that function's own
/// parameter variables; its captures are read the same way.
fn canonical_closure_surface(t: &mut Types, a: Ty) -> Ty {
    if !t.ctx().attrs(&a).mentions_closure_literal() {
        return t.unchanged(a);
    }
    t.map_type(
        || recursive::Mapper::CanonicalClosureSurface,
        a,
        |t| canonical_closure_surface_of(t, a),
    )
    .0
}

fn canonical_closure_surface_of(t: &mut Types, a: Ty) -> Ty {
    let base = t.descr(&a).clone();
    let mut canon = map_recursive_inputs_with(t, base, &mut canonical_closure_surface);
    for conj in &mut canon.funcs {
        for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
            let Some(lit) = sig.lit.as_mut() else {
                continue;
            };
            lit.captures = lit.captures.iter().map(|c| canonical_closure_surface(t, *c)).collect();
            if let Some(fn_id) = lit.fn_id {
                sig.args = (0..sig.args.len())
                    .map(|pos| t.intern(Descr::var(closure_var_id(fn_id, pos))))
                    .collect();
            }
        }
    }
    t.intern(canon)
}

fn erase_closure_identity_of(t: &mut Types, a: Ty) -> Ty {
    let base = t.descr(&a).clone();
    let mut erased = map_recursive_inputs_with(t, base, &mut erase_closure_identity);
    for conj in &mut erased.funcs {
        for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
            let Some(lit) = sig.lit.take() else {
                continue;
            };
            if lit.captures.is_empty() {
                continue;
            }
            let captures = lit
                .captures
                .iter()
                .map(|capture| erase_closure_identity(t, *capture))
                .collect();
            sig.lit = Some(ClosureLit {
                kind: lit.kind,
                fn_id: None,
                captures,
            });
        }
    }
    t.intern(erased)
}

/// `enclosing` holds every lambda whose captures the type sits inside, sorted.
/// A clause with a closure of one of them is cut to `fun`; any other closure
/// keeps its captures, read under its own lambda added to `enclosing`.
fn fold_self_nested_closures(t: &mut Types, a: Ty, enclosing: &[ClosureTarget]) -> Descr {
    let mut folded = t.descr(&a).clone();
    if folded.looks_empty() {
        return folded;
    }
    for conj in &mut folded.funcs {
        let self_nested =
            conj.pos.iter().filter_map(|sig| sig.lit.as_ref()).any(|lit| {
                lit.kind == CallableValueKind::Closure && lit.fn_id.is_some_and(|id| enclosing.contains(&id))
            });
        if self_nested {
            *conj = Conj::top();
        }
    }
    folded.map_children(&mut |ty, role| match role {
        ChildRole::Value | ChildRole::StructModule => t.fold_self_nested_closures_under(&ty, enclosing),
        ChildRole::Surface | ChildRole::LiteralSurface => ty,
        ChildRole::Capture { kind, fn_id } => {
            let mut inside = enclosing.to_vec();
            if let Some(fn_id) = fn_id.filter(|_| kind == CallableValueKind::Closure) {
                inside.push(fn_id);
                inside.sort();
            }
            t.fold_self_nested_closures_under(&ty, &inside)
        }
    });
    folded
}

/// Every finite atom set widened to `atom`, at any depth a value can sit in:
/// tuple fields, list elements, record values, resource payloads and closure
/// captures. A callable's arrow arguments and return are its surface, not a
/// value, and stay as stated.
fn widen_literals(t: &mut Types, a: Ty) -> Descr {
    let base = t.descr(&a).clone();
    if base.looks_empty() {
        return base;
    }
    let mut widened = base;
    widened.map_children(&mut |ty, role| match role {
        ChildRole::Value | ChildRole::Capture { .. } => t.widen_literals(&ty),
        ChildRole::StructModule | ChildRole::Surface | ChildRole::LiteralSurface => ty,
    });
    // A subtraction that named a literal would now subtract its whole kind,
    // and take values the type held. Without it the type holds every value
    // that differs from one it held only in which atoms it names.
    widened.keep_negatives_shared_with(t.descr(&a));
    if !widened.atoms.is_none() && !widened.atoms.is_any() {
        widened.atoms = FiniteSet::any();
    }
    widened
}

fn forget_list_heads(t: &mut Types, a: Ty, map_value: fn(&mut Types, &Ty) -> Ty) -> Descr {
    let mut forgotten = t.descr(&a).clone();
    if forgotten.looks_empty() {
        return Descr::none();
    }
    // Widening what a clause holds widens the clause; widening what it
    // subtracts narrows it. Only the positives are widened.
    for cons in forgotten
        .lists
        .iter_mut()
        .flat_map(|conj| conj.pos.iter_mut())
        .filter_map(|sig| sig.cons.as_mut())
    {
        *cons = ConsSig::homogeneous(cons.elem(), cons.last());
    }
    forgotten.map_positive_children(&mut |ty, role| match role {
        ChildRole::Value => map_value(t, &ty),
        // A function that accepts more is a different, smaller set of
        // functions, so what a callable accepts and returns stays as stated.
        ChildRole::StructModule | ChildRole::Surface | ChildRole::LiteralSurface | ChildRole::Capture { .. } => ty,
    });
    forgotten
}

/// Brands erased at every depth. A brand refines the structure held in the
/// same descriptor, so releasing its slot is the whole erasure.
fn runtime_reading(t: &mut Types, a: Ty) -> Descr {
    let base = t.descr(&a).clone();
    if base.looks_empty() {
        return Descr::none();
    }
    let mut erased = map_recursive_inputs_with(t, base, &mut |t, nested| t.runtime_reading(&nested));
    erased.brands = FiniteSet::any();
    erased
}

/// Returns an interned `Ty`: every result is canonically interned in `Types`,
/// so a widened type is never an un-interned `Descr` that a caller might compare
/// or store without canonicalization.
fn refine_widen_uncached(t: &mut Types, a: Ty, b: Ty) -> Ty {
    if let (Some(l), Some(r)) = (t.descr(&a).pure_tuple().cloned(), t.descr(&b).pure_tuple().cloned())
        && l.elems.len() == r.elems.len()
        && l.equal == r.equal
    {
        let elems: Vec<Ty> = l
            .elems
            .iter()
            .zip(r.elems.iter())
            .map(|(l, r)| t.refine_widen(l, r))
            .collect();
        return t.intern(Descr::tuple_sig(TupleSig { elems, equal: l.equal }));
    }
    let any = t.any();
    let terminator = t.core.terminator;
    if let (Some(l), Some(r)) = (
        t.descr(&a).as_pure_list(any, terminator),
        t.descr(&b).as_pure_list(any, terminator),
    ) {
        let cons = match (l.cons, r.cons) {
            (Some(l), Some(r)) => Some(ConsSig::homogeneous(
                t.refine_widen(&l.elem(), &r.elem()),
                t.union(l.last(), r.last()),
            )),
            (cons, None) | (None, cons) => cons,
        };
        let d = match cons {
            Some(cons) => Descr::list_sig(ListSig {
                empty: l.empty || r.empty,
                cons: Some(cons),
            }),
            None => Descr::empty_list(),
        };
        return t.intern(d);
    }
    if let (Some(l), Some(r)) = (t.descr(&a).pure_resource(any), t.descr(&b).pure_resource(any)) {
        let payload = t.refine_widen(&l.payload, &r.payload);
        return t.resource(payload);
    }
    if let (Some(l), Some(r)) = (t.descr(&a).pure_arrow().cloned(), t.descr(&b).pure_arrow().cloned())
        && l.args.len() == r.args.len()
    {
        // Pairwise arrow-merging is only a valid economy when both clauses
        // describe the same callable value (or neither carries one).
        // Mismatched identities fall through to the union so closure
        // callsites downstream can still resolve every target.
        let merged_lit = match (&l.lit, &r.lit) {
            (None, None) => Some(None),
            (Some(lhs_lit), Some(rhs_lit))
                if lhs_lit.kind == rhs_lit.kind
                    && lhs_lit.fn_id == rhs_lit.fn_id
                    && lhs_lit.captures.len() == rhs_lit.captures.len() =>
            {
                let captures = lhs_lit
                    .captures
                    .iter()
                    .zip(&rhs_lit.captures)
                    .map(|(lhs_capture, rhs_capture)| t.refine_widen(lhs_capture, rhs_capture))
                    .collect();
                Some(Some(ClosureLit {
                    kind: lhs_lit.kind,
                    fn_id: lhs_lit.fn_id,
                    captures,
                }))
            }
            _ => None,
        };
        if let Some(lit) = merged_lit {
            let args: Vec<Ty> = l.args.iter().zip(r.args.iter()).map(|(l, r)| t.union(*l, *r)).collect();
            let ret = t.refine_widen(&l.ret, &r.ret);
            return t.intern(Descr {
                funcs: vec![Conj::pos_of(ArrowSig { args, ret, lit })],
                ..Descr::unbranded()
            });
        }
    }
    if let Some((mut sig, theirs, excluded)) = records_of_one_kind(t, a, b) {
        for (key, rv) in theirs.fields {
            if let Some(lv) = sig.fields.get_mut(&key) {
                lv.ty = t.refine_widen(&lv.ty, &rv.ty);
                lv.optional |= rv.optional;
            } else {
                sig.fields.insert(key, rv);
            }
        }
        for domain in MapDomain::ALL {
            sig.domains[domain] = t.refine_widen(&sig.domains[domain], &theirs.domains[domain]);
        }
        return t.intern(Descr::record_excluding(sig, excluded));
    }

    t.union(a, b)
}

/// The signatures of two records that name the same module, or both name none,
/// and exclude the same maps: the pairs a field-wise widening may merge.
fn records_of_one_kind(t: &Types, a: Ty, b: Ty) -> Option<(MapSig, MapSig, Vec<MapSig>)> {
    let cx = t.ctx();
    let ours = t.descr(&a).sole_record()?;
    let theirs = t.descr(&b).sole_record()?;
    (ours.excluded == theirs.excluded && sig_struct(cx, ours.sig) == sig_struct(cx, theirs.sig))
        .then(|| (ours.sig.clone(), theirs.sig.clone(), ours.excluded.to_vec()))
}

/// `a` with its variables replaced by `sigma`, for a type that has some: the
/// callers answer a variable-free type with itself before asking.
fn instantiate(t: &mut Types, a: Ty, sigma: &Sigma<Ty>) -> Descr {
    let mut base = t.descr(&a).clone();
    let mut substituted = Descr::none();
    let mut replaced = false;
    if !base.vars.cofinite {
        let mut new_set = BTreeSet::new();
        for id in &base.vars.values {
            match sigma.get(id) {
                Some(replacement) => {
                    substituted = substituted.union(t.ctx(), t.descr(replacement));
                    replaced = true;
                }
                None => {
                    new_set.insert(*id);
                }
            }
        }
        base.vars = FiniteSet::finite(new_set);
    }
    let walked = map_recursive_inputs_with(t, base, &mut |t, nested| t.instantiate(&nested, sigma));
    if replaced {
        walked.union(t.ctx(), &substituted)
    } else {
        walked
    }
}

/// Which side of a subtyping constraint the position being walked binds for.
///
/// Passing argument `W` where parameter pattern `P` is declared asserts
/// `W ⊆ σ(P)`. Every covariant slot preserves that direction; an arrow's
/// PARAMETERS reverse it, because `(w) -> r ⊆ (σp) -> σr` needs `σp ⊆ w`. So a
/// variable under an arrow parameter is bounded from ABOVE, and an upper bound
/// is not evidence about any value -- it never instantiates anything. `Unify`
/// is the third case: the two sides describe the same thing rather than
/// standing in a constraint, so every position binds and no flip applies
/// (fz-kdt.184).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BindingSide {
    Unify,
    Lower,
    Upper,
}

impl BindingSide {
    pub fn flipped(self) -> Self {
        match self {
            Self::Unify => Self::Unify,
            Self::Lower => Self::Upper,
            Self::Upper => Self::Lower,
        }
    }
}

/// One substitution walk: the bindings recorded on the `target` side, and the
/// positions already walked.
///
/// A position is a (pattern, witness, side) triple. What it binds depends on
/// nothing but that triple, and a binding is only ever kept first-come, so
/// meeting a triple again adds nothing: a type that names itself is walked
/// through one unfolding and its back edge stops there.
struct SubstWalk<'a> {
    target: BindingSide,
    sigma: &'a mut Sigma<Ty>,
    walked: HashSet<(Ty, Ty, BindingSide)>,
}

impl<'a> SubstWalk<'a> {
    fn new(target: BindingSide, sigma: &'a mut Sigma<Ty>) -> Self {
        Self {
            target,
            sigma,
            walked: HashSet::default(),
        }
    }

    fn collect(&mut self, t: &mut Types, pattern: Ty, witness: Ty, side: BindingSide) {
        if !self.walked.insert((pattern, witness, side)) {
            return;
        }
        let any = t.any();
        let (pat, wit) = (t.descr(&pattern), t.descr(&witness));
        if let Some(ids) = pure_var_ids(pat) {
            if side == self.target {
                for id in ids {
                    self.sigma.entry(id).or_insert(witness);
                }
            }
            return;
        }
        for (p, w, child_side) in aligned_children(t, any, pat, wit, side) {
            self.collect(t, p, w, child_side);
        }
    }
}

/// The aligned child positions of `pat` and `wit`, each with the side it is
/// read on.
fn aligned_children(t: &Types, any: Ty, pat: &Descr, wit: &Descr, side: BindingSide) -> Vec<(Ty, Ty, BindingSide)> {
    let mut children: Vec<(Ty, Ty, BindingSide)> = Vec::new();
    if let (Some(ps), Some(ws)) = (pat.pure_tuple(), wit.pure_tuple())
        && ps.elems.len() == ws.elems.len()
    {
        children.extend(ps.elems.iter().zip(&ws.elems).map(|(p, w)| (*p, *w, side)));
    }
    let terminator = t.core.terminator;
    if let (Some(ps), Some(ws)) = (pat.as_pure_list(any, terminator), wit.as_pure_list(any, terminator))
        && let (Some(p), Some(w)) = (ps.cons, ws.cons)
    {
        children.push((p.elem(), w.elem(), side));
        children.push((p.last(), w.last(), side));
    }
    if let (Some(ps), Some(ws)) = (pat.pure_resource(any), wit.pure_resource(any)) {
        children.push((ps.payload, ws.payload, side));
    }
    if let (Some(ps), Some(ws)) = (pat.pure_arrow(), wit.pure_arrow())
        && ps.args.len() == ws.args.len()
    {
        children.extend(ps.args.iter().zip(&ws.args).map(|(p, w)| (*p, *w, side.flipped())));
        children.push((ps.ret, ws.ret, side));
    }
    if let (Some(ps), Some(ws)) = (pat.sole_record(), wit.sole_record())
        && witness_is_of_the_patterns_struct(t.ctx(), ps.sig, ws.sig)
    {
        let fields = ps
            .sig
            .fields
            .iter()
            .filter_map(|(key, p)| ws.sig.fields.get(key).map(|w| (p.ty, w.ty, side)));
        let domains = ps
            .sig
            .domains
            .tys()
            .zip(ws.sig.domains.tys())
            .map(|(p, w)| (p, w, side));
        children.extend(fields.chain(domains));
    }
    children
}

/// `d` with each child type but a closure's captures replaced by what `f`
/// makes of it.
fn map_recursive_inputs_with(t: &mut Types, mut d: Descr, f: &mut impl FnMut(&mut Types, Ty) -> Ty) -> Descr {
    d.map_children(&mut |ty, role| match role {
        ChildRole::Capture { .. } => ty,
        _ => f(t, ty),
    });
    d
}

#[cfg(test)]
mod tuple_equality_test;

#[cfg(test)]
mod types_test;

#[cfg(test)]
mod recursive_union_test;

#[cfg(test)]
#[path = "projection_test.rs"]
mod projection_test;

#[cfg(test)]
#[path = "rewrite_test.rs"]
mod rewrite_test;

#[cfg(test)]
mod attrs_test;

#[cfg(test)]
mod walker_cost_test;

#[cfg(test)]
mod sharing_test;

#[cfg(test)]
mod map_domains_test;

#[cfg(test)]
mod list_head_test;

#[cfg(test)]
mod widening_test;

#[cfg(test)]
mod key_before_normal_form_test;

#[cfg(test)]
mod cell_difference_test;

#[cfg(test)]
mod empty_coordinate_test;

#[cfg(test)]
mod lane_union_test;

/// One member of a union that travels in lanes: the atom that names it and
/// its arity, where a bare atom has arity 0.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LaneVariant {
    pub tag: String,
    pub arity: usize,
}

/// A union of tagged tuples and bare atoms in the form it travels in lanes:
/// its members, and the type of each lane. The member table is shared with
/// every compiler `ShapeDescr::Union` laid out
/// from it.
#[derive(Debug, PartialEq, Eq)]
pub struct LaneUnion {
    pub variants: Rc<[LaneVariant]>,
    pub fields: Box<[Ty]>,
}

#[cfg(test)]
mod recursive_closure_test;
