//! Private descriptor for the interned type implementation.

use super::bits::BasicBits;
use super::conj::Conj;
use super::dnf::{dnf_diff, dnf_intersect, dnf_union, every_meet, is_dnf_top};
use super::emptiness::{func_clause_empty, list_clause_empty, resource_clause_empty, tuple_clause_empty};
use super::map_line::map_clause_empty;
use super::recursive::Question;
use super::sigs::{ArrowSig, ClosureLit, ListSig, MapField, MapSig, ResourceSig, TupleSig};
use super::{BuiltinOpaque, MapKey, Ty, TyCtx, TypeVarId};
use crate::finite_set::FiniteSet;
use fz_runtime::module_name::ModuleName;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum OpaqueTag {
    Builtin(BuiltinOpaque),
    /// `Protocol.t(...)`'s domain marker, minted by `Types::protocol_domain_of` —
    /// the sole source-reachable producer of this axis now that a user
    /// `refines`/`opaque` `@type` mints a brand instead.
    ProtocolDomain(ModuleName),
    ProtocolTarget(ModuleName),
}

impl std::fmt::Display for OpaqueTag {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Builtin(builtin) => builtin.fmt(f),
            Self::ProtocolDomain(module) => write!(f, "protocol::{module}.t"),
            Self::ProtocolTarget(module) => write!(f, "protocol-target({module})"),
        }
    }
}

/// Singleton-type precision for atoms (and the atom-shaped nominal axes:
/// opaques, brands, vars — see [`VarSet`]). Numbers deliberately have no
/// literal sets — numeric constants are values, not types.
type AtomSet = FiniteSet<String>;

/// Parametric type-variable identifier. Vars are nominal placeholders
/// distinguished only by id; the lattice cannot tell them apart from opaques.
/// The difference is at use sites: opaques are fixed (the name *is* the type);
/// vars are substituted at instantiation sites.
///
/// Per-function scoping is handled by the planner, which renames at
/// function-typing entry to ensure alpha-equivalence across signatures; the id
/// itself carries no scope.
type VarSet = FiniteSet<TypeVarId>;

#[derive(Clone, PartialEq, Eq, Hash)]
#[cfg_attr(any(test, feature = "test-support"), derive(Debug))]
pub(super) struct Descr {
    pub(super) basic: BasicBits,
    pub(super) atoms: AtomSet,
    pub(super) opaques: FiniteSet<OpaqueTag>,
    pub(super) brands: FiniteSet<String>,
    pub(super) vars: VarSet,
    pub(super) tuples: Vec<Conj<TupleSig>>,
    pub(super) lists: Vec<Conj<ListSig>>,
    pub(super) resources: Vec<Conj<ResourceSig>>,
    pub(super) funcs: Vec<Conj<ArrowSig>>,
    pub(super) maps: Vec<Conj<MapSig>>,
}

/// One record and the map signatures it excludes.
#[derive(Clone, Copy)]
pub(super) struct Record<'a> {
    pub(super) sig: &'a MapSig,
    pub(super) excluded: &'a [MapSig],
}

impl Descr {
    pub(super) fn any() -> Self {
        Self {
            basic: BasicBits::ALL,
            atoms: AtomSet::any(),
            opaques: FiniteSet::any(),
            brands: FiniteSet::any(),
            vars: VarSet::any(),
            tuples: vec![Conj::top()],
            lists: vec![Conj::top()],
            resources: vec![Conj::top()],
            funcs: vec![Conj::top()],
            maps: vec![Conj::top()],
        }
    }

    /// The builder base for a VALUE constructor: no structural content yet,
    /// and the brand slot unconstrained. `brands` is a conjunctive REFINEMENT
    /// factor, not a kind of value — an unbranded `int` admits a branded int
    /// (`Meters <: int`), so its slot is top, and `Descr::none()`'s bottom slot
    /// is what makes `none` the union identity on that axis.
    pub(super) fn unbranded() -> Self {
        Self {
            brands: FiniteSet::any(),
            ..Self::none()
        }
    }

    pub(super) fn none() -> Self {
        Self {
            basic: BasicBits::NONE,
            atoms: AtomSet::none(),
            opaques: FiniteSet::none(),
            brands: FiniteSet::none(),
            vars: VarSet::none(),
            tuples: Vec::new(),
            lists: Vec::new(),
            resources: Vec::new(),
            funcs: Vec::new(),
            maps: Vec::new(),
        }
    }

    /// Whether the type holds nothing but lists that carry no brand.
    pub(super) fn lists_alone(&self) -> bool {
        self.basic == BasicBits::NONE
            && self.atoms == AtomSet::none()
            && self.opaques == FiniteSet::none()
            && self.brands == FiniteSet::any()
            && self.vars == VarSet::none()
            && self.tuples.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty()
            && self.maps.is_empty()
    }

    pub(super) fn builtin_opaque(builtin: BuiltinOpaque) -> Self {
        let mut d = Self::unbranded();
        d.opaques = FiniteSet::lit(OpaqueTag::Builtin(builtin));
        d
    }

    pub(super) fn var(id: TypeVarId) -> Self {
        let mut d = Self::unbranded();
        d.vars = VarSet::lit(id);
        d
    }

    pub(super) fn nil() -> Self {
        Self::atom_lit("nil")
    }

    pub(super) fn bool_t() -> Self {
        let mut d = Self::unbranded();
        d.atoms = AtomSet::lit("true".to_string()).union(&AtomSet::lit("false".to_string()));
        d
    }

    pub(super) fn atom_top() -> Self {
        let mut d = Self::unbranded();
        d.atoms = AtomSet::any();
        d
    }

    /// The top of the function axis — "any callable", with no other axis. The
    /// canonical value-lane representative for every callable value: a callable's
    /// runtime layout is one word (a code pointer or a closure ref) regardless of
    /// signature or identity, so every callable shares this one lane.
    pub(super) fn fun_top() -> Self {
        let mut d = Self::unbranded();
        d.funcs = vec![Conj::top()];
        d
    }

    pub(super) fn atom_lit(name: impl Into<String>) -> Self {
        let mut d = Self::unbranded();
        d.atoms = AtomSet::lit(name.into());
        d
    }

    pub(super) fn int() -> Self {
        Self::from_basic(BasicBits::INT)
    }

    pub(super) fn float() -> Self {
        Self::from_basic(BasicBits::FLOAT)
    }

    pub(super) fn str_t() -> Self {
        Self::from_basic(BasicBits::BINARY)
    }

    pub(super) fn bitstring_no_binary() -> Self {
        Self::from_basic(BasicBits::BITSTRING_NO_BINARY)
    }

    pub(super) fn bitstring() -> Self {
        Self::from_basic(BasicBits::BITSTRING)
    }

    fn from_basic(basic: BasicBits) -> Self {
        let mut d = Self::unbranded();
        d.basic = basic;
        d
    }

    pub(super) fn resource_of(payload: Ty) -> Self {
        let mut d = Self::unbranded();
        d.resources = vec![Conj::pos_of(ResourceSig { payload })];
        d
    }

    pub(super) fn tuple_of(elems: Vec<Ty>) -> Self {
        Self::tuple_sig(TupleSig::rectangle(elems))
    }

    pub(super) fn tuple_sig(sig: TupleSig) -> Self {
        let mut d = Self::unbranded();
        d.tuples.push(Conj::pos_of(sig));
        d
    }

    pub(super) fn list_sig(sig: ListSig) -> Self {
        let mut d = Self::unbranded();
        d.lists.push(Conj::pos_of(sig));
        d
    }

    pub(super) fn list_of(elem: Ty, last: Ty) -> Self {
        Self::list_sig(ListSig::possibly_empty(elem, last))
    }

    pub(super) fn non_empty_list_of(elem: Ty, last: Ty) -> Self {
        Self::list_sig(ListSig::non_empty(elem, last))
    }

    pub(super) fn list_headed(head: Ty, elem: Ty, last: Ty) -> Self {
        Self::list_sig(ListSig::possibly_empty_headed(head, elem, last))
    }

    pub(super) fn non_empty_list_headed(head: Ty, elem: Ty, last: Ty) -> Self {
        Self::list_sig(ListSig::non_empty_headed(head, elem, last))
    }

    /// Every value that can end a list: everything but a non-empty list.
    pub(super) fn any_terminator() -> Self {
        let mut d = Self::any();
        d.lists = vec![Conj::pos_of(ListSig::empty())];
        d
    }

    pub(super) fn empty_list() -> Self {
        Self::list_sig(ListSig::empty())
    }

    pub(super) fn arrow(args: impl IntoIterator<Item = Ty>, ret: Ty) -> Self {
        let mut d = Self::unbranded();
        d.funcs.push(Conj::pos_of(ArrowSig {
            args: args.into_iter().collect(),
            ret,
            lit: None,
        }));
        d
    }

    /// Every tuple of every arity: the tuple axis's factor-less clause.
    pub(super) fn tuple_top() -> Self {
        let mut d = Self::unbranded();
        d.tuples.push(Conj::top());
        d
    }

    /// Whether every value this describes is a map: no other kind has a
    /// clause.
    pub(super) fn admits_only_maps(&self) -> bool {
        self.basic.is_empty()
            && self.atoms == AtomSet::none()
            && self.opaques == FiniteSet::none()
            && self.vars == VarSet::none()
            && self.tuples.is_empty()
            && self.lists.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty()
    }

    pub(super) fn map_top() -> Self {
        let mut d = Self::unbranded();
        d.maps.push(Conj::top());
        d
    }

    pub(super) fn map_sig(sig: MapSig) -> Self {
        let mut d = Self::unbranded();
        d.maps.push(Conj::pos_of(sig));
        d
    }

    /// The atom this type is exactly: its atoms axis holds one name and no
    /// other axis holds anything, so `int | :a` is not `:a`.
    pub(super) fn as_atom_singleton(&self) -> Option<&str> {
        if self.atoms.cofinite || self.atoms.values.len() != 1 {
            return None;
        }
        let name = self.atoms.values.iter().next()?;
        (*self == Self::atom_lit(name.as_str())).then_some(name.as_str())
    }

    pub(super) fn atom_literals(&self) -> Option<Vec<String>> {
        (!self.atoms.cofinite).then(|| self.atoms.values.iter().cloned().collect())
    }

    pub(super) fn as_opaque_singleton(&self) -> Option<String> {
        (!self.opaques.cofinite && self.opaques.values.len() == 1)
            .then(|| {
                self.opaques.values.iter().next().and_then(|tag| match tag {
                    OpaqueTag::ProtocolDomain(module) => Some(module.dotted()),
                    OpaqueTag::Builtin(_) | OpaqueTag::ProtocolTarget(_) => None,
                })
            })
            .flatten()
    }

    pub(super) fn as_builtin_opaque_singleton(&self) -> Option<BuiltinOpaque> {
        (!self.opaques.cofinite && self.opaques.values.len() == 1)
            .then(|| match self.opaques.values.iter().next() {
                Some(OpaqueTag::Builtin(builtin)) => Some(*builtin),
                _ => None,
            })
            .flatten()
    }

    #[cfg(test)]
    pub(super) fn as_brand_singleton(&self) -> Option<&str> {
        (!self.brands.cofinite && self.brands.values.len() == 1)
            .then(|| self.brands.values.iter().next().map(String::as_str))
            .flatten()
    }

    #[cfg(test)]
    pub(super) fn as_tuple_singleton(&self) -> Option<&[Ty]> {
        if self.basic.is_empty()
            && self.atoms.is_none()
            && self.opaques.is_none()
            && self.brands.is_any()
            && self.vars.is_none()
            && self.lists.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty()
            && self.maps.is_empty()
            && self.tuples.len() == 1
            && self.tuples[0].neg.is_empty()
            && self.tuples[0].pos.len() == 1
        {
            Some(&self.tuples[0].pos[0].elems)
        } else {
            None
        }
    }

    pub(super) fn as_closure_lit(&self) -> Option<&ClosureLit> {
        (self.funcs.len() == 1 && self.funcs[0].neg.is_empty() && self.funcs[0].pos.len() == 1)
            .then(|| self.funcs[0].pos[0].lit.as_ref())
            .flatten()
    }

    pub(super) fn is_singleton_literal(&self) -> bool {
        // Only atoms have singleton types; numeric constants are values.
        self.as_atom_singleton().is_some()
    }

    pub(super) fn max_tuple_arity(&self) -> usize {
        self.tuples
            .iter()
            .flat_map(|c| c.pos.iter().map(|sig| sig.elems.len()))
            .max()
            .unwrap_or(0)
    }

    /// Replacing a map field with the very same interned type changes no
    /// descriptor. Returning `None` keeps that proof at the structural owner,
    /// so callers can retain their existing `Ty` without rebuilding and
    /// re-interning this descriptor.
    ///
    /// A clause with no positive signature is every map; after the write it
    /// is every map that holds `key`. What a clause excludes about `key`
    /// described the value the key held before, so an exclusion that limits
    /// `key`, by naming it or through its kind's domain, goes; one that
    /// leaves `key` unconstrained still holds of the map that results.
    /// `any` is the caller's interned `any`.
    pub(super) fn refine_map_field(&self, cx: TyCtx<'_>, key: &MapKey, vt: Ty, any: Ty) -> Option<Descr> {
        let refined = MapField::required(vt);
        let limits_key = |sig: &MapSig| sig.limits_key(cx, key);
        let changed = self.maps.iter().any(|clause| {
            clause.pos.is_empty()
                || clause.pos.iter().any(|sig| sig.fields.get(key) != Some(&refined))
                || clause.neg.iter().any(limits_key)
        });
        if !changed {
            return None;
        }
        let mut out = self.clone();
        for clause in &mut out.maps {
            if clause.pos.is_empty() {
                clause.pos.push(MapSig::open(BTreeMap::new(), any));
            }
            for sig in &mut clause.pos {
                sig.fields.insert(key.clone(), refined);
            }
            clause.neg.retain(|sig| !limits_key(sig));
        }
        Some(out)
    }

    /// This type read as ONE list signature, when it is purely a list and
    /// nothing else.
    ///
    /// `any_ty` and `terminator_ty` are the caller's interned `any` and
    /// [`Descr::any_terminator`], and they are what the axis TOP is read as:
    /// `types::axis` writes every axis's top as the clause with no factors, so
    /// the widest list carries no sig for this to borrow and the widest one
    /// has to be built. Every other clause shape answers from what it stores.
    pub(super) fn as_pure_list(&self, any_ty: Ty, terminator_ty: Ty) -> Option<ListSig> {
        self.pure_axis(&self.lists, || ListSig::possibly_empty(any_ty, terminator_ty))
            .filter(|_| {
                self.tuples.is_empty() && self.resources.is_empty() && self.funcs.is_empty() && self.maps.is_empty()
            })
    }

    /// True when this type is purely the list FAMILY — one or more list
    /// alternatives (e.g. `[int] | []`) and nothing on any other axis. Unlike
    /// [`as_pure_list`](Self::as_pure_list) it admits a union of list shapes, so
    /// the addressed convergence class can collapse a recursive list-family slot
    /// (`[int] | []`) to one addressed-element list rather than leaving the union
    /// uncollapsed (fz-f98.14.10.2).
    pub(super) fn is_pure_list_family(&self) -> bool {
        self.axis_free()
            && !self.lists.is_empty()
            && self.tuples.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty()
            && self.maps.is_empty()
    }

    /// True when some tuple, list, resource or map alternative has children to
    /// look into.
    pub(super) fn has_constructors(&self) -> bool {
        !(self.tuples.is_empty() && self.lists.is_empty() && self.resources.is_empty() && self.maps.is_empty())
    }

    pub(super) fn scalar_part(&self) -> Self {
        Self {
            basic: self.basic,
            atoms: self.atoms.clone(),
            opaques: self.opaques.clone(),
            brands: self.brands.clone(),
            vars: self.vars.clone(),
            ..Self::none()
        }
    }

    pub(super) fn projection_alternatives(&self) -> Option<Vec<Descr>> {
        if !self.axis_free() {
            return None;
        }
        let populated_axes = [
            !self.tuples.is_empty(),
            !self.lists.is_empty(),
            !self.resources.is_empty(),
            !self.funcs.is_empty(),
            !self.maps.is_empty(),
        ]
        .into_iter()
        .filter(|populated| *populated)
        .count();
        if populated_axes != 1 {
            return None;
        }
        if self.tuples.len() > 1 {
            return Some(one_per_clause(&self.tuples, |alternative| &mut alternative.tuples));
        }
        if self.lists.len() > 1 {
            return Some(one_per_clause(&self.lists, |alternative| &mut alternative.lists));
        }
        if self.maps.len() > 1 {
            return Some(one_per_clause(&self.maps, |alternative| &mut alternative.maps));
        }
        None
    }

    /// The tuples of `held` less `cuts`.
    pub(super) fn of_tuple(held: TupleSig, cuts: Vec<TupleSig>) -> Self {
        Self {
            tuples: vec![Conj {
                pos: vec![held],
                neg: cuts,
            }],
            ..Self::unbranded()
        }
    }

    /// The maps of `held` less `cuts`.
    pub(super) fn of_map(held: MapSig, cuts: Vec<MapSig>) -> Self {
        Self {
            maps: vec![Conj {
                pos: vec![held],
                neg: cuts,
            }],
            ..Self::unbranded()
        }
    }

    /// A type that is one tuple signature less others, as the two.
    pub(super) fn cut_tuple(&self) -> Option<(&TupleSig, &[TupleSig])> {
        let (held, cuts) = sole_cut_clause(&self.tuples)?;
        (*self == Self::of_tuple(held.clone(), cuts.to_vec())).then_some((held, cuts))
    }

    /// A type that is one map signature less others, as the two.
    pub(super) fn cut_map(&self) -> Option<(&MapSig, &[MapSig])> {
        let (held, cuts) = sole_cut_clause(&self.maps)?;
        (*self == Self::of_map(held.clone(), cuts.to_vec())).then_some((held, cuts))
    }

    /// A union of functions as one descriptor per function, or `None` for a
    /// type that is not purely callable or holds a single function.
    pub(super) fn callable_alternatives(&self) -> Option<Vec<Descr>> {
        (self.is_pure_callable() && self.funcs.len() > 1)
            .then(|| one_per_clause(&self.funcs, |alternative| &mut alternative.funcs))
    }

    pub(super) fn pure_tuple(&self) -> Option<&TupleSig> {
        self.axis_free()
            .then_some(())
            .and_then(|_| single_positive(&self.tuples))
            .filter(|_| {
                self.lists.is_empty() && self.resources.is_empty() && self.funcs.is_empty() && self.maps.is_empty()
            })
    }

    /// This type read as ONE resource signature. `any_ty` spells the axis top's
    /// payload, for the reason [`as_pure_list`](Self::as_pure_list) states.
    pub(super) fn pure_resource(&self, any_ty: Ty) -> Option<ResourceSig> {
        self.pure_axis(&self.resources, || ResourceSig { payload: any_ty })
            .filter(|_| {
                self.tuples.is_empty() && self.lists.is_empty() && self.funcs.is_empty() && self.maps.is_empty()
            })
    }

    /// One axis's single clause read as one signature: the sig it stores, or
    /// `widest` where the clause is the axis's top and stores none.
    ///
    /// Only the list and resource axes have a `widest` to name. Every tuple is
    /// not one `TupleSig` (arity is unbounded), every map is not one `MapSig`
    /// (tags are), and every callable is not one `ArrowSig`, so the tuple, map
    /// and arrow readers below answer `None` for their axis top and are right
    /// to.
    fn pure_axis<T: Clone>(&self, clauses: &[Conj<T>], widest: impl FnOnce() -> T) -> Option<T> {
        if !self.axis_free() {
            return None;
        }
        match clauses {
            [clause] if clause.is_top() => Some(widest()),
            _ => single_positive(clauses).cloned(),
        }
    }

    pub(super) fn pure_arrow(&self) -> Option<&ArrowSig> {
        self.axis_free()
            .then_some(())
            .and_then(|_| single_positive(&self.funcs))
            .filter(|_| {
                self.tuples.is_empty() && self.lists.is_empty() && self.resources.is_empty() && self.maps.is_empty()
            })
    }

    /// True when this type is purely a callable — one or more function clauses
    /// and nothing on any other axis. Unlike [`pure_arrow`] it admits a UNION of
    /// clauses (an opaque join of functions). `any` is excluded: it is not
    /// `axis_free`. This is the layout test for "this value is a callable word"
    /// driving the value-lane collapse.
    pub(super) fn is_pure_callable(&self) -> bool {
        self.axis_free()
            && !self.funcs.is_empty()
            && self.tuples.is_empty()
            && self.lists.is_empty()
            && self.resources.is_empty()
            && self.maps.is_empty()
    }

    /// True when some value of this type is known to be something other than
    /// a callable: it has a basic, atom, opaque, tuple, list, resource or map
    /// part. A type variable says nothing either way, so a variable alone
    /// does not count.
    pub(super) fn admits_non_callable(&self) -> bool {
        !self.basic.is_empty()
            || !self.atoms.is_none()
            || !self.opaques.is_none()
            || !self.tuples.is_empty()
            || !self.lists.is_empty()
            || !self.resources.is_empty()
            || !self.maps.is_empty()
    }

    /// The one record this type is, with whatever it excludes: an open map
    /// known to be no struct is its fields less the maps that name a module.
    pub(super) fn sole_record(&self) -> Option<Record<'_>> {
        let maps_only = self.axis_free()
            && self.tuples.is_empty()
            && self.lists.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty();
        let [clause] = self.maps.as_slice() else {
            return None;
        };
        let [sig] = clause.pos.as_slice() else {
            return None;
        };
        maps_only.then_some(Record {
            sig,
            excluded: &clause.neg,
        })
    }

    pub(super) fn record_excluding(sig: MapSig, excluded: Vec<MapSig>) -> Self {
        let mut d = Self::unbranded();
        d.maps.push(Conj {
            pos: vec![sig],
            neg: excluded,
        });
        d
    }

    fn axis_free(&self) -> bool {
        self.basic.is_empty()
            && self.atoms.is_none()
            && self.opaques.is_none()
            && self.brands.is_any()
            && self.vars.is_none()
    }

    /// The structural union carries nothing — the descriptor denotes the empty
    /// set however its brand slot reads.
    fn structure_looks_empty(&self) -> bool {
        self.basic.is_empty()
            && self.atoms.is_none()
            && self.opaques.is_none()
            && self.vars.is_none()
            && self.tuples.is_empty()
            && self.lists.is_empty()
            && self.resources.is_empty()
            && self.funcs.is_empty()
            && self.maps.is_empty()
    }

    /// A refinement of nothing is nothing, and a value carries at most one
    /// brand, so an empty brand slot (`Meters and Feet`) is empty too.
    ///
    /// Several DESCRIPTOR shapes reach the bottom — an empty slot over
    /// inhabited kind axes, empty kind axes under a slot still at top — and
    /// this is the test that recognizes all of them, so descriptor arithmetic
    /// can treat the bottom as the union identity before any id exists. After
    /// `Types::intern` those shapes are one interned identity, and
    /// `Types::is_empty(t)` holds exactly when `t` is `none()`.
    pub(super) fn looks_empty(&self) -> bool {
        self.brands.is_none() || self.structure_looks_empty()
    }

    /// Whether this descriptor denotes EVERY value.
    ///
    /// [`looks_full`](Self::looks_full) proves it structurally and answers
    /// almost every ask, but it is INCOMPLETE: an axis can denote its whole
    /// kind without being written as its top. The callable axis is the one
    /// intern leaves unabsorbed (`types::axis` says why), so
    /// `(int) -> int ∨ ¬((int) -> int)` is every callable in two clauses, and
    /// a descriptor carrying it is `any` that does not look full. The semantic
    /// check behind it is reached only for a descriptor that already meets
    /// every necessary condition — every scalar axis saturated and every
    /// structural axis inhabited — which keeps the negation it costs off the
    /// common path. It mints nothing: the question is asked of descriptors.
    ///
    /// This is the ONE implementation of "is this everything". A structural
    /// answer alone reports a false difference wherever the two spellings of
    /// `any` diverge, and both the axis absorber and the canonical rendering
    /// ask it.
    pub(super) fn is_full(&self, cx: TyCtx<'_>) -> bool {
        if self.looks_full() {
            return true;
        }
        let saturated = self.basic == BasicBits::ALL
            && self.atoms.is_any()
            && self.opaques.is_any()
            && self.brands.is_any()
            && self.vars.is_any()
            && !self.tuples.is_empty()
            && !self.lists.is_empty()
            && !self.resources.is_empty()
            && !self.funcs.is_empty()
            && !self.maps.is_empty();
        saturated && Descr::any().is_subtype(cx, self)
    }

    /// The structural half of [`is_full`](Self::is_full): every axis written as
    /// its top. Sound, never complete — ask `is_full` unless the caller wants
    /// the spelling rather than the denotation.
    pub(super) fn looks_full(&self) -> bool {
        self.basic == BasicBits::ALL
            && self.atoms.is_any()
            && self.opaques.is_any()
            && self.brands.is_any()
            && self.vars.is_any()
            && is_dnf_top(&self.tuples)
            && is_dnf_top(&self.lists)
            && is_dnf_top(&self.resources)
            && is_dnf_top(&self.funcs)
            && is_dnf_top(&self.maps)
    }

    /// The brand slot joins pointwise, which is exact whenever the operands
    /// agree on one factor (`Meters | int = int`, `Meters | Feet` = the two
    /// brands over one inner) and a hull when they differ on both
    /// (`Meters | utf8` widens to "int or binary, any brand").
    ///
    /// A BOTTOM is the identity first, before any of that. This runs on
    /// descriptors, BEFORE interning, and there the bottom has several shapes
    /// — a structural meet (`int and binary`) empties the kind axes and leaves
    /// the slot at top, a brand meet (`Meters and Feet`) empties the slot and
    /// leaves the kind axes inhabited. A pointwise hull would read an EMPTY
    /// operand's factors as constraints and widen the other side by them:
    /// `nothing | Meters(int)` would answer `int`.
    /// [`looks_empty`](Self::looks_empty) recognizes every shape, and asking
    /// it here is what keeps `∅ ∪ x = x` a law of the arithmetic rather than a
    /// property of the one identity interning later assigns.
    pub(super) fn union(&self, _cx: TyCtx<'_>, other: &Descr) -> Descr {
        if self.looks_empty() {
            // A join of two nothings is THE nothing: answering with either
            // operand would make the join non-commutative in the interned id
            // it produces, for no gain.
            return if other.looks_empty() {
                Descr::none()
            } else {
                other.clone()
            };
        }
        if other.looks_empty() {
            return self.clone();
        }
        Descr {
            basic: self.basic.union(other.basic),
            atoms: self.atoms.union(&other.atoms),
            opaques: self.opaques.union(&other.opaques),
            brands: self.brands.union(&other.brands),
            vars: self.vars.union(&other.vars),
            tuples: dnf_union(&self.tuples, &other.tuples),
            lists: dnf_union(&self.lists, &other.lists),
            resources: dnf_union(&self.resources, &other.resources),
            funcs: dnf_union(&self.funcs, &other.funcs),
            maps: dnf_union(&self.maps, &other.maps),
        }
    }

    /// Exact on every axis: a rectangle meets a rectangle. Two brands over one
    /// inner meet at an EMPTY slot, which is what makes `Meters and Feet`
    /// empty — a value carries at most one brand.
    pub(super) fn intersect(&self, other: &Descr) -> Descr {
        Descr {
            basic: self.basic.intersect(other.basic),
            atoms: self.atoms.intersect(&other.atoms),
            opaques: self.opaques.intersect(&other.opaques),
            brands: self.brands.intersect(&other.brands),
            vars: self.vars.intersect(&other.vars),
            tuples: dnf_intersect(&self.tuples, &other.tuples),
            lists: dnf_intersect(&self.lists, &other.lists),
            resources: dnf_intersect(&self.resources, &other.resources),
            funcs: dnf_intersect(&self.funcs, &other.funcs),
            maps: dnf_intersect(&self.maps, &other.maps),
        }
    }

    /// Our structure minus `other`'s, axis by axis, keeping our brand slot —
    /// the structural factor [`diff`](Self::diff) subtracts on its own.
    ///
    /// There is deliberately no whole-descriptor `neg`: the complement of a
    /// refinement is `¬structure` OR `structure with another brand`, two
    /// rectangles this representation cannot hold at once, so it could only
    /// widen to `any` — a "negation" that forgets the brand entirely. `diff`
    /// subtracts the two factors separately instead and stays exact, so
    /// difference, not complement, is the primitive callers get.
    fn diff_structure(&self, other: &Descr) -> Descr {
        Descr {
            brands: self.brands.clone(),
            basic: self.basic.intersect(other.basic.neg()),
            atoms: self.atoms.diff(&other.atoms),
            opaques: self.opaques.diff(&other.opaques),
            vars: self.vars.diff(&other.vars),
            tuples: dnf_diff(&self.tuples, &other.tuples),
            lists: dnf_diff(&self.lists, &other.lists),
            resources: dnf_diff(&self.resources, &other.resources),
            funcs: dnf_diff(&self.funcs, &other.funcs),
            maps: dnf_diff(&self.maps, &other.maps),
        }
    }

    /// `(S, B) \ (S', B') = (S \ S', B) union (S and S', B \ B')` — a union of
    /// two rectangles, of which this representation holds one. Three cases
    /// collapse it to one and are EXACT, and they are the cases a brand model
    /// actually produces:
    ///
    /// - the subtrahend's slot covers ours: the second rectangle is empty, so
    ///   the structural subtraction alone answers. `Meters \ int` is empty (a
    ///   brand is inside its inner);
    /// - the slots are disjoint: the subtrahend removes nothing, so `Meters \
    ///   Feet` is `Meters`;
    /// - the structures are equal — a brand beside its own inner, which is how
    ///   `mint_brand` builds one: the first rectangle is empty, so the slot
    ///   subtraction alone answers. `int \ Meters` is "an int not branded
    ///   Meters", which keeps `int` inhabited without swallowing `Meters`.
    ///
    /// What is left over-approximates: partial slot overlap across DIFFERENT
    /// structures (`(Meters | utf8) \ Meters`) is two rectangles that no
    /// single descriptor holds, so the whole minuend is returned. Every
    /// consumer asks `diff(..).is_empty()`, where a too-big difference can only
    /// answer `is_subtype = false`.
    pub(super) fn diff(&self, other: &Descr) -> Descr {
        if other.brands.contains_all(&self.brands) {
            return self.diff_structure(other);
        }
        if !self.brands.overlaps(&other.brands) {
            return self.clone();
        }
        if self.same_structure_by_construction(other) {
            let mut d = self.clone();
            d.brands = self.brands.intersect(&other.brands.neg());
            return d;
        }
        self.clone()
    }

    /// SYNTACTICALLY equal on every kind axis — the two descriptors differ, if
    /// at all, only in their brand slot. It is exact where it matters BY
    /// CONSTRUCTION: `mint_brand` builds a refinement by cloning its inner's
    /// structure, so a brand and its inner are literally equal here. It stays
    /// syntactic on purpose — asking whether the two structures are
    /// EQUIVALENT would call `is_equiv` -> `is_subtype` -> `diff` -> here, a
    /// recursion the emptiness path does not guard. Interned children
    /// compare by id, so two ids denoting one type answer `false` and cost
    /// precision, never soundness.
    fn same_structure_by_construction(&self, other: &Descr) -> bool {
        self.basic == other.basic
            && self.atoms == other.atoms
            && self.opaques == other.opaques
            && self.vars == other.vars
            && self.tuples == other.tuples
            && self.lists == other.lists
            && self.resources == other.resources
            && self.funcs == other.funcs
            && self.maps == other.maps
    }

    pub(super) fn is_empty(&self, cx: TyCtx<'_>) -> bool {
        if !cx.reaches_recursion(self) {
            return self.is_empty_walked(cx);
        }
        cx.recursion.assume(
            Question::Empty(self),
            || cx.answer_lifetime(self),
            || self.is_empty_walked(cx),
        )
    }

    fn is_empty_walked(&self, cx: TyCtx<'_>) -> bool {
        self.brands.is_none()
            || self.basic.is_empty()
                && self.atoms.is_none()
                && self.opaques.is_none()
                && self.vars.is_none()
                && self.tuples.iter().all(|c| tuple_clause_empty(cx, c))
                && self.lists.iter().all(|c| list_clause_empty(cx, c))
                && self.resources.iter().all(|c| resource_clause_empty(cx, c))
                && self.funcs.iter().all(|c| func_clause_empty(cx, c))
                && self.maps.iter().all(|c| map_clause_empty(cx, c))
    }

    /// `self.diff(other).is_empty(cx)`, answered axis by axis on borrowed
    /// clauses so no difference descriptor is built.
    ///
    /// When `other`'s brand slot covers ours the difference is the structural
    /// subtraction under our own slot, so emptiness is an empty slot or every
    /// axis of ours lying inside `other`'s. In the other two cases of
    /// [`diff`](Self::diff) our slot is inhabited and the difference keeps
    /// every kind axis of `self`, so it is empty exactly when `self` is.
    pub(super) fn is_subtype(&self, cx: TyCtx<'_>, other: &Descr) -> bool {
        if !(cx.reaches_recursion(self) || cx.reaches_recursion(other)) {
            return self.is_subtype_walked(cx, other);
        }
        cx.recursion.assume(
            Question::Subtype(self, other),
            || cx.answer_lifetime(self).max(cx.answer_lifetime(other)),
            || self.is_subtype_walked(cx, other),
        )
    }

    fn is_subtype_walked(&self, cx: TyCtx<'_>, other: &Descr) -> bool {
        if !other.brands.contains_all(&self.brands) {
            return self.is_empty(cx);
        }
        self.brands.is_none()
            || other.basic.contains_all(self.basic)
                && other.atoms.contains_all(&self.atoms)
                && other.opaques.contains_all(&self.opaques)
                && other.vars.contains_all(&self.vars)
                && clauses_within(cx, &self.tuples, &other.tuples, tuple_clause_empty)
                && clauses_within(cx, &self.lists, &other.lists, list_clause_empty)
                && clauses_within(cx, &self.resources, &other.resources, resource_clause_empty)
                && clauses_within(cx, &self.funcs, &other.funcs, func_clause_empty)
                && clauses_within(cx, &self.maps, &other.maps, map_clause_empty)
    }

    /// `self.intersect(other).is_empty(cx)`, answered axis by axis on borrowed
    /// clauses so no meet descriptor is built.
    ///
    /// The brand slot and the finite scalar axes meet exactly when their
    /// members overlap; a structural axis is decided only where both sides
    /// have clauses, because an axis one side lacks meets in nothing.
    pub(super) fn is_disjoint(&self, cx: TyCtx<'_>, other: &Descr) -> bool {
        if !(cx.reaches_recursion(self) || cx.reaches_recursion(other)) {
            return self.is_disjoint_walked(cx, other);
        }
        cx.recursion.assume(
            Question::Disjoint(self, other),
            || cx.answer_lifetime(self).max(cx.answer_lifetime(other)),
            || self.is_disjoint_walked(cx, other),
        )
    }

    fn is_disjoint_walked(&self, cx: TyCtx<'_>, other: &Descr) -> bool {
        !self.brands.overlaps(&other.brands)
            || self.basic.intersect(other.basic).is_empty()
                && !self.atoms.overlaps(&other.atoms)
                && !self.opaques.overlaps(&other.opaques)
                && !self.vars.overlaps(&other.vars)
                && clauses_disjoint(cx, &self.tuples, &other.tuples, tuple_clause_empty)
                && clauses_disjoint(cx, &self.lists, &other.lists, list_clause_empty)
                && clauses_disjoint(cx, &self.resources, &other.resources, resource_clause_empty)
                && clauses_disjoint(cx, &self.funcs, &other.funcs, func_clause_empty)
                && clauses_disjoint(cx, &self.maps, &other.maps, map_clause_empty)
    }

    pub(super) fn has_known_runtime_kinds(&self) -> bool {
        self.vars.is_none() && !self.opaques.cofinite && self.opaques.values.iter().all(is_runtime_kind)
    }
}

/// A C pointer is represented by an integer. These other builtins retain
/// their distinct kinds when the caller only knows their static type.
pub(super) fn is_runtime_kind(tag: &OpaqueTag) -> bool {
    matches!(
        tag,
        OpaqueTag::Builtin(BuiltinOpaque::Pid | BuiltinOpaque::Ref | BuiltinOpaque::Destination)
    )
}

/// Whether `ours ∧ ¬theirs` is empty on one structural axis. A product is
/// built only where both sides have clauses: no clause of `theirs` leaves
/// each clause of `ours` as it is, and no clause of `ours` leaves nothing to
/// test.
fn clauses_within<T: Clone + PartialEq>(
    cx: TyCtx<'_>,
    ours: &[Conj<T>],
    theirs: &[Conj<T>],
    clause_empty: impl Fn(TyCtx<'_>, &Conj<T>) -> bool,
) -> bool {
    if ours.is_empty() {
        return true;
    }
    if theirs.is_empty() {
        return ours
            .iter()
            .all(|c| c.pos.iter().any(|p| c.neg.contains(p)) || clause_empty(cx, c));
    }
    dnf_diff(ours, theirs).iter().all(|c| clause_empty(cx, c))
}

/// Whether `ours ∧ theirs` is empty on one structural axis: every pair of
/// clauses meets in nothing. Each pair is judged as it is met, so the product
/// is never built, and the first pair that meets ends the walk.
fn clauses_disjoint<T: Clone + PartialEq>(
    cx: TyCtx<'_>,
    ours: &[Conj<T>],
    theirs: &[Conj<T>],
    clause_empty: impl Fn(TyCtx<'_>, &Conj<T>) -> bool,
) -> bool {
    every_meet(ours, theirs, |met| clause_empty(cx, met))
}

/// Each clause of one axis as a descriptor that holds that clause alone.
fn one_per_clause<T: Clone>(clauses: &[Conj<T>], axis: impl Fn(&mut Descr) -> &mut Vec<Conj<T>>) -> Vec<Descr> {
    clauses
        .iter()
        .cloned()
        .map(|clause| {
            let mut alternative = Descr::unbranded();
            axis(&mut alternative).push(clause);
            alternative
        })
        .collect()
}

fn sole_cut_clause<T>(clauses: &[Conj<T>]) -> Option<(&T, &[T])> {
    let [Conj { pos, neg }] = clauses else {
        return None;
    };
    let [held] = pos.as_slice() else {
        return None;
    };
    (!neg.is_empty()).then_some((held, neg.as_slice()))
}

fn single_positive<T>(clauses: &[Conj<T>]) -> Option<&T> {
    let [clause] = clauses else {
        return None;
    };
    if !clause.neg.is_empty() {
        return None;
    }
    let [sig] = clause.pos.as_slice() else {
        return None;
    };
    Some(sig)
}
