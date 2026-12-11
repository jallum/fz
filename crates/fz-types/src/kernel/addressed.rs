//! Addressed type variables and the addressed-arrow builder.
//!
//! A type variable's canonical identity is its *structural address* in a
//! signature, not an encounter-order counter:
//!
//! ```text
//! @spec foo(a, {b, c}, d)   -->  (a0, {a1_0, a1_1}, a2 -> r0)
//! @spec flibble(t, t) :: t  -->  (a0, a0 -> a0)
//! ```
//!
//! parameter `i` addresses to `a{i}`; the result slot to `r0`; component `j`
//! of the slot at address `P` to `P_j`. A *name*'s canonical id is the address
//! of its **first occurrence** (pre-order: params left-to-right, result last);
//! repeats reuse it. Because the address is the structural path, `d` in `foo`
//! is `a2` regardless of how many fields the second parameter's tuple holds —
//! adding a field never renumbers `d`. This is what encounter-order numbering
//! cannot express — it would call `d` `a3` and drift when the tuple grows — and
//! is why the addressed arrow replaced it outright (fz-hwn.27.8 retired the last
//! encounter canonicalizer, `alpha_normalize_vars`).
//!
//! Addresses are interned ([`Types::address_id`]) so that
//! [`Types::param_alpha`]`(0)` always yields the same `a0`: structurally
//! identical signatures build byte-identical arrows, and the hash-consing
//! interner folds each alpha-equivalence class to one integer by construction.
//!
//! This is the construction-root machinery for the Addressed Arrow (fz-hwn.27);
//! it lands beside the old per-position normalization and is wired into the
//! resolver (fz-hwn.27.3) and the activation-key mint (fz-hwn.27.6) later.

use crate::fast_hash::{HashMap, HashSet};

use std::cell::OnceCell;
use std::collections::BTreeSet;

use super::children::ChildRole;
use super::closure_surface_var::closure_return_owner;
use super::conj::Conj;
use super::descr::Descr;
use super::sigs::ConsSig;
use super::{Ty, TypeVarId, Types, closure_ret_var_id, pure_var_ids};
use crate::finite_set::FiniteSet;
use crate::types::ClosureTarget;

/// One step of a structural address. A full address is a `&[AddrStep]` path
/// rooted at a parameter or the result slot.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AddrStep {
    /// Parameter `i` of the arrow (top level).
    Param(u16),
    /// The arrow's result slot.
    Result,
    /// Capture `i` of a closure literal attached to the current arrow.
    Capture(u16),
    /// Field `j` of the tuple at the current address.
    Field(u16),
    /// Alternative `k` of a tuple union at the current address.
    Variant(u16),
    /// The first cell of the list at the current address, when its type says
    /// more of it than of the other cells.
    Head,
    /// The element of the list at the current address.
    Elem,
    /// The terminator of the list at the current address.
    Last,
    /// The stored suffix of a constructed list cell.
    Tail,
    /// The payload of the resource at the current address.
    Payload,
    /// Child `j` (by position) of the map at the current address: its fields
    /// in key order, then its domains.
    MapField(u16),
    /// Disambiguator for the `k`-th variable when a single node carries a
    /// union of several variables (rare in signatures).
    VarSlot(u32),
    /// Provenance carried by an addressed provisional literal result.
    LiteralReturn(ClosureTarget),
}

/// Which binder owns addresses encountered while walking a type.
///
/// Ordinary values are embedded in the surrounding slot, so even an address
/// left by a prior surface is rewritten under that slot. `ArrowSig::args` and
/// `ArrowSig::ret` form an explicit callable binder of their own; addresses
/// already established inside that surface remain stable when the callable is
/// embedded elsewhere.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AddressOwner {
    EmbeddedValue,
    CallableSurface,
    CapturedValue,
}

#[derive(Default)]
struct AddressCorrelations {
    /// Variables owned by the addressed value surface as a whole.
    values: AddressedNames,
    /// Established callable addresses under the original input being visited.
    callable_addresses: Option<CallableAddresses>,
    /// One correlation frame per enclosing callable binder.
    binders: Vec<BinderCorrelations>,
    /// Present while the walk only reads: it builds no type.
    reading: Option<Reading>,
}

/// A walk that asks whether any variable would move, and builds nothing.
#[derive(Default)]
struct Reading {
    /// The recursive types the walk is below. One met again below itself is
    /// taken as unchanged: if no variable moves, its members' equations are
    /// the ones they already solve.
    below: Vec<(AddressOwner, Ty)>,
    /// Whether a variable would move.
    moved: bool,
}

#[derive(Default)]
struct BinderCorrelations {
    /// Originals that participate in this arrow's args or result.
    surface: HashMap<TypeVarId, TypeVarId>,
    /// Originals introduced by this arrow's literal captures.
    captures: AddressedNames,
}

#[derive(Default)]
struct AddressedNames {
    originals: HashMap<TypeVarId, TypeVarId>,
    occurrences: HashMap<TypeVarId, u32>,
}

/// Existing callable-surface identities retained from one original input.
struct CallableAddresses {
    root: Ty,
    retained: OnceCell<HashSet<TypeVarId>>,
}

impl CallableAddresses {
    fn new(root: Ty) -> Self {
        Self {
            root,
            retained: OnceCell::new(),
        }
    }

    fn occupies(&self, types: &Types, path: &[AddrStep]) -> bool {
        let Some(id) = types.address_vars.get(path) else {
            return false;
        };
        self.retained.get_or_init(|| self.collect(types)).contains(id)
    }

    fn collect(&self, types: &Types) -> HashSet<TypeVarId> {
        let mut retained = HashSet::default();
        let mut seen = HashSet::default();
        let mut pending = vec![(self.root, false)];
        while let Some((ty, in_surface)) = pending.pop() {
            if !types.has_vars(&ty) || !seen.insert((ty, in_surface)) {
                continue;
            }
            let descr = types.descr(&ty);
            if in_surface && !descr.vars.cofinite {
                retained.extend(descr.vars.values.iter().copied().filter(|id| id.0 & ADDRESS_TAG != 0));
            }
            pending.extend(descr.children().map(|(child, role)| {
                let child_surface = match role {
                    ChildRole::Surface | ChildRole::LiteralSurface => true,
                    ChildRole::Capture { .. } => false,
                    ChildRole::Value | ChildRole::StructModule => in_surface,
                };
                (child, child_surface)
            }));
        }
        retained
    }
}

impl AddressedNames {
    fn retain_callable_anchor(&mut self, types: &mut Types, original: TypeVarId, path: &[AddrStep]) {
        if let Some(slot) = types.slot_at_path(original, path) {
            let next = self.occurrences.entry(types.address_id(path)).or_default();
            *next = (*next).max(slot + 1);
            self.originals.entry(original).or_insert(original);
        }
    }

    fn address(
        &mut self,
        types: &mut Types,
        original: TypeVarId,
        path: &mut Vec<AddrStep>,
        several: bool,
    ) -> TypeVarId {
        self.address_avoiding(types, original, path, several, |_, _| false)
    }

    fn address_avoiding(
        &mut self,
        types: &mut Types,
        original: TypeVarId,
        path: &mut Vec<AddrStep>,
        several: bool,
        occupied: impl Fn(&Types, &[AddrStep]) -> bool,
    ) -> TypeVarId {
        *self.originals.entry(original).or_insert_with(|| {
            let use_base = !several && !occupied(types, path);
            let first = types.address_id(path);
            let count = self.occurrences.entry(first).or_default();
            if use_base && *count == 0 {
                *count += 1;
                return first;
            }
            loop {
                path.push(AddrStep::VarSlot(*count));
                *count += 1;
                let address = (!occupied(types, path)).then(|| types.address_id(path));
                path.pop();
                if let Some(address) = address {
                    return address;
                }
            }
        })
    }
}

/// The `TypeVarId` space is partitioned by its top bit so a var's KIND is
/// intrinsic to its id, with no out-of-band lookup. Bit 31 SET means a
/// structural address (minted here by [`Types::address_id`]); bit 31 CLEAR
/// means a free var — a closure-surface var (`closure_var_id`, `fn_id*64+pos`),
/// a resolver encounter var, or a typedef param. The two kinds densely overlap
/// the low range otherwise (`closure_var_id(0, 0) == 0 ==` the first address),
/// so the tag is what lets display render `a0`/`r0` for canonical addresses and
/// `αN` for free vars without guessing (fz-hwn.27.13). `closure_var_id` asserts
/// it never reaches the tag, which only tightens the `fn_id * 64` < `u32`
/// invariant the closure-var stride already relies on.
pub(super) const ADDRESS_TAG: u32 = 0x8000_0000;

/// The structural address path behind an interned address id, or `None` when
/// `id` is a free var (the tag is clear). The dense address index is the id
/// with its tag masked off, so the reverse table is a flat `Vec` lookup.
pub(super) fn address_path(paths: &[Vec<AddrStep>], id: TypeVarId) -> Option<&[AddrStep]> {
    if id.0 & ADDRESS_TAG == 0 {
        return None;
    }
    let index = (id.0 & !ADDRESS_TAG) as usize;
    paths.get(index).map(Vec::as_slice)
}

pub(super) fn literal_return_owner_at(paths: &[Vec<AddrStep>], id: TypeVarId) -> Option<ClosureTarget> {
    match address_path(paths, id).and_then(<[AddrStep]>::last) {
        Some(AddrStep::LiteralReturn(owner)) => Some(*owner),
        _ => closure_return_owner(id),
    }
}

pub(super) fn exactly_one<T>(mut values: impl Iterator<Item = T>) -> Option<T> {
    let value = values.next()?;
    values.next().is_none().then_some(value)
}

/// Render a structural address path for display: the root step names the slot
/// (`a{i}` for parameter `i`, `r0` for the result), and each nested step appends
/// `_<component>` so `[Param(1), Field(0)]` reads `a1_0` and `[Result, Elem]`
/// reads `r0_e` (fz-hwn.27.13). A legible mirror of the `AddrStep` path, never a
/// hard type — purely diagnostic.
pub(super) fn format_address(path: &[AddrStep]) -> String {
    let mut out = String::new();
    for (i, step) in path.iter().enumerate() {
        match (i, step) {
            (0, AddrStep::Param(p)) => out.push_str(&format!("a{p}")),
            (0, AddrStep::Result) => out.push_str("r0"),
            (_, AddrStep::Param(p)) => out.push_str(&format!("_p{p}")),
            (_, AddrStep::Result) => out.push_str("_r"),
            (_, AddrStep::LiteralReturn(_)) => {}
            (_, AddrStep::Capture(c)) => out.push_str(&format!("_c{c}")),
            // Every path is rooted at a Param or Result slot, so index 0 is
            // always one of the two arms above; nested component steps only ever
            // appear after the root.
            (_, AddrStep::Field(j)) | (_, AddrStep::MapField(j)) => out.push_str(&format!("_{j}")),
            (_, AddrStep::Variant(k)) => out.push_str(&format!("_u{k}")),
            (_, AddrStep::VarSlot(k)) => out.push_str(&format!("_v{k}")),
            (_, AddrStep::Head) => out.push_str("_h"),
            (_, AddrStep::Elem) => out.push_str("_e"),
            (_, AddrStep::Tail) => out.push_str("_tail"),
            (_, AddrStep::Last) => out.push_str("_t"),
            (_, AddrStep::Payload) => out.push_str("_p"),
        }
    }
    out
}

impl Types {
    pub(super) fn erase_literal_return_owner(&mut self, ret: Ty, target: ClosureTarget) -> Ty {
        let Some(id) = pure_var_ids(self.descr(&ret)).and_then(exactly_one) else {
            return ret;
        };
        match address_path(&self.address_paths, id).and_then(<[AddrStep]>::split_last) {
            Some((AddrStep::LiteralReturn(owner), path)) if *owner == target => {
                if let Some(&id) = self.address_vars.get(path) {
                    return self.type_var(id);
                }
                let path = path.to_vec();
                self.address_var(&path)
            }
            None if closure_return_owner(id) == Some(target) => self.result_alpha(),
            _ => ret,
        }
    }

    fn address_literal_return_at(
        &mut self,
        original: TypeVarId,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
    ) -> Option<TypeVarId> {
        let owner = literal_return_owner_at(&self.address_paths, original)?;
        let source = closure_ret_var_id(owner);
        let id = if let Some(&existing) = correlations.values.originals.get(&source) {
            existing
        } else if address_path(&self.address_paths, original).is_some() {
            original
        } else {
            path.push(AddrStep::LiteralReturn(owner));
            let id = self.address_id(path);
            path.pop();
            id
        };
        correlations.values.originals.entry(source).or_insert(id);
        correlations.values.originals.entry(original).or_insert(id);
        Some(id)
    }

    fn slot_at_path(&self, original: TypeVarId, path: &[AddrStep]) -> Option<u32> {
        match address_path(&self.address_paths, original)?.strip_prefix(path)? {
            [] => Some(0),
            [AddrStep::VarSlot(slot)] => Some(*slot),
            _ => None,
        }
    }

    /// Intern a structural address to its canonical [`TypeVarId`]. Same address
    /// always yields the same id, so `param_alpha(0)` is stable across every
    /// signature built by this `Types` instance. The id carries `ADDRESS_TAG`
    /// so it is structurally distinguishable from a free var, and its dense
    /// index (the tag masked off) keys the `Types::address_paths` reverse
    /// table that display reads back.
    pub(super) fn address_id(&mut self, path: &[AddrStep]) -> TypeVarId {
        if let Some(&id) = self.address_vars.get(path) {
            return id;
        }
        let index = self.address_vars.len() as u32;
        debug_assert!(index < ADDRESS_TAG, "address-id space exhausted below the tag bit");
        let id = TypeVarId(ADDRESS_TAG | index);
        self.address_vars.insert(path.to_vec(), id);
        self.address_paths.push(path.to_vec());
        self.address_tys.push(None);
        id
    }

    /// The interned type variable living at a structural address.
    pub(super) fn address_var(&mut self, path: &[AddrStep]) -> Ty {
        let id = self.address_id(path);
        let slot = (id.0 & !ADDRESS_TAG) as usize;
        if let Some(ty) = self.address_tys[slot] {
            return ty;
        }
        let ty = self.type_var(id);
        self.address_tys[slot] = Some(ty);
        ty
    }

    /// `a{i}` — the variable at parameter slot `i`.
    pub fn param_alpha(&mut self, i: usize) -> Ty {
        self.address_var(&[AddrStep::Param(i as u16)])
    }

    /// The `TypeVarId` of `a{i}` — the key consumers use to read a parameter
    /// slot's bound out of a `ResolvedArrow`'s
    /// bounds map without naming the `AddrStep` path.
    pub fn param_alpha_id(&mut self, i: usize) -> TypeVarId {
        self.address_id(&[AddrStep::Param(i as u16)])
    }

    /// `r0` — the variable at the result slot.
    pub fn result_alpha(&mut self) -> Ty {
        self.address_var(&[AddrStep::Result])
    }

    /// The `TypeVarId` of `r0` — the result slot's address key.
    pub fn result_alpha_id(&mut self) -> TypeVarId {
        self.address_id(&[AddrStep::Result])
    }

    /// Build the canonical addressed arrow for a signature. Each original
    /// variable is mapped to the address of its first occurrence (pre-order:
    /// `params[0..]` depth-first, then `result`); repeats reuse that address.
    /// Concrete structure (tuples, lists, brands, refinements) is preserved
    /// exactly — only variable identity is canonicalized.
    pub fn address_arrow(&mut self, params: &[Ty], result: Ty) -> Ty {
        self.address_arrow_with_env(params, result).0
    }

    /// Address an input vector among ITSELF — params left-to-right, sharing one
    /// substitution so a variable that recurs across inputs reuses its
    /// first-occurrence param address. No result slot participates, so the
    /// inputs map into the param-address space (`a0`, `a1`, …), disjoint from the
    /// result address `r0`. This is the activation-key / surface canonicalizer:
    /// the inputs are canonical by construction (whole-scope, one pass), and the
    /// interner folds two same-shape vectors to one identity — no separate
    /// normalization pass exists. The key's `r0` result is appended by the
    /// caller and cannot collide with an input address.
    ///
    /// The answer depends on the vector alone, so it is found once for each
    /// vector. A vector whose variables already sit at their addresses is
    /// read and returned as it is; only one with a variable to move is
    /// rebuilt. An answer that still names a recursive construction in flight
    /// stands for something unfinished and is not remembered.
    pub fn address_inputs(&mut self, inputs: &mut [Ty]) {
        if let Some(addressed) = self.addressed_inputs.get(&*inputs) {
            inputs.copy_from_slice(addressed);
            return;
        }
        let asked: Box<[Ty]> = inputs.into();
        if self.is_addressed(inputs) || self.readdress(inputs) {
            self.addressed_inputs.insert(asked, inputs.into());
        }
    }

    /// Whether every variable of `inputs` already sits at its address.
    fn is_addressed(&mut self, inputs: &[Ty]) -> bool {
        let mut correlations = AddressCorrelations {
            reading: Some(Reading::default()),
            ..AddressCorrelations::default()
        };
        let mut path = Vec::new();
        for (i, input) in inputs.iter().enumerate() {
            self.address_remap(*input, AddrStep::Param(i as u16), &mut path, &mut correlations);
        }
        !correlations.reading.is_some_and(|reading| reading.moved)
    }

    /// Rebuilds `inputs` with their variables at their addresses, and says
    /// whether the result is finished.
    fn readdress(&mut self, inputs: &mut [Ty]) -> bool {
        let mut correlations = AddressCorrelations::default();
        let mut path = Vec::new();
        let mut settled = true;
        for (i, input) in inputs.iter_mut().enumerate() {
            let (addressed, finished) =
                self.address_remap(*input, AddrStep::Param(i as u16), &mut path, &mut correlations);
            *input = addressed;
            settled &= finished;
        }
        settled
    }

    /// The OWN-SURFACE of a closure activation arrow: its parameter slots past
    /// the `captures_len` leading capture slots, re-addressed standalone. A
    /// closure activation surface is `(cap0..capK, param0..)` — the captures are
    /// leading addressed slots and the params are the suffix (fz-hwn.27.8). The
    /// suffix carries `a{K}..` addresses in the full arrow's frame; re-addressing
    /// rebases it to the canonical `a0`-based surface frame, so two closures that
    /// share a body but differ in captures yield one own-surface, comparable to a
    /// standalone `CallableSurface`. Idempotent when `captures_len` is 0.
    pub fn own_surface(&mut self, activation_inputs: &[Ty], captures_len: usize) -> Vec<Ty> {
        let mut surface = activation_inputs[captures_len..].to_vec();
        self.address_inputs(&mut surface);
        surface
    }

    /// The own-surface of a closure activation that carries `addressed_captures`
    /// as its leading slots, or `None` when it does not — a different closure
    /// instance (fz-hwn.27.8). The caller supplies the capture frame in the
    /// activation's own addressed namespace; exact prefix equality decides
    /// capture identity and the suffix re-addresses to the own-surface.
    pub fn own_surface_past_captures(
        &mut self,
        activation_inputs: &[Ty],
        addressed_captures: &[Ty],
    ) -> Option<Vec<Ty>> {
        let captures_len = addressed_captures.len();
        (activation_inputs.len() >= captures_len && activation_inputs[..captures_len] == *addressed_captures)
            .then(|| self.own_surface(activation_inputs, captures_len))
    }

    /// As [`address_arrow`](Self::address_arrow), but also returns the
    /// original-id -> address-id map. Callers re-key sidecars (variable bounds,
    /// human names) onto addresses through this map so they stay aligned with
    /// the canonical arrow.
    pub fn address_arrow_with_env(&mut self, params: &[Ty], result: Ty) -> (Ty, HashMap<TypeVarId, TypeVarId>) {
        let mut correlations = AddressCorrelations::default();
        let mut path = Vec::new();
        let params: Vec<Ty> = params
            .iter()
            .enumerate()
            .map(|(i, &p)| {
                self.address_remap(p, AddrStep::Param(i as u16), &mut path, &mut correlations)
                    .0
            })
            .collect();
        let result = self
            .address_remap(result, AddrStep::Result, &mut path, &mut correlations)
            .0;
        let arrow = self.arrow_owned(params, result);
        (arrow, correlations.values.originals)
    }

    /// Rewrite every variable in `ty` to its first-occurrence address, threading
    /// the explicit value/binder correlation scopes so repeats share only in
    /// their owning scope, and recursing with the address path extended. `path`
    /// is the shared buffer, empty on entry and on return; `root` is its first step.
    /// Returns the remapped type and whether it is finished: one that names a
    /// recursive construction in flight is not.
    fn address_remap(
        &mut self,
        ty: Ty,
        root: AddrStep,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
    ) -> (Ty, bool) {
        correlations.callable_addresses = Some(CallableAddresses::new(ty));
        self.address_step(ty, root, path, correlations, AddressOwner::EmbeddedValue)
    }

    /// The remap of the child of the current node reached by `step`.
    fn address_child(
        &mut self,
        ty: Ty,
        step: AddrStep,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> Ty {
        self.address_step(ty, step, path, correlations, owner).0
    }

    /// The remap of the type reached by `step`, and whether it is finished. A
    /// type with no variables is itself, and the path buffer is not touched
    /// for it.
    fn address_step(
        &mut self,
        ty: Ty,
        step: AddrStep,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> (Ty, bool) {
        if !self.has_vars(&ty) {
            return (ty, true);
        }
        path.push(step);
        let remapped = if correlations.reading.is_some() {
            self.read_step(ty, path, correlations, owner);
            (ty, true)
        } else {
            self.map_type(
                || super::recursive::Mapper::Address(owner),
                ty,
                |types| types.address_remap_with(ty, path, correlations, owner),
            )
        };
        path.pop();
        remapped
    }

    /// Reads `ty` for a variable that would move. The reading stops at the
    /// first one, and at a recursive type it is already below.
    fn read_step(
        &mut self,
        ty: Ty,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        let recursive = self.ctx().attrs(&ty).recursive();
        let reading = correlations.reading.as_mut().expect("a reading walk");
        if reading.moved || (recursive && reading.below.contains(&(owner, ty))) {
            return;
        }
        if recursive {
            reading.below.push((owner, ty));
        }
        self.address_remap_with(ty, path, correlations, owner);
        if recursive {
            correlations.reading.as_mut().expect("a reading walk").below.pop();
        }
    }

    /// Remap a type that has variables. The descriptor is read where it lives;
    /// an owned copy is made only for the first part that changes, and a type
    /// whose parts all map to themselves is returned as it is.
    fn address_remap_with(
        &mut self,
        ty: Ty,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> Ty {
        let mut changed: Option<Descr> = None;
        if let Some(vars) = self.address_vars_at(ty, path, correlations, owner) {
            self.owned_copy(&mut changed, ty).vars = vars;
        }
        self.address_remap_tuples(ty, &mut changed, path, correlations, owner);
        self.address_remap_lists(ty, &mut changed, path, correlations, owner);
        self.address_remap_resources(ty, &mut changed, path, correlations, owner);
        self.address_remap_funcs(ty, &mut changed, path, correlations);
        self.address_remap_maps(ty, &mut changed, path, correlations, owner);
        match (changed, &mut correlations.reading) {
            (None, _) => ty,
            (Some(_), Some(reading)) => {
                reading.moved = true;
                ty
            }
            (Some(d), None) => self.intern(d),
        }
    }

    fn owned_copy<'d>(&self, changed: &'d mut Option<Descr>, ty: Ty) -> &'d mut Descr {
        changed.get_or_insert_with(|| self.descr(&ty).clone())
    }

    /// Map the finite variable set living at `ty`'s root to address ids, or
    /// `None` when there is none or every variable already is its address. A
    /// single variable takes the node's address; a union of several takes
    /// `VarSlot(k)` sub-addresses so distinct variables never collide.
    fn address_vars_at(
        &mut self,
        ty: Ty,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> Option<FiniteSet<TypeVarId>> {
        let vars = &self.descr(&ty).vars;
        if vars.cofinite || vars.values.is_empty() {
            return None;
        }
        let single = vars.values.len() == 1;
        let first;
        let mut ordered;
        let originals = if single {
            first = *vars.values.first()?;
            std::slice::from_ref(&first)
        } else {
            ordered = vars.values.iter().copied().collect::<Vec<_>>();
            let order = self.clause_order();
            ordered.sort_unstable_by(|a, b| order.cmp_var(*a, *b));
            &ordered
        };
        let mut changed = false;
        let mut set = BTreeSet::new();
        for &original in originals {
            let mapped = if let Some(id) = self.address_literal_return_at(original, path, correlations) {
                id
            } else if owner == AddressOwner::CallableSurface {
                let binder = correlations
                    .binders
                    .last_mut()
                    .expect("callable surface has a correlation scope");
                if let Some(&id) = binder.surface.get(&original) {
                    id
                } else {
                    let id = if address_path(&self.address_paths, original).is_some() {
                        correlations.values.retain_callable_anchor(self, original, path);
                        original
                    } else {
                        let addresses = correlations.callable_addresses.as_ref().expect("addressed input");
                        correlations
                            .values
                            .address_avoiding(self, original, path, !single, |types, path| {
                                addresses.occupies(types, path)
                            })
                    };
                    binder.surface.insert(original, id);
                    id
                }
            } else if owner == AddressOwner::CapturedValue
                && let Some(id) = correlations
                    .binders
                    .iter()
                    .rev()
                    .find_map(|binder| binder.surface.get(&original).copied())
            {
                id
            } else if owner == AddressOwner::CapturedValue
                && let Some(binder) = correlations.binders.last_mut()
            {
                binder.captures.address(self, original, path, !single)
            } else {
                correlations.values.address(self, original, path, !single)
            };
            changed |= mapped != original;
            if !single || mapped != original {
                set.insert(mapped);
            }
        }
        changed.then_some(FiniteSet {
            values: set,
            cofinite: false,
        })
    }

    /// Recurse into every tuple field, extending the address path by the
    /// structural step at each child (mirrors `map_recursive_inputs_with`, but
    /// path-aware). A tuple union's alternatives are told apart by `Variant`.
    fn address_remap_tuples(
        &mut self,
        ty: Ty,
        changed: &mut Option<Descr>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        let clauses = self.descr(&ty).tuples.len();
        let alternatives = self.descr(&ty).tuples.iter().map(Conj::sig_count).sum::<usize>();
        let mut next_alternative = 0_u16;
        for ci in 0..clauses {
            for si in 0..self.descr(&ty).tuples[ci].sig_count() {
                let alternative = next_alternative;
                next_alternative = next_alternative.saturating_add(1);
                let depth = path.len();
                if alternatives > 1 {
                    path.push(AddrStep::Variant(alternative));
                }
                for j in 0..self.descr(&ty).tuples[ci].sig(si).elems.len() {
                    let child = self.descr(&ty).tuples[ci].sig(si).elems[j];
                    let remapped = self.address_child(child, AddrStep::Field(j as u16), path, correlations, owner);
                    if remapped != child {
                        self.owned_copy(changed, ty).tuples[ci].sig_mut(si).elems[j] = remapped;
                    }
                }
                path.truncate(depth);
            }
        }
    }

    fn address_remap_lists(
        &mut self,
        ty: Ty,
        changed: &mut Option<Descr>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        for ci in 0..self.descr(&ty).lists.len() {
            for si in 0..self.descr(&ty).lists[ci].sig_count() {
                let Some(cons) = self.descr(&ty).lists[ci].sig(si).cons else {
                    continue;
                };
                let elem = self.address_child(cons.elem, AddrStep::Elem, path, correlations, owner);
                let head = if cons.head == cons.elem {
                    elem
                } else {
                    self.address_child(cons.head, AddrStep::Head, path, correlations, owner)
                };
                let last = self.address_child(cons.last, AddrStep::Last, path, correlations, owner);
                let tail = cons
                    .tail
                    .map(|v| self.address_child(v, AddrStep::Tail, path, correlations, owner));
                if tail != cons.tail || head != cons.head || elem != cons.elem || last != cons.last {
                    self.owned_copy(changed, ty).lists[ci].sig_mut(si).cons = Some(ConsSig { tail, head, elem, last });
                }
            }
        }
    }

    fn address_remap_resources(
        &mut self,
        ty: Ty,
        changed: &mut Option<Descr>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        for ci in 0..self.descr(&ty).resources.len() {
            for si in 0..self.descr(&ty).resources[ci].sig_count() {
                let child = self.descr(&ty).resources[ci].sig(si).payload;
                let remapped = self.address_child(child, AddrStep::Payload, path, correlations, owner);
                if remapped != child {
                    self.owned_copy(changed, ty).resources[ci].sig_mut(si).payload = remapped;
                }
            }
        }
    }

    /// Each arrow clause is its own binder: its arguments and result are
    /// addressed as a callable surface, its closure captures as captured values.
    fn address_remap_funcs(
        &mut self,
        ty: Ty,
        changed: &mut Option<Descr>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
    ) {
        for ci in 0..self.descr(&ty).funcs.len() {
            for si in 0..self.descr(&ty).funcs[ci].sig_count() {
                correlations.binders.push(BinderCorrelations::default());
                for i in 0..self.descr(&ty).funcs[ci].sig(si).args.len() {
                    let child = self.descr(&ty).funcs[ci].sig(si).args[i];
                    let step = AddrStep::Param(i as u16);
                    let remapped = self.address_child(child, step, path, correlations, AddressOwner::CallableSurface);
                    if remapped != child {
                        self.owned_copy(changed, ty).funcs[ci].sig_mut(si).args[i] = remapped;
                    }
                }
                let ret = self.descr(&ty).funcs[ci].sig(si).ret;
                let remapped =
                    self.address_child(ret, AddrStep::Result, path, correlations, AddressOwner::CallableSurface);
                if remapped != ret {
                    self.owned_copy(changed, ty).funcs[ci].sig_mut(si).ret = remapped;
                }
                let captures = self.descr(&ty).funcs[ci]
                    .sig(si)
                    .lit
                    .as_ref()
                    .map_or(0, |lit| lit.captures.len());
                for i in 0..captures {
                    let child = self.descr(&ty).funcs[ci]
                        .sig(si)
                        .lit
                        .as_ref()
                        .expect("lit has captures")
                        .captures[i];
                    let step = AddrStep::Capture(i as u16);
                    let remapped = self.address_child(child, step, path, correlations, AddressOwner::CapturedValue);
                    if remapped != child {
                        let sig = self.owned_copy(changed, ty).funcs[ci].sig_mut(si);
                        sig.lit.as_mut().expect("lit has captures").captures[i] = remapped;
                    }
                }
                correlations.binders.pop().expect("callable correlation scope");
            }
        }
    }

    fn address_remap_maps(
        &mut self,
        ty: Ty,
        changed: &mut Option<Descr>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        for ci in 0..self.descr(&ty).maps.len() {
            for si in 0..self.descr(&ty).maps[ci].sig_count() {
                let children: Vec<Ty> = self.descr(&ty).maps[ci].sig(si).child_tys().collect();
                let remapped: Vec<Ty> = children
                    .iter()
                    .enumerate()
                    .map(|(j, &child)| {
                        self.address_child(child, AddrStep::MapField(j as u16), path, correlations, owner)
                    })
                    .collect();
                if remapped != children {
                    let sig = self.owned_copy(changed, ty).maps[ci].sig_mut(si);
                    for (field, remapped) in sig.child_tys_mut().zip(remapped) {
                        *field = remapped;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "addressed_test.rs"]
mod addressed_test;
