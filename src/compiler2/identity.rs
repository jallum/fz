use crate::fast_hash::HashMap;
use crate::modules::identity::ModuleName;
use fz_runtime::failure::RaiseKind;
use std::rc::Rc;
use std::sync::Arc;

use crate::function_surface::FunctionSurface;
use crate::source::Span;
use crate::types::ClosureTarget;

use super::code::SourceOwner;
use super::module_interface::{InterfaceExpectation, ModuleInterface};
use super::namespace::{Namespace, NamespaceSymbol};
use super::param_set::ParamSet;
use super::quoted_surface::ScopeSurface;
use super::source::{Horizon, QuotedSourceRoot};
use super::type_expr::{TypeDefBody, TypeExpr};
use super::types::{Ty, Types};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(u32);

impl ModuleId {
    pub const GLOBAL: Self = Self(0);

    pub fn as_u32(self) -> u32 {
        self.0
    }

    pub fn is_global(self) -> bool {
        self == Self::GLOBAL
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionId(u32);

impl FunctionId {
    pub fn denotation(self) -> fz_runtime::any_value::ClosureDenotationId {
        fz_runtime::any_value::ClosureDenotationId::user(self.0)
    }

    pub fn as_u32(self) -> u32 {
        self.0
    }

    /// Rebuilds an id from its raw coordinate.
    ///
    /// A bare coordinate names a function only in the world that minted it;
    /// a test standing in for the interner is the one holder.
    #[cfg(test)]
    pub(crate) fn from_coordinate(raw: u32) -> Self {
        Self(raw)
    }

    /// Recover the compiler identity for a closure target in this world.
    pub(crate) fn from_closure_target(target: ClosureTarget) -> Self {
        Self(target.0)
    }

    /// Convert an IR-layer `FnId` to a `FunctionId`. These carry the same raw
    /// index: compiler2 assigns `FunctionId` values and the IR layer stores
    /// them verbatim as `FnId`. Only use this at the interpreter/backend
    /// boundary where the two layers meet.
    pub fn from_fn_id(fn_id: crate::fz_ir::FnId) -> Self {
        Self(fn_id.0)
    }
}

impl From<FunctionId> for ClosureTarget {
    fn from(id: FunctionId) -> Self {
        Self(id.as_u32())
    }
}

#[cfg(test)]
pub(crate) fn test_function(types: &mut super::Types, coordinate: u32) -> FunctionId {
    types.define_test_callable(ClosureTarget(coordinate), &format!("fn{coordinate}"), 0);
    FunctionId::from_coordinate(coordinate)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RootId(u32);

impl RootId {
    pub fn as_u32(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActivationKey {
    pub root: RootId,
    pub function: FunctionId,
    /// The canonical activation signature as an interned arrow `(a0, a1, …) -> r0`.
    /// The dispatch identity is the params (input) side; the result slot is the
    /// addressed result variable `r0` — "return not yet known", an unknown to be
    /// resolved, NOT `none()` (⊥). `none`, like `any`, must be EARNED, never a
    /// fallback for an unknown (fz-f98.14.10.1). Read a slot via `slot`.
    pub arrow: Ty,
    /// The place this activation holds in a call cycle another activation
    /// entered; none when it is not in such a cycle.
    pub seat: Option<CycleSeat>,
}

/// The place an activation holds in a call cycle another activation entered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CycleSeat {
    /// The activation that entered the cycle.
    pub entry: (FunctionId, Ty),
    /// The input slots the cycle supplies. The key holds no type there.
    pub supplied: ParamSet,
}

/// What an activation key says about one input slot: a type, or that the
/// activation's call cycle supplies the slot, so the key holds nothing about
/// it. The joined input rows say what the slot carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeySlot {
    Type(Ty),
    Supplied,
}

/// Orders the seats in call cycles: none first, then by the entering
/// activation's function and arrow, then by the slots the cycle supplies.
pub(crate) fn cmp_cycle_seat(types: &Types, a: Option<CycleSeat>, b: Option<CycleSeat>) -> std::cmp::Ordering {
    match (a, b) {
        (None, None) => std::cmp::Ordering::Equal,
        (None, Some(_)) => std::cmp::Ordering::Less,
        (Some(_), None) => std::cmp::Ordering::Greater,
        (Some(a), Some(b)) => {
            let ((f, x), (g, y)) = (a.entry, b.entry);
            f.cmp(&g)
                .then_with(|| types.cmp_activation_ty(x, y))
                .then_with(|| a.supplied.cmp(&b.supplied))
        }
    }
}

impl ActivationKey {
    /// Construct a key from a raw input vector by whole-scope addressing: the
    /// inputs map into the param-address space `(a0, a1, …)` in one shared pass
    /// (distinct positions stay distinct, repeats share). The arrow is canonical
    /// the moment it is built, so the interner is the canonical form — there is
    /// no separate normalization pass. The result slot is the addressed result
    /// var `r0` (an unknown, not `none`): a key is minted from inputs ONLY, so
    /// there is no concrete result to preserve input↔result identity against yet
    /// (a source-contract concern — the resolver seam, B). Dispatch is on the
    /// inputs and nothing keys on the result; the activation's real pending
    /// return is the `ReturnType` fact (`Option`, unknown ≠ `none`). This is the
    /// single mint shared by
    /// `World::canonical_activation_key` and every other key-construction site.
    pub fn from_inputs(root: RootId, function: FunctionId, inputs: &[Ty], types: &mut super::types::Types) -> Self {
        let arrow = types.activation_arrow(inputs);
        Self {
            root,
            function,
            arrow,
            seat: None,
        }
    }

    /// This key holding `seat`: the arrow keeps the slot's address variable,
    /// "not yet known", at each slot the seat supplies, and never a type. The
    /// only way to set a seat, so the seat and the arrow cannot disagree.
    pub fn seated(self, seat: CycleSeat, types: &mut super::types::Types) -> Self {
        let params = (0..types.arrow_arity(&self.arrow))
            .map(|slot| {
                if seat.supplied.contains(slot) {
                    types.param_alpha(slot)
                } else {
                    types.arrow_param(&self.arrow, slot)
                }
            })
            .collect();
        let result = types.result_alpha();
        let arrow = types.arrow_owned(params, result);
        Self {
            arrow,
            seat: Some(seat),
            ..self
        }
    }

    /// What the key says about the input at `slot`.
    pub fn slot(&self, types: &super::types::Types, slot: usize) -> KeySlot {
        match self.seat {
            Some(seat) if seat.supplied.contains(slot) => KeySlot::Supplied,
            _ => KeySlot::Type(types.arrow_param(&self.arrow, slot)),
        }
    }

    /// The input types when the key states a type at every slot; `None` when
    /// a cycle supplies one.
    pub fn type_inputs<'t>(&self, types: &'t super::types::Types) -> Option<&'t [Ty]> {
        match self.seat {
            Some(seat) if !seat.supplied.is_empty() => None,
            _ => Some(types.arrow_params(&self.arrow)),
        }
    }

    /// Input arity without cloning the param vector.
    pub fn input_len(&self, types: &super::types::Types) -> usize {
        types.arrow_arity(&self.arrow)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutableNeed {
    Value,
    TupleFields(usize),
    /// The result is written into the open field a destination names, which
    /// the executable takes as one more input after its activation's. It
    /// returns nothing.
    Into(FieldRecipe),
}

/// Which field of which kind of cell a destination names: how a fill writes
/// the value it is given. A fill is compiled for exactly one recipe, so the
/// need names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldRecipe {
    /// The tail of a list cell.
    ListTail,
    /// Field `index` of a tuple of `arity` fields.
    TupleField { arity: u32, index: u32 },
    /// Value field `ordinal` of a struct of `module`.
    StructField { module: ModuleId, ordinal: u32 },
}

impl FieldRecipe {
    /// Whether the runtime can name this field with a destination word.
    pub fn fits(self) -> bool {
        use fz_runtime::heap::{FieldDestination, Layout};
        match self {
            Self::ListTail => FieldDestination::fits(Layout::ListTail),
            Self::TupleField { index, .. } => FieldDestination::fits(Layout::StructField(index as usize)),
            Self::StructField { ordinal, .. } => FieldDestination::fits(Layout::StructField(ordinal as usize)),
        }
    }
}

impl ExecutableNeed {
    /// How many inputs beyond its activation's an executable of this need
    /// takes.
    pub fn extra_inputs(self) -> usize {
        usize::from(matches!(self, Self::Into(_)))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExecutableKey {
    pub activation: ActivationKey,
    pub need: ExecutableNeed,
}

impl ActivationKey {
    /// The activation that entered this activation's call cycle: its seat's
    /// entry, or itself when it holds no seat. Activations with the same entry
    /// are one cycle group.
    pub fn cycle_entry(&self) -> (FunctionId, Ty) {
        self.seat.map_or((self.function, self.arrow), |seat| seat.entry)
    }
}

impl ExecutableKey {
    /// How many inputs this executable takes: its activation's, and the
    /// destination an `Into` need adds. Every reader of an executable's arity
    /// asks here; an activation's own length is the arity its source was
    /// written with.
    pub fn input_len(&self, types: &super::types::Types) -> usize {
        self.activation.input_len(types) + self.need.extra_inputs()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RootEntry {
    pub function: FunctionId,
    pub input: Vec<Ty>,
    pub need: ExecutableNeed,
    pub kind: RootKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootKind {
    Runtime,
    Macro,
}

#[derive(Debug, Clone)]
pub enum ModuleState {
    Placeholder {
        interface: Option<ModuleInterface>,
    },
    Indexed {
        source: ModuleSource,
        interface: Option<ModuleInterface>,
    },
    Scoped {
        source: ModuleSource,
        base: Namespace,
        interface: Option<ModuleInterface>,
    },
    Defined {
        source: Option<ModuleSource>,
        base: Namespace,
        interface: ModuleInterface,
    },
}

impl ModuleState {
    pub(crate) fn source(&self) -> Option<&ModuleSource> {
        match self {
            ModuleState::Placeholder { .. } => None,
            ModuleState::Indexed { source, .. } | ModuleState::Scoped { source, .. } => Some(source),
            ModuleState::Defined { source, .. } => source.as_ref(),
        }
    }

    fn base_namespace(&self) -> Option<Namespace> {
        match self {
            ModuleState::Scoped { base, .. } => Some(*base),
            ModuleState::Defined { base, .. } => Some(*base),
            _ => None,
        }
    }

    fn interface_or_default_mut(&mut self) -> &mut ModuleInterface {
        match self {
            ModuleState::Placeholder { interface }
            | ModuleState::Indexed { interface, .. }
            | ModuleState::Scoped { interface, .. } => interface.get_or_insert_default(),
            ModuleState::Defined { interface, .. } => interface,
        }
    }

    fn set_interface(&mut self, next: ModuleInterface) {
        match self {
            ModuleState::Placeholder { interface }
            | ModuleState::Indexed { interface, .. }
            | ModuleState::Scoped { interface, .. } => *interface = Some(next),
            ModuleState::Defined { interface, .. } => *interface = next,
        }
    }

    pub(crate) fn interface(&self) -> Option<&ModuleInterface> {
        match self {
            ModuleState::Placeholder { interface } => interface.as_ref(),
            ModuleState::Indexed { interface, .. } | ModuleState::Scoped { interface, .. } => interface.as_ref(),
            ModuleState::Defined { interface, .. } => Some(interface),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ModuleSource {
    pub owner: SourceOwner,
    pub parent: ModuleId,
    pub source: QuotedSourceRoot,
    /// Where the definition is written. Two definitions of one module name
    /// are told apart by it and by their owner, and the later one is kept.
    pub span: Span,
    pub kind: ModuleSourceKind,
}

#[derive(Debug, Clone)]
pub enum ModuleSourceKind {
    Body(Rc<ScopeSurface>),
    Protocol(Rc<ScopeSurface>),
    /// A `defimpl Protocol, for: Target`: the module named `Protocol.Target`.
    /// `DefineModule(impl_module)` demands it independently of its lexical
    /// host. The protocol and target resolve at the declaration site; the
    /// saved namespace supplies the callbacks' lexical resolution context.
    ProtocolImpl(ProtocolImplSource),
}

#[derive(Debug, Clone)]
pub struct ProtocolImplSource {
    pub protocol: ModuleId,
    pub target: ModuleId,
    pub body: Rc<ScopeSurface>,
}

#[derive(Debug, Clone)]
pub enum FunctionState {
    Placeholder,
    Noted {
        source: Rc<FunctionSource>,
    },
    Defined {
        source: Rc<FunctionSource>,
        expanded_source: Box<FunctionSource>,
        surface: Rc<FunctionSurface>,
    },
}

/// What a one-parameter function's per-clause `@spec`s say when it is a type
/// predicate: every clause has its own spec, each spec answers a literal
/// `true` or `false`, the `true` clauses come first, and the last clause's
/// spec takes `any` and answers `false`. The function tests for the union of
/// the `true` clauses' domains.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct TypePredicate {
    /// Each clause's `@spec` parameter type and the literal it answers, in
    /// clause order.
    pub(crate) clauses: Vec<(TypeExpr, bool)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSource {
    pub owner: SourceOwner,
    pub owner_module: ModuleId,
    pub(crate) scopes: ClauseScopes,
    pub capture_params: Vec<crate::ast::Var>,
    pub variadic: bool,
    /// What the function's per-clause `@spec`s say when it is a type
    /// predicate, read once when the source is noted.
    pub(crate) type_predicate: Option<TypePredicate>,
    pub body: FunctionBody,
}

impl FunctionSource {
    pub fn declared_root(&self) -> Option<&QuotedSourceRoot> {
        self.body.declared_root()
    }

    /// The namespace the definition captured. Expansion leaves every clause
    /// readable in it.
    pub fn namespace(&self) -> Namespace {
        self.scopes.captured
    }
}

/// The namespaces a function's clauses were written in. A definition is a list
/// of items, its clauses and their `@spec`s, and an attribute, an `alias` or an
/// `import` between two clauses puts the later one in another namespace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ClauseScopes {
    /// The namespace the first clause was written in.
    captured: Namespace,
    /// Each item from which on the definition is in another namespace.
    moves: Vec<(usize, Namespace)>,
}

impl ClauseScopes {
    /// The items from `item` on were written in `namespace`.
    pub(crate) fn move_to(&mut self, item: usize, namespace: Namespace) {
        if self.at(item) != namespace {
            self.moves.push((item, namespace));
        }
    }

    /// The namespace the item at `item` was written in.
    pub(crate) fn at(&self, item: usize) -> Namespace {
        self.moves
            .iter()
            .rev()
            .find(|(from, _)| *from <= item)
            .map_or(self.captured, |(_, namespace)| *namespace)
    }

    /// The namespaces a later item was written in, past the first one's.
    pub(crate) fn later(&self) -> impl Iterator<Item = Namespace> {
        self.moves.iter().map(|(_, namespace)| *namespace)
    }
}

impl From<Namespace> for ClauseScopes {
    fn from(captured: Namespace) -> Self {
        Self {
            captured,
            moves: Vec::new(),
        }
    }
}

/// Where a function's clauses come from. A declared function is written in
/// source. A generated function (a lambda) has no text of its own: its owner's
/// lowering mints it, so the owner is its only origin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionBody {
    Declared(QuotedSourceRoot),
    Generated { owner: FunctionId },
}

impl FunctionBody {
    /// Declared bodies agree when their quoted roots mean the same thing in
    /// full; generated bodies agree when they come from the same owner.
    fn same_as(&self, other: &FunctionBody) -> bool {
        match (self, other) {
            (FunctionBody::Declared(left), FunctionBody::Declared(right)) => left.semantically_eq(right, Horizon::Full),
            (FunctionBody::Generated { owner: left }, FunctionBody::Generated { owner: right }) => left == right,
            _ => false,
        }
    }

    pub fn declared_root(&self) -> Option<&QuotedSourceRoot> {
        match self {
            FunctionBody::Declared(root) => Some(root),
            FunctionBody::Generated { .. } => None,
        }
    }

    pub fn generated_owner(&self) -> Option<FunctionId> {
        match self {
            FunctionBody::Declared(_) => None,
            FunctionBody::Generated { owner } => Some(*owner),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct GeneratedFunctionKey {
    owner: FunctionId,
    occurrence: crate::ast::LambdaOccurrence,
    arity: usize,
}

pub use fz_runtime::function_denotation::{FunctionDenotation, FunctionOrigin};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionRef {
    pub module: ModuleId,
    pub denotation: Arc<FunctionDenotation>,
}

impl std::ops::Deref for FunctionRef {
    type Target = FunctionDenotation;
    fn deref(&self) -> &Self::Target {
        &self.denotation
    }
}

/// The identity of a named type: its owning module, source name, and arity.
///
/// Keying on the owning `ModuleId` (not a dotted string) means `t` resolved
/// inside `SomeModule` and `SomeModule.t` resolved from outside land on one
/// identity, and a module alias never changes it. `t/0` and `t/1` are distinct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeName {
    pub module: ModuleId,
    pub name: String,
    pub arity: usize,
}

/// A `@type` declaration as noted during scoping: its formal parameters, its
/// parsed-but-unresolved body, and the namespace in scope where it appeared.
///
/// `DeriveTypeDef` (fz-rh2.12.2) reads this to resolve the body to a hard `Ty`
/// against the captured namespace — the namespace, not a `ModuleTypeEnv`, is
/// the resolution context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotedTypeDecl {
    pub params: Vec<String>,
    pub body: TypeDefBody,
    pub namespace: Namespace,
    pub span: Span,
}

#[derive(Debug, Default)]
pub struct ModuleMap {
    slots: Vec<ModuleState>,
    names: Vec<Option<ModuleName>>,
    by_name: HashMap<ModuleName, ModuleId>,
}

impl ModuleMap {
    pub fn new() -> Self {
        Self {
            slots: vec![ModuleState::Defined {
                source: None,
                base: Namespace::default(),
                interface: ModuleInterface::default(),
            }],
            names: vec![None],
            by_name: HashMap::default(),
        }
    }

    /// The module already known by `name`, if any is.
    pub fn named(&self, name: &ModuleName) -> Option<ModuleId> {
        self.by_name.get(name).copied()
    }

    pub fn reference(&mut self, name: ModuleName) -> ModuleId {
        if let Some(id) = self.by_name.get(&name) {
            return *id;
        }
        let id = ModuleId(self.slots.len() as u32);
        self.slots.push(ModuleState::Placeholder { interface: None });
        self.names.push(Some(name.clone()));
        self.by_name.insert(name, id);
        id
    }

    pub fn define(&mut self, id: ModuleId, base: Namespace, interface: ModuleInterface) -> bool {
        let module = &mut self.slots[id.0 as usize];
        let source = module.source().cloned();
        let next = ModuleState::Defined {
            base: module.base_namespace().unwrap_or(base),
            interface,
            source,
        };
        update_if_changed(module, next)
    }

    pub fn define_interface(&mut self, id: ModuleId, interface: ModuleInterface) -> bool {
        let module = &mut self.slots[id.0 as usize];
        let changed = module.interface() != Some(&interface);
        module.set_interface(interface);
        changed
    }

    pub fn record_interface_expectation(&mut self, id: ModuleId, expectation: InterfaceExpectation) {
        self.slots[id.0 as usize]
            .interface_or_default_mut()
            .record_expectation(expectation);
    }

    pub fn scope(&mut self, id: ModuleId, base_namespace: Namespace) -> bool {
        let module = self
            .slots
            .get_mut(id.0 as usize)
            .expect("module ids should be known before scoping modules");
        assert!(module.source().is_some(), "modules should be indexed before scoping");
        match module {
            ModuleState::Scoped { base, .. } | ModuleState::Defined { base, .. } => {
                let changed = *base != base_namespace;
                *base = base_namespace;
                changed
            }
            ModuleState::Indexed { .. } => {
                let ModuleState::Indexed { source, interface } =
                    std::mem::replace(module, ModuleState::Placeholder { interface: None })
                else {
                    unreachable!("the arm matched an indexed module")
                };
                *module = ModuleState::Scoped {
                    source,
                    base: base_namespace,
                    interface,
                };
                true
            }
            ModuleState::Placeholder { .. } => unreachable!("a module with a source is not a placeholder"),
        }
    }

    pub fn index_body(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        surface: ScopeSurface,
    ) -> bool {
        let module = &mut self.slots[id.0 as usize];
        let next = ModuleState::Indexed {
            source: ModuleSource {
                owner,
                parent,
                source,
                span,
                kind: ModuleSourceKind::Body(Rc::new(surface)),
            },
            interface: module.interface().cloned(),
        };
        update_if_changed(module, next)
    }

    pub fn index_protocol(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        surface: ScopeSurface,
    ) -> bool {
        let module = &mut self.slots[id.0 as usize];
        let next = ModuleState::Indexed {
            source: ModuleSource {
                owner,
                parent,
                source,
                span,
                kind: ModuleSourceKind::Protocol(Rc::new(surface)),
            },
            interface: module.interface().cloned(),
        };
        update_if_changed(module, next)
    }

    pub fn index_protocol_impl(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        impl_source: ProtocolImplSource,
    ) -> bool {
        let module = &mut self.slots[id.0 as usize];
        let next = ModuleState::Indexed {
            source: ModuleSource {
                owner,
                parent,
                source,
                span,
                kind: ModuleSourceKind::ProtocolImpl(impl_source),
            },
            interface: module.interface().cloned(),
        };
        update_if_changed(module, next)
    }

    pub fn get(&self, id: ModuleId) -> &ModuleState {
        self.slots
            .get(id.0 as usize)
            .expect("module ids should be known before reading module slots")
    }

    pub fn name(&self, id: ModuleId) -> Option<&ModuleName> {
        self.names
            .get(id.0 as usize)
            .expect("module ids should be known before reading module names")
            .as_ref()
    }
}

/// What a declaration said a function is.
///
/// Recorded where the name is reserved, so a reader holding only the id can
/// ask before the owning module publishes an interface. This is a different
/// question from `InterfaceCallableKind`, which says what a module exports:
/// a private function has a declared kind and no interface entry at all.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclaredCallableKind {
    Function,
    Macro,
}

impl DeclaredCallableKind {
    pub fn namespace_symbol(self, function: FunctionId) -> NamespaceSymbol {
        match self {
            Self::Function => NamespaceSymbol::Function(function),
            Self::Macro => NamespaceSymbol::Macro(function),
        }
    }
}

#[derive(Debug, Default)]
pub struct FunctionMap {
    slots: Vec<FunctionState>,
    refs: Vec<Arc<FunctionRef>>,
    /// What each slot's declaration said it is. `None` until a declaration is
    /// seen: a bare cross-module reference mints a slot whose kind only its
    /// owning module's interface can settle.
    declared_kinds: Vec<Option<DeclaredCallableKind>>,
    by_key: HashMap<(ModuleId, usize), HashMap<String, FunctionId>>,
    generated_by_key: HashMap<GeneratedFunctionKey, FunctionId>,
}

impl FunctionMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn reference(
        &mut self,
        module: ModuleId,
        module_name: Option<&ModuleName>,
        name: impl AsRef<str> + Into<String>,
        arity: usize,
    ) -> FunctionId {
        if let Some(id) = self
            .by_key
            .get(&(module, arity))
            .and_then(|names| names.get(name.as_ref()))
        {
            return *id;
        }
        let name: String = name.into();
        let id = FunctionId(self.slots.len() as u32);
        self.slots.push(FunctionState::Placeholder);
        self.declared_kinds.push(None);
        self.refs.push(Arc::new(FunctionRef {
            module,
            denotation: Arc::new(FunctionDenotation {
                origin: FunctionOrigin::Named {
                    module: module_name.cloned(),
                    name: name.clone(),
                },
                arity,
            }),
        }));
        self.by_key.entry((module, arity)).or_default().insert(name, id);
        id
    }

    /// The function `module` holds under `name/arity`, when one was referenced.
    pub fn named(&self, module: ModuleId, name: &str, arity: usize) -> Option<FunctionId> {
        self.by_key.get(&(module, arity))?.get(name).copied()
    }

    pub fn reference_generated(
        &mut self,
        owner: FunctionId,
        module: ModuleId,
        occurrence: crate::ast::LambdaOccurrence,
        arity: usize,
    ) -> FunctionId {
        let key = GeneratedFunctionKey {
            owner,
            occurrence,
            arity,
        };
        if let Some(id) = self.generated_by_key.get(&key) {
            return *id;
        }
        let id = FunctionId(self.slots.len() as u32);
        self.slots.push(FunctionState::Placeholder);
        // A generated lambda is a function by construction; nothing declares it
        // a macro.
        self.declared_kinds.push(Some(DeclaredCallableKind::Function));
        self.refs.push(Arc::new(FunctionRef {
            module,
            denotation: Arc::new(FunctionDenotation {
                origin: FunctionOrigin::Generated {
                    owner: Arc::clone(&self.refs[owner.0 as usize].denotation),
                    occurrence,
                },
                arity,
            }),
        }));
        self.generated_by_key.insert(key, id);
        id
    }

    /// Records what a declaration says `id` is.
    ///
    /// The latest declaration stands. Reserving, publishing and rescoping all
    /// re-declare the same key, so an edit that turns a `def` into a `defmacro`
    /// is tracked by the rescope that reads the new source — nothing has to
    /// notice that it changed. Two contradicting declarations inside one module
    /// never reach here: grouping the quoted surface refuses them first, as
    /// `parse/mixed-function-visibility`.
    pub fn declare_kind(&mut self, id: FunctionId, kind: DeclaredCallableKind) {
        self.declared_kinds[id.0 as usize] = Some(kind);
    }

    pub fn declared_kind(&self, id: FunctionId) -> Option<DeclaredCallableKind> {
        self.declared_kinds.get(id.0 as usize).copied().flatten()
    }

    pub fn note(&mut self, id: FunctionId, source: FunctionSource) -> bool {
        let function = &mut self.slots[id.0 as usize];
        match function {
            FunctionState::Placeholder => {
                *function = FunctionState::Noted {
                    source: Rc::new(source),
                };
                true
            }
            FunctionState::Noted { source: current } => {
                let changed = !source_same(current, &source);
                *current = Rc::new(source);
                changed
            }
            FunctionState::Defined { source: current, .. } => {
                let changed = !source_same(current, &source);
                // Re-noting source invalidates the definition fact through the
                // scheduler, but the richer Defined state must remain in place
                // until DefineFunction recomputes it. Otherwise stable scope
                // publication can demote a defined function back to Noted and
                // manufacture a revision churn loop.
                *current = Rc::new(source);
                changed
            }
        }
    }

    pub fn define(
        &mut self,
        id: FunctionId,
        source: FunctionSource,
        expanded_source: FunctionSource,
        surface: FunctionSurface,
    ) -> bool {
        let function = &mut self.slots[id.0 as usize];
        let next = FunctionState::Defined {
            source: Rc::new(source),
            expanded_source: Box::new(expanded_source),
            surface: Rc::new(surface),
        };
        update_if_changed(function, next)
    }

    pub fn get(&self, id: FunctionId) -> &FunctionState {
        self.slots
            .get(id.0 as usize)
            .expect("function ids should be known before reading function slots")
    }

    pub fn reference_for(&self, id: FunctionId) -> &FunctionRef {
        self.refs
            .get(id.0 as usize)
            .expect("function ids should be known before reading reverse references")
    }

    pub fn shared_reference_for(&self, id: FunctionId) -> Arc<FunctionRef> {
        Arc::clone(&self.refs[id.0 as usize])
    }

    /// The reverse reference for `id`, or `None` when `id` is not a known
    /// function slot. Unlike [`reference_for`](Self::reference_for) this does
    /// not assume the id is in range, so a caller decoding an id of uncertain
    /// provenance (a packed closure-surface var, a quoted callable
    /// coordinate) can probe it safely.
    pub fn try_reference_for(&self, id: FunctionId) -> Option<&FunctionRef> {
        self.refs.get(id.0 as usize).map(Arc::as_ref)
    }
}

#[derive(Debug, Default)]
pub struct ExpandedFunctionSourceMap {
    slots: Vec<Option<FunctionSource>>,
}

impl ExpandedFunctionSourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn define(&mut self, function: FunctionId, source: FunctionSource) -> bool {
        self.ensure(function);
        let slot = &mut self.slots[function.as_u32() as usize];
        let changed = slot.as_ref() != Some(&source);
        *slot = Some(source);
        changed
    }

    pub fn get(&self, function: FunctionId) -> Option<&FunctionSource> {
        self.slots.get(function.as_u32() as usize)?.as_ref()
    }

    fn ensure(&mut self, function: FunctionId) {
        let index = function.as_u32() as usize;
        if self.slots.len() <= index {
            self.slots.resize_with(index + 1, || None);
        }
    }
}

/// What each submitted source declares: the modules it writes, the functions
/// it defines and the `@type`s it declares, in the order they were noted, each
/// by name, so the check of a source an edit replaced meets what stands now. A
/// declaration is checked because its source wrote it, whether or not
/// anything reaches it, and this is where that check finds them.
#[derive(Debug, Default)]
pub struct SourceDeclarationMap {
    by_owner: HashMap<SourceOwner, SourceDeclarations>,
    callbacks: HashMap<ModuleId, Vec<NotedCallback>>,
}

#[derive(Debug, Default)]
pub struct SourceDeclarations {
    pub modules: Vec<ModuleId>,
    pub functions: Vec<FunctionId>,
    pub types: Vec<TypeName>,
    top_level_callbacks: Vec<NotedCallback>,
}

/// A `@callback` as written: its signature, the namespace it resolves in, and
/// what its type positions refer to. A callback belongs to no function, so
/// the module it was written in carries it.
#[derive(Debug, Clone, PartialEq)]
pub struct NotedCallback {
    pub spec: crate::ast::SpecDecl,
    pub namespace: Namespace,
    pub types: Vec<TypeName>,
    pub structs: Vec<ModuleId>,
}

impl SourceDeclarationMap {
    /// The `@callback`s of `module` as defined now, in place of those before.
    /// Those outside any module are `owner`'s own.
    pub fn define_callbacks(&mut self, owner: SourceOwner, module: ModuleId, callbacks: Vec<NotedCallback>) {
        if module.is_global() {
            self.by_owner.entry(owner).or_default().top_level_callbacks = callbacks;
        } else {
            self.callbacks.insert(module, callbacks);
        }
    }

    /// The `@callback`s `owner`'s source writes outside any module, and those
    /// of every module it writes.
    pub fn callbacks(&self, owner: SourceOwner) -> impl Iterator<Item = &NotedCallback> {
        self.by_owner.get(&owner).into_iter().flat_map(|declared| {
            let in_modules = declared.modules.iter().filter_map(|module| self.callbacks.get(module));
            declared.top_level_callbacks.iter().chain(in_modules.flatten())
        })
    }

    pub fn note_module(&mut self, owner: SourceOwner, module: ModuleId) {
        note_once(&mut self.by_owner.entry(owner).or_default().modules, module);
    }

    pub fn note_function(&mut self, owner: SourceOwner, function: FunctionId) {
        note_once(&mut self.by_owner.entry(owner).or_default().functions, function);
    }

    pub fn note_type(&mut self, owner: SourceOwner, name: &TypeName) {
        let types = &mut self.by_owner.entry(owner).or_default().types;
        if !types.contains(name) {
            types.push(name.clone());
        }
    }

    pub fn get(&self, owner: SourceOwner) -> Option<&SourceDeclarations> {
        self.by_owner.get(&owner)
    }
}

fn note_once<T: PartialEq>(noted: &mut Vec<T>, item: T) {
    if !noted.contains(&item) {
        noted.push(item);
    }
}

/// The noted `@type` declarations, keyed by [`TypeName`]. Populated while
/// scoping (fz-rh2.12.1) and read by `DeriveTypeDef` (fz-rh2.12.2). A type is
/// an identity that may be referenced before — or without ever — being
/// declared, so a missing entry is an unresolved-frontier question, not a
/// panic.
#[derive(Debug, Default)]
pub struct TypeDeclMap {
    decls: HashMap<TypeName, NotedTypeDecl>,
}

impl TypeDeclMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn note(&mut self, name: TypeName, decl: NotedTypeDecl) -> bool {
        let changed = self.decls.get(&name) != Some(&decl);
        self.decls.insert(name, decl);
        changed
    }

    pub fn get(&self, name: &TypeName) -> Option<&NotedTypeDecl> {
        self.decls.get(name)
    }
}

/// The type names each consumer references, recorded by the reference walk
/// (fz-rh2.12.12). A function (its `@spec`/extern) and a `@type` body each gain
/// a dependency list — the exact set of `TypeDefined` facts that consumer waits
/// on before it resolves (fz-rh2.12.2/.4). Recorded at index, never resolved.
#[derive(Debug, Default)]
pub struct TypeRefMap {
    by_function: HashMap<FunctionId, Vec<TypeName>>,
    by_type: HashMap<TypeName, Vec<TypeName>>,
    /// The struct modules a `@type` body's `%Mod{...}` records name — the
    /// `StructDefined` wait-set `DeriveTypeDef` resolves against before
    /// asking `resolve.rs` for precise field order (fz-rh2.17.5.6.10),
    /// alongside `by_type`'s `TypeDefined` wait-set.
    by_type_structs: HashMap<TypeName, Vec<ModuleId>>,
    /// The same, for a function's type positions (`@spec`, param annotations,
    /// extern contract): the `StructDefined` wait-set the contract and
    /// entry-dispatch jobs resolve against before asking `resolve.rs` for
    /// precise field order. One walk (`record_function_type_refs`) feeds this
    /// for every function type position, so `@spec` and guard annotations
    /// share a single obligation/wait record just as they share `by_function`.
    by_function_structs: HashMap<FunctionId, Vec<ModuleId>>,
    /// Where each referenced type name is written, in the order the walk met
    /// them. Kept apart from the wait-sets so a reference that moves does not
    /// change what its consumer waits on.
    written_at: HashMap<TypeName, Vec<Span>>,
}

impl TypeRefMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn record_function(&mut self, function: FunctionId, refs: Vec<TypeName>) -> bool {
        let changed = self.by_function.get(&function) != Some(&refs);
        self.by_function.insert(function, refs);
        changed
    }

    // Consumed by the contract re-seat (fz-rh2.12.4); recorded one inch ahead.
    pub fn function_refs(&self, function: FunctionId) -> &[TypeName] {
        self.by_function.get(&function).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn record_type(&mut self, name: &TypeName, refs: Vec<TypeName>) -> bool {
        let changed = self.by_type.get(name) != Some(&refs);
        self.by_type.insert(name.clone(), refs);
        changed
    }

    // Consumed by DeriveTypeDef (fz-rh2.12.2); recorded one inch ahead.
    pub fn type_refs(&self, name: &TypeName) -> &[TypeName] {
        self.by_type.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn record_type_structs(&mut self, name: TypeName, refs: Vec<ModuleId>) -> bool {
        let changed = self.by_type_structs.get(&name) != Some(&refs);
        self.by_type_structs.insert(name, refs);
        changed
    }

    // Consumed by DeriveTypeDef's struct wait-loop (fz-rh2.17.5.6.10).
    pub fn type_struct_refs(&self, name: &TypeName) -> &[ModuleId] {
        self.by_type_structs.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn record_function_structs(&mut self, function: FunctionId, refs: Vec<ModuleId>) -> bool {
        let changed = self.by_function_structs.get(&function) != Some(&refs);
        self.by_function_structs.insert(function, refs);
        changed
    }

    pub fn note_written_at(&mut self, name: &TypeName, span: Span) {
        let sites = self.written_at.entry(name.clone()).or_default();
        if !sites.contains(&span) {
            sites.push(span);
        }
    }

    pub fn first_written_at(&self, name: &TypeName) -> Option<Span> {
        self.written_at.get(name).and_then(|sites| sites.first().copied())
    }

    // Consumed by the contract and entry-dispatch struct wait-loops.
    pub fn function_struct_refs(&self, function: FunctionId) -> &[ModuleId] {
        self.by_function_structs
            .get(&function)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
}

#[derive(Debug, Default)]
pub struct RootMap {
    slots: Vec<RootEntry>,
}

impl RootMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn define(&mut self, entry: RootEntry) -> RootId {
        let id = RootId(self.slots.len() as u32);
        self.slots.push(entry);
        id
    }

    pub fn get(&self, id: RootId) -> &RootEntry {
        self.slots
            .get(id.0 as usize)
            .expect("root ids should be known before reading root slots")
    }
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }
}

/// Reconciles a fact's value when it is (re)produced. `current` is `None`
/// until the fact is first computed — distinct from any value, so fixpoint
/// facts never mistake "not yet known" for a result. Returns the settled value
/// and whether it changed; revision arithmetic belongs to the caller.
trait Reconcile: Sized {
    fn reconcile(current: Option<&Self>, incoming: Self) -> (Self, bool);
}

/// The modules a value can name, ordered by name. The set only grows, and its
/// order is a function of its members, never of when each was noted.
#[derive(Debug, Default)]
pub(crate) struct NameableModules(std::collections::BTreeMap<ModuleName, ModuleId>);

impl NameableModules {
    /// Returns whether `module` is new to the set.
    pub(crate) fn note(&mut self, name: ModuleName, module: ModuleId) -> bool {
        self.0.insert(name, module).is_none()
    }

    pub(crate) fn modules(&self) -> impl Iterator<Item = ModuleId> + '_ {
        self.0.values().copied()
    }
}

/// One thing a raise can hand a handler.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Raised {
    /// A struct of this exception module, `shape` of it: the keys the raise
    /// proves, each held as `any`.
    Exception { module: ModuleId, shape: Ty },
    /// The exception of this module the runtime builds from its
    /// `defexception`. Its shape is the declaration's, so it is read off the
    /// published definition when a handler is handed it.
    Declared(ModuleId),
    /// A value no exception module accounts for.
    Anything,
}

/// What a raise of one kind can hand a handler: the shapes of exception it
/// can hand over and the exception modules whose declared exception it can
/// hand over, each in the order first noted, and whether it can also be any
/// other value. All only grow. A raise joins only when what a handler is
/// already handed does not cover it (`World::note_raisable`), since only then
/// does it change what a handler reads.
#[derive(Debug, Default)]
pub(crate) struct RaisableOfKind {
    shapes: indexmap::IndexSet<Ty>,
    declared: indexmap::IndexSet<ModuleId>,
    anything_else: bool,
}

impl RaisableOfKind {
    /// Whether no raise of this kind is known.
    pub(crate) fn is_empty(&self) -> bool {
        self.shapes.is_empty() && self.declared.is_empty() && !self.anything_else
    }

    pub(crate) fn shapes(&self) -> impl Iterator<Item = Ty> + '_ {
        self.shapes.iter().copied()
    }

    pub(crate) fn declared(&self) -> impl Iterator<Item = ModuleId> + '_ {
        self.declared.iter().copied()
    }

    pub(crate) fn anything_else(&self) -> bool {
        self.anything_else
    }
}

/// What the program can raise, for each kind of raise.
#[derive(Debug, Default)]
pub(crate) struct Raisable([RaisableOfKind; RaiseKind::ALL.len()]);

impl Raisable {
    /// Returns whether `raised` is new to `kind`.
    pub(crate) fn note(&mut self, kind: RaiseKind, raised: Raised) -> bool {
        let of_kind = &mut self.0[kind as usize];
        match raised {
            Raised::Exception { shape, .. } => of_kind.shapes.insert(shape),
            Raised::Declared(module) => of_kind.declared.insert(module),
            Raised::Anything => !std::mem::replace(&mut of_kind.anything_else, true),
        }
    }

    pub(crate) fn of(&self, kind: RaiseKind) -> &RaisableOfKind {
        &self.0[kind as usize]
    }
}

/// The monotonic reconcile policy: the value always advances to `incoming`;
/// `changed` is true unless `same` holds against the current value.
fn monotonic<T>(current: Option<&T>, incoming: T, same: impl Fn(&T, &T) -> bool) -> (T, bool) {
    let changed = !current.is_some_and(|current| same(current, &incoming));
    (incoming, changed)
}

fn update_if_changed<T: Reconcile>(state: &mut T, next: T) -> bool {
    let (value, changed) = T::reconcile(Some(state), next);
    // Always store the fresh value; signal changed only when the fact's
    // horizon deems it so. A module's body-only edit keeps its revision put
    // but still refreshes the stored source for the per-function facts that
    // re-derive from it.
    *state = value;
    changed
}

impl Reconcile for ModuleState {
    /// A module's stage only moves forward for the same source: indexing a
    /// scoped or defined module again from the source it already has keeps
    /// the stage and reports no change. A different source starts over.
    fn reconcile(current: Option<&Self>, incoming: Self) -> (Self, bool) {
        if let Some(kept) = current.and_then(|current| current.kept_for(&incoming)) {
            return (kept, false);
        }
        monotonic(current, incoming, ModuleState::same)
    }
}

impl ModuleState {
    /// This state refreshed with the source of an `Indexed` re-index, when
    /// the re-index is of the source this later-stage state already has.
    fn kept_for(&self, incoming: &Self) -> Option<Self> {
        let ModuleState::Indexed { source: fresh, .. } = incoming else {
            return None;
        };
        match self {
            ModuleState::Scoped {
                source,
                base,
                interface,
                ..
            } if source.same_source(fresh) => Some(ModuleState::Scoped {
                source: fresh.clone(),
                base: *base,
                interface: interface.clone(),
            }),
            ModuleState::Defined {
                source: Some(source),
                base,
                interface,
            } if source.same_source(fresh) => Some(ModuleState::Defined {
                source: Some(fresh.clone()),
                base: *base,
                interface: interface.clone(),
            }),
            _ => None,
        }
    }

    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (
                ModuleState::Placeholder {
                    interface: left_interface,
                },
                ModuleState::Placeholder {
                    interface: right_interface,
                },
            ) => left_interface == right_interface,
            (
                ModuleState::Indexed {
                    source: left_source,
                    interface: left_interface,
                },
                ModuleState::Indexed {
                    source: right_source,
                    interface: right_interface,
                },
            ) => left_source.same_source(right_source) && left_interface == right_interface,
            (
                ModuleState::Scoped {
                    source: left_source,
                    base: left_base,
                    interface: left_interface,
                },
                ModuleState::Scoped {
                    source: right_source,
                    base: right_base,
                    interface: right_interface,
                },
            ) => left_source.same_source(right_source) && left_base == right_base && left_interface == right_interface,
            (
                ModuleState::Defined {
                    source: left_source,
                    base: left_base,
                    interface: left_interface,
                },
                ModuleState::Defined {
                    source: right_source,
                    base: right_base,
                    interface: right_interface,
                },
            ) => {
                (match (left_source, right_source) {
                    (Some(left), Some(right)) => left.same_source(right),
                    (None, None) => true,
                    _ => false,
                }) && left_base == right_base
                    && left_interface == right_interface
            }
            _ => false,
        }
    }
}

impl ModuleSource {
    fn same_source(&self, other: &Self) -> bool {
        self.owner == other.owner
            && self.parent == other.parent
            && self.source.semantically_eq(&other.source, Horizon::Surface)
    }
}

impl Reconcile for FunctionState {
    fn reconcile(current: Option<&Self>, incoming: Self) -> (Self, bool) {
        monotonic(current, incoming, FunctionState::same)
    }
}

impl FunctionState {
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (FunctionState::Placeholder, FunctionState::Placeholder) => true,
            (FunctionState::Noted { source: l }, FunctionState::Noted { source: r }) => source_same(l, r),
            (
                FunctionState::Defined {
                    source: l_source,
                    expanded_source: l_expanded,
                    ..
                },
                FunctionState::Defined {
                    source: r_source,
                    expanded_source: r_expanded,
                    ..
                },
            ) => source_same(l_source, r_source) && source_same(l_expanded, r_expanded),
            _ => false,
        }
    }
}

fn source_same(left: &FunctionSource, right: &FunctionSource) -> bool {
    left.owner == right.owner
        && left.owner_module == right.owner_module
        && left.scopes == right.scopes
        && left.capture_params == right.capture_params
        && left.variadic == right.variadic
        && left.body.same_as(&right.body)
}

#[cfg(test)]
#[path = "identity_test.rs"]
mod identity_test;
