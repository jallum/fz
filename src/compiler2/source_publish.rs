//! Compiler-owned publication for quoted source forms.
//!
//! Source jobs schedule work. This module owns the source-form rules that turn
//! quoted surface readers into namespace mutations and compiler2 fact outputs.

use crate::fast_hash::{HashMap, HashSet};
use std::collections::hash_map::Entry;
use std::rc::Rc;

use fz_runtime::any_value::{Stored, ValueKind};

use crate::ast::{SpecDecl, TypeAliasDecl, TypeExprBody, Var};
use crate::diag::{Diagnostic, codes};
use crate::function_surface::FunctionSurface;
use crate::modules::identity::ModuleName;
use crate::source::{SourceMap, Span};
use crate::telemetry::TelemetryExt as _;

use super::code::SourceOwner;
use super::definition_time::{self, BodyBinding, Evaluated, Evaluation, names_of};
use super::drive::{DerivationKey, FactKey, JobDerivation, JobEffects, current_uses, emit_job_diagnostic};
use super::identity::{
    ClauseScopes, DeclaredCallableKind, FunctionBody, FunctionId, FunctionSource, ModuleId, ModuleSource,
    NotedCallback, NotedTypeDecl, ProtocolImplSource, TypeName, TypePredicate,
};
use super::module_interface::{InterfaceCallableKind, InterfaceRequester, ModuleInterface, ModuleInterfaceCallable};
use super::namespace::{Namespace, NamespaceSymbol};
use super::protocol::ProtocolCallbackImpl;
use super::quoted_expander::{
    DirectedScope, ExpandedScopeFragment, ExpandedValue, ExpansionContext, QuotedExpansionCtx, ScopeHandoff,
    emit_internal_surface_error, emit_surface_read_error, expand_item_macro_fragment, read_compiler_fragment_root,
    read_expanded_items,
};
use super::quoted_surface::{
    AttributeForm, BareForm, BareValue, CompilerService, CompilerServiceForm, Documentation, FragmentForm,
    FunctionForm, MacroCallForm, OverridableForm, ProtocolImplForm, ReservedSourceDefinition, ScopeForm, ScopeSurface,
    StatementForm, StructFields, StructForm, attribute_symbol, defines_a_function, is_documentation_value,
    is_written_literal, read_module_body_surface, read_protocol_body_surface, read_protocol_impl_body_surface,
    read_struct_fields, reads_attribute, reserved_source_definition, written_structs,
};
use super::scope::ScopeSnapshot;
use super::scope_directives::{DirectivePlace, ScopeDirective, advance_scope};
use super::source::{QuotedSourceError, QuotedSourceHeap, QuotedSourceMetadata, QuotedSourceRoot};
use super::structdef::StructDef;
use super::type_expr::{NominalKind, TypeDefBody, TypeExpr, parse_type_def_body, parse_type_expr};
use super::world::{ProtocolCallbackSurface, World};
use fz_engine::FatalError;

type Outputs = Vec<FactKey>;
type Changed = Vec<FactKey>;
use super::drive::ProductAddress;
use super::pull::ProductSessions;

pub(crate) enum ScopePublication {
    Complete {
        namespace: Namespace,
        revision_floor: u64,
        reads: Vec<FactKey>,
        product_reads: Vec<ProductAddress>,
        /// One answer per function the walk reached, each standing on the
        /// ground above it.
        derivations: Vec<JobDerivation>,
        outputs: Outputs,
        changed: Changed,
        interface: ModuleInterface,
    },
    Blocked(Box<JobEffects>),
}

struct PendingType {
    name: TypeName,
    params: Vec<String>,
    body: TypeDefBody,
    span: Span,
}

#[derive(Clone, Copy)]
enum FragmentDiscovery {
    AlreadyIndexed,
    DiscoverNestedModules,
}

#[derive(Clone)]
struct FragmentPublicationContext {
    discovery: FragmentDiscovery,
    /// Whether a function form of this fragment is a definition the walk has
    /// not counted yet. The fragment `Fz.Compiler.define` hands back is the
    /// `def` the walk already reserved.
    functions_are_new: bool,
}

impl FragmentPublicationContext {
    fn module_surface() -> Self {
        Self {
            discovery: FragmentDiscovery::AlreadyIndexed,
            functions_are_new: true,
        }
    }

    fn expanded_fragment() -> Self {
        Self {
            discovery: FragmentDiscovery::DiscoverNestedModules,
            functions_are_new: true,
        }
    }
}

/// The documentation attributes the walk has reached and nothing has taken. A
/// definition or callback takes the `@doc` above it, a type takes the
/// `@typedoc`, and nothing takes the `@moduledoc`.
#[derive(Default)]
struct PendingDocs {
    waiting: Vec<PendingDoc>,
    /// The code of the module reached so far, in order: what it ran, and its
    /// functions.
    code: Vec<QuotedSourceRoot>,
}

/// What the values a module body has computed so far came from. A function can
/// hold such a value, through an attribute or an `unquote`, and so can a
/// struct's field list. No module or implementation is named or written by one.
#[derive(Default)]
struct ComputedReads {
    facts: Vec<FactKey>,
    products: Vec<ProductAddress>,
}

struct PendingDoc {
    attribute: Documentation,
    span: Span,
    /// Whether it holds text, rather than `false` or `nil`.
    has_text: bool,
    /// Where in `PendingDocs::code` the code that can read it starts.
    read_from: usize,
}

impl PendingDocs {
    fn set(&mut self, attribute: Documentation, span: Span, has_text: bool) {
        self.waiting.push(PendingDoc {
            attribute,
            span,
            has_text,
            read_from: self.code.len(),
        });
    }

    fn take(&mut self, attribute: Documentation) -> Option<PendingDoc> {
        let index = self.waiting.iter().position(|doc| doc.attribute == attribute)?;
        Some(self.waiting.remove(index))
    }

    fn was_read(&self, doc: &PendingDoc, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
        for code in &self.code[doc.read_from..] {
            if reads_attribute(&code.cursor(), doc.attribute.name(), sources)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// What the walk knows about one function of the module it is walking.
struct LocalCallable {
    symbol: NamespaceSymbol,
    /// The definitions of this function the walk has reserved and has yet to
    /// reach.
    to_come: usize,
    standing: Standing,
    /// How many of this function's definitions a later one has replaced.
    replaced: usize,
    /// The sources of replaced definitions published since this function's
    /// last answer. The definition that stands is the answer they belong to.
    superseded: Vec<FunctionPublication>,
}

/// Where a function stands as the walk reaches each of its forms.
enum Standing {
    NotDefined,
    Defined(ReachedDefinition),
    /// Defined, and marked by `defoverridable`: the next definition replaces
    /// this one.
    Overridable(ReachedDefinition),
}

impl Standing {
    /// Marks a defined function overridable, and answers whether it was
    /// defined.
    fn mark_overridable(&mut self) -> bool {
        match std::mem::replace(self, Standing::NotDefined) {
            Standing::Defined(definition) => {
                *self = Standing::Overridable(definition);
                true
            }
            unmarked => {
                *self = unmarked;
                false
            }
        }
    }
}

/// A definition the walk has reached, kept with the scopes its clauses were
/// reached in until the walk knows whether it stands or a later definition
/// replaces it. A replaced definition is still the one its replacement's
/// `super` calls.
#[derive(Clone)]
struct ReachedDefinition {
    function: FunctionForm,
    scopes: ClauseScopes,
    /// The definition this one replaced, which every clause of this one sees
    /// as `super`.
    replaced: Option<NamespaceSymbol>,
}

struct ScopeSession<'world, 'tel, T: crate::telemetry::Telemetry> {
    world: &'world mut World,
    telemetry: &'tel T,
    products: Option<&'world ProductSessions>,
    product_reads: Vec<ProductAddress>,
    /// What the expressions the body ran have read. `reads` and
    /// `product_reads` hold everything else the walk has read.
    computed: ComputedReads,
    source_owner: SourceOwner,
    current_module: ModuleId,
    namespace: Namespace,
    local_callables: HashMap<(String, usize), LocalCallable>,
    pending_types: Vec<PendingType>,
    reads: Vec<FactKey>,
    /// One answer per function the walk has reached, each carrying the ground
    /// that stood above it at that point.
    derivations: Vec<JobDerivation>,
    outputs: Outputs,
    changed: Changed,
    callables: Vec<ModuleInterfaceCallable>,
    revision_floor: u64,
    struct_form_seen: bool,
    callbacks: Vec<NotedCallback>,
    docs: PendingDocs,
    /// How many definition-time expressions this walk has evaluated.
    definition_time_evaluations: usize,
    /// The variables the module body has bound so far, each with the code
    /// that rebuilds its value. A definition-time expression runs with the
    /// ones it reads bound.
    body_bindings: Vec<BodyBinding>,
    /// The expressions a submitted file's top level holds, in walk order. They
    /// become the file's `main/0` once every definition is published.
    statements: Vec<StatementForm>,
    /// How many macro invocations this session has visited, whether or not
    /// an expansion hit the memoization cache (`next_expansion_number` on
    /// `QuotedExpansionCtx`). Local to this job attempt, reset with it.
    expansions_visited: i64,
    /// Where the expansion in progress stands; see
    /// `QuotedExpansionCtx::expansion_context`.
    expansion_context: ExpansionContext,
    /// See `QuotedExpansionCtx::scope_handoff`.
    scope_handoff: ScopeHandoff,
    /// How many item macros' results hold the form in hand.
    item_macro_depth: usize,
}

impl<'world, 'tel, T: crate::telemetry::Telemetry> QuotedExpansionCtx for ScopeSession<'world, 'tel, T> {
    type Telemetry = T;
    fn world(&mut self) -> &mut World {
        self.world
    }

    fn telemetry(&self) -> &T {
        self.telemetry
    }

    fn split(&mut self) -> (&mut World, &T) {
        (self.world, self.telemetry)
    }

    fn current_module(&self) -> ModuleId {
        self.current_module
    }

    fn expanding_function(&self) -> Option<FunctionId> {
        None
    }

    fn note_read(&mut self, fact: FactKey) {
        self.reads.push(fact);
    }

    fn products(&self) -> Option<&ProductSessions> {
        self.products
    }
    fn note_product_read(&mut self, product: ProductAddress) {
        self.product_reads.push(product);
    }

    fn lookup_current_module_macro(&mut self, _scope: ScopeSnapshot, name: &str, arity: usize) -> Option<FunctionId> {
        match self.local_callables.get(&(name.to_string(), arity))?.symbol {
            NamespaceSymbol::Macro(function) if self.world.function_module(function) == self.current_module => {
                Some(function)
            }
            _ => None,
        }
    }

    fn apply_scope_directive(
        &mut self,
        scope: ScopeSnapshot,
        directive: &ScopeForm,
    ) -> Result<DirectedScope, FatalError> {
        advance_scope(
            ScopeDirective {
                world: &mut *self.world,
                telemetry: self.telemetry,
                current_module: self.current_module,
                source_owner: self.source_owner,
                place: DirectivePlace::ModuleBody,
                reads: &mut self.reads,
                namespace: scope.namespace(),
            },
            scope,
            directive,
        )
    }

    fn expansion_context(&mut self) -> &mut ExpansionContext {
        &mut self.expansion_context
    }

    fn scope_handoff(&mut self) -> &mut ScopeHandoff {
        &mut self.scope_handoff
    }

    fn expansions_visited(&self) -> i64 {
        self.expansions_visited
    }

    fn next_expansion_number(&mut self) -> i64 {
        let number = self.expansions_visited;
        self.expansions_visited = self
            .expansions_visited
            .checked_add(1)
            .expect("expansion number space exhausted");
        number
    }
}

pub(crate) fn publish_scope(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    products: Option<&ProductSessions>,
    source_owner: SourceOwner,
    current_scope: ScopeSnapshot,
    surface: &ScopeSurface,
) -> Result<ScopePublication, FatalError> {
    ScopeSession::new(world, tel, products, source_owner, current_scope).publish(surface)
}

pub(crate) fn publish_protocol_surface(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    products: Option<&ProductSessions>,
    source_owner: SourceOwner,
    scope: ScopeSnapshot,
    surface: &ScopeSurface,
) -> Result<ScopePublication, FatalError> {
    ScopeSession::new(world, tel, products, source_owner, scope).publish_protocol(surface)
}

pub(crate) fn publish_protocol_impl_surface(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    products: Option<&ProductSessions>,
    scope: ScopeSnapshot,
    definition: &ModuleSource,
    source: &ProtocolImplSource,
) -> Result<ScopePublication, FatalError> {
    ScopeSession::new(world, tel, products, definition.owner, scope).publish_protocol_impl(definition, source)
}

/// One module a source indexed: the facts that say so, and which of them are
/// news.
pub(crate) struct IndexedModule {
    module: ModuleId,
    pub(crate) outputs: Outputs,
    pub(crate) changed: Changed,
}

impl IndexedModule {
    /// A module with source is one a value can name, so the set of those is
    /// published beside it.
    fn new(world: &mut World, module: ModuleId, revision: bool) -> Self {
        let mut indexed = Self {
            module,
            outputs: Vec::new(),
            changed: Vec::new(),
        };
        indexed.publish(FactKey::ModuleIndexed(module), revision);
        indexed.publish(FactKey::NameableModules, world.note_nameable_module(module));
        indexed
    }

    fn publish(&mut self, fact: FactKey, changed: bool) {
        if changed {
            self.changed.push(fact.clone());
        }
        self.outputs.push(fact);
    }
}

/// Warns at each clause the surface wrote apart from the clauses of its own
/// name and arity, as Elixir does when it stores the definition.
fn warn_ungrouped_clauses(world: &mut World, tel: &impl crate::telemetry::Telemetry, surface: &ScopeSurface) {
    let source_map = world.source_map();
    let diagnostics: Vec<_> = {
        let source_map = source_map.borrow();
        surface
            .ungrouped
            .iter()
            .map(|clause| {
                let first = source_map.locate(clause.first_span);
                let file = source_map.display_name(first.source_version).unwrap_or("<unnamed>");
                super::source_diagnostics::ungrouped_clause_diagnostic(clause, file, first.line)
            })
            .collect()
    };
    for diagnostic in diagnostics {
        super::drive::ExecutionContext::new(world, tel).emit_warning_once(diagnostic);
    }
}

pub(crate) fn discover_modules(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    source_owner: SourceOwner,
    parent_module: ModuleId,
    surface: &ScopeSurface,
    indexed: &mut Vec<IndexedModule>,
) -> Result<(), FatalError> {
    warn_ungrouped_clauses(world, tel, surface);
    for form in &surface.forms {
        match form {
            ScopeForm::Module(module) => {
                let module_id = reference_declared_module(world, parent_module, &module.name);
                let source_map = world.source_map();
                let nested = read_module_body_surface(module, &source_map.borrow())
                    .map_err(|error| emit_surface_read_error(tel, "nested module body read failed", &error))?;
                let revision = world.index_module_body(
                    module_id,
                    source_owner,
                    parent_module,
                    module.source.clone(),
                    module.span,
                    nested.clone(),
                );
                indexed.push(IndexedModule::new(world, module_id, revision));
                discover_modules(world, tel, source_owner, module_id, &nested, indexed)?;
            }
            ScopeForm::Protocol(protocol) => {
                let module_id = reference_declared_module(world, parent_module, &protocol.name);
                let source_map = world.source_map();
                let protocol_surface = read_protocol_body_surface(protocol, &source_map.borrow())
                    .map_err(|error| emit_surface_read_error(tel, "quoted protocol body read failed", &error))?;
                let revision = world.index_protocol_module(
                    module_id,
                    source_owner,
                    parent_module,
                    protocol.source.clone(),
                    protocol.span,
                    protocol_surface,
                );
                indexed.push(IndexedModule::new(world, module_id, revision));
            }
            ScopeForm::MacroCall(macro_call) => {
                let source_map = world.source_map();
                let Some(definition) = reserved_source_definition(&macro_call.source, &source_map.borrow())
                    .map_err(|error| emit_surface_read_error(tel, "raw discovery reservation failed", &error))?
                else {
                    continue;
                };
                let fragment = read_compiler_fragment_root(
                    tel,
                    &macro_call.source,
                    "raw scope-definition fragment",
                    &source_map.borrow(),
                )?;
                let Some(fragment_form) = fragment.forms.first() else {
                    continue;
                };
                match (definition, fragment_form) {
                    (ReservedSourceDefinition::Module { .. }, ScopeForm::Module(module)) => {
                        let module_id = reference_declared_module(world, parent_module, &module.name);
                        let source_map = world.source_map();
                        let nested = read_module_body_surface(module, &source_map.borrow())
                            .map_err(|error| emit_surface_read_error(tel, "nested module body read failed", &error))?;
                        let revision = world.index_module_body(
                            module_id,
                            source_owner,
                            parent_module,
                            module.source.clone(),
                            module.span,
                            nested.clone(),
                        );
                        indexed.push(IndexedModule::new(world, module_id, revision));
                        discover_modules(world, tel, source_owner, module_id, &nested, indexed)?;
                    }
                    (ReservedSourceDefinition::Protocol { .. }, ScopeForm::Protocol(protocol)) => {
                        let module_id = reference_declared_module(world, parent_module, &protocol.name);
                        let protocol_surface =
                            read_protocol_body_surface(protocol, &source_map.borrow()).map_err(|error| {
                                emit_surface_read_error(tel, "quoted protocol body read failed", &error)
                            })?;
                        let revision = world.index_protocol_module(
                            module_id,
                            source_owner,
                            parent_module,
                            protocol.source.clone(),
                            protocol.span,
                            protocol_surface,
                        );
                        indexed.push(IndexedModule::new(world, module_id, revision));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(crate) fn record_function_type_refs(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    surface: &FunctionSurface,
) -> Result<(), FatalError> {
    let (scopes, owner, module) = {
        let source = world
            .function_source(function)
            .expect("function type refs should only be recorded after function source is noted");
        (source.scopes.clone(), source.owner, source.owner_module)
    };
    let mut refs = TypeReferences::default();
    for spec in &surface.specs {
        collect_spec_references(world, tel, scopes.at(spec.item), spec, owner, module, &mut refs)?;
    }
    if let Some(extern_spec) = surface.extern_contract_decl() {
        collect_spec_references(
            world,
            tel,
            scopes.at(extern_spec.item),
            &extern_spec,
            owner,
            module,
            &mut refs,
        )?;
    }
    super::drive::ExecutionContext::new(world, tel).record_function_type_refs(&function, refs.types);
    world.record_function_type_struct_refs(function, refs.structs);
    Ok(())
}

fn type_expr_body_span(body: &TypeExprBody) -> Span {
    body.0.iter().map(|token| token.span).fold(Span::DUMMY, Span::merge)
}

impl<'world, 'tel, T: crate::telemetry::Telemetry> ScopeSession<'world, 'tel, T> {
    fn new(
        world: &'world mut World,
        telemetry: &'tel T,
        products: Option<&'world ProductSessions>,
        source_owner: SourceOwner,
        current_scope: ScopeSnapshot,
    ) -> Self {
        Self {
            world,
            telemetry,
            products,
            product_reads: Vec::new(),
            computed: ComputedReads::default(),
            source_owner,
            current_module: current_scope.module_id(),
            namespace: current_scope.namespace(),
            local_callables: HashMap::default(),
            pending_types: Vec::new(),
            reads: Vec::new(),
            derivations: Vec::new(),
            outputs: Vec::new(),
            changed: Vec::new(),
            callables: Vec::new(),
            revision_floor: 0,
            struct_form_seen: false,
            callbacks: Vec::new(),
            docs: PendingDocs::default(),
            definition_time_evaluations: 0,
            body_bindings: Vec::new(),
            statements: Vec::new(),
            expansions_visited: 0,
            expansion_context: ExpansionContext::Expression,
            scope_handoff: ScopeHandoff::default(),
            item_macro_depth: 0,
        }
    }

    /// Walks one scope in source order and publishes every source-form fact it
    /// defines through this session's accumulated state.
    fn publish(mut self, surface: &ScopeSurface) -> Result<ScopePublication, FatalError> {
        let context = FragmentPublicationContext::module_surface();
        if let Some(blocked) = self.apply_surface_fragment(surface, &context)? {
            return Ok(ScopePublication::Blocked(Box::new(blocked)));
        }
        self.warn_unattached_docs()?;
        self.publish_script_main()?;
        self.publish_program_entry()?;
        if let Some(blocked) = self.publish_module_info()? {
            return Ok(ScopePublication::Blocked(Box::new(self.blocked_effects(blocked))));
        }
        Ok(self.complete())
    }

    /// A submitted file's top level is a script when it holds expressions:
    /// they are the body of the program's `main/0`.
    fn is_script_scope(&self) -> bool {
        self.current_module.is_global() && !self.world.is_prelude(self.source_owner)
    }

    fn publish_script_main(&mut self) -> Result<(), FatalError> {
        let Some(span) = self
            .statements
            .iter()
            .map(|statement| statement.span)
            .reduce(Span::merge)
        else {
            return Ok(());
        };
        if let Some(main) = self.local_callables.get(&("main".to_string(), 0)) {
            return Err(self.script_and_main_diagnostic(span, main.symbol.clone()));
        }
        let function = build_script_main(&self.statements, span);
        let publication = self.define_source_function(self.namespace, &function);
        if let Some(callable) = publication.callable {
            self.callables.push(callable);
        }
        Ok(())
    }

    /// A submitted file that has a `main/0`, written or made from its top-level
    /// expressions, also gets the entry its first process starts in.
    fn publish_program_entry(&mut self) -> Result<(), FatalError> {
        let has_main = self.local_callables.contains_key(&("main".to_string(), 0))
            || self
                .callables
                .iter()
                .any(|callable| callable.matches_name_arity("main", 0));
        if !self.is_script_scope() || !has_main {
            return Ok(());
        }
        let function = build_program_entry();
        let main = self
            .world
            .reference_function(self.current_module, "main".to_string(), 0);
        let namespace = self
            .world
            .bind_namespace(self.namespace, "main".to_string(), NamespaceSymbol::Function(main));
        let publication = self.define_source_function(namespace, &function);
        if let Some(callable) = publication.callable {
            self.callables.push(callable);
        }
        Ok(())
    }

    fn script_and_main_diagnostic(&self, first_statement: Span, main: NamespaceSymbol) -> FatalError {
        let mut diagnostic = Diagnostic::error(
            codes::RESOLVE_SCRIPT_AND_MAIN,
            "a file with top-level expressions cannot also define `main/0`",
            first_statement,
        );
        if let Some(span) = self.definition_span(&main) {
            diagnostic = diagnostic.with_secondary(span, "the file's own `main/0` is defined here");
        }
        emit_job_diagnostic(self.telemetry, diagnostic)
    }

    fn definition_span(&self, symbol: &NamespaceSymbol) -> Option<Span> {
        let (NamespaceSymbol::Function(function)
        | NamespaceSymbol::Macro(function)
        | NamespaceSymbol::Callable(function)) = symbol
        else {
            return None;
        };
        let source = self.world.function_source(*function)?;
        let source_map = self.world.source_map();
        first_clause_span(source.declared_root()?, &source_map.borrow())
    }

    fn publish_module_info(&mut self) -> Result<Option<JobEffects>, FatalError> {
        if self.current_module.is_global()
            || self
                .callables
                .iter()
                .any(|callable| callable.matches_name_arity("__info__", 1))
        {
            return Ok(None);
        }

        let module_name = self
            .world
            .module_name(self.current_module)
            .ok_or_else(|| {
                emit_internal_surface_error(
                    self.telemetry,
                    "module info synthesis expected a named current module".to_string(),
                )
            })?
            .to_string();
        let function = build_module_info_function(&self.callables, &module_name);
        let function_id = self
            .world
            .reference_function(self.current_module, function.name.clone(), function.arity);
        self.namespace = self.world.bind_namespace(
            self.namespace,
            function.name.clone(),
            NamespaceSymbol::Function(function_id),
        );
        let publication = self.define_source_function(self.namespace, &function);
        if let Some(callable) = publication.callable {
            self.callables.push(callable);
        }
        Ok(None)
    }

    fn reserve_types(&mut self, forms: &[ScopeForm]) -> Result<(), FatalError> {
        for form in forms {
            let ScopeForm::Type(decl) = form else {
                continue;
            };
            let body = parse_type_def_body(&decl.body_tokens.0).map_err(|error| {
                emit_job_diagnostic(
                    self.telemetry,
                    Diagnostic::error(
                        codes::RESOLVE_TYPE_ALIAS,
                        format!("compiler2 could not parse `@type {}`: {}", decl.name, error.msg),
                        error.span,
                    ),
                )
            })?;
            let name = TypeName {
                module: self.current_module,
                name: decl.name.clone(),
                arity: decl.params.len(),
            };
            self.namespace =
                self.world
                    .bind_namespace(self.namespace, decl.name.clone(), NamespaceSymbol::Type(name.clone()));
            self.pending_types.push(PendingType {
                name,
                params: decl.params.clone(),
                body,
                span: decl.span,
            });
        }
        Ok(())
    }

    /// Binds the name of a definition the walk will reach, and counts the
    /// definition unless the walk counted it already.
    fn reserve_local_callable(&mut self, name: &str, arity: usize, is_macro: bool, is_new: bool) {
        let callable = match self.local_callables.entry((name.to_string(), arity)) {
            Entry::Occupied(callable) => callable.into_mut(),
            Entry::Vacant(vacant) => {
                let kind = declared_callable_kind(is_macro);
                let function =
                    self.world
                        .reference_declared_callable(self.current_module, name.to_string(), arity, kind);
                vacant.insert(LocalCallable {
                    symbol: kind.namespace_symbol(function),
                    to_come: 0,
                    standing: Standing::NotDefined,
                    replaced: 0,
                    superseded: Vec::new(),
                })
            }
        };
        if is_new {
            callable.to_come += 1;
        }
        // Bound wherever the name does not already reach this function, so the
        // module's own function stands in front of a name an `import` above it
        // bound.
        if self.world.lookup_namespace(self.namespace, name).as_ref() != Some(&callable.symbol) {
            let symbol = callable.symbol.clone();
            self.namespace = self.world.bind_namespace(self.namespace, name.to_string(), symbol);
        }
    }

    fn reserve_local_forms(
        &mut self,
        forms: &[ScopeForm],
        context: &FragmentPublicationContext,
    ) -> Result<(), FatalError> {
        for form in forms {
            match form {
                ScopeForm::Function(function) => {
                    self.reserve_local_callable(
                        &function.name,
                        function.arity,
                        function.is_macro,
                        context.functions_are_new,
                    );
                }
                ScopeForm::Callback(callback) => {
                    let function =
                        self.world
                            .reference_function(self.current_module, callback.name.clone(), callback.arity);
                    self.namespace = self.world.bind_namespace(
                        self.namespace,
                        callback.name.clone(),
                        NamespaceSymbol::Function(function),
                    );
                }
                ScopeForm::Module(module) => {
                    let module_id = reference_declared_module(self.world, self.current_module, &module.name);
                    self.namespace =
                        bind_declared_module(self.world, self.namespace, self.current_module, &module.name, module_id);
                }
                ScopeForm::Protocol(protocol) => {
                    let protocol_id = reference_declared_module(self.world, self.current_module, &protocol.name);
                    self.namespace = bind_declared_module(
                        self.world,
                        self.namespace,
                        self.current_module,
                        &protocol.name,
                        protocol_id,
                    );
                }
                // A `Fz.Compiler.define` call written into a fragment is a
                // definition the walk has not met as a `def`.
                ScopeForm::CompilerService(service) if context.functions_are_new => {
                    let source_map = self.world.source_map();
                    let definition =
                        reserved_source_definition(&service.source, &source_map.borrow()).map_err(|error| {
                            emit_internal_surface_error(
                                self.telemetry,
                                format!("compiler service reservation failed: {error}"),
                            )
                        })?;
                    if let Some(ReservedSourceDefinition::Function { name, arity, is_macro }) = definition {
                        self.reserve_local_callable(&name, arity, is_macro, true);
                    }
                }
                // A `defstruct` defines the module's `__struct__/0`, and the
                // struct itself when its field list is written out. A list that
                // builds the module's own struct is refused before it is read;
                // one that names it through an alias is refused where the walk
                // has bound the alias (`apply_struct`).
                ScopeForm::Struct(form) => {
                    self.reserve_local_callable(STRUCT_FUNCTION, 0, false, true);
                    self.refuse_structs_not_yet_defined(&form.fields, form.span)?;
                    if let StructFields::Written(def) = self.read_struct_fields(form, &form.fields)? {
                        self.publish_struct_def(&def, Self::answer_as_written)?;
                    }
                }
                // A fragment's head names what it defines when its name is
                // written; a name that computes is bound once it has run.
                ScopeForm::Fragment(fragment) => {
                    if let Some(head) = &fragment.head {
                        self.reserve_local_callable(&head.name, head.arity, head.is_macro, true);
                    }
                }
                ScopeForm::Alias(_)
                | ScopeForm::Import(_)
                | ScopeForm::Require(_)
                | ScopeForm::CompilerService(_)
                | ScopeForm::Overridable(_)
                | ScopeForm::Statement(_)
                | ScopeForm::Bare(_)
                | ScopeForm::ProtocolImpl(_)
                | ScopeForm::Type(_)
                | ScopeForm::CallbackSpec(_)
                | ScopeForm::Attribute(_) => {}
                ScopeForm::MacroCall(macro_call) => {
                    let source_map = self.world.source_map();
                    let Some(definition) = reserved_source_definition(&macro_call.source, &source_map.borrow())
                        .map_err(|error| {
                            emit_internal_surface_error(
                                self.telemetry,
                                format!("raw definition reservation failed: {error}"),
                            )
                        })?
                    else {
                        continue;
                    };
                    match definition {
                        ReservedSourceDefinition::Function { name, arity, is_macro } => {
                            self.reserve_local_callable(&name, arity, is_macro, true);
                        }
                        ReservedSourceDefinition::Module { name } => {
                            let module_id = reference_declared_module(self.world, self.current_module, &name);
                            self.namespace =
                                bind_declared_module(self.world, self.namespace, self.current_module, &name, module_id);
                        }
                        ReservedSourceDefinition::Protocol { name } => {
                            let protocol_id = reference_declared_module(self.world, self.current_module, &name);
                            self.namespace = bind_declared_module(
                                self.world,
                                self.namespace,
                                self.current_module,
                                &name,
                                protocol_id,
                            );
                        }
                        // A `defimpl` binds no local name; its provider mapping is
                        // resolved at scope time where the namespace is available.
                        ReservedSourceDefinition::ProtocolImpl => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// Notes each `@callback` of the scope as a declaration to check, with the
    /// types and structs its positions name.
    fn note_callbacks(&mut self, forms: &[ScopeForm]) -> Result<(), FatalError> {
        for form in forms {
            let ScopeForm::CallbackSpec(spec) = form else {
                continue;
            };
            let mut refs = TypeReferences::default();
            collect_spec_references(
                self.world,
                self.telemetry,
                self.namespace,
                spec,
                self.source_owner,
                self.current_module,
                &mut refs,
            )?;
            self.callbacks.push(NotedCallback {
                spec: spec.clone(),
                namespace: self.namespace,
                types: refs.types,
                structs: refs.structs,
            });
        }
        Ok(())
    }

    fn note_pending_types(&mut self) {
        let pending = std::mem::take(&mut self.pending_types);
        for PendingType {
            name,
            params,
            body,
            span,
        } in pending
        {
            let requester = self.interface_requester(span);
            let mut refs = TypeReferences::default();
            collect_type_references(self.world, self.namespace, &body.inner, &requester, &mut refs);
            super::drive::ExecutionContext::new(self.world, self.telemetry).record_type_def_refs(&name, refs.types);
            self.world.record_type_def_struct_refs(name.clone(), refs.structs);
            self.world.note_declared_type(self.source_owner, &name);

            super::drive::ExecutionContext::new(self.world, self.telemetry).note_type_decl(
                &name,
                NotedTypeDecl {
                    params,
                    body,
                    namespace: self.namespace,
                    span,
                },
            );
        }
    }

    fn apply_ordered_forms(
        &mut self,
        forms: &[ScopeForm],
        context: &FragmentPublicationContext,
    ) -> Result<Option<JobEffects>, FatalError> {
        for form in forms {
            if let Some(blocked) = self.apply_scope_form(form, context)? {
                return Ok(Some(self.blocked_effects(blocked)));
            }
        }
        Ok(None)
    }

    fn apply_compiler_service(
        &mut self,
        service: &CompilerServiceForm,
        context: &FragmentPublicationContext,
    ) -> Result<Option<JobEffects>, FatalError> {
        match service.service {
            CompilerService::Define => self.apply_compiler_define(service, context),
        }
    }

    fn apply_compiler_define(
        &mut self,
        service: &CompilerServiceForm,
        outer: &FragmentPublicationContext,
    ) -> Result<Option<JobEffects>, FatalError> {
        let source_map = self.world.source_map();
        let surface = read_compiler_fragment_root(
            self.telemetry,
            &service.source,
            "Fz.Compiler.define source",
            &source_map.borrow(),
        )?;
        if surface.forms.len() != 1 {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::INTERNAL_POST_RESOLUTION_LEFTOVER,
                    "Fz.Compiler.define expected one fully expanded source definition",
                    service.span,
                ),
            ));
        }
        let Some(form) = surface.forms.first() else {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::INTERNAL_POST_RESOLUTION_LEFTOVER,
                    "Fz.Compiler.define expected one fully expanded source definition",
                    service.span,
                ),
            ));
        };
        if matches!(
            form,
            ScopeForm::CompilerService(_) | ScopeForm::MacroCall(_) | ScopeForm::Type(_) | ScopeForm::CallbackSpec(_)
        ) {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::INTERNAL_POST_RESOLUTION_LEFTOVER,
                    "Fz.Compiler.define expected one fully expanded source definition",
                    service.span,
                ),
            ));
        }
        let context = FragmentPublicationContext {
            discovery: outer.discovery,
            functions_are_new: false,
        };
        self.apply_surface_fragment(&surface, &context)
    }

    /// Publishes a module the walk indexed as one answer of the walk, as
    /// `define_source_function_superseding` does a function: the module is
    /// indexed whatever the rest of the scope turns out to need, so code that
    /// runs further down can use it.
    fn answer_indexed(&mut self, indexed: IndexedModule) {
        self.answer_as_written(DerivationKey::Module(indexed.module), indexed.outputs, indexed.changed);
    }

    /// Publishes one answer of the walk, standing on everything read so far,
    /// what the body's values came from included. It stands in place of an
    /// earlier answer to the same question.
    fn answer(&mut self, key: DerivationKey, outputs: Outputs, changed: Changed) {
        let mut reads = self.reads.clone();
        let mut product_reads = self.product_reads.clone();
        reads.extend(self.computed.facts.iter().cloned());
        product_reads.extend(self.computed.products.iter().cloned());
        self.record_answer(key, reads, product_reads, outputs, changed);
    }

    /// Publishes an answer that no value the body computes can change, and
    /// leaves out what those values came from. A value computed by calling a
    /// protocol stands on which implementations there are, on the functions
    /// they define and on which of their targets are structs, so an
    /// implementation or a struct that stood on the values above it would wait
    /// on itself.
    fn answer_as_written(&mut self, key: DerivationKey, outputs: Outputs, changed: Changed) {
        self.record_answer(key, self.reads.clone(), self.product_reads.clone(), outputs, changed);
    }

    fn record_answer(
        &mut self,
        key: DerivationKey,
        reads: Vec<FactKey>,
        product_reads: Vec<ProductAddress>,
        outputs: Outputs,
        changed: Changed,
    ) {
        self.derivations.retain(|derivation| derivation.key != key);
        self.derivations.push(JobDerivation {
            key,
            reads: current_uses(reads),
            product_reads,
            outputs,
            changed,
        });
    }

    fn define_source_function(&mut self, namespace: Namespace, function: &FunctionForm) -> FunctionPublication {
        self.define_source_function_superseding(namespace.into(), function, Vec::new())
    }

    /// Publishes `function`'s source as one answer of the walk, together
    /// with the sources of the definitions it replaced: they were published
    /// when the walk reached it, from the same ground.
    fn define_source_function_superseding(
        &mut self,
        scopes: ClauseScopes,
        function: &FunctionForm,
        superseded: Vec<FunctionPublication>,
    ) -> FunctionPublication {
        let publication = publish_function_source(
            self.world,
            self.telemetry,
            self.source_owner,
            self.current_module,
            scopes,
            function,
        );
        // Reaching this definition is one answer of the walk: whatever the
        // rest of the scope turns out to need, this function's source follows
        // from the ground the walk has read so far and nothing below it.
        // A function that gains clauses is published again, and this answer
        // stands in place of the one it supersedes.
        let published = || std::iter::once(&publication).chain(&superseded);
        let outputs = published()
            .map(|published| FactKey::FunctionSource(published.function))
            .collect();
        let changed = published()
            .filter(|published| published.source_changed)
            .map(|published| FactKey::FunctionSource(published.function))
            .collect();
        self.answer(DerivationKey::Function(publication.function), outputs, changed);
        publication
    }

    fn apply_item_macro_call(&mut self, macro_call: &MacroCallForm) -> Result<Option<JobEffects>, FatalError> {
        let namespace = self.world.module_body_scope(self.namespace, self.current_module);
        let scope = ScopeSnapshot::module(self.current_module, namespace);
        let surface = match expand_item_macro_fragment(self, macro_call, scope, self.item_macro_depth)? {
            ExpandedScopeFragment::Complete(surface) => surface,
            ExpandedScopeFragment::NotAMacro => {
                let statement = StatementForm {
                    source: macro_call.source.clone(),
                    span: macro_call.span,
                };
                return self.apply_statement(&statement);
            }
            ExpandedScopeFragment::Blocked(effects) => return Ok(Some(*effects)),
        };
        // The fragment a `def` expands to is the definition the walk counted
        // when it reserved the `def`.
        let source_map = self.world.source_map();
        let functions_are_new = !defines_a_function(&macro_call.source, &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "item macro call read failed", &error))?;
        let indexed = matches!(
            reserved_source_definition(&macro_call.source, &source_map.borrow())
                .map_err(|error| emit_surface_read_error(self.telemetry, "item macro call read failed", &error))?,
            Some(ReservedSourceDefinition::Module { .. } | ReservedSourceDefinition::Protocol { .. })
        );
        let context = FragmentPublicationContext {
            functions_are_new,
            discovery: if indexed {
                FragmentDiscovery::AlreadyIndexed
            } else {
                FragmentDiscovery::DiscoverNestedModules
            },
        };
        self.item_macro_depth += 1;
        let applied = self.apply_surface_fragment(&surface, &context);
        self.item_macro_depth -= 1;
        applied
    }

    /// Runs an unquote fragment: the definition is quoted in the module as
    /// the walk has it, each `unquote` takes its value, and what comes back
    /// is defined as if it had been written.
    fn apply_fragment(&mut self, fragment: &FragmentForm) -> Result<Option<JobEffects>, FatalError> {
        let expansion = match self.evaluate_at_definition(&fragment.source, Evaluation::Fragment, fragment.span)? {
            Evaluated::Value(expansion) => expansion,
            Evaluated::Blocked(effects) => return Ok(Some(*effects)),
        };
        let source_map = self.world.source_map();
        let surface = read_expanded_items(self.telemetry, &expansion, &source_map.borrow())?;
        self.require_fragment_definition(fragment, &surface)?;
        let context = FragmentPublicationContext {
            functions_are_new: fragment.head.is_none(),
            ..FragmentPublicationContext::expanded_fragment()
        };
        self.apply_surface_fragment(&surface, &context)
    }

    /// A fragment defines the one function its head names, so a result that
    /// defines anything else is a fault in the walk's reading of the head.
    fn require_fragment_definition(&self, fragment: &FragmentForm, surface: &ScopeSurface) -> Result<(), FatalError> {
        let defined = match surface.forms.as_slice() {
            [ScopeForm::Function(function)] => Some(function),
            _ => None,
        };
        let agrees = defined.is_some_and(|function| {
            fragment.head.as_ref().is_none_or(|head| {
                head.name == function.name && head.arity == function.arity && head.is_macro == function.is_macro
            })
        });
        if agrees {
            return Ok(());
        }
        Err(emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::INTERNAL_POST_RESOLUTION_LEFTOVER,
                "an unquote fragment evaluated to something other than the one function its head names",
                fragment.span,
            ),
        ))
    }

    /// A script's expression is part of its `main/0`; a module body's runs
    /// now, once, and its value is dropped. The variables it binds stay
    /// bound for what the body runs after it.
    fn apply_statement(&mut self, statement: &StatementForm) -> Result<Option<JobEffects>, FatalError> {
        if self.is_script_scope() {
            self.docs.code.push(statement.source.clone());
            self.statements.push(statement.clone());
            return Ok(None);
        }
        self.refuse_structs_not_yet_defined(&statement.source, statement.span)?;
        let source_map = self.world.source_map();
        let names = names_of(&statement.source, &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "module body statement read failed", &error))?;
        let bindings = self.bindings_among(&names.free);
        let evaluation = if names.bound.is_empty() {
            Evaluation::Run
        } else {
            Evaluation::Bind(&names.bound)
        };
        let evaluated = match self.evaluate_with(&statement.source, evaluation, &bindings, statement.span)? {
            Evaluated::Value(value) => value,
            Evaluated::Blocked(effects) => return Ok(Some(*effects)),
        };
        self.bind_body_variables(names.bound, &statement.source, &evaluated)?;
        Ok(None)
    }

    /// A script's bare value is part of its `main/0`, whose body warns about
    /// it. A module body's warns here, unless it is the body's value. A literal
    /// has nothing to run; a variable runs, since it must be bound, and an
    /// attribute runs, since one never set warns.
    fn apply_bare(&mut self, bare: &BareForm) -> Result<Option<JobEffects>, FatalError> {
        use super::source_diagnostics as diagnostics;

        let statement = &bare.statement;
        if self.is_script_scope() {
            return self.apply_statement(statement);
        }
        if !bare.is_last {
            let warning = match &bare.value {
                BareValue::Literal => {
                    diagnostics::unused_literal_diagnostic(statement.span, &statement.source.cursor()).map_err(
                        |error| emit_surface_read_error(self.telemetry, "unused literal read failed", &error),
                    )?
                }
                BareValue::Variable(name) => diagnostics::variable_without_effect_diagnostic(statement.span, name),
                BareValue::Attribute(name) => diagnostics::attribute_without_effect_diagnostic(statement.span, name),
            };
            super::drive::ExecutionContext::new(self.world, self.telemetry).emit_warning_once(warning);
        }
        match bare.value {
            BareValue::Literal => Ok(None),
            BareValue::Variable(_) | BareValue::Attribute(_) => self.apply_statement(statement),
        }
    }

    /// The body variables `free` names, which an expression that reads them
    /// runs with bound.
    fn bindings_among(&self, free: &HashSet<Var>) -> Vec<BodyBinding> {
        self.body_bindings
            .iter()
            .filter(|binding| free.contains(&binding.var))
            .cloned()
            .collect()
    }

    /// Binds each of `vars` to its element of `values`, the quoted list a
    /// `Bind` evaluation answers, replacing an earlier binding of it.
    fn bind_body_variables(
        &mut self,
        vars: Vec<Var>,
        owner: &QuotedSourceRoot,
        values: &QuotedSourceRoot,
    ) -> Result<(), FatalError> {
        if vars.is_empty() {
            return Ok(());
        }
        let values = values
            .cursor()
            .list_items()
            .map_err(|error| emit_surface_read_error(self.telemetry, "module body binding read failed", &error))?;
        for (var, value) in vars.into_iter().zip(values) {
            self.body_bindings.retain(|binding| binding.var != var);
            self.body_bindings.push(BodyBinding {
                var,
                value: owner.subroot(value.root()),
            });
        }
        Ok(())
    }

    fn apply_surface_fragment(
        &mut self,
        surface: &ScopeSurface,
        context: &FragmentPublicationContext,
    ) -> Result<Option<JobEffects>, FatalError> {
        if matches!(context.discovery, FragmentDiscovery::DiscoverNestedModules) {
            let mut indexed = Vec::new();
            discover_modules(
                self.world,
                self.telemetry,
                self.source_owner,
                self.current_module,
                surface,
                &mut indexed,
            )?;
            for module in indexed {
                self.answer_indexed(module);
            }
        }
        self.reserve_types(&surface.forms)?;
        self.reserve_local_forms(&surface.forms, context)?;
        self.note_pending_types();
        self.note_callbacks(&surface.forms)?;
        self.apply_ordered_forms(&surface.forms, context)
    }

    fn apply_directive(&mut self, form: &ScopeForm) -> Result<Option<JobEffects>, FatalError> {
        self.direct_scope(|directive| directive.apply(form))
    }

    fn direct_scope<R>(&mut self, direct: impl FnOnce(&mut ScopeDirective<'_, T>) -> R) -> R {
        let mut directive = ScopeDirective {
            world: &mut *self.world,
            telemetry: self.telemetry,
            current_module: self.current_module,
            source_owner: self.source_owner,
            place: DirectivePlace::ModuleBody,
            reads: &mut self.reads,
            namespace: self.namespace,
        };
        let result = direct(&mut directive);
        self.namespace = directive.namespace;
        result
    }

    fn apply_scope_form(
        &mut self,
        form: &ScopeForm,
        context: &FragmentPublicationContext,
    ) -> Result<Option<JobEffects>, FatalError> {
        match form {
            ScopeForm::Alias(_) | ScopeForm::Import(_) | ScopeForm::Require(_) => self.apply_directive(form),
            ScopeForm::CompilerService(service) => self.apply_compiler_service(service, context),
            ScopeForm::Overridable(overridable) => {
                self.mark_overridable(overridable)?;
                Ok(None)
            }
            ScopeForm::Function(function) => self.apply_function(function),
            ScopeForm::Callback(callback) => {
                self.apply_callback(callback)?;
                Ok(None)
            }
            ScopeForm::Module(module) => {
                let module_id = reference_declared_module(self.world, self.current_module, &module.name);
                self.world.scope_module(module_id, self.namespace);
                let source_map = self.world.source_map();
                let body = read_module_body_surface(module, &source_map.borrow())
                    .map_err(|error| emit_surface_read_error(self.telemetry, "module body read failed", &error))?;
                self.register_protocol_impl_providers(module_id, &body)
            }
            ScopeForm::Protocol(protocol) => {
                let protocol_id = reference_declared_module(self.world, self.current_module, &protocol.name);
                self.world.scope_module(protocol_id, self.namespace);
                Ok(None)
            }
            ScopeForm::ProtocolImpl(protocol_impl) => self.register_protocol_impl(protocol_impl),
            ScopeForm::MacroCall(macro_call) => self.apply_item_macro_call(macro_call),
            ScopeForm::Fragment(fragment) => self.apply_fragment(fragment),
            ScopeForm::Statement(statement) => self.apply_statement(statement),
            ScopeForm::Bare(bare) => self.apply_bare(bare),
            ScopeForm::Attribute(attribute) => self.apply_attribute(attribute),
            ScopeForm::Type(declared) => {
                self.take_typedoc(declared);
                Ok(None)
            }
            ScopeForm::CallbackSpec(_) => {
                self.take_pending(Documentation::Doc);
                Ok(None)
            }
            ScopeForm::Struct(form) => self.apply_struct(form),
        }
    }

    /// Binds `@name` to the attribute's value for what follows it in the
    /// module, as Elixir's `Module.put_attribute/3` does. A keyword list adds
    /// metadata to the documentation and is no value of the attribute.
    fn apply_attribute(&mut self, attribute: &AttributeForm) -> Result<Option<JobEffects>, FatalError> {
        let value = match self.attribute_value(attribute)? {
            Evaluated::Value(value) => value,
            Evaluated::Blocked(effects) => return Ok(Some(*effects)),
        };
        if let Some(effects) = self.refuse_undocumenting_value(attribute, &value)? {
            return Ok(Some(effects));
        }
        if let Some(documentation) = Documentation::of(&attribute.name) {
            let kind = value.cursor().root().value_kind();
            if kind == ValueKind::LIST {
                return Ok(None);
            }
            let has_text = matches!(kind, ValueKind::BITSTRING | ValueKind::BINVIEW);
            self.set_doc(documentation, attribute.span, has_text)?;
        }
        self.bind_attribute(&attribute.name, value);
        Ok(None)
    }

    /// Makes the `attribute` at `span` the one that waits, in place of an
    /// earlier one.
    fn set_doc(&mut self, attribute: Documentation, span: Span, has_text: bool) -> Result<(), FatalError> {
        if let Some(replaced) = self.take_pending(attribute)
            && !self.was_read(&replaced)?
        {
            let first_line = self.world.source_map().borrow().locate(replaced.span).line;
            self.warn(super::source_diagnostics::redefined_doc_diagnostic(
                span,
                attribute.name(),
                first_line,
            ));
        }
        self.docs.set(attribute, span, has_text);
        Ok(())
    }

    /// Hands over the `attribute` that waits: the walk's scope goes on as if
    /// it had never been set.
    fn take_pending(&mut self, attribute: Documentation) -> Option<PendingDoc> {
        let doc = self.docs.take(attribute)?;
        self.namespace = self
            .world
            .unbind_attribute(self.namespace, &attribute_symbol(attribute.name()));
        Some(doc)
    }

    /// Hands the `@doc` above `function` to it.
    fn take_doc(&mut self, function: &FunctionForm) -> Result<(), FatalError> {
        let Some(doc) = self.take_pending(Documentation::Doc) else {
            return Ok(());
        };
        if doc.has_text && function.is_private {
            let source_map = self.world.source_map();
            let kind = function
                .kind(&source_map.borrow())
                .map_err(|error| emit_surface_read_error(self.telemetry, "documented function read failed", &error))?;
            self.warn(super::source_diagnostics::private_doc_diagnostic(
                doc.span,
                &kind,
                &function.name,
                function.arity,
            ));
        }
        Ok(())
    }

    /// Hands the `@typedoc` above `declared` to it.
    fn take_typedoc(&mut self, declared: &TypeAliasDecl) {
        if let Some(doc) = self.take_pending(Documentation::Typedoc)
            && doc.has_text
            && declared.is_private
        {
            self.warn(super::source_diagnostics::private_typedoc_diagnostic(
                doc.span,
                &declared.name,
                declared.params.len(),
            ));
        }
    }

    fn was_read(&self, doc: &PendingDoc) -> Result<bool, FatalError> {
        self.docs
            .was_read(doc, &self.world.source_map().borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "module body read failed", &error))
    }

    fn warn_unattached_docs(&mut self) -> Result<(), FatalError> {
        for (attribute, taker) in [(Documentation::Doc, "definition"), (Documentation::Typedoc, "type")] {
            if let Some(doc) = self.docs.take(attribute)
                && !self.was_read(&doc)?
            {
                self.warn(super::source_diagnostics::unattached_doc_diagnostic(
                    doc.span,
                    attribute.name(),
                    taker,
                ));
            }
        }
        Ok(())
    }

    fn warn(&mut self, warning: Diagnostic) {
        super::drive::ExecutionContext::new(self.world, self.telemetry).emit_warning_once(warning);
    }

    fn bind_attribute(&mut self, name: &str, value: QuotedSourceRoot) {
        self.namespace =
            self.world
                .bind_namespace(self.namespace, attribute_symbol(name), NamespaceSymbol::Splice(value));
    }

    /// A documentation attribute holds a binary, `false`, `nil` or a keyword
    /// list; any other value is the author's error, reported as Elixir does.
    fn refuse_undocumenting_value(
        &mut self,
        attribute: &AttributeForm,
        value: &QuotedSourceRoot,
    ) -> Result<Option<JobEffects>, FatalError> {
        if Documentation::of(&attribute.name).is_none() {
            return Ok(None);
        }
        let valid = is_documentation_value(&value.cursor())
            .map_err(|error| emit_surface_read_error(self.telemetry, "documentation attribute read failed", &error))?;
        if valid {
            return Ok(None);
        }
        let inspected = match self.evaluate_at_definition(value, INSPECT, attribute.span)? {
            Evaluated::Value(inspected) => inspected,
            Evaluated::Blocked(effects) => return Ok(Some(*effects)),
        };
        let inspected = inspected
            .cursor()
            .utf8_binary_text()
            .map_err(|error| emit_surface_read_error(self.telemetry, "inspected value read failed", &error))?;
        Err(emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::LOWER_INVALID_DOCUMENTATION,
                format!(
                    "@{} is a built-in module attribute for documentation. It should be either false, nil, a string, or a keyword list, got: {inspected}",
                    attribute.name
                ),
                attribute.span,
            ),
        ))
    }

    /// The quoted code that rebuilds an attribute's value. A written literal
    /// is its own; an expression that computes runs now, once, and its value
    /// is escaped.
    fn attribute_value(&mut self, attribute: &AttributeForm) -> Result<Evaluated<QuotedSourceRoot>, FatalError> {
        self.refuse_structs_not_yet_defined(&attribute.value, attribute.span)?;
        let source_map = self.world.source_map();
        let written = is_written_literal(&attribute.value, attribute.span, &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "module attribute read failed", &error))?;
        if written {
            return Ok(Evaluated::Value(attribute.value.clone()));
        }
        self.evaluate_at_definition(&attribute.value, MACRO_ESCAPE, attribute.span)
    }

    /// Code the module body runs -- an expression, an attribute's value, a
    /// `defstruct`'s fields -- cannot build a struct of that module or of one defined inside
    /// it: neither is loaded until the body is done. Whether the value is ever
    /// used does not matter; the refusal is Elixir's.
    fn refuse_structs_not_yet_defined(&mut self, code: &QuotedSourceRoot, span: Span) -> Result<(), FatalError> {
        if self.current_module == ModuleId::GLOBAL {
            return Ok(());
        }
        let source_map = self.world.source_map();
        let enclosing = self.world.module_name(self.current_module).cloned();
        let structs = written_structs(&code.cursor(), enclosing.as_ref(), &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "module body struct read failed", &error))?;
        for written in structs {
            let module = self.world.resolve_module_target(self.namespace, &written.module);
            if !self
                .world
                .module_is_being_defined_in(module, self.current_module, self.source_owner)
            {
                continue;
            }
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::RESOLVE_MODULE_NOT_LOADED,
                    format!(
                        "cannot access struct {}, the struct was not yet defined or the struct is being accessed in the same context that defines it",
                        self.world.diagnosed_module_name(module)
                    ),
                    written.span.unwrap_or(span),
                ),
            ));
        }
        Ok(())
    }

    /// Defines the module's struct function and, when its field list computes,
    /// the struct: the list is evaluated now and its value read as a written
    /// one. `reserve_local_forms` has published a struct whose list is written.
    fn apply_struct(&mut self, form: &StructForm) -> Result<Option<JobEffects>, FatalError> {
        self.refuse_structs_not_yet_defined(&form.fields, form.span)?;
        if let StructFields::Computed = self.read_struct_fields(form, &form.fields)? {
            let fields = match self.evaluate_at_definition(&form.fields, DEFSTRUCT_FIELDS, form.span)? {
                Evaluated::Value(fields) => fields,
                Evaluated::Blocked(effects) => return Ok(Some(*effects)),
            };
            let StructFields::Written(def) = self.read_struct_fields(form, &fields)? else {
                return Err(emit_internal_surface_error(
                    self.telemetry,
                    "an evaluated defstruct field list is a list of names and escaped defaults".to_string(),
                ));
            };
            self.publish_struct_def(&def, Self::answer)?;
        }
        self.apply_function(&build_struct_function(&form.source, form.span))
    }

    fn read_struct_fields(&self, form: &StructForm, fields: &QuotedSourceRoot) -> Result<StructFields, FatalError> {
        let source_map = self.world.source_map();
        read_struct_fields(fields, form.span, &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "defstruct read failed", &error))
    }

    /// Runs `expr` in the module as the walk has defined it so far, and gives
    /// back the quoted code `escape` makes of its value.
    fn evaluate_at_definition(
        &mut self,
        expr: &QuotedSourceRoot,
        evaluation: Evaluation,
        span: Span,
    ) -> Result<Evaluated<QuotedSourceRoot>, FatalError> {
        let bindings = self.bindings_read_by(expr)?;
        self.evaluate_with(expr, evaluation, &bindings, span)
    }

    /// The body variables `expr` reads: none to look for until the body has
    /// bound one.
    fn bindings_read_by(&self, expr: &QuotedSourceRoot) -> Result<Vec<BodyBinding>, FatalError> {
        if self.body_bindings.is_empty() {
            return Ok(Vec::new());
        }
        let source_map = self.world.source_map();
        let names = names_of(expr, &source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "module body variable read failed", &error))?;
        Ok(self.bindings_among(&names.free))
    }

    fn evaluate_with(
        &mut self,
        expr: &QuotedSourceRoot,
        evaluation: Evaluation,
        bindings: &[BodyBinding],
        span: Span,
    ) -> Result<Evaluated<QuotedSourceRoot>, FatalError> {
        self.docs.code.push(expr.clone());
        let name = definition_time::evaluator_name(self.definition_time_evaluations);
        self.definition_time_evaluations += 1;
        let function_id =
            self.world
                .reference_declared_callable(self.current_module, name.clone(), 0, declared_callable_kind(true));
        let evaluator = self.world.definition_time_evaluator(function_id, expr, bindings, || {
            definition_time::evaluator(expr, evaluation, bindings, &name, span)
        });
        let function = FunctionForm {
            source: evaluator.definition,
            name,
            arity: 0,
            is_macro: true,
            is_private: true,
            variadic: false,
            span,
        };
        let namespace = self.world.module_body_scope(self.namespace, self.current_module);
        let publication = self.define_source_function(namespace, &function);
        let scope = ScopeSnapshot::module(self.current_module, namespace);
        let owner = expr.clone();
        let invocation = evaluator.invocation;
        let reads_before = self.reads.len();
        let products_before = self.product_reads.len();
        let expanded = self.expand_macro_invocation(&owner, invocation, publication.function, scope, 0, &[])?;
        self.computed.facts.extend(self.reads.drain(reads_before..));
        self.computed
            .products
            .extend(self.product_reads.drain(products_before..));
        match expanded {
            ExpandedValue::Complete(value) => Ok(Evaluated::Value(owner.subroot(value))),
            ExpandedValue::Blocked(effects) => Ok(Evaluated::Blocked(effects)),
        }
    }

    fn apply_function(&mut self, function: &FunctionForm) -> Result<Option<JobEffects>, FatalError> {
        let documented = self.namespace;
        self.take_doc(function)?;
        self.docs.code.push(function.source.clone());
        let Some(reached) = self.reach_definition(function, documented)? else {
            return Ok(None);
        };
        let superseded = std::mem::take(&mut self.local_callable(&function.name, function.arity).superseded);
        let publication = self.define_source_function_superseding(reached.scopes, &reached.function, superseded);
        self.callables
            .retain(|callable| callable.function != publication.function);
        if let Some(callable) = publication.callable {
            self.callables.push(callable);
        }
        Ok(None)
    }

    /// Records that the walk has reached `function`, and answers the
    /// definition to publish, or `None` when more of it is still to come: a
    /// later definition adds its clauses to this one or replaces it. A
    /// definition that replaces one marked overridable sees that one as
    /// `super`. Otherwise its clauses join the function's earlier ones, in the
    /// order they were reached, each keeping the scope it was reached in. The
    /// first clause was reached in `documented`, where the `@doc` it takes is
    /// still set.
    fn reach_definition(
        &mut self,
        function: &FunctionForm,
        documented: Namespace,
    ) -> Result<Option<ReachedDefinition>, FatalError> {
        let callable = self.local_callable(&function.name, function.arity);
        callable.to_come = callable
            .to_come
            .checked_sub(1)
            .expect("the walk reaches each definition it counted once");
        let reached = match std::mem::replace(&mut callable.standing, Standing::NotDefined) {
            Standing::NotDefined => self.first_reached(function, documented, None)?,
            Standing::Overridable(replaced) if replaced.function.is_macro == function.is_macro => {
                callable.replaced += 1;
                let ordinal = callable.replaced;
                let replaced = self.publish_super(replaced, ordinal);
                self.first_reached(function, documented, Some(replaced))?
            }
            Standing::Overridable(replaced) => {
                return Err(emit_job_diagnostic(
                    self.telemetry,
                    overridden_as_another_kind(function, &replaced.function),
                ));
            }
            Standing::Defined(first) => self.join_clauses(first, function, documented)?,
        };
        let callable = self.local_callable(&function.name, function.arity);
        callable.standing = Standing::Defined(reached.clone());
        Ok((callable.to_come == 0).then_some(reached))
    }

    fn first_reached(
        &mut self,
        function: &FunctionForm,
        documented: Namespace,
        replaced: Option<NamespaceSymbol>,
    ) -> Result<ReachedDefinition, FatalError> {
        let mut scopes = self.clause_scope(documented, replaced.as_ref()).into();
        self.leave_doc_behind(&mut scopes, 0, function, replaced.as_ref())?;
        Ok(ReachedDefinition {
            function: function.clone(),
            scopes,
            replaced,
        })
    }

    /// Moves the clauses after `function`'s first, whose items start at
    /// `start`, to the walk's scope, where the `@doc` is taken.
    fn leave_doc_behind(
        &mut self,
        scopes: &mut ClauseScopes,
        start: usize,
        function: &FunctionForm,
        replaced: Option<&NamespaceSymbol>,
    ) -> Result<(), FatalError> {
        let after = self.clause_scope(self.namespace, replaced);
        if scopes.at(start) == after {
            return Ok(());
        }
        let source_map = self.world.source_map();
        let end = function
            .first_clause_end(&source_map.borrow())
            .map_err(|error| emit_surface_read_error(self.telemetry, "documented function read failed", &error))?;
        scopes.move_to(start + end, after);
        Ok(())
    }

    /// `namespace` as a clause of a definition that replaced `replaced` sees
    /// it.
    fn clause_scope(&mut self, namespace: Namespace, replaced: Option<&NamespaceSymbol>) -> Namespace {
        match replaced {
            Some(symbol) => self.world.bind_namespace(namespace, "super", symbol.clone()),
            None => namespace,
        }
    }

    /// `first` with `later`'s clauses after its own, when both are the same
    /// kind of definition. An `extern` is one declaration and takes none.
    fn join_clauses(
        &mut self,
        first: ReachedDefinition,
        later: &FunctionForm,
        documented: Namespace,
    ) -> Result<ReachedDefinition, FatalError> {
        let sources = self.world.source_map();
        let read_failed =
            |error| emit_internal_surface_error(self.telemetry, format!("function clause join failed: {error}"));
        let kind = first.function.kind(&sources.borrow()).map_err(read_failed)?;
        let later_kind = later.kind(&sources.borrow()).map_err(read_failed)?;
        if kind != later_kind || kind == "extern" {
            return Err(emit_job_diagnostic(
                self.telemetry,
                defined_again(later, &later_kind, &first.function, &kind),
            ));
        }
        let joined_at = first.function.item_count().map_err(read_failed)?;
        let function = first.function.followed_by(later).map_err(read_failed)?;
        let namespace = self.clause_scope(documented, first.replaced.as_ref());
        let mut scopes = first.scopes;
        scopes.move_to(joined_at, namespace);
        self.leave_doc_behind(&mut scopes, joined_at, later, first.replaced.as_ref())?;
        Ok(ReachedDefinition {
            function,
            scopes,
            ..first
        })
    }

    fn local_callable(&mut self, name: &str, arity: usize) -> &mut LocalCallable {
        self.local_callables
            .get_mut(&(name.to_string(), arity))
            .expect("a definition is reserved before the walk reaches it")
    }

    /// Publishes a replaced definition as a private function named the way
    /// Elixir names it, `name (overridable N)`, and answers what `super` is
    /// in the definition that replaces it.
    fn publish_super(&mut self, replaced: ReachedDefinition, ordinal: usize) -> NamespaceSymbol {
        let name = replaced.function.name.clone();
        let function = FunctionForm {
            name: format!("{name} (overridable {ordinal})"),
            is_private: true,
            ..replaced.function
        };
        let publication = publish_function_source(
            self.world,
            self.telemetry,
            self.source_owner,
            self.current_module,
            replaced.scopes,
            &function,
        );
        let symbol = declared_callable_kind(function.is_macro).namespace_symbol(publication.function);
        self.local_callable(&name, function.arity).superseded.push(publication);
        symbol
    }

    fn mark_overridable(&mut self, overridable: &OverridableForm) -> Result<(), FatalError> {
        for (name, arity) in &overridable.functions {
            let marked = self
                .local_callables
                .get_mut(&(name.clone(), *arity))
                .is_some_and(|callable| callable.standing.mark_overridable());
            if !marked {
                return Err(emit_job_diagnostic(
                    self.telemetry,
                    Diagnostic::error(
                        codes::RESOLVE_OVERRIDABLE,
                        format!("cannot make function `{name}/{arity}` overridable because it was not defined"),
                        overridable.span,
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Publishes `def`'s ordered fields under the enclosing module, and
    /// `FactKey::StructDefined` as an answer of its own, so code the module
    /// body runs can use the struct's implementations while the module is
    /// still being defined. Mirrors `TypeDefined`'s store shape.
    ///
    /// A module defines one struct, as in Elixir. A second `defstruct` the walk
    /// reaches in the same body, written there or made by a macro, is an error
    /// at its own span, whether or not it repeats the first one's fields. What
    /// an earlier run stored is no second `defstruct`: this run's replaces it.
    fn publish_struct_def(
        &mut self,
        def: &StructDef,
        answer: fn(&mut Self, DerivationKey, Outputs, Changed),
    ) -> Result<(), FatalError> {
        let module = self.current_module;
        if module.is_global() {
            return Err(self.struct_outside_module_diagnostic(def.span));
        }
        if self.struct_form_seen {
            return Err(self.duplicate_struct_diagnostic(module, def.span));
        }
        self.struct_form_seen = true;
        let changed =
            super::drive::ExecutionContext::new(self.world, self.telemetry).define_struct_def(module, def.clone());
        let defined = vec![FactKey::StructDefined(module)];
        let news = if changed { defined.clone() } else { Vec::new() };
        answer(self, DerivationKey::Struct(module), defined, news);
        Ok(())
    }

    /// Elixir: `cannot invoke defstruct/1 outside module`.
    fn struct_outside_module_diagnostic(&mut self, span: Span) -> FatalError {
        emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::RESOLVE_STRUCT_OUTSIDE_MODULE,
                "cannot define a struct outside a module".to_string(),
                span,
            ),
        )
    }

    fn duplicate_struct_diagnostic(&mut self, module: ModuleId, span: Span) -> FatalError {
        let module_name = self.world.diagnosed_module_name(module);
        emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::RESOLVE_DUPLICATE_STRUCT,
                format!("module `{}` already defines a struct", module_name),
                span,
            ),
        )
    }

    /// Resolves the `defimpl`s declared in the body of a scoped module or
    /// implementation to ids and records `module` as their provider. This is
    /// the one place the impl's protocol/target names touch the namespace —
    /// semantics reads only ids. Each name is read through the `alias`es and
    /// `require`s written above it, as the definition of `module` reads it.
    /// It records the provider relation without defining the module: the
    /// `defimpl` is pulled (its callbacks registered) only when a concrete
    /// receiver later demands `DefineModule(provider)`.
    fn register_protocol_impl_providers(
        &mut self,
        module: ModuleId,
        body: &ScopeSurface,
    ) -> Result<Option<JobEffects>, FatalError> {
        let outer_namespace = self.namespace;
        let bound = self.bind_sibling_module_names(module, self.namespace, &body.forms);
        let result = match bound {
            Ok((namespace, definitions)) => {
                self.namespace = namespace;
                self.register_protocol_impl_providers_walk(module, body, &definitions)
            }
            Err(error) => Err(error),
        };
        self.namespace = outer_namespace;
        result
    }

    /// Binds `forms`' own `defmodule`/`defprotocol` declarations into
    /// `namespace` as `module`'s children. A real scoping session builds this
    /// same binding for its own module as part of `reserve_local_forms`,
    /// before walking its forms in order; this discovery walk visits a nested
    /// module's body without ever running that session for it, so a nested
    /// `defimpl`'s bare protocol or target name -- naming a sibling declared
    /// right next to it, such as a protocol defined in the same enclosing
    /// module -- would otherwise resolve against the outer file's namespace
    /// instead of its own.
    ///
    /// Every `MacroCall` form's reservation is decoded here, once, and handed
    /// back alongside the namespace it produced (`None` for a form that
    /// isn't a `MacroCall`, or that reserved nothing): `register_protocol_impl_providers_walk`
    /// needs that same reservation, by form, to register providers, and reads
    /// it from here rather than decoding its source a second time.
    fn bind_sibling_module_names(
        &mut self,
        module: ModuleId,
        namespace: Namespace,
        forms: &[ScopeForm],
    ) -> Result<(Namespace, Vec<Option<ReservedSourceDefinition>>), FatalError> {
        let mut namespace = namespace;
        let mut definitions = Vec::with_capacity(forms.len());
        for form in forms {
            let definition = match form {
                ScopeForm::Module(child) => {
                    let child_id = reference_declared_module(self.world, module, &child.name);
                    namespace = bind_declared_module(self.world, namespace, module, &child.name, child_id);
                    None
                }
                ScopeForm::Protocol(protocol) => {
                    let protocol_id = reference_declared_module(self.world, module, &protocol.name);
                    namespace = bind_declared_module(self.world, namespace, module, &protocol.name, protocol_id);
                    None
                }
                ScopeForm::MacroCall(macro_call) => {
                    let source_map = self.world.source_map();
                    let definition =
                        reserved_source_definition(&macro_call.source, &source_map.borrow()).map_err(|error| {
                            emit_surface_read_error(self.telemetry, "impl discovery reservation failed", &error)
                        })?;
                    match &definition {
                        Some(ReservedSourceDefinition::Module { name }) => {
                            let child_id = reference_declared_module(self.world, module, name);
                            namespace = bind_declared_module(self.world, namespace, module, name, child_id);
                        }
                        Some(ReservedSourceDefinition::Protocol { name }) => {
                            let protocol_id = reference_declared_module(self.world, module, name);
                            namespace = bind_declared_module(self.world, namespace, module, name, protocol_id);
                        }
                        Some(ReservedSourceDefinition::Function { .. } | ReservedSourceDefinition::ProtocolImpl)
                        | None => {}
                    }
                    definition
                }
                _ => None,
            };
            definitions.push(definition);
        }
        Ok((namespace, definitions))
    }

    fn register_protocol_impl_providers_walk(
        &mut self,
        module: ModuleId,
        body: &ScopeSurface,
        definitions: &[Option<ReservedSourceDefinition>],
    ) -> Result<Option<JobEffects>, FatalError> {
        for (form, definition) in body.forms.iter().zip(definitions) {
            match form {
                ScopeForm::Alias(_) | ScopeForm::Require(_) => {
                    self.direct_scope(|directive| directive.bind_module_names(form))?;
                }
                ScopeForm::ProtocolImpl(impl_form) => {
                    if let Some(blocked) = self.register_protocol_impl(impl_form)? {
                        return Ok(Some(blocked));
                    }
                }
                ScopeForm::Module(child) => {
                    let child_id = reference_declared_module(self.world, module, &child.name);
                    let source_map = self.world.source_map();
                    let nested = read_module_body_surface(child, &source_map.borrow()).map_err(|error| {
                        emit_surface_read_error(self.telemetry, "nested module body read failed", &error)
                    })?;
                    if let Some(blocked) = self.register_protocol_impl_providers(child_id, &nested)? {
                        return Ok(Some(blocked));
                    }
                }
                ScopeForm::MacroCall(macro_call) => {
                    let Some(definition) = definition else {
                        continue;
                    };
                    match definition {
                        ReservedSourceDefinition::ProtocolImpl => {
                            let fragment = read_compiler_fragment_root(
                                self.telemetry,
                                &macro_call.source,
                                "raw scope-definition fragment",
                                &self.world.source_map().borrow(),
                            )?;
                            if let Some(ScopeForm::ProtocolImpl(impl_form)) = fragment.forms.first() {
                                let impl_form = impl_form.clone();
                                if let Some(blocked) = self.register_protocol_impl(&impl_form)? {
                                    return Ok(Some(blocked));
                                }
                            }
                        }
                        ReservedSourceDefinition::Module { .. } => {
                            let fragment = read_compiler_fragment_root(
                                self.telemetry,
                                &macro_call.source,
                                "raw scope-definition fragment",
                                &self.world.source_map().borrow(),
                            )?;
                            if let Some(ScopeForm::Module(child)) = fragment.forms.first() {
                                let child_id = reference_declared_module(self.world, module, &child.name);
                                let source_map = self.world.source_map();
                                let nested =
                                    read_module_body_surface(child, &source_map.borrow()).map_err(|error| {
                                        emit_surface_read_error(
                                            self.telemetry,
                                            "nested module body read failed",
                                            &error,
                                        )
                                    })?;
                                if let Some(blocked) = self.register_protocol_impl_providers(child_id, &nested)? {
                                    return Ok(Some(blocked));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// The effects of a walk that has blocked, with everything the walk
    /// accumulated moved in. A blocked walk ends the session, so the session
    /// hands its collections over rather than copying them.
    fn blocked_effects(&mut self, mut effects: JobEffects) -> JobEffects {
        effects.reads.extend(current_uses(std::mem::take(&mut self.reads)));
        effects.product_reads.append(&mut self.product_reads);
        effects
            .reads
            .extend(current_uses(std::mem::take(&mut self.computed.facts)));
        effects.product_reads.append(&mut self.computed.products);
        // The answers the walk reached before it blocked are complete, and each
        // stands on the ground above it, so they are published as their own
        // derivations rather than left dirty behind the wait.
        effects.derivations.append(&mut self.derivations);
        effects.outputs.append(&mut self.outputs);
        effects.changed.append(&mut self.changed);
        effects
    }

    fn interface_requester(&self, span: Span) -> InterfaceRequester {
        InterfaceRequester {
            owner: self.source_owner,
            module: self.current_module,
            span,
        }
    }

    /// Hoist a `defimpl Protocol, for: Target` to its own independently-
    /// demandable module identified by the typed `(protocol, target)` pair. Discovery
    /// records the impl as a `ProtocolImpl` module source resolved
    /// at its lexical site; `DefineModule(impl_module)`
    /// later publishes it without defining its lexical host. The provider index
    /// points at that module so dispatch demands exactly the impl.
    ///
    /// The provider registration below runs unconditionally, whether or not
    /// the protocol it names ever resolves: a forward-declared or genuinely
    /// undefined protocol must still get a provider entry, so later dispatch
    /// has something to point at rather than nothing. The missing-callback
    /// check that follows is the only part that can wait.
    ///
    /// The implementations written in this one's body are registered with it:
    /// a call can need one of them when nothing needs this one.
    fn register_protocol_impl(&mut self, form: &ProtocolImplForm) -> Result<Option<JobEffects>, FatalError> {
        let protocol = self.world.resolve_module_name(self.namespace, &form.protocol);
        self.world
            .note_module_reference_expectation(protocol, self.interface_requester(form.span));
        let target = self.world.resolve_module_name(self.namespace, &form.target);
        let impl_module = self.world.reference_protocol_impl_module(protocol, target);
        let source_map = self.world.source_map();
        let body = Rc::new(
            read_protocol_impl_body_surface(form, &source_map.borrow())
                .map_err(|error| emit_surface_read_error(self.telemetry, "protocol impl body read failed", &error))?,
        );
        // The protocol owns this typed implementation pair, not its lexical
        // host. This edge keeps the implementation independently demandable.
        let revision = self.world.index_protocol_impl_module(
            impl_module,
            self.source_owner,
            protocol,
            form.source.clone(),
            form.span,
            ProtocolImplSource {
                protocol,
                target,
                body: Rc::clone(&body),
            },
        );
        self.world.scope_module(impl_module, self.namespace);
        let mut indexed = IndexedModule::new(self.world, impl_module, revision);
        let grew = self
            .world
            .register_protocol_impl_provider(protocol, target, impl_module);
        indexed.publish(FactKey::ProtocolImplProviders(protocol), grew);
        self.answer_indexed(indexed);
        // An implementation that defines through macros answers for its
        // callbacks once it is defined (`publish_protocol_impl`).
        let declared = match self.declared_callbacks(protocol, form.span)? {
            Evaluated::Value(declared) => declared,
            Evaluated::Blocked(effects) => return Ok(Some(*effects)),
        };
        if writes_every_definition(&body) {
            let defined = public_functions_written_in(&body);
            self.warn_missing_callbacks(protocol, impl_module, form.span, &declared, &defined);
        }
        self.register_protocol_impl_providers(impl_module, &body)
    }

    /// The `(name, arity)` of each callback `protocol` declares, for the
    /// implementation of it written at `span`.
    ///
    /// The protocol may live in a file nothing has indexed yet, a library
    /// protocol most of all. This then waits on whatever fact would index it
    /// (`ExecutionContext::wait_for_module_indexed`, the escalation
    /// `Job::DefineModule` climbs for any other unresolved module).
    /// `register_protocol_impl` has noted that the protocol is expected at
    /// this span, so a name nothing defines ends in the "module is not
    /// defined" diagnostic there.
    ///
    /// A name that resolves to a module other than a `defprotocol` is an
    /// error, as in Elixir.
    fn declared_callbacks(
        &mut self,
        protocol: ModuleId,
        span: Span,
    ) -> Result<Evaluated<Vec<(String, usize)>>, FatalError> {
        match self.world.protocol_callback_surface(protocol) {
            ProtocolCallbackSurface::Unindexed => Ok(Evaluated::Blocked(Box::new(
                super::drive::ExecutionContext::new(self.world, self.telemetry).wait_for_module_indexed(protocol),
            ))),
            ProtocolCallbackSurface::NotAProtocol => Err(emit_job_diagnostic(
                self.telemetry,
                super::source_diagnostics::not_a_protocol_diagnostic(span, &self.module_display(protocol)),
            )),
            ProtocolCallbackSurface::Declared(surface) => Ok(Evaluated::Value(callbacks_written_in(surface))),
        }
    }

    /// Warns at each declared callback the implementation written at `span`
    /// leaves out, under `protocol/missing-callback`. The warning names the
    /// arity the implementation defines instead when it defines the name at
    /// one.
    fn warn_missing_callbacks(
        &mut self,
        protocol: ModuleId,
        impl_module: ModuleId,
        span: Span,
        declared: &[(String, usize)],
        defined: &[(String, usize)],
    ) {
        let protocol_display = self.module_display(protocol);
        let implementation_display = self.module_display(impl_module);
        for (name, arity) in declared.iter().filter(|callback| !defined.contains(callback)) {
            let other_arity = defined
                .iter()
                .find(|(defined_name, _)| defined_name == name)
                .map(|(_, defined_arity)| *defined_arity);
            let diagnostic = super::source_diagnostics::protocol_missing_callback_diagnostic(
                span,
                name,
                *arity,
                &protocol_display,
                &implementation_display,
                other_arity,
            );
            super::drive::ExecutionContext::new(self.world, self.telemetry).emit_warning_once(diagnostic);
        }
    }

    fn module_display(&self, module: ModuleId) -> String {
        self.world
            .module_name(module)
            .expect("a referenced module has a name")
            .to_string()
    }

    /// Publishes a protocol as the module it is. What it adds to one is the
    /// type `t` of the values it is implemented for, its callbacks, and the
    /// dispatch they go through. A `@doc` no callback follows is no warning in
    /// one, as in Elixir.
    fn publish_protocol(mut self, surface: &ScopeSurface) -> Result<ScopePublication, FatalError> {
        self.declare_protocol_domain(&surface.forms);
        // No file's discovery reaches into a protocol, so the walk indexes the
        // modules written in this one.
        let context = FragmentPublicationContext::expanded_fragment();
        if let Some(blocked) = self.apply_surface_fragment(surface, &context)? {
            return Ok(ScopePublication::Blocked(Box::new(blocked)));
        }
        if let Some(blocked) = self.publish_module_info()? {
            return Ok(ScopePublication::Blocked(Box::new(self.blocked_effects(blocked))));
        }
        let (mut outputs, mut changed) = self.refresh_protocol_dispatch(self.current_module);
        self.outputs.append(&mut outputs);
        self.changed.append(&mut changed);
        Ok(self.complete())
    }

    /// Declares the protocol's `t` and `t(a)`, each unless the protocol
    /// declares its own.
    fn declare_protocol_domain(&mut self, forms: &[ScopeForm]) {
        for params in [Vec::new(), vec!["a".to_string()]] {
            let is_declared = forms.iter().any(
                |form| matches!(form, ScopeForm::Type(decl) if decl.name == "t" && decl.params.len() == params.len()),
            );
            if is_declared {
                continue;
            }
            let name = TypeName {
                module: self.current_module,
                name: "t".to_string(),
                arity: params.len(),
            };
            self.namespace =
                self.world
                    .bind_namespace(self.namespace, "t".to_string(), NamespaceSymbol::Type(name.clone()));
            note_protocol_domain_type(self.world, self.telemetry, name, self.namespace, params);
        }
    }

    fn apply_callback(&mut self, callback: &FunctionForm) -> Result<(), FatalError> {
        self.take_doc(callback)?;
        let function = self
            .world
            .reference_function(self.current_module, callback.name.clone(), callback.arity);
        super::drive::ExecutionContext::new(self.world, self.telemetry)
            .define_protocol_callback(&function, &self.current_module);
        self.callables.retain(|callable| callable.function != function);
        self.callables.push(ModuleInterfaceCallable {
            function,
            reference: self.world.function_ref(function).clone(),
            kind: InterfaceCallableKind::PublicFunction,
            variadic: false,
        });
        Ok(())
    }

    fn refresh_protocol_dispatch(&mut self, protocol: ModuleId) -> (Outputs, Changed) {
        let refreshed =
            super::drive::ExecutionContext::new(self.world, self.telemetry).refresh_protocol_dispatch(protocol);
        let dispatch = vec![FactKey::ProtocolDispatch(protocol)];
        let changed = if refreshed { dispatch.clone() } else { Vec::new() };
        (dispatch, changed)
    }

    /// Publishes an implementation as the module it is, run by
    /// `DefineModule(impl_module)`, and its public functions as what the
    /// protocol's callbacks dispatch to for its target.
    fn publish_protocol_impl(
        mut self,
        definition: &ModuleSource,
        source: &ProtocolImplSource,
    ) -> Result<ScopePublication, FatalError> {
        for (name, module) in [("protocol", source.protocol), ("for", source.target)] {
            let value = self.world.module_atom_value(&definition.source.builder(), module);
            self.bind_attribute(name, definition.source.subroot(value));
        }
        // No file's discovery reaches into an implementation, so the walk
        // indexes the modules written in this one.
        let context = FragmentPublicationContext::expanded_fragment();
        let written_out = writes_every_definition(&source.body);
        if written_out {
            self.publish_written_callbacks(source);
        }
        if let Some(blocked) = self.apply_surface_fragment(&source.body, &context)? {
            return Ok(ScopePublication::Blocked(Box::new(blocked)));
        }
        self.warn_unattached_docs()?;
        if !written_out {
            let declared = match self.declared_callbacks(source.protocol, definition.span)? {
                Evaluated::Value(declared) => declared,
                Evaluated::Blocked(effects) => {
                    return Ok(ScopePublication::Blocked(Box::new(self.blocked_effects(*effects))));
                }
            };
            let defined: Vec<_> = self
                .public_functions()
                .map(|callable| (callable.reference.name().to_string(), callable.reference.arity))
                .collect();
            self.warn_missing_callbacks(
                source.protocol,
                self.current_module,
                definition.span,
                &declared,
                &defined,
            );
            self.publish_defined_callbacks(source, &defined);
        }
        if let Some(blocked) = self.publish_module_info()? {
            return Ok(ScopePublication::Blocked(Box::new(self.blocked_effects(blocked))));
        }
        Ok(self.complete())
    }

    fn public_functions(&self) -> impl Iterator<Item = &ModuleInterfaceCallable> {
        self.callables
            .iter()
            .filter(|callable| callable.kind == InterfaceCallableKind::PublicFunction)
    }

    /// Publishes the callbacks of an implementation that writes every function
    /// it defines, before its body runs: nothing the body computes changes
    /// them, and code the body runs can call the protocol.
    fn publish_written_callbacks(&mut self, source: &ProtocolImplSource) {
        let written = public_functions_written_in(&source.body);
        let (outputs, changed) = self.define_protocol_callbacks(source, &written);
        self.answer_as_written(DerivationKey::Implementation(self.current_module), outputs, changed);
    }

    /// Publishes the callbacks of an implementation once its body has run,
    /// when a macro or an `unquote` in it can define one.
    fn publish_defined_callbacks(&mut self, source: &ProtocolImplSource, defined: &[(String, usize)]) {
        let (outputs, changed) = self.define_protocol_callbacks(source, defined);
        self.answer(DerivationKey::Implementation(self.current_module), outputs, changed);
    }

    /// Keys each public function by the protocol's callback identity, the
    /// interned `FunctionId` a callsite resolves to, and refreshes the
    /// protocol's dispatch.
    fn define_protocol_callbacks(
        &mut self,
        source: &ProtocolImplSource,
        functions: &[(String, usize)],
    ) -> (Outputs, Changed) {
        let owner_module = self.current_module;
        let mut callbacks = HashMap::default();
        for (name, arity) in functions {
            let callback = self.world.reference_function(source.protocol, name.clone(), *arity);
            let function = self.world.reference_function(owner_module, name.clone(), *arity);
            callbacks.insert(callback, ProtocolCallbackImpl { function, owner_module });
        }
        super::drive::ExecutionContext::new(self.world, self.telemetry).define_protocol_impl(
            &source.protocol,
            &source.target,
            callbacks,
        );
        self.refresh_protocol_dispatch(source.protocol)
    }

    fn complete(mut self) -> ScopePublication {
        self.reads.append(&mut self.computed.facts);
        self.product_reads.append(&mut self.computed.products);
        self.world
            .define_callbacks(self.source_owner, self.current_module, self.callbacks);
        ScopePublication::Complete {
            namespace: self.namespace,
            revision_floor: self.revision_floor,
            reads: self.reads,
            product_reads: self.product_reads,
            derivations: self.derivations,
            outputs: self.outputs,
            changed: self.changed,
            interface: ModuleInterface::new(self.callables),
        }
    }
}

/// Whether every function `body` defines is written in it as a `def`: no
/// macro call or unquote fragment stands there to define another.
fn writes_every_definition(body: &ScopeSurface) -> bool {
    !body.forms.iter().any(|form| {
        matches!(
            form,
            ScopeForm::MacroCall(_) | ScopeForm::CompilerService(_) | ScopeForm::Fragment(_)
        )
    })
}

/// The `(name, arity)` of each callback a protocol's `surface` declares.
fn callbacks_written_in(surface: &ScopeSurface) -> Vec<(String, usize)> {
    surface
        .forms
        .iter()
        .filter_map(|form| match form {
            ScopeForm::Callback(callback) => Some((callback.name.clone(), callback.arity)),
            _ => None,
        })
        .collect()
}

/// The `(name, arity)` of each public function written in `surface`.
fn public_functions_written_in(surface: &ScopeSurface) -> Vec<(String, usize)> {
    surface
        .forms
        .iter()
        .filter_map(|form| match form {
            ScopeForm::Function(function) if !function.is_private && !function.is_macro => {
                Some((function.name.clone(), function.arity))
            }
            _ => None,
        })
        .collect()
}

pub(super) fn first_clause_span(source: &QuotedSourceRoot, sources: &SourceMap) -> Option<Span> {
    let clause = source.cursor().list_items().ok()?.into_iter().next()?;
    clause.ast_node(sources).ok()??.span
}

/// `def main() do <statements> end`: one statement is the body as written,
/// several are one `__block__` in walk order.
fn build_script_main(statements: &[StatementForm], span: Span) -> FunctionForm {
    let builder = statements[0].source.builder();
    let meta = QuotedSourceMetadata {
        span: Some(span),
        ..QuotedSourceMetadata::default()
    };
    let roots: Vec<Stored> = statements.iter().map(|statement| statement.source.root()).collect();
    let body = match roots.as_slice() {
        [only] => *only,
        _ => builder.call("__block__", &meta, &roots),
    };
    let head = builder.call("main", &meta, &[]);
    let do_kw = builder.list(&[builder.keyword("do", body)]);
    let clause = builder.call("def", &meta, &[head, do_kw]);
    FunctionForm {
        source: statements[0].source.subroot(builder.list(&[clause])),
        name: "main".to_string(),
        arity: 0,
        is_macro: false,
        is_private: false,
        variadic: false,
        span,
    }
}

/// The library function that escapes an evaluated `defstruct` field list,
/// as Elixir's `Kernel.Utils.defstruct` does.
const DEFSTRUCT_FIELDS: Evaluation = Evaluation::Escape("Kernel.Utils", "defstruct_fields");
const MACRO_ESCAPE: Evaluation = Evaluation::Escape("Macro", "escape");
/// A string is its own quoted code, so the text `inspect/1` gives is read back
/// as it is.
const INSPECT: Evaluation = Evaluation::Escape("Kernel", "inspect");

/// The function a program's first process starts in.
pub(crate) const PROGRAM_ENTRY: &str = "__entry__";

/// `main/0` under the handler that renders an error nothing rescued:
///
/// ```text
/// def __entry__() do
///   try do
///     main()
///   rescue
///     exception -> Exception.__uncaught__(exception)
///   end
/// end
/// ```
fn build_program_entry() -> FunctionForm {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = QuotedSourceMetadata::default();
    let bound = builder.variable(&Var::user("exception"), &meta);
    let exception = builder.alias(&meta, &["Exception"]);
    let uncaught = builder.call(".", &meta, &[exception, builder.atom("__uncaught__")]);
    let rendered = builder.call_callee(uncaught, &meta, &[bound]);
    let rescued = builder.call("->", &meta, &[builder.list(&[bound]), rendered]);
    let clauses = builder.list(&[
        builder.keyword("do", builder.call("main", &meta, &[])),
        builder.keyword("rescue", builder.list(&[rescued])),
    ]);
    let body = builder.call("try", &meta, &[clauses]);
    let clause = def_clause(&builder, &meta, PROGRAM_ENTRY, &[], body);
    FunctionForm {
        source: builder.root(builder.list(&[clause])),
        name: PROGRAM_ENTRY.to_string(),
        arity: 0,
        is_macro: false,
        is_private: false,
        variadic: false,
        span: Span::DUMMY,
    }
}

fn build_module_info_function(callables: &[ModuleInterfaceCallable], module_name: &str) -> FunctionForm {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = QuotedSourceMetadata::default();
    let functions = module_info_pairs(&builder, callables, |kind| {
        matches!(kind, InterfaceCallableKind::PublicFunction)
    });
    let macros = module_info_pairs(&builder, callables, |kind| matches!(kind, InterfaceCallableKind::Macro));
    let kind = builder.variable(&Var::user("kind"), &meta);
    let body = module_info_case(&builder, &meta, kind, functions, macros, builder.atom(module_name));
    let clause = def_clause(&builder, &meta, "__info__", &[kind], body);
    FunctionForm {
        source: builder.root(builder.list(&[clause])),
        name: "__info__".to_string(),
        arity: 1,
        is_macro: false,
        is_private: false,
        variadic: false,
        span: Span::DUMMY,
    }
}

fn module_info_pairs(
    builder: &super::source::QuotedSourceBuilder,
    callables: &[ModuleInterfaceCallable],
    keep: impl Fn(InterfaceCallableKind) -> bool,
) -> Stored {
    let pairs = callables
        .iter()
        .filter(|callable| keep(callable.kind))
        .map(|callable| {
            builder.tuple(&[
                builder.atom(callable.reference.name()),
                builder.int(callable.reference.arity as i64),
            ])
        })
        .collect::<Vec<_>>();
    builder.list(&pairs)
}

/// The function a `defstruct` gives its module.
const STRUCT_FUNCTION: &str = "__struct__";

/// `def __struct__(), do: %__MODULE__{}`: the struct the module declares, each
/// field at its default.
fn build_struct_function(defstruct: &QuotedSourceRoot, span: Span) -> FunctionForm {
    let builder = defstruct.builder();
    let meta = QuotedSourceMetadata {
        span: Some(span),
        ..QuotedSourceMetadata::default()
    };
    let module = builder.user_variable("__MODULE__", &meta);
    let fields = builder.call("%{}", &meta, &[]);
    let body = builder.call("%", &meta, &[module, fields]);
    let clause = def_clause(&builder, &meta, STRUCT_FUNCTION, &[], body);
    FunctionForm {
        source: defstruct.interned_list_subroot(&[clause]),
        name: STRUCT_FUNCTION.to_string(),
        arity: 0,
        is_macro: false,
        is_private: false,
        variadic: false,
        span,
    }
}

fn def_clause(
    builder: &super::source::QuotedSourceBuilder,
    meta: &QuotedSourceMetadata,
    name: &str,
    params: &[Stored],
    body: Stored,
) -> Stored {
    let head = builder.call(name, meta, params);
    let do_kw = builder.keyword("do", body);
    let kw = builder.list(&[do_kw]);
    builder.call("def", meta, &[head, kw])
}

fn module_info_case(
    builder: &super::source::QuotedSourceBuilder,
    meta: &QuotedSourceMetadata,
    subject: Stored,
    functions: Stored,
    macros: Stored,
    module: Stored,
) -> Stored {
    let clauses = [
        module_info_match_clause(builder, meta, builder.atom("functions"), functions),
        module_info_match_clause(builder, meta, builder.atom("macros"), macros),
        module_info_match_clause(builder, meta, builder.atom("module"), module),
        module_info_match_clause(builder, meta, builder.variable(&Var::user("_"), meta), builder.nil()),
    ];
    let body = builder.list(&clauses);
    let kw = builder.list(&[builder.keyword("do", body)]);
    builder.call("case", meta, &[subject, kw])
}

fn module_info_match_clause(
    builder: &super::source::QuotedSourceBuilder,
    meta: &QuotedSourceMetadata,
    pattern: Stored,
    body: Stored,
) -> Stored {
    let patterns = builder.list(&[pattern]);
    builder.call("->", meta, &[patterns, body])
}

fn defined_again(later: &FunctionForm, later_kind: &str, first: &FunctionForm, first_kind: &str) -> Diagnostic {
    Diagnostic::error(
        codes::RESOLVE_DUPLICATE_FUNCTION,
        super::source_diagnostics::defined_as_another_kind(later_kind, &later.name, later.arity, first_kind),
        later.span,
    )
    .with_secondary(first.span, "first defined here")
}

fn overridden_as_another_kind(function: &FunctionForm, replaced: &FunctionForm) -> Diagnostic {
    let (was, now) = if replaced.is_macro {
        ("macro", "a function")
    } else {
        ("function", "a macro")
    };
    Diagnostic::error(
        codes::RESOLVE_OVERRIDABLE,
        format!("cannot override {was} `{}/{}` as {now}", function.name, function.arity),
        function.span,
    )
    .with_secondary(replaced.span, "the definition it would replace")
}

fn declared_callable_kind(is_macro: bool) -> DeclaredCallableKind {
    if is_macro {
        DeclaredCallableKind::Macro
    } else {
        DeclaredCallableKind::Function
    }
}

struct FunctionPublication {
    function: FunctionId,
    callable: Option<ModuleInterfaceCallable>,
    /// Whether this walk changed `function`'s source. Callers fold this into
    /// their job's `FactKey::FunctionSource(function)` output/changed pair, so
    /// a re-scope that supersedes a body reaches every consumer through the
    /// standing changed-revision path rather than a manual enqueue.
    source_changed: bool,
}

fn publish_function_source(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    source_owner: SourceOwner,
    module: ModuleId,
    scopes: ClauseScopes,
    function: &FunctionForm,
) -> FunctionPublication {
    let function_id = world.reference_declared_callable(
        module,
        function.name.clone(),
        function.arity,
        declared_callable_kind(function.is_macro),
    );
    // The walk notes the source as it reaches the definition, so the fact is
    // this walk's own conclusion. Noting a source is not body work: the
    // expansion, surface and lowering below it stay pulled by consumers, and a
    // function the program never reaches goes no further than here.
    let source = FunctionSource {
        owner: source_owner,
        owner_module: module,
        type_predicate: type_predicate_of(world, function, &scopes),
        scopes,
        capture_params: Vec::new(),
        variadic: function.variadic,
        body: FunctionBody::Declared(function.source.clone()),
    };
    let source_changed =
        super::drive::ExecutionContext::new(world, tel).note_function_source(function_id, source.clone());
    if source_changed {
        emit_compiler_service_define(world, tel, &function_id, &source);
    }

    let callable = (!function.is_private).then(|| ModuleInterfaceCallable {
        function: function_id,
        reference: world.function_ref(function_id).clone(),
        kind: if function.is_macro {
            InterfaceCallableKind::Macro
        } else {
            InterfaceCallableKind::PublicFunction
        },
        variadic: function.variadic,
    });
    FunctionPublication {
        function: function_id,
        callable,
        source_changed,
    }
}

/// The type predicate a one-parameter function's clause specs declare. It is
/// read from the source as written, in one scope, so a function whose clauses
/// were written in several is called as any function is. A source the substrate
/// cannot read has none; its definition reports the fault.
fn type_predicate_of(world: &World, function: &FunctionForm, scopes: &ClauseScopes) -> Option<TypePredicate> {
    if function.arity != 1 || function.is_macro || !world.read_as_one(scopes) {
        return None;
    }
    let sources = world.source_map();
    super::quoted_function::type_predicate(&function.source, &sources.borrow())
        .ok()
        .flatten()
}

fn emit_compiler_service_define(
    world: &World,
    tel: &impl crate::telemetry::Telemetry,
    function: &FunctionId,
    source: &FunctionSource,
) {
    tel.raw_event3(
        &["fz", "compiler2", "compiler_service", "define"],
        world,
        function,
        source,
    );
}

/// What a declaration's type expressions refer to: the named types its
/// consumer waits on (`TypeDefined`), and the modules its `%Mod{...}` records
/// name (`StructDefined`).
#[derive(Default)]
pub(super) struct TypeReferences {
    pub(super) types: Vec<TypeName>,
    pub(super) structs: Vec<ModuleId>,
}

/// Walks a parsed type expression, collecting what it refers to and noting
/// where each reference is written, so a name that never resolves is
/// reported under it. Builtins, free type variables and unresolvable bare
/// names are not references: resolution decides them, under their own
/// spans. A `%Mod{...}` record is remembered as a use of `Mod` as a struct, so
/// a module that defines none is reported there.
pub(super) fn collect_type_references(
    world: &mut World,
    scope: Namespace,
    expr: &TypeExpr,
    requester: &InterfaceRequester,
    refs: &mut TypeReferences,
) {
    match expr {
        TypeExpr::Name { path, args, span } => {
            if let Some(type_name) = world.reference_type(scope, path, args.len()) {
                let written = InterfaceRequester {
                    span: *span,
                    ..requester.clone()
                };
                if path.len() > 1 {
                    world.note_module_reference_expectation(type_name.module, written.clone());
                }
                world.note_type_reference(&type_name, written.span);
                refs.types.push(type_name);
            }
            for arg in args {
                collect_type_references(world, scope, arg, requester, refs);
            }
        }
        TypeExpr::List(inner) => collect_type_references(world, scope, inner, requester, refs),
        TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
            for elem in elems {
                collect_type_references(world, scope, elem, requester, refs);
            }
        }
        TypeExpr::Arrow { params, result } => {
            for param in params {
                collect_type_references(world, scope, param, requester, refs);
            }
            collect_type_references(world, scope, result, requester, refs);
        }
        TypeExpr::StructRecord { module, span, fields } => {
            let module_name = ModuleName::from_segments(module.clone());
            let module_id = world.resolve_module_name(scope, &module_name);
            refs.structs.push(module_id);
            world.note_struct_reference_expectation(
                module_id,
                InterfaceRequester {
                    span: *span,
                    ..requester.clone()
                },
            );
            for (_, value) in fields {
                collect_type_references(world, scope, value, requester, refs);
            }
        }
        TypeExpr::Map(pairs) => {
            for pair in pairs {
                collect_type_references(world, scope, &pair.key, requester, refs);
                collect_type_references(world, scope, &pair.value, requester, refs);
            }
        }
        TypeExpr::EmptyList
        | TypeExpr::AtomLit(_)
        | TypeExpr::IntLit(_)
        | TypeExpr::FloatLit(_)
        | TypeExpr::Wildcard => {}
    }
}

/// Walks every type-position of a spec: each parameter, the result, and each
/// constraint bound.
fn collect_spec_references(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    scope: Namespace,
    spec: &SpecDecl,
    owner: SourceOwner,
    module: ModuleId,
    refs: &mut TypeReferences,
) -> Result<(), FatalError> {
    for body in spec
        .param_body_tokens
        .iter()
        .chain(std::iter::once(&spec.result_body_tokens))
        .chain(spec.bounds().map(|(_, bound)| bound))
    {
        collect_body_references(world, tel, scope, body, owner, module, refs)?;
    }
    Ok(())
}

/// Parses one type-expression body of a function's declaration and walks it,
/// from the function's `owner`/`module`, at the body's own span.
fn collect_body_references(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    scope: Namespace,
    body: &TypeExprBody,
    owner: SourceOwner,
    module: ModuleId,
    refs: &mut TypeReferences,
) -> Result<(), FatalError> {
    if body.0.is_empty() {
        return Ok(());
    }
    let expr = parse_type_expr(&body.0).map_err(|error| {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::RESOLVE_TYPE_ALIAS,
                format!("compiler2 could not parse a type expression: {}", error.msg),
                error.span,
            ),
        )
    })?;
    let requester = InterfaceRequester {
        owner,
        module,
        span: type_expr_body_span(body),
    };
    collect_type_references(world, scope, &expr, &requester, refs);
    Ok(())
}

fn note_protocol_domain_type(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    name: TypeName,
    namespace: Namespace,
    params: Vec<String>,
) {
    super::drive::ExecutionContext::new(world, tel).note_type_decl(
        &name,
        NotedTypeDecl {
            params,
            body: TypeDefBody {
                kind: NominalKind::ProtocolDomain,
                inner: TypeExpr::Wildcard,
            },
            namespace,
            span: Span::DUMMY,
        },
    );
    super::drive::ExecutionContext::new(world, tel).record_type_def_refs(&name, Vec::new());
}

/// The namespace binding a module declaration makes in the scope that
/// declares it, as Elixir's `defmodule` does: a single-segment name binds
/// itself to the declared module; a dotted name declared at the root binds
/// nothing; a dotted name nested in a module binds its first segment to the
/// parent's child of that segment, so `H.T.me()` inside `M` reaches `M.H.T`;
/// a name written from `Elixir` binds nothing.
fn declared_module_binding(
    world: &mut World,
    parent: ModuleId,
    name: &ModuleName,
    declared: ModuleId,
) -> Option<(String, ModuleId)> {
    if name.is_bare_atom() || name.written_from_root().is_some() {
        return None;
    }
    let first = name.segments().first()?.clone();
    if name.segments().len() == 1 {
        return Some((first, declared));
    }
    if parent.is_global() {
        return None;
    }
    let first_module = world.reference_child_module(parent, &first);
    Some((first, first_module))
}

fn bind_declared_module(
    world: &mut World,
    namespace: Namespace,
    parent: ModuleId,
    name: &ModuleName,
    declared: ModuleId,
) -> Namespace {
    match declared_module_binding(world, parent, name, declared) {
        Some((local, module)) => world.bind_namespace(namespace, local, NamespaceSymbol::Module(module)),
        None => namespace,
    }
}

fn reference_declared_module(world: &mut World, parent: ModuleId, name: &ModuleName) -> ModuleId {
    if let Some(name) = name.written_from_root() {
        return world.reference_module(name);
    }
    let name = match world.module_name(parent) {
        Some(parent) if !name.is_bare_atom() => {
            ModuleName::from_segments(parent.segments().iter().chain(name.segments()).cloned().collect())
        }
        _ => name.clone(),
    };
    world.reference_module(name)
}

#[cfg(test)]
#[path = "source_publish_test.rs"]
mod source_publish_test;
