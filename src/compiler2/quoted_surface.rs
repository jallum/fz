use crate::fast_hash::HashMap;
use std::collections::hash_map::Entry;

use fz_runtime::any_value::Stored;
use fz_runtime::process::AtomName;

use crate::ast::{DefinitionForm, ModuleTarget, SpecDecl, TypeAliasDecl, TypeExprBody, VarCounter};
use crate::modules::identity::ModuleName;
use crate::parser::lexer::Tok;
use crate::source::{SourceMap, Span};

use super::namespace::ENCLOSING_MODULE;
use super::quoted_expander::{attribute_read_name, variable_name};
use super::quoted_function::{
    decode_module_target, decode_spec_decl, decode_standalone_expr, is_alias, module_atom, names_a_module, source_text,
};
use super::source::{QuotedAstNode, QuotedSourceCursor, QuotedSourceError, QuotedSourceMetadata, QuotedSourceRoot};
use super::source_diagnostics::defined_as_another_kind;
use super::structdef::StructDef;
use super::token_payload;
use crate::literal_term::LiteralTerm;

#[derive(Debug, Clone)]
pub struct ScopeSurface {
    pub forms: Vec<ScopeForm>,
    /// The clauses written apart from the clauses of their own name and arity.
    pub ungrouped: Vec<UngroupedClause>,
}

/// A function clause written after a clause of a different function although an
/// earlier clause of its own name and arity is already written.
#[derive(Debug, Clone)]
pub struct UngroupedClause {
    /// The definition head the clause is written with: `def`, `defp`, ...
    pub head: String,
    pub name: String,
    pub arity: usize,
    pub span: Span,
    /// The first clause written for this name and arity.
    pub first_span: Span,
    /// The clause written just before is of the same name and another arity.
    pub follows_same_name: bool,
}

/// Whether `head` names a macro definition (`defmacro` or `defmacrop`).
pub(crate) fn is_macro_definition_head(head: &str) -> bool {
    DefinitionForm::of(head).is_some_and(DefinitionForm::is_macro)
}

pub(crate) fn is_function_definition_head(head: &str) -> bool {
    DefinitionForm::of(head).is_some()
}

pub(crate) fn is_scope_definition_head(head: &str) -> bool {
    is_function_definition_head(head) || matches!(head, "defmodule" | "defprotocol" | "defimpl")
}

#[derive(Debug, Clone)]
pub enum ScopeForm {
    Directive(DirectiveForm),
    CompilerService(CompilerServiceForm),
    Function(FunctionForm),
    /// A protocol's `def name(args)`: a function its implementations define.
    Callback(FunctionForm),
    Module(ModuleForm),
    Protocol(ProtocolForm),
    ProtocolImpl(ProtocolImplForm),
    Struct(StructForm),
    Fragment(FragmentForm),
    Overridable(OverridableForm),
    MacroCall(MacroCallForm),
    Statement(StatementForm),
    Bare(BareForm),
    Attribute(AttributeForm),
    /// `@type`, `@typep` or `@opaque`.
    Type(TypeAliasDecl),
    /// `@callback name(T1) :: R` and `@macrocallback`: a signature the module
    /// declares for its implementers, written as a `@spec` is and attached to
    /// no function.
    CallbackSpec(SpecDecl),
}

/// `@name value`: a module attribute. Every definition after it in the module
/// reads `@name` as this value, until a later `@name` sets another.
#[derive(Debug, Clone)]
pub struct AttributeForm {
    pub name: String,
    pub value: QuotedSourceRoot,
    pub span: Span,
}

/// `defoverridable name: arity, ..`: the functions a later definition in the
/// same module may replace.
#[derive(Debug, Clone)]
pub struct OverridableForm {
    pub functions: Vec<(String, usize)>,
    pub span: Span,
}

/// A top-level item that is not a call: nothing can make it a definition, so
/// it can only be an expression of the file's `main/0`. A literal carries no
/// source position of its own, so its span is that of the module around it,
/// or `Span::DUMMY` outside one.
#[derive(Debug, Clone)]
pub struct StatementForm {
    pub source: QuotedSourceRoot,
    pub span: Span,
}

/// A number, a string, a variable or an attribute read standing as an item. It
/// does nothing, so its value is wanted only as the last item's.
#[derive(Debug, Clone)]
pub struct BareForm {
    pub statement: StatementForm,
    pub value: BareValue,
    pub is_last: bool,
}

#[derive(Debug, Clone)]
pub enum BareValue {
    Literal,
    Variable(AtomName),
    Attribute(String),
}

/// An `alias`, `import` or `require` as written. What its target names is
/// known only in the scope it stands in, so it is read there, once the target
/// has been expanded (`read_directive`).
#[derive(Debug, Clone)]
pub struct DirectiveForm {
    pub source: QuotedSourceRoot,
    pub span: Span,
}

/// What a directive says once its target is expanded. `import Foo.{A, B}` is
/// one import per member, and `require` reads the same way.
#[derive(Debug, Clone)]
pub enum Directive {
    Alias(AliasForm),
    Import(Vec<ImportForm>),
    Require(Vec<ImportForm>),
}

/// One `alias`: the module a name stands for. `alias Foo.{A, B}` binds one
/// name per member.
#[derive(Debug, Clone)]
pub struct AliasForm {
    pub bindings: Vec<AliasBinding>,
    /// The macro expansion that wrote it, if one did.
    pub expansion: Option<VarCounter>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct AliasBinding {
    pub module: ModuleTarget,
    /// The name bound, where it is not the last segment of the module's own.
    pub as_name: Option<String>,
}

/// What `only:` selects: the listed `name: arity` pairs, or every callable of
/// a kind.
#[derive(Debug, Clone)]
pub enum ImportSelection {
    Listed(Vec<(String, usize)>),
    Kind(CallableKind),
}

/// The kinds `import M, only: :macros` and its siblings name. A sigil is a
/// callable whose name begins `sigil_`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallableKind {
    Macros,
    Functions,
    Sigils,
}

#[derive(Debug, Clone)]
pub struct ImportForm {
    pub module: ModuleTarget,
    /// The macro expansion that wrote it, if one did.
    pub expansion: Option<VarCounter>,
    pub only: Option<ImportSelection>,
    pub except: Option<Vec<(String, usize)>>,
    /// The name `require M, as: X` binds to the module.
    pub as_name: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CompilerServiceForm {
    pub service: CompilerService,
    pub source: QuotedSourceRoot,
    pub env: QuotedSourceRoot,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerService {
    Define,
}

#[derive(Debug, Clone)]
pub struct FunctionForm {
    pub source: QuotedSourceRoot,
    pub name: String,
    pub arity: usize,
    pub is_macro: bool,
    pub is_private: bool,
    pub variadic: bool,
    pub span: Span,
}

impl FunctionForm {
    /// The function that has this one's clauses and then `later`'s, as Elixir
    /// joins the clauses of a name and arity in the order the module defines
    /// them.
    pub(crate) fn followed_by(&self, later: &FunctionForm) -> Result<FunctionForm, QuotedSourceError> {
        let mut items = self.clause_items()?;
        items.extend(later.clause_items()?);
        Ok(FunctionForm {
            source: self.source.interned_list_subroot(&items),
            ..self.clone()
        })
    }

    /// The word that defines it: `def`, `defp`, `defmacro`, `defmacrop` or
    /// `extern`.
    pub(crate) fn kind(&self, sources: &SourceMap) -> Result<AtomName, QuotedSourceError> {
        surface_head_name(&self.source, sources)?
            .ok_or_else(|| QuotedSourceError::new("expected atom-headed function form"))
    }

    /// How many items the definition is made of.
    pub(crate) fn item_count(&self) -> Result<usize, QuotedSourceError> {
        self.clause_items().map(|items| items.len())
    }

    /// How many items the first clause ends after: the `@spec`s above it, and
    /// itself.
    pub(crate) fn first_clause_end(&self, sources: &SourceMap) -> Result<usize, QuotedSourceError> {
        if self.source.cursor().ast_node(sources)?.is_some() {
            return Ok(1);
        }
        let mut specs = 0;
        for item in self.source.cursor().list_iter() {
            let node = expect_ast_cursor_node(&item?, "grouped function item", sources)?;
            if !node.head.atom_name()?.starts_with('@') {
                break;
            }
            specs += 1;
        }
        Ok(specs + 1)
    }

    /// The items of the definition: its one clause, or the attributes and
    /// clauses of a group.
    fn clause_items(&self) -> Result<Vec<Stored>, QuotedSourceError> {
        if self.source.cursor().root().value_kind() == fz_runtime::any_value::ValueKind::LIST {
            return self
                .source
                .cursor()
                .list_iter()
                .map(|item| item.map(|item| item.root()))
                .collect();
        }
        Ok(vec![self.source.cursor().root()])
    }
}

#[derive(Debug, Clone)]
pub struct ModuleForm {
    pub source: QuotedSourceRoot,
    pub name: ModuleName,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ProtocolForm {
    pub source: QuotedSourceRoot,
    pub name: ModuleName,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ProtocolImplForm {
    pub source: QuotedSourceRoot,
    pub protocol: ModuleName,
    pub target: ModuleName,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructForm {
    pub source: QuotedSourceRoot,
    /// The field list as written: a list, or an expression that computes one.
    pub fields: QuotedSourceRoot,
    pub span: Span,
}

/// A definition with an `unquote` outside any `quote`: Elixir's unquote
/// fragment. The `unquote` runs in the module body as the walk has it, and
/// its value is spliced into the definition as quoted code, so the form is
/// the quote of what was written. Until it runs, nothing tells what it
/// defines beyond what the head spells out.
#[derive(Debug, Clone)]
pub struct FragmentForm {
    /// The definition, with the `@spec` written above it, as one expression.
    pub source: QuotedSourceRoot,
    /// The function the head names without running anything, when it does.
    pub head: Option<FragmentHead>,
    pub span: Span,
}

/// The function a fragment's head names: its name is written as an atom, or
/// as `unquote` of an atom, and its parameters are counted by their number.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentHead {
    pub name: String,
    pub arity: usize,
    pub is_macro: bool,
}

#[derive(Debug, Clone)]
pub struct MacroCallForm {
    pub source: QuotedSourceRoot,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub(crate) enum ReservedSourceDefinition {
    Function { name: String, arity: usize, is_macro: bool },
    Module { name: ModuleName },
    Protocol { name: ModuleName },
    ProtocolImpl,
}

#[derive(Debug, Clone, Copy)]
enum FunctionFormContext {
    Definition,
    ProtocolCallback,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct FunctionGroupKey {
    name: AtomName,
    arity: usize,
}

/// The order function clauses are written in, across the whole surface and
/// whatever sits between them: a macro call, a statement or an attribute
/// separates nothing, only another function's clause does.
#[derive(Default)]
struct ClauseOrder {
    last: Option<FunctionGroupKey>,
    first_spans: HashMap<FunctionGroupKey, Span>,
    ungrouped: Vec<UngroupedClause>,
}

impl ClauseOrder {
    fn note(&mut self, key: &FunctionGroupKey, head: &str, span: Span) {
        match self.first_spans.get(key) {
            None => {
                self.first_spans.insert(key.clone(), span);
            }
            Some(&first_span) if self.last.as_ref() != Some(key) && !span.is_dummy() && !first_span.is_dummy() => {
                let follows_same_name = self.last.as_ref().is_some_and(|last| last.name == key.name);
                self.ungrouped.push(UngroupedClause {
                    head: head.to_string(),
                    name: key.name.to_string(),
                    arity: key.arity,
                    span,
                    first_span,
                    follows_same_name,
                });
            }
            Some(_) => {}
        }
        self.last = Some(key.clone());
    }
}

#[derive(Debug, Clone)]
struct PendingFunctionGroup {
    item_roots: Vec<Stored>,
    kind: String,
}

/// Reads user surface: there is exactly one source read, and a def-head
/// (`def`/`defp`/`defmacro`/`defmodule`/...) is just a macro call to be expanded
/// later. Structure is never re-parsed from source here; it emerges from the
/// expand -> `Fz.Compiler.define` -> define pipeline.
pub fn read_scope_surface(source: &QuotedSourceRoot, sources: &SourceMap) -> Result<ScopeSurface, QuotedSourceError> {
    read_surface(source, Span::DUMMY, sources)
}

/// Reads canonical content — the bootstrap source and any post-expansion node
/// (a `Fz.Compiler.define` payload, item-macro output, protocol/impl bodies).
/// Identical to the user read, then every def-head the user read left as a
/// `MacroCall` is extracted into its typed [`ScopeForm`] via
/// [`build_definition_form`]: in canonical content a def-head is a definition to
/// extract, not a macro to expand.
pub fn read_compiler_fragment_surface(
    source: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<ScopeSurface, QuotedSourceError> {
    canonicalize_definitions(
        read_surface(source, Span::DUMMY, sources)?,
        FunctionFormContext::Definition,
        sources,
    )
}

/// Extracts the typed definitions out of an already-read surface. A def-head
/// that the user reader produced as a `MacroCall` becomes its typed form; every
/// other form passes through unchanged.
fn canonicalize_definitions(
    surface: ScopeSurface,
    function_context: FunctionFormContext,
    sources: &SourceMap,
) -> Result<ScopeSurface, QuotedSourceError> {
    let ScopeSurface { forms, ungrouped } = surface;
    let mut canonical = Vec::with_capacity(forms.len());
    for form in forms {
        match form {
            ScopeForm::MacroCall(call) => match surface_head_name(&call.source, sources)? {
                Some(head) if is_scope_definition_head(&head) => {
                    canonical.push(build_definition_form(call.source, &head, function_context, sources)?);
                }
                _ => canonical.push(ScopeForm::MacroCall(call)),
            },
            other => canonical.push(other),
        }
    }
    Ok(ScopeSurface {
        forms: canonical,
        ungrouped,
    })
}

/// The forms `source`, a list of items, holds. `around` is where the scope
/// they stand in is written, for the items that carry no position.
fn read_surface(
    source: &QuotedSourceRoot,
    around: Span,
    sources: &SourceMap,
) -> Result<ScopeSurface, QuotedSourceError> {
    let mut forms = Vec::new();
    let mut group_order: Vec<FunctionGroupKey> = Vec::new();
    let mut groups: HashMap<FunctionGroupKey, PendingFunctionGroup> = HashMap::default();
    let mut pending_specs = Vec::new();
    let mut clause_order = ClauseOrder::default();

    let mut items = source.cursor().list_iter().peekable();
    while let Some(quoted_item) = items.next() {
        let quoted_item = quoted_item?;
        let Some(node) = quoted_item.ast_node(sources)? else {
            flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
            let statement = StatementForm {
                source: source.subroot(quoted_item.root()),
                span: around,
            };
            forms.push(if quoted_item.is_number_or_string() {
                ScopeForm::Bare(BareForm {
                    statement,
                    value: BareValue::Literal,
                    is_last: items.peek().is_none(),
                })
            } else {
                ScopeForm::Statement(statement)
            });
            continue;
        };
        if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
            flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
            forms.push(build_form(source.subroot(quoted_item.root()), sources)?);
            continue;
        }
        if let Some(value) = bare_value(&node, sources)? {
            flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
            forms.push(ScopeForm::Bare(BareForm {
                statement: StatementForm {
                    source: source.subroot(quoted_item.root()),
                    span: node.span.unwrap_or(around),
                },
                value,
                is_last: items.peek().is_none(),
            }));
            continue;
        }
        let head_name = node.head.atom_name()?;
        if head_name.starts_with('@') {
            match head_name.as_str() {
                "@spec" => pending_specs.push(quoted_item.root()),
                "@type" | "@typep" | "@opaque" | "@callback" | "@macrocallback" => {
                    flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
                    forms.push(parse_declaration(&quoted_item, sources)?);
                }
                _ => {
                    flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
                    forms.push(ScopeForm::Attribute(parse_value_attribute(
                        source,
                        &quoted_item,
                        sources,
                    )?));
                }
            }
            continue;
        }

        match head_name.as_str() {
            head if is_function_definition_head(head) && mentions_unquote(&quoted_item, sources)? => {
                flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
                let mut item_roots = std::mem::take(&mut pending_specs);
                item_roots.push(quoted_item.root());
                forms.push(ScopeForm::Fragment(build_fragment_form(
                    source,
                    &item_roots,
                    &quoted_item,
                    sources,
                )?));
            }
            head if is_function_definition_head(head) => {
                let clause_span = node.span.unwrap_or(Span::DUMMY);
                let key = parse_function_group_key(&source.subroot(quoted_item.root()), sources).map_err(|error| {
                    QuotedSourceError::user(
                        crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
                        Some(clause_span),
                        format!("invalid `{head_name}` function head: {error}"),
                    )
                })?;
                if let Some((code, message)) = crate::function_surface::arity_refusal(
                    format!("`{head_name} {}/{}`", key.name, key.arity),
                    key.arity,
                ) {
                    return Err(QuotedSourceError::user(code, Some(clause_span), message));
                }
                clause_order.note(&key, head, clause_span);
                let entry = match groups.entry(key) {
                    Entry::Occupied(group) => {
                        if group.get().kind != head_name.as_str() {
                            let FunctionGroupKey { name, arity } = group.key();
                            return Err(QuotedSourceError::user(
                                crate::diag::codes::RESOLVE_DUPLICATE_FUNCTION,
                                node.span,
                                defined_as_another_kind(&head_name, name, *arity, &group.get().kind),
                            ));
                        }
                        group.into_mut()
                    }
                    Entry::Vacant(slot) => {
                        group_order.push(slot.key().clone());
                        slot.insert(PendingFunctionGroup {
                            item_roots: Vec::new(),
                            kind: head_name.to_string(),
                        })
                    }
                };
                entry.item_roots.append(&mut pending_specs);
                entry.item_roots.push(quoted_item.root());
            }
            "extern" => {
                flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
                let mut item_roots = std::mem::take(&mut pending_specs);
                item_roots.push(quoted_item.root());
                let grouped = source.interned_list_subroot(&item_roots);
                forms.push(build_form(grouped, sources)?);
            }
            _ => {
                flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
                forms.push(build_form(source.subroot(quoted_item.root()), sources)?);
            }
        }
    }

    flush_function_groups(source, &mut forms, &mut group_order, &mut groups, sources)?;
    reject_dangling_specs(source, &pending_specs, sources)?;
    Ok(ScopeSurface {
        forms,
        ungrouped: clause_order.ungrouped,
    })
}

pub fn read_module_body_surface(form: &ModuleForm, sources: &SourceMap) -> Result<ScopeSurface, QuotedSourceError> {
    read_do_body_surface(&form.source, sources)
}

pub fn read_protocol_body_surface(form: &ProtocolForm, sources: &SourceMap) -> Result<ScopeSurface, QuotedSourceError> {
    canonicalize_definitions(
        read_do_body_surface(&form.source, sources)?,
        FunctionFormContext::ProtocolCallback,
        sources,
    )
}

pub fn read_protocol_impl_body_surface(
    form: &ProtocolImplForm,
    sources: &SourceMap,
) -> Result<ScopeSurface, QuotedSourceError> {
    canonicalize_definitions(
        read_do_body_surface(&form.source, sources)?,
        FunctionFormContext::Definition,
        sources,
    )
}

fn read_do_body_surface(source: &QuotedSourceRoot, sources: &SourceMap) -> Result<ScopeSurface, QuotedSourceError> {
    let body = extract_do_body_list_root(source, sources)?;
    let around = source
        .cursor()
        .ast_node(sources)?
        .and_then(|node| node.span)
        .unwrap_or(Span::DUMMY);
    read_surface(&body, around, sources)
}

/// A `@spec` attaches to the next function group or extern, whatever code
/// stands between them. One the scope ends without attaching is an error here,
/// where it is written.
fn reject_dangling_specs(
    source: &QuotedSourceRoot,
    pending: &[Stored],
    sources: &SourceMap,
) -> Result<(), QuotedSourceError> {
    let Some(root) = pending.first() else {
        return Ok(());
    };
    let span = surface_span(&source.subroot(*root), sources)?;
    Err(QuotedSourceError::user(
        crate::diag::codes::PARSE_DANGLING_FUNCTION_ATTR,
        Some(span),
        "`@spec` does not attach to any function definition: no function follows it".to_string(),
    ))
}

fn flush_function_groups(
    source: &QuotedSourceRoot,
    forms: &mut Vec<ScopeForm>,
    order: &mut Vec<FunctionGroupKey>,
    groups: &mut HashMap<FunctionGroupKey, PendingFunctionGroup>,
    sources: &SourceMap,
) -> Result<(), QuotedSourceError> {
    for key in order.drain(..) {
        if let Some(group) = groups.remove(&key) {
            let grouped = source.interned_list_subroot(&group.item_roots);
            forms.push(build_form(grouped, sources)?);
        }
    }
    Ok(())
}

/// Builds the typed [`ScopeForm`] for a recognized scope-definition head
/// (`def`/`defp`/`defmacro`/`defmodule`/`defprotocol`/`defimpl`). This is the
/// canonical structural extraction of a def-head — the analogue of Elixir
/// `store_definition`/module compile — invoked by the define pipeline and the
/// bootstrap. It does not depend on any surface-read mode: it always extracts a
/// definition from a node already known to be a def-head.
fn build_definition_form(
    source: QuotedSourceRoot,
    head: &str,
    function_context: FunctionFormContext,
    sources: &SourceMap,
) -> Result<ScopeForm, QuotedSourceError> {
    Ok(match head {
        "def" if matches!(function_context, FunctionFormContext::ProtocolCallback) => {
            ScopeForm::Callback(parse_function_form(source, function_context, sources)?)
        }
        head if is_function_definition_head(head) => {
            ScopeForm::Function(parse_function_form(source, FunctionFormContext::Definition, sources)?)
        }
        "defmodule" => ScopeForm::Module(parse_module_form(source, sources)?),
        "defprotocol" => ScopeForm::Protocol(parse_protocol_form(source, sources)?),
        "defimpl" => ScopeForm::ProtocolImpl(parse_protocol_impl_form(source, sources)?),
        _ => unreachable!("covered by is_scope_definition_head"),
    })
}

/// Reads a fragment's definition and the attributes written above it as the
/// one expression a `quote` runs.
fn build_fragment_form(
    source: &QuotedSourceRoot,
    item_roots: &[Stored],
    clause: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<FragmentForm, QuotedSourceError> {
    let span = clause
        .ast_node(sources)?
        .and_then(|node| node.span)
        .unwrap_or(Span::DUMMY);
    let expression = match item_roots {
        [only] => source.subroot(*only),
        items => {
            let builder = source.builder();
            let meta = QuotedSourceMetadata {
                span: Some(span),
                ..QuotedSourceMetadata::default()
            };
            source.subroot(builder.call("__block__", &meta, items))
        }
    };
    Ok(FragmentForm {
        source: expression,
        head: fragment_head(clause, sources)?,
        span,
    })
}

/// Calls `visit` on every call node of `cursor` that runs when the code runs,
/// outside any `quote`, which holds data. `visit` answers whether to stop, and
/// so does the walk.
fn visit_running_nodes(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
    visit: &mut impl FnMut(&QuotedAstNode) -> Result<bool, QuotedSourceError>,
) -> Result<bool, QuotedSourceError> {
    use fz_runtime::any_value::ValueKind;
    let Some(node) = cursor.ast_node(sources)? else {
        let items = match cursor.root().value_kind() {
            ValueKind::LIST => cursor.list_items()?,
            ValueKind::STRUCT if cursor.tuple_arity() == Some(2) => cursor.tuple_items()?,
            _ => return Ok(false),
        };
        return visit_running_nodes_among(&items, sources, visit);
    };
    if visit(&node)? {
        return Ok(true);
    }
    let head_is_atom = node.head.root().value_kind() == ValueKind::ATOM;
    if head_is_atom && node.head.atom_name()? == "quote" {
        return Ok(false);
    }
    if !head_is_atom && visit_running_nodes(&node.head, sources, visit)? {
        return Ok(true);
    }
    if !node.tail.is_list_like() {
        return Ok(false);
    }
    visit_running_nodes_among(&node.tail.list_items()?, sources, visit)
}

fn visit_running_nodes_among(
    items: &[QuotedSourceCursor],
    sources: &SourceMap,
    visit: &mut impl FnMut(&QuotedAstNode) -> Result<bool, QuotedSourceError>,
) -> Result<bool, QuotedSourceError> {
    for item in items {
        if visit_running_nodes(item, sources, visit)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `cursor` holds an `unquote` that no `quote` encloses: code the
/// module body runs, not code that is being quoted.
fn mentions_unquote(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    visit_running_nodes(cursor, sources, &mut |node| {
        Ok(node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM
            && matches!(node.head.atom_name()?.as_str(), "unquote" | "unquote_splicing"))
    })
}

/// The function a fragment's head names, when its name and parameter count
/// are written: `def name(a, b)`, `def unquote(:name)(a, b)` and
/// `def unquote(:name)`. A computed name, or a parameter list that splices,
/// is known only once it runs.
fn fragment_head(clause: &QuotedSourceCursor, sources: &SourceMap) -> Result<Option<FragmentHead>, QuotedSourceError> {
    let Some(definition) = clause.ast_node(sources)? else {
        return Ok(None);
    };
    let is_macro = is_macro_definition_head(&definition.head.atom_name()?);
    let Some(mut head) = definition.tail.list_iter().next().transpose()? else {
        return Ok(None);
    };
    if let Some(guarded) = head.ast_node(sources)?
        && guarded.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM
        && guarded.head.atom_name()? == "when"
    {
        let Some(inner) = guarded.tail.list_iter().next().transpose()? else {
            return Ok(None);
        };
        head = inner;
    }
    let Some(call) = head.ast_node(sources)? else {
        return Ok(None);
    };
    let (name, parameters) = if call.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM {
        let name = call.head.atom_name()?;
        if name == "unquote" {
            (unquoted_atom(&call.tail)?, None)
        } else {
            (Some(name.to_string()), Some(call.tail))
        }
    } else {
        let Some(callee) = call.head.ast_node(sources)? else {
            return Ok(None);
        };
        if callee.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM
            || callee.head.atom_name()? != "unquote"
        {
            return Ok(None);
        }
        (unquoted_atom(&callee.tail)?, Some(call.tail))
    };
    let Some(name) = name else {
        return Ok(None);
    };
    let arity = match parameters {
        None => 0,
        Some(parameters) if parameters.is_list_like() => {
            if mentions_unquote_splicing(&parameters, sources)? {
                return Ok(None);
            }
            parameters.list_len()?
        }
        Some(_) => 0,
    };
    Ok(Some(FragmentHead { name, arity, is_macro }))
}

/// The atom `unquote(:name)` splices, when it is written out.
fn unquoted_atom(arguments: &QuotedSourceCursor) -> Result<Option<String>, QuotedSourceError> {
    let mut arguments = arguments.list_iter();
    let (Some(argument), None) = (arguments.next().transpose()?, arguments.next()) else {
        return Ok(None);
    };
    if argument.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
        return Ok(None);
    }
    Ok(Some(argument.atom_name()?.to_string()))
}

fn mentions_unquote_splicing(parameters: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    for parameter in parameters.list_iter() {
        if let Some(node) = parameter?.ast_node(sources)?
            && node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM
            && node.head.atom_name()? == "unquote_splicing"
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The variable or attribute an item reads, when it does only that.
fn bare_value(node: &QuotedAstNode, sources: &SourceMap) -> Result<Option<BareValue>, QuotedSourceError> {
    if let Some(name) = attribute_read_name(node, sources)? {
        return Ok(Some(BareValue::Attribute(name)));
    }
    Ok(bare_variable(node)?.map(BareValue::Variable))
}

/// The variable an item is, when it is one. A `__NAME__` may stand for the
/// module or its environment, which only expansion knows.
fn bare_variable(node: &QuotedAstNode) -> Result<Option<AtomName>, QuotedSourceError> {
    Ok(variable_name(node)?.filter(|name| !name.starts_with("__")))
}

fn build_form(source: QuotedSourceRoot, sources: &SourceMap) -> Result<ScopeForm, QuotedSourceError> {
    if let Some(service) = parse_compiler_service_form(source.clone(), sources)? {
        return Ok(ScopeForm::CompilerService(service));
    }

    let head = match surface_head_name(&source, sources)? {
        Some(head) => head,
        None if source.cursor().ast_node(sources)?.is_some() => {
            return Ok(ScopeForm::MacroCall(MacroCallForm {
                span: surface_span(&source, sources)?,
                source,
            }));
        }
        None => return Err(QuotedSourceError::new("expected quoted item AST node")),
    };
    match head.as_str() {
        head if is_scope_directive_head(head) => Ok(ScopeForm::Directive(DirectiveForm {
            span: surface_span(&source, sources)?,
            source,
        })),
        head if is_scope_definition_head(head) => Ok(ScopeForm::MacroCall(MacroCallForm {
            span: surface_span(&source, sources)?,
            source,
        })),
        "extern" => Ok(ScopeForm::Function(parse_function_form(
            source,
            FunctionFormContext::Definition,
            sources,
        )?)),
        "defstruct" => Ok(ScopeForm::Struct(parse_struct_form(source, sources)?)),
        "defoverridable" => Ok(ScopeForm::Overridable(parse_overridable_form(source, sources)?)),
        _ => Ok(ScopeForm::MacroCall(MacroCallForm {
            span: surface_span(&source, sources)?,
            source,
        })),
    }
}

fn parse_compiler_service_form(
    source: QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<Option<CompilerServiceForm>, QuotedSourceError> {
    let Some(node) = source.cursor().ast_node(sources)? else {
        return Ok(None);
    };
    let Some(callee) = node.head.ast_node(sources)? else {
        return Ok(None);
    };
    if callee.head.atom_name()? != "." {
        return Ok(None);
    }
    let Some((module, function)) = callee.tail.list_pair()? else {
        return Ok(None);
    };
    if !matches_alias(&module, &["Fz", "Compiler"], sources)? {
        return Ok(None);
    }
    let service = match function.atom_name()?.as_str() {
        "define" => CompilerService::Define,
        other => {
            return Err(QuotedSourceError::new(format!(
                "unsupported Fz.Compiler service `{other}`"
            )));
        }
    };
    let Some((service_source, env)) = node.tail.list_pair()? else {
        return Err(QuotedSourceError::new(
            "Fz.Compiler.define expects source root and __ENV__ arguments",
        ));
    };
    Ok(Some(CompilerServiceForm {
        service,
        source: source.subroot(service_source.root()),
        env: source.subroot(env.root()),
        span: node.span.unwrap_or(Span::DUMMY),
    }))
}

fn matches_alias(
    cursor: &QuotedSourceCursor,
    expected: &[&str],
    sources: &SourceMap,
) -> Result<bool, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(false);
    };
    if node.head.atom_name()? != "__aliases__" {
        return Ok(false);
    }
    let segments = node.tail.list_atom_names()?;
    Ok(segments.iter().map(String::as_str).eq(expected.iter().copied()))
}

fn parse_value_attribute(
    source: &QuotedSourceRoot,
    item: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<AttributeForm, QuotedSourceError> {
    let node = expect_ast_cursor_node(item, "module attribute", sources)?;
    let head = node.head.atom_name()?;
    let Some(value) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new(format!(
            "module attribute `{head}` is missing its value"
        )));
    };
    Ok(AttributeForm {
        name: head.trim_start_matches('@').to_string(),
        value: source.subroot(value.root()),
        span: node.span.unwrap_or(Span::DUMMY),
    })
}

/// The namespace name an attribute's value is bound under. No source name
/// starts with `@`, so it shadows nothing.
pub(crate) fn attribute_symbol(name: &str) -> String {
    format!("@{name}")
}

/// A struct literal or pattern that code runs, and where it is written.
pub(crate) struct WrittenStruct {
    pub(crate) module: ModuleTarget,
    pub(crate) span: Option<Span>,
}

/// Every struct literal or pattern that `code` runs, in source order, whose
/// module is written outright: an alias, a module atom, or `__MODULE__` (by
/// itself or ahead of more segments) for `enclosing`. What a `quote` holds is
/// data and runs nothing. A name that is a variable or a pin is the decoder's
/// to judge.
pub(crate) fn written_structs(
    code: &QuotedSourceCursor,
    enclosing: Option<&ModuleName>,
    sources: &SourceMap,
) -> Result<Vec<WrittenStruct>, QuotedSourceError> {
    let mut found = Vec::new();
    visit_running_nodes(code, sources, &mut |node| {
        if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM || node.head.atom_name()? != "%" {
            return Ok(false);
        }
        if !node.tail.is_list_like() {
            return Ok(false);
        }
        let arguments = node.tail.list_items()?;
        let [name, _payload] = arguments.as_slice() else {
            return Ok(false);
        };
        if let Some(module) = struct_module_written(name, enclosing, sources)? {
            found.push(WrittenStruct {
                module,
                span: node.span,
            });
        }
        Ok(false)
    })?;
    Ok(found)
}

fn struct_module_written(
    name: &QuotedSourceCursor,
    enclosing: Option<&ModuleName>,
    sources: &SourceMap,
) -> Result<Option<ModuleTarget>, QuotedSourceError> {
    if let Some(module) = module_atom(name) {
        return Ok(Some(ModuleTarget::Exact(module)));
    }
    if names_enclosing_module(name, sources)? {
        return Ok(enclosing.cloned().map(ModuleTarget::Exact));
    }
    let Some(node) = name.ast_node(sources)? else {
        return Ok(None);
    };
    if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM
        || node.head.atom_name()? != "__aliases__"
    {
        return Ok(None);
    }
    let segments = node.tail.list_items()?;
    match segments.split_first() {
        Some((first, rest)) if names_enclosing_module(first, sources)? => {
            let Some(mut module) = enclosing.cloned() else {
                return Ok(None);
            };
            for segment in rest {
                module = module.child(segment.atom_name()?.to_string());
            }
            Ok(Some(ModuleTarget::Exact(module)))
        }
        _ => Ok(decode_module_target(name, sources).ok()),
    }
}

/// Whether `cursor` is the variable `__MODULE__`.
fn names_enclosing_module(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(false);
    };
    Ok(node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM
        && node.head.atom_name()? == ENCLOSING_MODULE
        && !node.tail.is_list_like())
}

/// Whether `value` is written out as a literal, so that the code is its own
/// value and nothing needs to run to have it.
pub(crate) fn is_written_literal(
    value: &QuotedSourceRoot,
    span: Span,
    sources: &SourceMap,
) -> Result<bool, QuotedSourceError> {
    Ok(written_literal(&value.cursor(), span, sources)?.is_some())
}

/// The literal `cursor` writes outright, or `None` when code has to run to
/// have its value. An alias that starts with code, as `__MODULE__.Inner`
/// does, is such code: it names a module only once it is expanded.
fn written_literal(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Option<LiteralTerm>, QuotedSourceError> {
    if mentions_code_alias(cursor, sources)? {
        return Ok(None);
    }
    let expr = decode_standalone_expr(cursor, Some(span), sources)?;
    Ok(LiteralTerm::of(&expr.node))
}

/// Whether `cursor` holds an alias, outside any `quote`, whose first segment
/// is code rather than an atom.
fn mentions_code_alias(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    visit_running_nodes(cursor, sources, &mut |node| {
        if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM
            || node.head.atom_name()? != "__aliases__"
            || !node.tail.is_list_like()
        {
            return Ok(false);
        }
        Ok(match node.tail.list_iter().next().transpose()? {
            Some(first) => first.ast_node(sources)?.is_some(),
            None => false,
        })
    })
}

/// An attribute that documents: a definition, the module itself, or a type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Documentation {
    Doc,
    Moduledoc,
    Typedoc,
}

impl Documentation {
    /// The one the attribute `name` is, or `None` for any other attribute.
    pub(crate) fn of(name: &str) -> Option<Self> {
        [Self::Doc, Self::Moduledoc, Self::Typedoc]
            .into_iter()
            .find(|documentation| documentation.name() == name)
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Doc => "doc",
            Self::Moduledoc => "moduledoc",
            Self::Typedoc => "typedoc",
        }
    }
}

/// Whether running `code` reads the attribute `name`.
pub(crate) fn reads_attribute(
    code: &QuotedSourceCursor,
    name: &str,
    sources: &SourceMap,
) -> Result<bool, QuotedSourceError> {
    visit_running_nodes(code, sources, &mut |node| {
        Ok(attribute_read_name(node, sources)?.is_some_and(|read| read.as_str() == name))
    })
}

/// Whether `value` is what documentation holds, as Elixir's
/// `Module.put_attribute/3` requires: a binary, `false`, `nil` or a keyword
/// list.
pub(crate) fn is_documentation_value(value: &QuotedSourceCursor) -> Result<bool, QuotedSourceError> {
    use fz_runtime::any_value::ValueKind;
    Ok(match value.root().value_kind() {
        ValueKind::BITSTRING | ValueKind::BINVIEW | ValueKind::LIST => true,
        ValueKind::ATOM => matches!(value.atom_name()?.as_str(), "false" | "nil"),
        _ => false,
    })
}

fn parse_declaration(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<ScopeForm, QuotedSourceError> {
    let node = expect_ast_cursor_node(cursor, "scope attribute", sources)?;
    let head = node.head.atom_name()?;
    let Some(value) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new(format!(
            "quoted scope attribute `{head}` is missing its payload"
        )));
    };
    let span = node.span.unwrap_or(Span::DUMMY);
    match head.as_str() {
        "@type" | "@typep" | "@opaque" => {
            decode_type_alias(&value, head.as_str() == "@typep", span, sources).map(ScopeForm::Type)
        }
        "@callback" | "@macrocallback" => decode_spec_decl(&value, sources).map(ScopeForm::CallbackSpec),
        other => Err(QuotedSourceError::new(format!(
            "unsupported quoted scope attribute `{other}`"
        ))),
    }
}

fn decode_type_alias(
    payload: &QuotedSourceCursor,
    is_private: bool,
    span: Span,
    sources: &SourceMap,
) -> Result<TypeAliasDecl, QuotedSourceError> {
    let mut tokens = token_payload::decode_tokens(payload, sources)?.into_iter().peekable();

    let name = match tokens.next().map(|token| token.tok) {
        Some(Tok::Upper(name)) | Some(Tok::Ident(name)) => name,
        Some(other) => {
            return Err(QuotedSourceError::new(format!(
                "expected type-alias name after `@type`, got {:?}",
                other
            )));
        }
        None => return Err(QuotedSourceError::new("expected type-alias name after `@type`")),
    };

    let mut params = Vec::new();
    if matches!(tokens.peek().map(|token| &token.tok), Some(Tok::LParen)) {
        tokens.next();
        if !matches!(tokens.peek().map(|token| &token.tok), Some(Tok::RParen)) {
            loop {
                match tokens.next().map(|token| token.tok) {
                    Some(Tok::Ident(param)) => params.push(param),
                    Some(other) => {
                        return Err(QuotedSourceError::new(format!(
                            "expected type parameter name in `@type` head, got {:?}",
                            other
                        )));
                    }
                    None => return Err(QuotedSourceError::new("expected type parameter name in `@type` head")),
                }
                if !matches!(tokens.peek().map(|token| &token.tok), Some(Tok::Comma)) {
                    break;
                }
                tokens.next();
            }
        }
        match tokens.next().map(|token| token.tok) {
            Some(Tok::RParen) => {}
            Some(other) => {
                return Err(QuotedSourceError::new(format!(
                    "expected `)` after `@type` parameters, got {:?}",
                    other
                )));
            }
            None => return Err(QuotedSourceError::new("expected `)` after `@type` parameters")),
        }
    }

    match tokens.next().map(|token| token.tok) {
        Some(Tok::ColonColon) => {}
        Some(other) => {
            return Err(QuotedSourceError::new(format!(
                "expected `::` in `@type`, got {:?}",
                other
            )));
        }
        None => return Err(QuotedSourceError::new("expected `::` in `@type`")),
    }

    let body_tokens = tokens.collect::<Vec<_>>();
    if body_tokens.is_empty() {
        return Err(QuotedSourceError::new(
            "expected type expression body after `::` in `@type`",
        ));
    }

    Ok(TypeAliasDecl {
        name,
        name_span: span,
        is_private,
        params,
        body_tokens: TypeExprBody(body_tokens),
        span,
    })
}

/// The heads of the three forms that move a scope forward.
pub(crate) fn is_scope_directive_head(head: &str) -> bool {
    matches!(head, "alias" | "import" | "require")
}

/// The target of the directive `source`: the code that names its module.
pub(crate) fn directive_target(
    source: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<QuotedSourceCursor, QuotedSourceError> {
    expect_surface_node(source, sources)?
        .tail
        .list_iter()
        .next()
        .transpose()?
        .ok_or_else(|| QuotedSourceError::new("a directive has a target"))
}

/// Reads the directive `written`, whose target expanded to `target`.
pub(crate) fn read_directive(
    written: &QuotedSourceRoot,
    target: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Directive, QuotedSourceError> {
    let node = expect_surface_node(written, sources)?;
    let head = node.head.atom_name()?;
    let target = DirectiveTarget {
        head: &head,
        written: directive_target(written, sources)?,
        expanded: target.clone(),
        expansion: node.meta.var_counter()?,
        span: node.span.unwrap_or(Span::DUMMY),
    };
    let options = node.tail.list_iter().nth(1).transpose()?;
    match head.as_str() {
        "alias" => read_alias(&target, options.as_ref(), sources).map(Directive::Alias),
        "import" => read_imports(&target, options.as_ref(), sources).map(Directive::Import),
        "require" => read_imports(&target, options.as_ref(), sources).map(Directive::Require),
        other => unreachable!("`{other}` is no directive"),
    }
}

/// A directive's target, with what an error about it has to say.
struct DirectiveTarget<'a> {
    head: &'a str,
    written: QuotedSourceCursor,
    expanded: QuotedSourceCursor,
    /// The macro expansion that wrote the directive, if one did.
    expansion: Option<VarCounter>,
    span: Span,
}

impl DirectiveTarget<'_> {
    /// The modules the target names: one, or a group's members. The flag says
    /// that it is a group.
    fn modules(&self, sources: &SourceMap) -> Result<(Vec<ModuleTarget>, bool), QuotedSourceError> {
        let Some((prefix, members)) = alias_group(&self.expanded, sources)? else {
            return Ok((vec![self.module(&self.expanded, &self.written, sources)?], false));
        };
        let prefix = self.module(&prefix, &prefix, sources)?;
        let modules = members
            .iter()
            .map(|member| {
                if !is_alias(member, sources)? {
                    return Err(self.names_no_module(member, sources)?);
                }
                Ok(member_of(&prefix, parse_alias_segments(member, sources)?))
            })
            .collect::<Result<_, _>>()?;
        Ok((modules, true))
    }

    fn module(
        &self,
        code: &QuotedSourceCursor,
        written: &QuotedSourceCursor,
        sources: &SourceMap,
    ) -> Result<ModuleTarget, QuotedSourceError> {
        if names_a_module(code, sources)? {
            decode_module_target(code, sources)
        } else {
            Err(self.names_no_module(written, sources)?)
        }
    }

    fn names_no_module(
        &self,
        written: &QuotedSourceCursor,
        sources: &SourceMap,
    ) -> Result<QuotedSourceError, QuotedSourceError> {
        let got = written_text(written, sources)?;
        Ok(QuotedSourceError::user(
            crate::diag::codes::RESOLVE_DIRECTIVE_TARGET,
            Some(self.span),
            format!(
                "invalid argument for {}, expected a compile time atom or alias, got: {got}",
                self.head
            ),
        ))
    }
}

/// The module `member` is under `prefix`. A `nil` prefix, which `__MODULE__`
/// is outside any module, adds nothing, as in Elixir's `Module.concat/2`.
fn member_of(prefix: &ModuleTarget, member: Vec<String>) -> ModuleTarget {
    match prefix {
        ModuleTarget::Exact(module) if module.atom_name() == "nil" => {
            ModuleTarget::Exact(ModuleName::from_segments(member))
        }
        _ => prefix.clone().descendant(member),
    }
}

/// `code` as the source has it, or the value itself when it is a literal,
/// which carries no position.
fn written_text(code: &QuotedSourceCursor, sources: &SourceMap) -> Result<String, QuotedSourceError> {
    match code.ast_node(sources)?.and_then(|node| node.span) {
        Some(span) if !span.is_dummy() => Ok(source_text(sources, span)),
        _ => code.inspect(),
    }
}

fn read_alias(
    target: &DirectiveTarget<'_>,
    options: Option<&QuotedSourceCursor>,
    sources: &SourceMap,
) -> Result<AliasForm, QuotedSourceError> {
    let as_name = match options {
        Some(options) => parse_alias_keyword_args(options, sources)?,
        None => None,
    };
    let (modules, is_group) = target.modules(sources)?;
    if is_group && as_name.is_some() {
        return Err(QuotedSourceError::user(
            crate::diag::codes::RESOLVE_ALIAS_NAME,
            Some(target.span),
            ":as option is not supported by multi-alias call",
        ));
    }
    let bindings = modules
        .into_iter()
        .map(|module| AliasBinding {
            module,
            as_name: as_name.clone(),
        })
        .collect();
    Ok(AliasForm {
        bindings,
        expansion: target.expansion.clone(),
        span: target.span,
    })
}

/// The prefix and members of `Prefix.{Member, ...}`, when `target` is that
/// group.
pub(crate) fn alias_group(
    target: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<(QuotedSourceCursor, Vec<QuotedSourceCursor>)>, QuotedSourceError> {
    let Some(node) = target.ast_node(sources)? else {
        return Ok(None);
    };
    let Some(callee) = node.head.ast_node(sources)? else {
        return Ok(None);
    };
    if callee.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM || callee.head.atom_name()? != "." {
        return Ok(None);
    }
    let Some((prefix, name)) = callee.tail.list_pair()? else {
        return Ok(None);
    };
    if name.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM || name.atom_name()? != "{}" {
        return Ok(None);
    }
    Ok(Some((prefix, node.tail.list_items()?)))
}

fn read_imports(
    target: &DirectiveTarget<'_>,
    options: Option<&QuotedSourceCursor>,
    sources: &SourceMap,
) -> Result<Vec<ImportForm>, QuotedSourceError> {
    let (modules, _) = target.modules(sources)?;
    modules
        .into_iter()
        .map(|module| read_import(module, target, options, sources))
        .collect()
}

fn read_import(
    module: ModuleTarget,
    target: &DirectiveTarget<'_>,
    options: Option<&QuotedSourceCursor>,
    sources: &SourceMap,
) -> Result<ImportForm, QuotedSourceError> {
    let mut form = ImportForm {
        module,
        expansion: target.expansion.clone(),
        only: None,
        except: None,
        as_name: None,
        span: target.span,
    };
    if let Some(options) = options {
        for entry in options.list_iter() {
            let entry = entry?;
            if entry.tuple_arity() != Some(2) {
                return Err(QuotedSourceError::new("expected keyword tuple"));
            }
            let value = entry.tuple_item(1)?;
            match entry.tuple_item(0)?.atom_name()?.as_str() {
                "only" => form.only = Some(import_selection(&value)?),
                "except" => form.except = Some(name_arity_pairs(&value)?),
                "as" => form.as_name = parse_alias_segments(&value, sources)?.pop(),
                _ => {}
            }
        }
    }
    Ok(form)
}

fn import_selection(value: &QuotedSourceCursor) -> Result<ImportSelection, QuotedSourceError> {
    if value.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
        return name_arity_pairs(value).map(ImportSelection::Listed);
    }
    match value.atom_name()?.as_str() {
        "macros" => Ok(ImportSelection::Kind(CallableKind::Macros)),
        "functions" => Ok(ImportSelection::Kind(CallableKind::Functions)),
        "sigils" => Ok(ImportSelection::Kind(CallableKind::Sigils)),
        other => Err(QuotedSourceError::new(format!(
            "import `only:` takes a list or :macros, :functions or :sigils, got `:{other}`"
        ))),
    }
}

fn parse_function_form(
    source: QuotedSourceRoot,
    context: FunctionFormContext,
    sources: &SourceMap,
) -> Result<FunctionForm, QuotedSourceError> {
    let span = surface_span(&source, sources)?;
    let head = surface_head_name(&source, sources)?
        .ok_or_else(|| QuotedSourceError::new("expected atom-headed function form"))?;
    if head == "extern" {
        let node = first_non_attr_node(&source, sources)?;
        let Some((_, details)) = node.tail.list_pair()? else {
            return Err(QuotedSourceError::new("quoted extern expects ABI and detail map"));
        };
        let details = &details;
        let name = details
            .map_value("name")?
            .ok_or_else(|| QuotedSourceError::new("quoted extern is missing `name`"))?
            .utf8_binary_text()?;
        let arity = details
            .map_value("params")?
            .ok_or_else(|| QuotedSourceError::new("quoted extern is missing `params`"))?
            .list_len()?;
        let variadic = decode_bool(
            &details
                .map_value("variadic")?
                .ok_or_else(|| QuotedSourceError::new("quoted extern is missing `variadic`"))?,
        )?;
        let is_private = decode_bool(
            &details
                .map_value("private")?
                .ok_or_else(|| QuotedSourceError::new("quoted extern is missing `private`"))?,
        )?;
        return Ok(FunctionForm {
            source,
            name,
            arity,
            is_macro: false,
            is_private,
            variadic,
            span,
        });
    }

    let FunctionGroupKey { name, arity } = validate_function_clauses(&source, context, sources)?;
    Ok(FunctionForm {
        source,
        name: name.to_string(),
        arity,
        is_macro: is_macro_definition_head(&head),
        is_private: DefinitionForm::of(&head).is_some_and(DefinitionForm::is_private),
        variadic: false,
        span,
    })
}

fn validate_function_clauses(
    source: &QuotedSourceRoot,
    context: FunctionFormContext,
    sources: &SourceMap,
) -> Result<FunctionGroupKey, QuotedSourceError> {
    let mut group_key = None;
    if source.cursor().ast_node(sources)?.is_some() {
        group_key = clause_group_key(&source.cursor(), context, sources)?;
    } else {
        for item in source.cursor().list_iter() {
            let key = clause_group_key(&item?, context, sources)?;
            group_key = group_key.or(key);
        }
    }
    group_key.ok_or_else(|| QuotedSourceError::new("grouped quoted function source has no clauses"))
}

/// The group key of one clause; an attribute carries none.
fn clause_group_key(
    item: &QuotedSourceCursor,
    context: FunctionFormContext,
    sources: &SourceMap,
) -> Result<Option<FunctionGroupKey>, QuotedSourceError> {
    let Some(node) = item.ast_node(sources)? else {
        return Err(QuotedSourceError::new("expected quoted function clause AST node"));
    };
    let head = node.head.atom_name()?;
    if head.starts_with('@') {
        return Ok(None);
    }
    let clause_span = node.span.unwrap_or(Span::DUMMY);
    let key = match context {
        FunctionFormContext::Definition => match node.tail.list_pair()? {
            Some((function_head, body)) if is_function_body_keyword(&body) => {
                parse_function_head_key(&function_head, sources)
                    .map_err(|error| QuotedSourceError::new(format!("invalid `{head}` function head: {error}")))
            }
            _ => Err(QuotedSourceError::new(format!(
                "`{head}` function clause must have one `do` body, with only `rescue`, `catch`, `else` or `after` beside it"
            ))),
        },
        FunctionFormContext::ProtocolCallback => {
            validate_protocol_callback_clause(&node, sources).map(|(name, arity)| FunctionGroupKey { name, arity })
        }
    }
    .map_err(|error| {
        QuotedSourceError::user(
            crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
            Some(clause_span),
            error.to_string(),
        )
    })?;
    Ok(Some(key))
}

/// Whether a definition's body is a keyword list of `do` and, beside it, only
/// the sections that make it an implicit `try`. A tail of `raises:` and
/// `reason:` alone states the function's domain and has no body. Repeated sections pass here
/// and are refused where the `try` is decoded, in Elixir's words.
fn is_function_body_keyword(cursor: &QuotedSourceCursor) -> bool {
    let mut has_do = false;
    for entry in cursor.list_iter() {
        let Some(key) = keyword_entry_key(entry) else {
            return false;
        };
        if !is_function_body_section(key.as_str()) && !matches!(key.as_str(), "raises" | "reason" | "message") {
            return false;
        }
        has_do |= matches!(key.as_str(), "do" | "raises");
    }
    has_do
}

/// The sections a definition's body may carry: its `do`, and the sections of
/// the implicit `try` around it. Each is code of the function's body.
pub(crate) fn is_function_body_section(key: &str) -> bool {
    matches!(key, "do" | "rescue" | "catch" | "else" | "after")
}

fn keyword_entry_key(entry: Result<QuotedSourceCursor, QuotedSourceError>) -> Option<AtomName> {
    let entry = entry.ok()?;
    let mut fields = entry.tuple_iter().ok()?;
    let (Some(Ok(key)), Some(Ok(_)), None) = (fields.next(), fields.next(), fields.next()) else {
        return None;
    };
    key.atom_name().ok()
}

pub(crate) fn validate_protocol_callback_clause(
    node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<(AtomName, usize), QuotedSourceError> {
    let definition_head = node.head.atom_name()?;
    let mut args = node.tail.list_iter();
    let (Some(head), None) = (args.next(), args.next()) else {
        return Err(QuotedSourceError::new(format!(
            "protocol callback `{definition_head}` cannot have a body"
        )));
    };
    let head = head?;
    let callback = head
        .ast_node(sources)?
        .ok_or_else(|| QuotedSourceError::new("protocol callback expected a function head"))?;
    if callback.head.atom_name()? == "when" {
        return Err(QuotedSourceError::new(format!(
            "protocol callback `{definition_head}` cannot have a guard"
        )));
    }
    let key = parse_function_head_key(&head, sources)?;
    if key.arity == 0 {
        return Err(QuotedSourceError::new(format!(
            "protocol callback `{definition_head}` must have at least one parameter"
        )));
    }
    Ok((key.name, key.arity))
}

fn parse_module_form(source: QuotedSourceRoot, sources: &SourceMap) -> Result<ModuleForm, QuotedSourceError> {
    let node = expect_surface_node(&source, sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let Some(name) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new("defmodule expects a module alias"));
    };
    let name = parse_module_name(&name, sources)?;
    Ok(ModuleForm { source, name, span })
}

fn parse_protocol_form(source: QuotedSourceRoot, sources: &SourceMap) -> Result<ProtocolForm, QuotedSourceError> {
    let node = expect_surface_node(&source, sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let Some(name) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new("defprotocol expects a protocol alias"));
    };
    let name = ModuleName::from_segments(parse_alias_segments(&name, sources)?);
    Ok(ProtocolForm { source, name, span })
}

fn parse_protocol_impl_form(
    source: QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<ProtocolImplForm, QuotedSourceError> {
    let node = expect_surface_node(&source, sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let Some((protocol, options)) = node.tail.list_pair()? else {
        return Err(QuotedSourceError::new(
            "defimpl expects a protocol alias and keyword args",
        ));
    };
    let protocol = ModuleName::from_segments(parse_alias_segments(&protocol, sources)?);
    let mut target = None;
    for entry in options.list_iter() {
        let entry = entry?;
        if entry.tuple_arity() != Some(2) {
            continue;
        }
        let key = entry.tuple_item(0)?;
        if key.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM || key.atom_name()? != "for" {
            continue;
        }
        target = Some(ModuleName::from_segments(parse_alias_segments(
            &entry.tuple_item(1)?,
            sources,
        )?));
        break;
    }
    let target = target.ok_or_else(|| QuotedSourceError::new("defimpl is missing `for:` target"))?;
    Ok(ProtocolImplForm {
        source,
        protocol,
        target,
        span,
    })
}

fn parse_struct_form(source: QuotedSourceRoot, sources: &SourceMap) -> Result<StructForm, QuotedSourceError> {
    let node = expect_surface_node(&source, sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let Some(declared) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new("defstruct expects a field list"));
    };
    Ok(StructForm {
        fields: source.subroot(declared.root()),
        source,
        span,
    })
}

/// What a `defstruct` field list says before anything runs.
pub(crate) enum StructFields {
    /// A list of names and literal defaults: the definition itself.
    Written(StructDef),
    /// The list, or a default in it, computes: it is evaluated while the
    /// module is defined, and its value read again.
    Computed,
}

/// Reads a `defstruct` field list. A list of atoms and `name: literal`
/// entries is the definition; anything that computes is left to evaluation.
pub(crate) fn read_struct_fields(
    fields: &QuotedSourceRoot,
    span: Span,
    sources: &SourceMap,
) -> Result<StructFields, QuotedSourceError> {
    let declared = fields.cursor();
    if declared.root().value_kind() != fz_runtime::any_value::ValueKind::LIST {
        return Ok(StructFields::Computed);
    }
    let mut names = Vec::new();
    let mut defaults = HashMap::default();
    for field in declared.list_iter() {
        let Ok(field) = field else {
            return Ok(StructFields::Computed);
        };
        if let Ok(name) = field.atom_name() {
            names.push(name.to_string());
            continue;
        }
        let Some((name, default)) = parse_struct_field_default(&field, span, sources)? else {
            return Ok(StructFields::Computed);
        };
        defaults.insert(name.clone(), default);
        names.push(name);
    }
    Ok(StructFields::Written(StructDef {
        fields: names,
        defaults,
        span,
    }))
}

/// A `name: default` entry of a `defstruct`, or `None` when the default
/// computes. A literal default is written once and read by every literal
/// that omits the field, in whatever module that literal stands.
fn parse_struct_field_default(
    field: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Option<(String, LiteralTerm)>, QuotedSourceError> {
    if field.tuple_arity() != Some(2) {
        return Err(QuotedSourceError::new(
            "a defstruct field is an atom or a `name: default` entry",
        ));
    }
    let name = field.tuple_item(0)?.atom_name()?.to_string();
    let default = written_literal(&field.tuple_item(1)?, span, sources)?;
    Ok(default.map(|term| (name, term)))
}

fn parse_overridable_form(source: QuotedSourceRoot, sources: &SourceMap) -> Result<OverridableForm, QuotedSourceError> {
    let node = expect_surface_node(&source, sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let not_a_list = || {
        QuotedSourceError::user(
            crate::diag::codes::RESOLVE_OVERRIDABLE,
            Some(span),
            "defoverridable takes the functions to mark as `name: arity` pairs",
        )
    };
    let mut args = node.tail.list_iter();
    let (Some(functions), None) = (args.next().transpose()?, args.next()) else {
        return Err(not_a_list());
    };
    let functions = name_arity_pairs(&functions).map_err(|_| not_a_list())?;
    Ok(OverridableForm { functions, span })
}

/// The `name: arity` pairs of a keyword list.
fn name_arity_pairs(cursor: &QuotedSourceCursor) -> Result<Vec<(String, usize)>, QuotedSourceError> {
    cursor
        .list_iter()
        .map(|pair| {
            let pair = pair?;
            if pair.tuple_arity() != Some(2) {
                return Err(QuotedSourceError::new("expected a `name: arity` pair"));
            }
            Ok((
                pair.tuple_item(0)?.atom_name()?.to_string(),
                pair.tuple_item(1)?.int_value()? as usize,
            ))
        })
        .collect()
}

fn parse_function_group_key(
    root: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<FunctionGroupKey, QuotedSourceError> {
    let node = first_non_attr_node(root, sources)?;
    let Some(head) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new(
            "quoted function clause is missing its head expression",
        ));
    };
    parse_function_head_key(&head, sources)
}

/// Whether `source` is a `def`, `defp` or `defmacro`: a form
/// [`reserved_source_definition`] answers with a function.
pub(crate) fn defines_a_function(source: &QuotedSourceRoot, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    Ok(surface_head_name(source, sources)?.is_some_and(|head| is_function_definition_head(head.as_str())))
}

pub(crate) fn reserved_source_definition(
    source: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<Option<ReservedSourceDefinition>, QuotedSourceError> {
    let Some(head) = surface_head_name(source, sources)? else {
        return Ok(None);
    };
    Ok(match head.as_str() {
        head if is_function_definition_head(head) => {
            let FunctionGroupKey { name, arity } = parse_function_group_key(source, sources)?;
            Some(ReservedSourceDefinition::Function {
                name: name.to_string(),
                arity,
                is_macro: is_macro_definition_head(head),
            })
        }
        "defmodule" => {
            let node = expect_surface_node(source, sources)?;
            let Some(name) = node.tail.list_iter().next().transpose()? else {
                return Err(QuotedSourceError::new("defmodule expects a module alias"));
            };
            let name = parse_module_name(&name, sources)?;
            Some(ReservedSourceDefinition::Module { name })
        }
        "defprotocol" => {
            let node = expect_surface_node(source, sources)?;
            let Some(name) = node.tail.list_iter().next().transpose()? else {
                return Err(QuotedSourceError::new("defprotocol expects a protocol alias"));
            };
            Some(ReservedSourceDefinition::Protocol {
                name: ModuleName::from_segments(parse_alias_segments(&name, sources)?),
            })
        }
        "defimpl" => {
            // Recognition only: scope-time registration resolves the protocol
            // and target into the implementation's typed owner pair. Validate
            // just the arity here.
            let node = expect_surface_node(source, sources)?;
            if node.tail.list_len()? != 2 {
                return Err(QuotedSourceError::new(
                    "defimpl expects a protocol alias and keyword args",
                ));
            }
            Some(ReservedSourceDefinition::ProtocolImpl)
        }
        _ => None,
    })
}

fn parse_function_head_key(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<FunctionGroupKey, QuotedSourceError> {
    parse_function_head_key_inner(cursor, true, sources)
}

fn parse_function_head_key_inner(
    cursor: &QuotedSourceCursor,
    allow_guard: bool,
    sources: &SourceMap,
) -> Result<FunctionGroupKey, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Err(QuotedSourceError::new("expected quoted function head AST node"));
    };
    let name = node.head.atom_name()?;
    if name == "when" {
        if !allow_guard {
            return Err(QuotedSourceError::new(
                "quoted function head cannot contain nested `when` guards",
            ));
        }
        let mut args = node.tail.list_iter();
        let (Some(inner), Some(_guard), None) = (args.next(), args.next(), args.next()) else {
            return Err(QuotedSourceError::new(
                "quoted `when` function head expects head and guard",
            ));
        };
        return parse_function_head_key_inner(&inner?, false, sources);
    }
    let arity = function_head_arity(&node.tail)?;
    if let Some(arities) = definable_operator_arities(&name) {
        if !arities.contains(&arity) {
            return Err(QuotedSourceError::new(format!(
                "operator function `{name}` must have {} parameters",
                arities
                    .iter()
                    .map(|arity| arity_word(*arity))
                    .collect::<Vec<_>>()
                    .join(" or ")
            )));
        }
    } else if !name.starts_with(|first: char| first.is_alphabetic() || first == '_') {
        // Any atom spelled as a word names a function, as `unquote(:true)`
        // does; a symbol that is no definable operator (`=`, `->`) does not.
        return Err(QuotedSourceError::new(format!(
            "`{name}` is not a definable function name"
        )));
    }
    Ok(FunctionGroupKey { name, arity })
}

/// The parameter counts an operator may be defined with. `+` and `-` are both
/// the binary operator and the unary one.
fn definable_operator_arities(name: &str) -> Option<&'static [usize]> {
    match name {
        "+" | "-" => Some(&[1, 2]),
        "*" | "/" | "%" | "<>" | "==" | "!=" | "===" | "!==" | "<" | "<=" | ">" | ">=" | "|>" | "&&" | "||" | "&&&"
        | "|||" | "<<<" | ">>>" | "++" | "--" | ".." => Some(&[2]),
        "!" => Some(&[1]),
        _ => None,
    }
}

fn arity_word(arity: usize) -> &'static str {
    if arity == 1 { "one" } else { "two" }
}

/// A function name written with no parens at all (`def foo do ... end`, or
/// `def hello do ... end` inside a macro's own quote) is the same shape as a
/// plain variable reference: an atom head and a context tail, not an
/// argument list. That is a bare name with zero arguments, whatever context
/// its tail carries — the same "variable or call?" question `decode_expr`
/// answers with `is_list_like`.
pub(crate) fn function_head_arity(tail: &QuotedSourceCursor) -> Result<usize, QuotedSourceError> {
    if tail.is_list_like() { tail.list_len() } else { Ok(0) }
}

/// The name a `defmodule` gives: an alias path, or a bare atom, which is the
/// module's own name.
fn parse_module_name(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<ModuleName, QuotedSourceError> {
    if cursor.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM {
        return ModuleName::from_atom_name(&cursor.atom_name()?)
            .filter(ModuleName::is_bare_atom)
            .ok_or_else(|| QuotedSourceError::new("defmodule expects a module alias or a bare atom"));
    }
    Ok(ModuleName::from_segments(parse_alias_segments(cursor, sources)?))
}

fn parse_alias_segments(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Vec<String>, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Err(QuotedSourceError::new("expected alias AST node"));
    };
    if node.head.atom_name()? != "__aliases__" {
        return Err(QuotedSourceError::new("expected __aliases__ node"));
    }
    node.tail.list_atom_names()
}

fn parse_alias_keyword_args(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<String>, QuotedSourceError> {
    for entry in cursor.list_iter() {
        let entry = entry?;
        if entry.tuple_arity() != Some(2) {
            return Err(QuotedSourceError::new("expected alias keyword tuple"));
        }
        if entry.tuple_item(0)?.atom_name()? == "as" {
            let path = parse_alias_segments(&entry.tuple_item(1)?, sources)?;
            return path
                .last()
                .cloned()
                .map(Some)
                .ok_or_else(|| QuotedSourceError::new("alias `as:` expects a module alias"));
        }
    }
    Ok(None)
}

fn decode_bool(cursor: &QuotedSourceCursor) -> Result<bool, QuotedSourceError> {
    match cursor.atom_name()?.as_str() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(QuotedSourceError::new(format!("expected boolean atom, got `{other}`"))),
    }
}

fn extract_do_body_list_root(
    root: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<QuotedSourceRoot, QuotedSourceError> {
    let Some(node) = root.cursor().ast_node(sources)? else {
        return Err(QuotedSourceError::new("expected quoted call node with a do body"));
    };
    let Some(kwargs) = node.tail.list_iter().nth(1).transpose()? else {
        return Err(QuotedSourceError::new("expected quoted call keyword args"));
    };
    for entry in kwargs.list_iter() {
        let entry = entry?;
        if entry.tuple_arity() != Some(2) {
            return Err(QuotedSourceError::new("expected keyword tuple in quoted do body"));
        }
        if entry.tuple_item(0)?.atom_name()? == "do" {
            return Ok(root.subroot(entry.tuple_item(1)?.root()));
        }
    }
    Err(QuotedSourceError::new("expected quoted do-body keyword"))
}

fn surface_head_name(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<Option<AtomName>, QuotedSourceError> {
    if let Some(node) = root.cursor().ast_node(sources)? {
        return atom_head_name(&node);
    }
    atom_head_name(&first_non_attr_node(root, sources)?)
}

fn first_non_attr_node(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<QuotedAstNode, QuotedSourceError> {
    if let Some(node) = root.cursor().ast_node(sources)? {
        return Ok(node);
    }
    for item in root.cursor().list_iter() {
        let Some(node) = item?.ast_node(sources)? else {
            return Err(QuotedSourceError::new("expected quoted grouped surface item AST node"));
        };
        if !atom_head_name(&node)?.is_some_and(|head| head.starts_with('@')) {
            return Ok(node);
        }
    }
    Err(QuotedSourceError::new(
        "expected grouped quoted surface to contain a non-attribute form",
    ))
}

/// Where a definition's first clause writes the name it defines: `node` in
/// `def node(x) when is_integer(x), do: x`.
pub(crate) fn definition_name_span(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<Span, QuotedSourceError> {
    let clause = first_non_attr_node(root, sources)?;
    let mut head = clause
        .tail
        .call_args()
        .next()
        .ok_or_else(|| QuotedSourceError::new("expected a definition to have a head"))??;
    loop {
        let node = head
            .ast_node(sources)?
            .ok_or_else(|| QuotedSourceError::new("expected quoted function head AST node"))?;
        let name = node.head.atom_name()?;
        if name != "when" {
            return Ok(name_at_start_of(node.span.unwrap_or(Span::DUMMY), &name, sources));
        }
        head = node
            .tail
            .call_args()
            .next()
            .ok_or_else(|| QuotedSourceError::new("quoted `when` function head expects head and guard"))??;
    }
}

/// The part of `head` that is `name`, when the head is written name first as
/// `node(x)` is; an operator's head, `a + b`, is the whole of it.
fn name_at_start_of(head: Span, name: &str, sources: &SourceMap) -> Span {
    if head.is_dummy() {
        return head;
    }
    let written = &sources.code(head.source_version).bytes[head.start as usize..head.end as usize];
    if written.starts_with(name) {
        Span::new(head.source_version, head.start, head.start + name.len() as u32)
    } else {
        head
    }
}

fn expect_surface_node(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<QuotedAstNode, QuotedSourceError> {
    root.cursor()
        .ast_node(sources)?
        .ok_or_else(|| QuotedSourceError::new("expected quoted item AST node"))
}

fn expect_ast_cursor_node(
    cursor: &QuotedSourceCursor,
    label: &str,
    sources: &SourceMap,
) -> Result<QuotedAstNode, QuotedSourceError> {
    cursor
        .ast_node(sources)?
        .ok_or_else(|| QuotedSourceError::new(format!("expected {label} AST node")))
}

fn surface_span(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<Span, QuotedSourceError> {
    if let Some(node) = root.cursor().ast_node(sources)? {
        return Ok(node.span.unwrap_or(Span::DUMMY));
    }
    let mut merged: Option<Span> = None;
    for item in root.cursor().list_iter() {
        let Some(node) = item?.ast_node(sources)? else {
            return Err(QuotedSourceError::new("expected grouped quoted surface item AST node"));
        };
        let span = node.span.unwrap_or(Span::DUMMY);
        merged = Some(match merged {
            Some(current) => current.merge(span),
            None => span,
        });
    }
    Ok(merged.unwrap_or(Span::DUMMY))
}

fn atom_head_name(node: &QuotedAstNode) -> Result<Option<AtomName>, QuotedSourceError> {
    if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
        return Ok(None);
    }
    node.head.atom_name().map(Some)
}
