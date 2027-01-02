//! What `quote` records about the scope it is written in, as Elixir's
//! `elixir_quote.erl` records it: a node named like something the scope
//! imports carries `context:` and `imports:` metadata, and a variable carries
//! the quote's context as its tail. A module name carries `alias:`, the module
//! it names in that scope. That metadata is the only thing that carries a
//! quoted name's meaning across the macro boundary: wherever the
//! quoted code lands, an unqualified call of a listed arity calls the import
//! (`QuotedSourceCursor::imported_from`), and a call with no entry means what
//! it names where it lands.
//!
//! The scope is known where a function body is expanded, so the expander
//! annotates the body of each `quote` it meets, and quote lowering copies the
//! annotations into the code it builds.

use fz_runtime::any_value::{Stored, ValueKind};
use fz_runtime::process::AtomName;

use crate::source::SourceMap;

use super::identity::ModuleId;
use super::namespace::Namespace;
use super::quoted_function::module_target;
use super::source::{
    META_ALIAS_KEY, META_CONTEXT_KEY, META_IMPORTS_KEY, QuotedAstNode, QuotedSourceBuilder, QuotedSourceCursor,
    QuotedSourceError,
};
use super::world::World;

/// The quote whose body is being annotated: its context, and how many `quote`s
/// of the body enclose the node in hand. An unquote fragment has no context: it
/// is the code as it was written, so nothing is recorded in it.
pub(super) struct QuoteSite {
    context: Option<AtomName>,
    nested: usize,
}

impl QuoteSite {
    pub(super) fn quote(context: AtomName) -> Self {
        Self {
            context: Some(context),
            nested: 0,
        }
    }

    pub(super) fn fragment() -> Self {
        Self {
            context: None,
            nested: 0,
        }
    }

    /// The site of the body of a `quote` this one's body contains.
    pub(super) fn inside_quote(&self) -> Self {
        Self {
            context: self.context.clone(),
            nested: self.nested + 1,
        }
    }

    /// Whether an `unquote` here belongs to this quote, and so is code.
    pub(super) fn unquotes_here(&self) -> bool {
        self.nested == 0
    }
}

/// Whether `name` heads a definition whose first argument names what it
/// defines (Elixir's `?defs`).
pub(super) fn is_definition_head(name: &str) -> bool {
    matches!(name, "def" | "defp" | "defmacro" | "defmacrop" | "@")
}

/// The metadata and tail `node` has once `quote` has recorded what `namespace`
/// imports under its name: Elixir's `do_quote` clauses for a node whose head is
/// an atom.
pub(super) fn annotated_parts(
    world: &mut World,
    builder: &QuotedSourceBuilder,
    namespace: Namespace,
    site: &QuoteSite,
    node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<(Stored, Stored), QuotedSourceError> {
    let unchanged = (node.meta.root(), node.tail.root());
    if node.head.root().value_kind() != ValueKind::ATOM {
        return Ok(unchanged);
    }
    let Some(context) = &site.context else {
        return Ok(unchanged);
    };
    let name = node.head.atom_name()?;
    let mut entries = MetaEntries::of(&node.meta)?;
    if !node.tail.is_list_like() {
        record_imports(world, builder, namespace, context, &mut entries, &name);
        return Ok((entries.build(builder), context_tail(builder, context, node)));
    }
    let arguments = node.tail.list_items()?;
    match (name.as_str(), arguments.len()) {
        ("__aliases__", _) => record_module(world, builder, namespace, &mut entries, node)?,
        ("quote", 1 | 2) => entries.keystore(builder, META_CONTEXT_KEY, builder.atom(context.as_str())),
        ("&", 1) => record_capture(world, builder, namespace, context, &mut entries, &arguments[0], sources)?,
        _ => {
            record_imports(world, builder, namespace, context, &mut entries, &name);
            if !arguments.is_empty() && matches!(name.as_str(), "import" | "alias" | "require") {
                entries.keystore(builder, META_CONTEXT_KEY, builder.atom(context.as_str()));
            }
        }
    }
    Ok((entries.build(builder), node.tail.root()))
}

/// `definition`, the first argument of a `def`, `defp`, `defmacro`,
/// `defmacrop` or `@`, with the quote's context on the function it names
/// (Elixir's `annotate_def`). A `when` guards the head, and names the function
/// on its left.
pub(super) fn annotated_definition_head(
    builder: &QuotedSourceBuilder,
    site: &QuoteSite,
    definition: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Stored, QuotedSourceError> {
    let Some(context) = &site.context else {
        return Ok(definition.root());
    };
    let Some(node) = definition.ast_node(sources)? else {
        return Ok(definition.root());
    };
    if node.head.root().value_kind() == ValueKind::ATOM && node.head.atom_name()? == "when" {
        let arguments = node.tail.call_args().collect::<Result<Vec<_>, _>>()?;
        let [signature, rest @ ..] = arguments.as_slice() else {
            return Ok(definition.root());
        };
        if rest.len() != 1 {
            return Ok(definition.root());
        }
        let signature = annotated_definition_head(builder, site, signature, sources)?;
        let tail = builder.list(&[signature, rest[0].root()]);
        return Ok(builder.tuple(&[node.head.root(), node.meta.root(), tail]));
    }
    let mut entries = MetaEntries::of(&node.meta)?;
    entries.keystore(builder, META_CONTEXT_KEY, builder.atom(context.as_str()));
    Ok(builder.tuple(&[node.head.root(), entries.build(builder), node.tail.root()]))
}

/// Elixir's `do_quote` of an alias: `alias:` is the module the quote's scope
/// gives the name, or `false` when the scope gives it none. A name rooted at
/// `Elixir`, or headed by code, is left as written.
fn record_module(
    world: &mut World,
    builder: &QuotedSourceBuilder,
    namespace: Namespace,
    entries: &mut MetaEntries,
    node: &QuotedAstNode,
) -> Result<(), QuotedSourceError> {
    let Some(first) = node.tail.list_iter().next().transpose()? else {
        return Ok(());
    };
    if first.root().value_kind() != ValueKind::ATOM || first.atom_name()? == "Elixir" {
        return Ok(());
    }
    let meant = match world.module_a_quote_means(namespace, &module_target(node)?) {
        Some(module) => builder.atom(&module.atom_name()),
        None => builder.atom("false"),
    };
    entries.keystore(builder, META_ALIAS_KEY, meant);
    Ok(())
}

/// Elixir's `import_meta/5`: when the scope imports something under `name` and
/// the node lists no imports of its own, the node records the quote's context
/// and every `{arity, module}` imported.
fn record_imports(
    world: &mut World,
    builder: &QuotedSourceBuilder,
    namespace: Namespace,
    context: &AtomName,
    entries: &mut MetaEntries,
    name: &str,
) {
    if entries.has(META_IMPORTS_KEY) {
        return;
    }
    let imports = world.imports_named(namespace, name);
    if imports.is_empty() {
        return;
    }
    entries.keystore(builder, META_CONTEXT_KEY, builder.atom(context.as_str()));
    entries.keystore(builder, META_IMPORTS_KEY, import_list(world, builder, &imports));
}

/// `&name/arity` of an imported function lists that one import, then the
/// context; any other capture is left as written.
fn record_capture(
    world: &mut World,
    builder: &QuotedSourceBuilder,
    namespace: Namespace,
    context: &AtomName,
    entries: &mut MetaEntries,
    operand: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<(), QuotedSourceError> {
    let Some((name, arity)) = captured_name_and_arity(operand, sources)? else {
        return Ok(());
    };
    let Some(&import) = world
        .imports_named(namespace, &name)
        .iter()
        .find(|(imported, _)| *imported == arity)
    else {
        return Ok(());
    };
    entries.keystore(builder, META_IMPORTS_KEY, import_list(world, builder, &[import]));
    entries.keystore(builder, META_CONTEXT_KEY, builder.atom(context.as_str()));
    Ok(())
}

/// The name and arity `name/arity` captures, when `operand` is that and the
/// name is a bare one.
fn captured_name_and_arity(
    operand: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<(String, usize)>, QuotedSourceError> {
    let Some(slash) = operand.ast_node(sources)? else {
        return Ok(None);
    };
    if slash.head.root().value_kind() != ValueKind::ATOM || slash.head.atom_name()? != "/" || !slash.tail.is_list_like()
    {
        return Ok(None);
    }
    let Some((target, arity)) = slash.tail.list_pair()? else {
        return Ok(None);
    };
    let Some(target) = target.ast_node(sources)? else {
        return Ok(None);
    };
    if target.head.root().value_kind() != ValueKind::ATOM
        || target.tail.is_list_like()
        || arity.root().value_kind() != ValueKind::INT
    {
        return Ok(None);
    }
    let Ok(arity) = usize::try_from(arity.int_value()?) else {
        return Ok(None);
    };
    Ok(Some((target.head.atom_name()?.to_string(), arity)))
}

/// A variable's tail is its context: the quote's, where the source wrote none.
fn context_tail(builder: &QuotedSourceBuilder, context: &AtomName, node: &QuotedAstNode) -> Stored {
    let written_none =
        node.tail.root().value_kind() == ValueKind::ATOM && node.tail.atom_name().is_ok_and(|name| name == "nil");
    if written_none {
        builder.atom(context.as_str())
    } else {
        node.tail.root()
    }
}

/// `[{arity, module}, ...]`, the modules as the atoms they are in value
/// position.
fn import_list(world: &World, builder: &QuotedSourceBuilder, imports: &[(usize, ModuleId)]) -> Stored {
    let pairs = imports
        .iter()
        .map(|&(arity, module)| {
            let name = world.module_name(module).expect("an imported module is a named module");
            builder.tuple(&[builder.int(arity as i64), builder.atom(&name.atom_name())])
        })
        .collect::<Vec<_>>();
    builder.list(&pairs)
}

/// A node's metadata entries, for the `Keyword` edits `quote` makes.
struct MetaEntries {
    original: Stored,
    entries: Vec<(String, Stored, Stored)>,
    edited: bool,
}

impl MetaEntries {
    fn of(meta: &QuotedSourceCursor) -> Result<Self, QuotedSourceError> {
        Ok(Self {
            original: meta.root(),
            entries: meta
                .meta_entries()?
                .into_iter()
                .map(|(key, value)| Ok((key.atom_name()?.to_string(), key.root(), value.root())))
                .collect::<Result<_, QuotedSourceError>>()?,
            edited: false,
        })
    }

    fn has(&self, key: &str) -> bool {
        self.entries.iter().any(|(name, ..)| name == key)
    }

    /// `Keyword.keystore`: `value` replaces the first `key` entry where it
    /// stands, and is added at the end when there is none.
    fn keystore(&mut self, builder: &QuotedSourceBuilder, key: &str, value: Stored) {
        self.edited = true;
        match self.entries.iter_mut().find(|(name, ..)| name == key) {
            Some(entry) => entry.2 = value,
            None => self.entries.push((key.to_string(), builder.atom(key), value)),
        }
    }

    /// The metadata as edited: the list it started as when nothing was.
    fn build(&self, builder: &QuotedSourceBuilder) -> Stored {
        if !self.edited {
            return self.original;
        }
        let entries: Vec<_> = self.entries.iter().map(|(_, key, value)| (*key, *value)).collect();
        builder.keyword_list(&entries)
    }
}
