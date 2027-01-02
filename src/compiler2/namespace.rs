use super::identity::{FunctionId, ModuleId, TypeName};
use super::source::{Horizon, QuotedSourceRoot};
use crate::ast::VarCounter;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct BindingId(u32);

impl BindingId {
    pub const END: Self = Self(0);

    pub fn is_end(self) -> bool {
        self == Self::END
    }
}

pub type Namespace = BindingId;

/// The name a module's scope binds to the module itself, so `__MODULE__` in
/// a written module name (`%__MODULE__{}`, `__MODULE__.Inner.t()`) resolves as
/// any other first segment does.
pub const ENCLOSING_MODULE: &str = "__MODULE__";

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NamespaceSymbol {
    Module(ModuleId),
    Function(FunctionId),
    Macro(FunctionId),
    Callable(FunctionId),
    /// A type-position name bound to its identity. Resolution (fz-rh2.12.3)
    /// reads it; value/callable lookups filter it out, so a type and a value
    /// of the same name never collide.
    Type(TypeName),
    /// A name bound to a quoted AST snippet, spliced in place when the name is
    /// referenced during macro expansion. The mechanism is generic: `__ENV__`
    /// and `__MODULE__` are bound this way just before a body is expanded.
    Splice(QuotedSourceRoot),
}

/// The import a binding came from: the module, and the arity the module
/// exports the name at.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Import {
    module: ModuleId,
    arity: usize,
}

/// Where a scope's binding of a callable name comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallableOrigin {
    /// A definition no `import` brought in.
    Local(FunctionId),
    /// The module an `import` took the name from.
    Imported(ModuleId),
}

/// What one pass over a scope says of one module's import of one name. An
/// import that replaces the module's bindings ends the exceptions before it,
/// so only the exceptions since the newest such import count.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct ImportOf {
    imported: bool,
    excepted_arities: Vec<usize>,
}

impl ImportOf {
    /// Whether the scope imports the module without leaving the name out at
    /// `arity`.
    pub(crate) fn brings_in(&self, arity: usize) -> bool {
        self.imported && !self.excepted_arities.contains(&arity)
    }
}

/// A binding of a callable name as a lookup meets it.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Met<'a> {
    pub(crate) symbol: &'a NamespaceSymbol,
    /// The module an `import` took the binding from.
    pub(crate) imported_from: Option<ModuleId>,
    /// The module whose body runs the code that looks the name up.
    pub(crate) in_body_of: Option<ModuleId>,
}

/// An entry of a scope that no later import of its module has replaced or
/// left out.
enum Live<'a> {
    InBodyOf(ModuleId),
    Bound(&'a str, &'a NamespaceSymbol, Option<ModuleId>),
    Excepted(ModuleId, &'a str, usize),
}

/// What a bare callable name and arity reach in a scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BareCallable {
    /// The binding resolution picks.
    pub(crate) reached: NamespaceSymbol,
    /// The module an `import` took `reached` from.
    pub(crate) imported_from: Option<ModuleId>,
    /// The other meaning the scope holds for the same name and arity.
    pub(crate) rival: Option<Rival>,
}

impl BareCallable {
    /// A callable no scope was walked for, so nothing rivals it.
    pub(crate) fn with_one_meaning(reached: NamespaceSymbol) -> Self {
        Self {
            reached,
            imported_from: None,
            rival: None,
        }
    }
}

/// A second meaning of a bare name and arity: a module's own function on one
/// side, an import from another module on the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rival {
    /// Resolution picked a module's own function, and this module's import
    /// names it too.
    ImportFrom(ModuleId),
    /// Resolution picked an import, and the scope holds this function of a
    /// module too.
    LocalDefinition(FunctionId),
}

/// What one link of a scope's binding chain says.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Entry {
    /// A name bound to a symbol; every name lookup reads these. `imported_from`
    /// names the import that brought the binding in.
    Named {
        name: String,
        symbol: NamespaceSymbol,
        imported_from: Option<Import>,
    },
    /// Every binding an earlier `import` of this module made is gone from
    /// here back: importing a module again replaces what the first import
    /// brought in.
    ImportsReplaced(ModuleId),
    /// An `import` of `module` left `name/arity` out: its `except:` names it.
    /// A binding an earlier import of `module` made for that name and arity
    /// is gone from here on.
    ImportExcepted {
        module: ModuleId,
        name: String,
        arity: usize,
    },
    /// An `alias` a macro expansion wrote. Names the same expansion wrote read
    /// it, whatever the scope around them binds; no other name does.
    QuotedAlias {
        name: String,
        expansion: VarCounter,
        module: ModuleId,
    },
    /// The code that looks names up from here on is run by the body of this
    /// module, whose own definitions do not exist yet.
    InBodyOf(ModuleId),
    /// A macro `require` made callable by its qualified name. It binds no
    /// name, so no lookup by name can meet it.
    RequiredMacro(FunctionId),
    /// A `require` of a module, whether or not it has macros. It binds no
    /// name, so no lookup by name can meet it.
    RequiredModule(ModuleId),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Binding {
    entry: Entry,
    prev: Namespace,
}

#[derive(Debug, Default)]
pub struct NamespaceStore {
    bindings: Vec<Binding>,
    by_binding: crate::fast_hash::HashMap<Binding, Namespace>,
    /// The splice bindings made on each head under each name. A splice is
    /// bound by what its value says, not where its value was built, so a value
    /// built again binds the namespace it bound before.
    splices: crate::fast_hash::HashMap<(Namespace, String), Vec<Namespace>>,
    prelude_head: Namespace,
}

impl NamespaceStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn bind(&mut self, head: Namespace, name: impl Into<String>, symbol: NamespaceSymbol) -> Namespace {
        let name = name.into();
        let NamespaceSymbol::Splice(value) = &symbol else {
            return self.push(
                head,
                Entry::Named {
                    name,
                    symbol,
                    imported_from: None,
                },
            );
        };
        if let Some(bound) = self.equal_splice(head, &name, value) {
            return bound;
        }
        let key = (head, name.clone());
        let bound = self.push(
            head,
            Entry::Named {
                name,
                symbol,
                imported_from: None,
            },
        );
        self.splices.entry(key).or_default().push(bound);
        bound
    }

    fn equal_splice(&self, head: Namespace, name: &str, value: &QuotedSourceRoot) -> Option<Namespace> {
        let candidates = self.splices.get(&(head, name.to_string()))?;
        candidates.iter().copied().find(|&candidate| {
            matches!(
                &self.bindings[candidate.0 as usize - 1].entry,
                Entry::Named { symbol: NamespaceSymbol::Splice(bound), .. } if bound.semantically_eq(value, Horizon::Full)
            )
        })
    }

    /// Binds `name` to a callable `import` took from `module`, which exports
    /// it at `arity`.
    pub fn bind_import(
        &mut self,
        head: Namespace,
        name: impl Into<String>,
        symbol: NamespaceSymbol,
        module: ModuleId,
        arity: usize,
    ) -> Namespace {
        self.push(
            head,
            Entry::Named {
                name: name.into(),
                symbol,
                imported_from: Some(Import { module, arity }),
            },
        )
    }

    /// `head`, with every binding an earlier import of `module` made retired
    /// when there is one, so the import about to be bound replaces it.
    pub fn replace_imports_of(&mut self, head: Namespace, module: ModuleId) -> Namespace {
        let imported = self.entries(head).any(|entry| match entry {
            Entry::Named {
                imported_from: Some(Import { module: from, .. }),
                ..
            }
            | Entry::ImportExcepted { module: from, .. } => *from == module,
            _ => false,
        });
        if imported {
            self.push(head, Entry::ImportsReplaced(module))
        } else {
            head
        }
    }

    /// Records that the import of `module` being bound leaves `name/arity` out.
    pub fn bind_import_exception(
        &mut self,
        head: Namespace,
        module: ModuleId,
        name: impl Into<String>,
        arity: usize,
    ) -> Namespace {
        self.push(
            head,
            Entry::ImportExcepted {
                module,
                name: name.into(),
                arity,
            },
        )
    }

    /// Whether the chain from `head` holds a live binding an import of
    /// `module` made.
    pub fn imports(&self, head: Namespace, module: ModuleId) -> bool {
        self.named_origins(head).any(|(_, _, from)| from == Some(module))
    }

    /// Records that `macro_function` may be called by its qualified name from
    /// `head` on.
    pub fn bind_required_macro(&mut self, head: Namespace, macro_function: FunctionId) -> Namespace {
        self.push(head, Entry::RequiredMacro(macro_function))
    }

    /// Records that `module` was `require`d from `head` on.
    pub fn bind_required_module(&mut self, head: Namespace, module: ModuleId) -> Namespace {
        self.push(head, Entry::RequiredModule(module))
    }

    /// Records the `alias` of `module` as `name` that `expansion` wrote.
    pub fn bind_quoted_alias(
        &mut self,
        head: Namespace,
        name: impl Into<String>,
        expansion: VarCounter,
        module: ModuleId,
    ) -> Namespace {
        self.push(
            head,
            Entry::QuotedAlias {
                name: name.into(),
                expansion,
                module,
            },
        )
    }

    /// The scope of code the body of `module` runs at `head`.
    pub fn in_body_of(&mut self, head: Namespace, module: ModuleId) -> Namespace {
        self.push(head, Entry::InBodyOf(module))
    }

    /// The module the nearest alias `expansion` wrote gives `name`.
    pub fn quoted_alias(&self, head: Namespace, name: &str, expansion: &VarCounter) -> Option<ModuleId> {
        self.entries(head).find_map(|entry| match entry {
            Entry::QuotedAlias {
                name: bound,
                expansion: by,
                module,
            } if bound == name && by == expansion => Some(*module),
            _ => None,
        })
    }

    fn push(&mut self, head: Namespace, entry: Entry) -> Namespace {
        let binding = Binding { entry, prev: head };
        if let Some(&id) = self.by_binding.get(&binding) {
            return id;
        }
        let id = BindingId(self.bindings.len() as u32 + 1);
        self.bindings.push(binding.clone());
        self.by_binding.insert(binding, id);
        id
    }

    /// The chain's entries from `head` back to its start, newest first.
    fn entries(&self, head: Namespace) -> impl Iterator<Item = &Entry> {
        std::iter::successors((!head.is_end()).then_some(head), |&link| {
            let prev = self.bindings[link.0 as usize - 1].prev;
            (!prev.is_end()).then_some(prev)
        })
        .map(|link| &self.bindings[link.0 as usize - 1].entry)
    }

    /// The modules `require`d in the chain from `head`, newest first.
    pub fn required_modules(&self, head: Namespace) -> impl Iterator<Item = ModuleId> {
        self.entries(head).filter_map(|entry| match entry {
            Entry::RequiredModule(module) => Some(*module),
            Entry::Named { .. }
            | Entry::QuotedAlias { .. }
            | Entry::InBodyOf(_)
            | Entry::RequiredMacro(_)
            | Entry::ImportsReplaced(_)
            | Entry::ImportExcepted { .. } => None,
        })
    }

    /// The chain's live named bindings from `head`, newest first: the ones a
    /// later import of the same module has neither replaced nor left out.
    pub fn named(&self, head: Namespace) -> impl Iterator<Item = (&str, &NamespaceSymbol)> {
        self.named_origins(head).map(|(name, symbol, _)| (name, symbol))
    }

    /// The chain's live entries from `head`, newest first: the named bindings
    /// a later import of the same module has neither replaced nor left out,
    /// and the names its imports left out that no later import replaced.
    fn live(&self, head: Namespace) -> impl Iterator<Item = Live<'_>> {
        let mut replaced: Vec<ModuleId> = Vec::new();
        let mut excepted: Vec<(ModuleId, &str, usize)> = Vec::new();
        self.entries(head).filter_map(move |entry| match entry {
            Entry::Named {
                name,
                symbol,
                imported_from,
            } => match imported_from {
                Some(import)
                    if replaced.contains(&import.module)
                        || excepted.contains(&(import.module, name.as_str(), import.arity)) =>
                {
                    None
                }
                _ => Some(Live::Bound(name, symbol, imported_from.map(|import| import.module))),
            },
            Entry::ImportExcepted { module, name, arity } => {
                if replaced.contains(module) {
                    return None;
                }
                excepted.push((*module, name, *arity));
                Some(Live::Excepted(*module, name, *arity))
            }
            Entry::ImportsReplaced(module) => {
                replaced.push(*module);
                None
            }
            Entry::InBodyOf(module) => Some(Live::InBodyOf(*module)),
            Entry::QuotedAlias { .. } | Entry::RequiredMacro(_) | Entry::RequiredModule(_) => None,
        })
    }

    /// `named`, with the module an `import` took each binding from.
    pub fn named_origins(&self, head: Namespace) -> impl Iterator<Item = (&str, &NamespaceSymbol, Option<ModuleId>)> {
        self.live(head).filter_map(|entry| match entry {
            Live::Bound(name, symbol, imported_from) => Some((name, symbol, imported_from)),
            Live::Excepted(..) | Live::InBodyOf(_) => None,
        })
    }

    /// Shows `each` every live binding of `name` in the chain from `head`,
    /// newest first, and answers in the same pass what the scope's import of
    /// `importer` does with `name`.
    pub(crate) fn bindings_of<'a>(
        &'a self,
        head: Namespace,
        name: &str,
        importer: ModuleId,
        mut each: impl FnMut(Met<'a>),
    ) -> ImportOf {
        let mut import = ImportOf::default();
        let mut in_body_of = None;
        for entry in self.live(head) {
            match entry {
                Live::Bound(bound, symbol, imported_from) => {
                    import.imported |= imported_from == Some(importer);
                    if bound == name {
                        each(Met {
                            symbol,
                            imported_from,
                            in_body_of,
                        });
                    }
                }
                Live::Excepted(module, excepted, arity) if module == importer => {
                    import.imported = true;
                    if excepted == name {
                        import.excepted_arities.push(arity);
                    }
                }
                Live::Excepted(..) => {}
                Live::InBodyOf(module) => in_body_of = in_body_of.or(Some(module)),
            }
        }
        import
    }

    pub fn lookup(&self, head: Namespace, name: &str) -> Option<&NamespaceSymbol> {
        self.named(head)
            .find_map(|(bound, symbol)| (bound == name).then_some(symbol))
    }

    /// The value last set for the attribute bound as `name`.
    pub(crate) fn lookup_attribute(&self, head: Namespace, name: &str) -> Option<&QuotedSourceRoot> {
        self.named(head).find_map(|(bound, symbol)| match symbol {
            NamespaceSymbol::Splice(value) if bound == name => Some(value),
            _ => None,
        })
    }

    /// `head` as it would be had the nearest `name` never been bound.
    pub(crate) fn unbind(&mut self, head: Namespace, name: &str) -> Namespace {
        let mut above = Vec::new();
        let mut link = head;
        while !link.is_end() {
            let binding = self.binding(link).clone();
            link = binding.prev;
            if matches!(&binding.entry, Entry::Named { name: bound, .. } if bound == name) {
                return above
                    .into_iter()
                    .rev()
                    .fold(link, |head, entry| self.rebind(head, entry));
            }
            above.push(binding.entry);
        }
        head
    }

    /// `head` without what a module keeps to itself: its attributes, and each
    /// name it defines, which `is_a_modules` tells from one defined outside any
    /// module. What an `import` brought in stays.
    pub(crate) fn without_definitions(
        &mut self,
        head: Namespace,
        is_a_modules: impl Fn(&NamespaceSymbol) -> bool,
    ) -> Namespace {
        let is_kept = |entry: &Entry| match entry {
            Entry::Named {
                name,
                symbol,
                imported_from: None,
            } => !name.starts_with('@') && !is_a_modules(symbol),
            _ => true,
        };
        let mut read = Vec::new();
        let mut left_out = None;
        let mut link = head;
        while !link.is_end() {
            let binding = self.binding(link);
            link = binding.prev;
            if is_kept(&binding.entry) {
                read.push(binding.entry.clone());
            } else {
                left_out = Some((link, read.len()));
            }
        }
        let Some((below, above)) = left_out else {
            return head;
        };
        read.truncate(above);
        read.into_iter()
            .rev()
            .fold(below, |head, entry| self.rebind(head, entry))
    }

    fn rebind(&mut self, head: Namespace, entry: Entry) -> Namespace {
        match entry {
            Entry::Named {
                name,
                symbol: symbol @ NamespaceSymbol::Splice(_),
                imported_from: None,
            } => self.bind(head, name, symbol),
            entry => self.push(head, entry),
        }
    }

    /// Whether `left` and `right` hold the same entries once the module
    /// attributes of both are left out, so that every other name means the
    /// same in each.
    pub(crate) fn differ_only_in_attributes(&self, left: Namespace, right: Namespace) -> bool {
        let (mut left, mut right) = (left, right);
        loop {
            if left == right {
                return true;
            }
            left = self.past_attributes(left);
            right = self.past_attributes(right);
            if left == right {
                return true;
            }
            if left.is_end() || right.is_end() {
                return false;
            }
            let (left_binding, right_binding) = (self.binding(left), self.binding(right));
            if left_binding.entry != right_binding.entry {
                return false;
            }
            (left, right) = (left_binding.prev, right_binding.prev);
        }
    }

    /// `head`, or the nearest link back from it that binds no attribute.
    fn past_attributes(&self, mut head: Namespace) -> Namespace {
        while !head.is_end() {
            let binding = self.binding(head);
            if !matches!(&binding.entry, Entry::Named { name, .. } if name.starts_with('@')) {
                break;
            }
            head = binding.prev;
        }
        head
    }

    fn binding(&self, link: Namespace) -> &Binding {
        &self.bindings[link.0 as usize - 1]
    }

    /// Whether `require` made `macro_function` callable by its qualified name
    /// in the chain from `head`.
    pub fn is_required_macro(&self, head: Namespace, macro_function: FunctionId) -> bool {
        self.entries(head)
            .any(|entry| matches!(entry, Entry::RequiredMacro(required) if *required == macro_function))
    }

    /// Whether any named binding in the chain from `head` carries a symbol
    /// `predicate` accepts.
    pub fn any_symbol(&self, head: Namespace, mut predicate: impl FnMut(&NamespaceSymbol) -> bool) -> bool {
        self.named(head).any(|(_, symbol)| predicate(symbol))
    }

    pub fn lookup_matching(
        &self,
        head: Namespace,
        name: &str,
        mut predicate: impl FnMut(&NamespaceSymbol) -> bool,
    ) -> Option<&NamespaceSymbol> {
        self.named(head)
            .find_map(|(bound, symbol)| (bound == name && predicate(symbol)).then_some(symbol))
    }

    /// The binding of `name` that `score` ranks highest, the newest among
    /// equals, and what the scope's import of `importer` does with `name`.
    /// `score` is shown every live binding of the name, newest first.
    pub(crate) fn lookup_best_matching<'a, T: Ord>(
        &'a self,
        head: Namespace,
        name: &str,
        importer: ModuleId,
        mut score: impl FnMut(Met<'a>) -> Option<T>,
    ) -> (Option<Met<'a>>, ImportOf) {
        let mut best: Option<(T, Met<'a>)> = None;
        let import = self.bindings_of(head, name, importer, |met| {
            if let Some(candidate) = score(met)
                && best.as_ref().is_none_or(|(current, _)| candidate > *current)
            {
                best = Some((candidate, met));
            }
        });
        (best.map(|(_, met)| met), import)
    }

    pub fn restore(&self, savepoint: Namespace) -> Namespace {
        savepoint
    }

    pub fn prelude_head(&self) -> Namespace {
        self.prelude_head
    }

    pub fn set_prelude_head(&mut self, head: Namespace) {
        self.prelude_head = head;
    }
}
