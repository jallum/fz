use super::namespace::ImportOf;
use super::{BindingId, FunctionMap, ModuleId, ModuleMap, NamespaceStore, NamespaceSymbol, QuotedSourceRoot, TypeName};

#[test]
fn compiler2_namespace_type_binding_coexists_with_a_value_of_the_same_name() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();

    let module = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Range").unwrap());
    let type_t = TypeName {
        module,
        name: "t".to_string(),
        arity: 0,
    };
    let value_t = functions.reference(module, None, "t", 0);

    // Reserve the type first (deepest), then bind a value of the same name on
    // top — exactly as `define_scope` does, so values shadow types.
    let with_type = namespaces.bind(BindingId::END, "t", NamespaceSymbol::Type(type_t.clone()));
    let head = namespaces.bind(with_type, "t", NamespaceSymbol::Function(value_t));

    assert_eq!(
        namespaces.lookup(head, "t"),
        Some(&NamespaceSymbol::Function(value_t)),
        "an unfiltered lookup resolves the value, never the shadowed type",
    );
    assert_eq!(
        namespaces.lookup_matching(head, "t", |symbol| matches!(symbol, NamespaceSymbol::Type(_))),
        Some(&NamespaceSymbol::Type(type_t)),
        "a type-position lookup finds the type even when a value of the same name shadows it",
    );
}

#[test]
fn compiler2_namespace_store_shadows_and_restores_by_head() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();

    let kernel = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Kernel").unwrap());
    let _ = modules.define(kernel, BindingId::END, crate::compiler2::ModuleInterface::default());
    let dbg_fn = functions.reference(kernel, None, "dbg", 1);
    let plus_fn = functions.reference(kernel, None, "+", 2);

    let prelude = namespaces.bind(BindingId::END, "dbg", NamespaceSymbol::Function(dbg_fn));
    namespaces.set_prelude_head(prelude);

    let savepoint = namespaces.prelude_head();
    let head = namespaces.bind(savepoint, "dbg", NamespaceSymbol::Function(plus_fn));
    let head = namespaces.bind(head, "Kernel", NamespaceSymbol::Module(kernel));

    assert_eq!(
        namespaces.lookup(head, "dbg"),
        Some(&NamespaceSymbol::Function(plus_fn)),
        "first match should win within the current head"
    );
    assert_eq!(
        namespaces.lookup(head, "Kernel"),
        Some(&NamespaceSymbol::Module(kernel)),
        "new bindings should resolve immediately"
    );

    let restored = namespaces.restore(savepoint);
    assert_eq!(
        namespaces.lookup(restored, "dbg"),
        Some(&NamespaceSymbol::Function(dbg_fn)),
        "restoring the savepoint should drop shadowing bindings"
    );
    assert_eq!(
        namespaces.lookup(restored, "Kernel"),
        None,
        "restoring the savepoint should hide bindings added after it"
    );
}

#[test]
fn compiler2_namespace_store_reuses_identical_binding_chains() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();

    let kernel = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Kernel").unwrap());
    let _ = modules.define(kernel, BindingId::END, crate::compiler2::ModuleInterface::default());
    let dbg_fn = functions.reference(kernel, None, "dbg", 1);

    let first = namespaces.bind(BindingId::END, "dbg", NamespaceSymbol::Function(dbg_fn));
    let second = namespaces.bind(BindingId::END, "dbg", NamespaceSymbol::Function(dbg_fn));
    assert_eq!(
        first, second,
        "rebinding the same immutable namespace edge should reuse its existing binding id",
    );

    let first_chain = namespaces.bind(first, "Kernel", NamespaceSymbol::Module(kernel));
    let second_chain = namespaces.bind(second, "Kernel", NamespaceSymbol::Module(kernel));
    assert_eq!(
        first_chain, second_chain,
        "replaying the same namespace chain should stabilize on the same head id",
    );
}

#[test]
fn compiler2_namespace_required_macro_is_invisible_to_name_lookup() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();

    let module = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Helpers").unwrap());
    let twice = functions.reference(module, None, "twice", 1);
    let other = functions.reference(module, None, "thrice", 1);

    let bound = namespaces.bind(BindingId::END, "twice", NamespaceSymbol::Function(twice));
    let head = namespaces.bind_required_macro(bound, other);

    assert!(
        namespaces.is_required_macro(head, other),
        "a require makes its macro callable by qualified name from there on",
    );
    assert!(
        !namespaces.is_required_macro(bound, other),
        "the scope before the require does not see it",
    );
    assert!(
        !namespaces.is_required_macro(head, twice),
        "a require covers the macro it names, not its neighbours",
    );
    assert_eq!(
        namespaces.lookup(head, "twice"),
        Some(&NamespaceSymbol::Function(twice)),
        "a required macro binds no name, so lookups see the bindings beneath it",
    );
    assert!(
        !namespaces.any_symbol(
            head,
            |symbol| matches!(symbol, NamespaceSymbol::Function(f) if *f == other)
        ),
        "a required macro is not an imported symbol",
    );
}

fn quoted_value(text: &str) -> super::QuotedSourceRoot {
    let telemetry = crate::telemetry::ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("value.fz"), text);
    crate::compiler2::parse_quoted_program(&sources, version, &telemetry).expect("quoted parse should succeed")
}

#[test]
fn compiler2_namespace_splice_is_bound_by_what_its_value_says() {
    // A module attribute's value is computed again each time its module is
    // walked, into a new heap. The namespace a definition records must be the
    // same one each time, or the definition never settles.
    let mut namespaces = NamespaceStore::new();
    let first = namespaces.bind(
        BindingId::END,
        "@size",
        NamespaceSymbol::Splice(quoted_value("[1, {:a, 2}]")),
    );
    let rebuilt = namespaces.bind(
        BindingId::END,
        "@size",
        NamespaceSymbol::Splice(quoted_value("[1, {:a, 2}]")),
    );
    let other = namespaces.bind(
        BindingId::END,
        "@size",
        NamespaceSymbol::Splice(quoted_value("[1, {:a, 3}]")),
    );

    assert_eq!(
        first, rebuilt,
        "a splice whose value says the same thing binds the same namespace"
    );
    assert_ne!(
        first, other,
        "a splice whose value differs binds a namespace of its own"
    );
}

/// A scope that imports `a/1`, `b/1` and `b/2` from `L`, binds its own `b`,
/// and imports another module's `b/1`.
struct ImportedScope {
    namespaces: NamespaceStore,
    l: ModuleId,
    a: NamespaceSymbol,
    b1: NamespaceSymbol,
    b2: NamespaceSymbol,
    own_b: NamespaceSymbol,
    other_b: NamespaceSymbol,
    head: BindingId,
}

fn imported_scope() -> ImportedScope {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let name = |text| crate::modules::identity::ModuleName::parse_dotted(text).unwrap();
    let l = modules.reference(name("L"));
    let other = modules.reference(name("Other"));
    let own = modules.reference(name("M"));
    let a = NamespaceSymbol::Function(functions.reference(l, None, "a", 1));
    let b1 = NamespaceSymbol::Function(functions.reference(l, None, "b", 1));
    let b2 = NamespaceSymbol::Function(functions.reference(l, None, "b", 2));
    let own_b = NamespaceSymbol::Function(functions.reference(own, None, "b", 1));
    let other_b = NamespaceSymbol::Function(functions.reference(other, None, "b", 1));

    let head = namespaces.bind(BindingId::END, "b", own_b.clone());
    let head = namespaces.bind_import(head, "b", other_b.clone(), other, 1);
    let head = namespaces.bind_import(head, "a", a.clone(), l, 1);
    let head = namespaces.bind_import(head, "b", b1.clone(), l, 1);
    let head = namespaces.bind_import(head, "b", b2.clone(), l, 2);
    ImportedScope {
        namespaces,
        l,
        a,
        b1,
        b2,
        own_b,
        other_b,
        head,
    }
}

fn live_symbols(namespaces: &NamespaceStore, head: BindingId) -> Vec<NamespaceSymbol> {
    namespaces.named(head).map(|(_, symbol)| symbol.clone()).collect()
}

#[test]
fn compiler2_namespace_import_exception_hides_only_the_binding_its_module_imported_at_that_arity() {
    let mut scope = imported_scope();
    let excepted = scope.namespaces.bind_import_exception(scope.head, scope.l, "b", 1);

    assert_eq!(
        live_symbols(&scope.namespaces, excepted),
        vec![
            scope.b2.clone(),
            scope.a.clone(),
            scope.other_b.clone(),
            scope.own_b.clone()
        ],
        "leaving b/1 out of the import of L hides L's b/1 and nothing else: not L's b/2, not \
         another module's b/1, not the scope's own b",
    );
    assert_eq!(
        live_symbols(&scope.namespaces, scope.head).len(),
        5,
        "the scope before the exception still sees every binding",
    );
}

#[test]
fn compiler2_namespace_import_exceptions_add_up_until_the_module_is_imported_again() {
    let mut scope = imported_scope();
    let without_b1 = scope.namespaces.bind_import_exception(scope.head, scope.l, "b", 1);
    let without_a = scope.namespaces.bind_import_exception(without_b1, scope.l, "a", 1);
    assert_eq!(
        live_symbols(&scope.namespaces, without_a),
        vec![scope.b2.clone(), scope.other_b.clone(), scope.own_b.clone()],
        "a second exception leaves its name out as well as the first one's",
    );

    let replaced = scope.namespaces.replace_imports_of(without_a, scope.l);
    let again = scope
        .namespaces
        .bind_import(replaced, "b", scope.b1.clone(), scope.l, 1);
    assert_eq!(
        live_symbols(&scope.namespaces, again),
        vec![scope.b1.clone(), scope.other_b.clone(), scope.own_b.clone()],
        "an import that replaces the module's bindings ends the earlier exceptions, so the b/1 \
         it binds is live",
    );
}

#[test]
fn compiler2_namespace_imports_a_module_while_one_of_its_imported_bindings_is_live() {
    let mut scope = imported_scope();
    assert!(scope.namespaces.imports(scope.head, scope.l));
    assert!(
        !scope.namespaces.imports(BindingId::END, scope.l),
        "a scope with no binding from the module does not import it",
    );

    let mut head = scope.head;
    for (name, arity) in [("a", 1), ("b", 1)] {
        head = scope.namespaces.bind_import_exception(head, scope.l, name, arity);
    }
    assert!(
        scope.namespaces.imports(head, scope.l),
        "b/2 is still imported from the module",
    );
    let nothing_left = scope.namespaces.bind_import_exception(head, scope.l, "b", 2);
    assert!(
        !scope.namespaces.imports(nothing_left, scope.l),
        "with every imported name left out, the scope imports nothing from the module",
    );
}

/// What one pass over the scope at `head` says of `module`'s import of `max`.
fn import_of_max(namespaces: &NamespaceStore, head: BindingId, module: ModuleId) -> ImportOf {
    namespaces.bindings_of(head, "max", module, |_| {})
}

#[test]
fn compiler2_namespace_import_exception_lasts_until_the_module_is_imported_again() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let kernel = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Kernel").unwrap());
    let other = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Other").unwrap());
    let min = functions.reference(kernel, None, "min", 2);

    let excepting = namespaces.bind_import_exception(BindingId::END, kernel, "max", 2);
    let excepting = namespaces.bind_import(excepting, "min", NamespaceSymbol::Function(min), kernel, 2);
    assert!(!import_of_max(&namespaces, excepting, kernel).brings_in(2));
    assert!(
        import_of_max(&namespaces, excepting, kernel).brings_in(3),
        "an exception names one arity"
    );
    assert!(
        !import_of_max(&namespaces, excepting, other).brings_in(2),
        "a module the scope does not import brings nothing in"
    );
    assert_eq!(namespaces.lookup(excepting, "max"), None, "an exception binds no name");

    let again = namespaces.replace_imports_of(excepting, kernel);
    assert!(
        !import_of_max(&namespaces, again, kernel).brings_in(2),
        "the import that excepted is replaced, and nothing is imported in its place yet"
    );
    let again = namespaces.bind_import(again, "min", NamespaceSymbol::Function(min), kernel, 2);
    assert!(
        import_of_max(&namespaces, again, kernel).brings_in(2),
        "importing the module again brings back what the replaced import left out"
    );
}

#[test]
fn compiler2_namespace_one_pass_shows_a_names_live_bindings_and_answers_for_an_importer() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let kernel = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Kernel").unwrap());
    let own = modules.reference(crate::modules::identity::ModuleName::parse_dotted("M").unwrap());
    let kernel_max = functions.reference(kernel, None, "max", 2);
    let kernel_min = functions.reference(kernel, None, "min", 2);
    let own_max = functions.reference(own, None, "max", 2);

    let prelude = namespaces.bind_import(BindingId::END, "max", NamespaceSymbol::Function(kernel_max), kernel, 2);
    let replaced = namespaces.replace_imports_of(prelude, kernel);
    let excepting = namespaces.bind_import_exception(replaced, kernel, "max", 2);
    let excepting = namespaces.bind_import(excepting, "min", NamespaceSymbol::Function(kernel_min), kernel, 2);
    let head = namespaces.bind(excepting, "max", NamespaceSymbol::Function(own_max));

    let mut shown = Vec::new();
    let import = namespaces.bindings_of(head, "max", kernel, |met| {
        shown.push((met.symbol.clone(), met.imported_from))
    });
    assert_eq!(
        shown,
        vec![(NamespaceSymbol::Function(own_max), None)],
        "the binding the replaced import made is not live, and another name's binding is not shown"
    );
    assert!(!import.brings_in(2), "the live import leaves max/2 out");
    assert!(import.brings_in(1), "and brings in every other arity");

    let mut before_replacement = Vec::new();
    let import = namespaces.bindings_of(prelude, "max", kernel, |met| {
        before_replacement.push((met.symbol.clone(), met.imported_from))
    });
    assert_eq!(
        before_replacement,
        vec![(NamespaceSymbol::Function(kernel_max), Some(kernel))]
    );
    assert!(import.brings_in(2));
}

#[test]
fn a_scope_without_definitions_keeps_what_was_imported_aliased_and_defined_outside_a_module() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let outer = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Outer").unwrap());
    let other = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Other").unwrap());
    let top_level = NamespaceSymbol::Function(functions.reference(ModuleId::GLOBAL, None, "top_level", 0));
    let imported = NamespaceSymbol::Function(functions.reference(other, None, "imported", 0));
    let own = NamespaceSymbol::Function(functions.reference(outer, None, "own", 0));

    let scope = namespaces.bind(BindingId::END, "top_level", top_level);
    let without_either = namespaces.bind_import(scope, "imported", imported.clone(), other, 0);
    let without_either = namespaces.bind(without_either, "Short", NamespaceSymbol::Module(other));

    let scope = namespaces.bind(scope, "own", own.clone());
    let scope = namespaces.bind_import(scope, "imported", imported, other, 0);
    let scope = namespaces.bind(scope, "@size", NamespaceSymbol::Splice(QuotedSourceRoot::empty()));
    let scope = namespaces.bind(scope, "Short", NamespaceSymbol::Module(other));

    assert_eq!(
        namespaces.without_definitions(scope, |symbol| *symbol == own),
        without_either,
        "the scope is the one in which the definition and the attribute were never written"
    );
    assert_eq!(
        namespaces.without_definitions(without_either, |symbol| *symbol == own),
        without_either,
        "a scope with nothing to leave out is itself"
    );
}

#[test]
fn unbinding_a_name_leaves_the_scope_as_if_it_had_never_been_bound() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let module = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Shape").unwrap());
    let size = NamespaceSymbol::Function(functions.reference(module, None, "size", 1));

    let start = namespaces.bind(BindingId::END, "Shape", NamespaceSymbol::Module(module));
    let documented = namespaces.bind(start, "@doc", NamespaceSymbol::Module(module));
    let named = namespaces.bind(documented, "size", size.clone());
    let undocumented = namespaces.bind(start, "size", size);

    assert_eq!(namespaces.unbind(documented, "@doc"), start);
    assert_eq!(
        namespaces.unbind(named, "@doc"),
        undocumented,
        "what was bound after the name stays bound"
    );
    assert_eq!(namespaces.unbind(start, "@doc"), start, "a name never bound");
}

#[test]
fn scopes_that_differ_only_in_attributes_are_told_from_those_that_bind_another_name() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let module = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Shape").unwrap());
    let size = NamespaceSymbol::Function(functions.reference(module, None, "size", 1));

    let start = namespaces.bind(BindingId::END, "Shape", NamespaceSymbol::Module(module));
    let documented = namespaces.bind(start, "@doc", NamespaceSymbol::Module(module));
    let named = namespaces.bind(start, "size", size.clone());
    let documented_and_named = namespaces.bind(documented, "size", size);

    assert!(namespaces.differ_only_in_attributes(start, start));
    assert!(namespaces.differ_only_in_attributes(start, documented));
    assert!(
        namespaces.differ_only_in_attributes(documented_and_named, named),
        "the attribute may stand below another name"
    );
    assert!(!namespaces.differ_only_in_attributes(start, named));
    assert!(!namespaces.differ_only_in_attributes(named, documented));
}

#[test]
fn an_alias_an_expansion_wrote_is_read_only_by_that_expansion() {
    let mut modules = ModuleMap::new();
    let mut namespaces = NamespaceStore::new();
    let name = |text: &str| crate::modules::identity::ModuleName::parse_dotted(text).unwrap();
    let (theirs, ours) = (modules.reference(name("Theirs")), modules.reference(name("Ours")));
    let expansion = crate::ast::VarCounter::Integer(1);
    let other = crate::ast::VarCounter::Integer(2);

    let caller = namespaces.bind(BindingId::END, "J", NamespaceSymbol::Module(theirs));
    assert_eq!(
        namespaces.quoted_alias(caller, "J", &expansion),
        None,
        "the caller's alias means nothing to a name the macro wrote"
    );

    let head = namespaces.bind_quoted_alias(caller, "J", expansion.clone(), ours);
    assert_eq!(namespaces.quoted_alias(head, "J", &expansion), Some(ours));
    assert_eq!(namespaces.quoted_alias(head, "J", &other), None);
    assert_eq!(
        namespaces.lookup(head, "J"),
        Some(&NamespaceSymbol::Module(theirs)),
        "and the record binds no name the caller wrote"
    );
}

#[test]
fn a_lookup_is_told_which_module_body_runs_the_code_that_asks() {
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();
    let mut namespaces = NamespaceStore::new();
    let module = modules.reference(crate::modules::identity::ModuleName::parse_dotted("M").unwrap());
    let other = modules.reference(crate::modules::identity::ModuleName::parse_dotted("Other").unwrap());
    let own = functions.reference(module, None, "f", 1);

    let scope = namespaces.bind(BindingId::END, "f", NamespaceSymbol::Function(own));
    let body = namespaces.in_body_of(scope, module);
    let asked_from = |head| {
        let mut seen = Vec::new();
        namespaces.bindings_of(head, "f", other, |met| seen.push((met.symbol.clone(), met.in_body_of)));
        seen
    };

    let bound = NamespaceSymbol::Function(own);
    assert_eq!(asked_from(body), vec![(bound.clone(), Some(module))]);
    assert_eq!(
        asked_from(scope),
        vec![(bound, None)],
        "the module's functions are written in the scope without the mark"
    );
}
