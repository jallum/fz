use std::rc::Rc;

use super::super::identity::{ClauseScopes, DeclaredCallableKind};
use super::super::quoted_surface::ScopeSurface;
use super::super::{
    CodeMap, CodeState, FunctionBody, FunctionMap, FunctionSource, FunctionState, Horizon, ModuleId, ModuleMap,
    ModuleState, NamespaceStore, NamespaceSymbol, QuotedCodeSource, QuotedSourceRoot, parse_quoted_program,
};
use crate::ast::{Expr, FnClause, Spanned, TypeExprBody};
use crate::function_surface::FunctionSurface;
use crate::telemetry::ConfiguredTelemetry;

#[test]
fn module_identity_preserves_source_segment_boundaries() {
    use crate::modules::identity::ModuleName;
    let flat = ModuleName::from_segments(vec!["A.B".into()]);
    let nested = ModuleName::from_segments(vec!["A".into(), "B".into()]);
    assert_eq!(flat.dotted(), nested.dotted());
    let mut modules = ModuleMap::new();
    let left = modules.reference(flat.clone());
    let right = modules.reference(nested.clone());
    assert_ne!(
        left, right,
        "distinct source paths cannot collapse through display spelling"
    );
    assert_eq!(modules.name(left), Some(&flat));
    assert_eq!(modules.name(right), Some(&nested));
}

#[test]
fn function_denotation_is_retained_across_new_functions_and_generated_sites() {
    let mut functions = FunctionMap::new();
    let owner = functions.reference(ModuleId::GLOBAL, None, "make", 1);
    let first = functions.reference_generated(owner, ModuleId::GLOBAL, crate::ast::LambdaOccurrence::from_u32(2), 0);
    let second = functions.reference_generated(owner, ModuleId::GLOBAL, crate::ast::LambdaOccurrence::from_u32(3), 0);
    let retained = functions.shared_reference_for(first);
    assert!(std::ptr::eq(
        retained.lexical_owner(),
        functions.reference_for(owner).denotation.as_ref()
    ));
    let denotation = first.denotation();
    functions.reference(ModuleId::GLOBAL, None, "earlier_in_source_order", 0);
    assert_ne!(
        first, second,
        "different structural lambda sites are different denotations"
    );
    assert_eq!(
        first,
        functions.reference_generated(owner, ModuleId::GLOBAL, crate::ast::LambdaOccurrence::from_u32(2), 0)
    );
    assert_eq!(
        first.denotation(),
        denotation,
        "another package cannot rerank a live denotation"
    );
    assert!(std::sync::Arc::ptr_eq(
        &retained,
        &functions.shared_reference_for(first)
    ));
}

/// A function's typed origin carries module, name and NUMERIC arity, so two
/// references to `same` order 2 before 10 whichever was minted first. The
/// relation on types that reads this is the activation order; storage clause
/// order deliberately reads no origin at all, and
/// `types::types_test::normal_form_is_a_function_of_the_descriptor` holds both
/// halves of that split.
#[test]
fn callable_origin_orders_by_source_fields_and_numeric_arity_independent_of_mint_order() {
    for reverse in [false, true] {
        let mut world = super::super::World::new();
        let arities = if reverse { [10, 2] } else { [2, 10] };
        let ids = arities.map(|arity| world.reference_function(ModuleId::GLOBAL, "same", arity));
        let (two, ten) = if reverse { (ids[1], ids[0]) } else { (ids[0], ids[1]) };
        assert_eq!(
            world.function_ref(two).semantic_cmp(world.function_ref(ten)),
            std::cmp::Ordering::Less,
            "typed numeric arity must not inherit the lexical order of rendered /10 and /2"
        );
    }
}

fn quoted_source(source_name: &str, text: &str) -> QuotedSourceRoot {
    let tel = ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(source_name), text);
    parse_quoted_program(&sources, version, &tel).expect("quoted parse should succeed")
}

fn function_surface_with_int(name: &str, value: i64) -> FunctionSurface {
    FunctionSurface {
        name: name.to_string(),
        name_span: crate::source::Span::DUMMY,
        clauses: vec![FnClause {
            params: vec![],
            guard: None,
            body: Spanned::dummy(Expr::Int(value)),
            specs: Default::default(),
            declared_failure: None,
            span: crate::source::Span::DUMMY,
        }],
        is_macro: false,
        extern_abi: None,
        extern_param_tokens: vec![],
        extern_ret_tokens: TypeExprBody(vec![]),
        extern_constraints: vec![],
        extern_raises: None,
        extern_delivers: None,
        extern_borrows: false,
        extern_projects: None,
        extern_reads: None,
        variadic: false,
        specs: vec![],
        span: crate::source::Span::DUMMY,
    }
}

fn function_surface(name: &str) -> FunctionSurface {
    function_surface_with_int(name, 42)
}

fn empty_scope_surface() -> ScopeSurface {
    ScopeSurface {
        forms: Vec::new(),
        ungrouped: Vec::new(),
    }
}

#[test]
fn compiler2_identity_maps_promote_placeholders_and_preserve_reverse_lookup() {
    let mut code = CodeMap::new();
    let namespaces = NamespaceStore::new();
    let mut modules = ModuleMap::new();
    let mut functions = FunctionMap::new();

    let source_owner = code.define(Some("math.fz".to_string()), "def add(x, y), do: x + y\n".to_string());
    let namespace = namespaces.prelude_head();

    let math_ref = modules.reference(crate::modules::identity::ModuleName::from_segments(vec!["Math".into()]));
    let math_def = math_ref;
    let math_changed = modules.define(math_def, namespace, crate::compiler2::ModuleInterface::default());
    assert_eq!(
        math_ref, math_def,
        "module definition should fill the referenced placeholder"
    );
    assert!(math_changed, "first module define should be a change");
    let same_math_changed = modules.define(math_def, namespace, crate::compiler2::ModuleInterface::default());
    assert!(
        !same_math_changed,
        "replaying the same module definition should not signal a change"
    );
    assert_eq!(
        modules.name(math_def),
        Some(&crate::modules::identity::ModuleName::from_segments(vec![
            "Math".into()
        ]))
    );
    let module = modules.get(math_def);
    match module {
        ModuleState::Defined { base, interface, .. } => {
            assert_eq!(*base, namespaces.prelude_head());
            assert!(interface.callables().is_empty());
        }
        other => panic!("module should promote from placeholder to defined, got {other:?}"),
    }

    let scoped_ref = modules.reference(crate::modules::identity::ModuleName::from_segments(vec![
        "Scoped".into(),
    ]));
    let scoped_source = quoted_source("scoped.fz", "defmodule Scoped do\nend\n");
    let indexed_changed = modules.index_body(
        scoped_ref,
        source_owner,
        ModuleId::GLOBAL,
        scoped_source.clone(),
        crate::source::Span::DUMMY,
        empty_scope_surface(),
    );
    let same_indexed_changed = modules.index_body(
        scoped_ref,
        source_owner,
        ModuleId::GLOBAL,
        scoped_source,
        crate::source::Span::DUMMY,
        empty_scope_surface(),
    );
    assert!(indexed_changed, "first module index_body should be a change");
    assert!(
        !same_indexed_changed,
        "replaying the same module index should not signal a change"
    );
    let scoped_changed = modules.scope(scoped_ref, namespace);
    let same_scoped_changed = modules.scope(scoped_ref, namespace);
    assert!(scoped_changed, "first module scope should be a change");
    assert!(
        !same_scoped_changed,
        "replaying the same module scope should not signal a change"
    );

    let add_ref = functions.reference(math_def, None, "add", 2);
    let add_def = add_ref;
    let add_ast = function_surface("Math.add");
    let add_source = quoted_source("math.fz", "def add(x, y), do: 42\n");
    let add_changed = functions.define(
        add_def,
        FunctionSource {
            owner: source_owner,
            owner_module: math_def,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(add_source.clone()),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: math_def,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(x, y), do: 42\n")),
        },
        add_ast.clone(),
    );
    let same_add_changed = functions.define(
        add_def,
        FunctionSource {
            owner: source_owner,
            owner_module: math_def,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(add_source),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: math_def,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(x, y), do: 42\n")),
        },
        add_ast,
    );
    assert!(add_changed, "first function define should be a change");
    assert!(
        !same_add_changed,
        "replaying the same function definition should not signal a change"
    );
    assert_eq!(
        add_ref, add_def,
        "function definition should fill the referenced placeholder"
    );
    let add_ref_data = functions.reference_for(add_def);
    assert_eq!(add_ref_data.module, math_def);
    assert_eq!(add_ref_data.name(), "add");
    assert_eq!(add_ref_data.arity, 2);
    let generated = functions.reference_generated(add_def, math_def, crate::ast::LambdaOccurrence::from_u32(5), 1);
    let same_generated = functions.reference_generated(add_def, math_def, crate::ast::LambdaOccurrence::from_u32(5), 1);
    assert_eq!(
        generated, same_generated,
        "generated function identity should be stable per owner and source site"
    );
    let peer = functions.reference_generated(add_def, math_def, crate::ast::LambdaOccurrence::from_u32(6), 1);
    assert_ne!(generated, peer, "same-range structural peers are distinct occurrences");
    let generated_ref = functions.reference_for(generated);
    let super::super::identity::FunctionOrigin::Generated { owner, occurrence } = &generated_ref.origin else {
        panic!("generated callable has typed origin");
    };
    assert!(std::sync::Arc::ptr_eq(
        owner,
        &functions.reference_for(add_def).denotation
    ));
    assert_eq!(*occurrence, crate::ast::LambdaOccurrence::from_u32(5));
    let function = functions.get(add_def);
    match function {
        FunctionState::Defined { source, surface, .. } => {
            assert_eq!(source.owner, source_owner);
            assert_eq!(surface.name, "Math.add");
        }
        other => panic!("function should promote from placeholder to defined, got {other:?}"),
    }

    assert!(
        matches!(code.get(source_owner), CodeState::Pending { .. }),
        "new code should remain pending until indexing runs"
    );
    let code_source = quoted_source("math.fz", "def add(x, y), do: x + y\n");
    let indexed_code_changed = code.index(
        source_owner,
        QuotedCodeSource {
            quoted: code_source.clone(),
            surface: Rc::new(empty_scope_surface()),
        },
    );
    let same_indexed_code_changed = code.index(
        source_owner,
        QuotedCodeSource {
            quoted: code_source,
            surface: Rc::new(empty_scope_surface()),
        },
    );
    assert!(indexed_code_changed, "first code index should be a change");
    assert!(
        !same_indexed_code_changed,
        "replaying the same code index should not signal a change"
    );

    let mut namespaces = namespaces;
    let head = namespaces.bind(namespace, "add", NamespaceSymbol::Function(add_def));
    assert_eq!(
        namespaces.lookup(head, "add"),
        Some(&NamespaceSymbol::Function(add_def)),
        "namespace lookup should preserve grouped function bindings"
    );
}

#[test]
fn compiler2_code_index_revisions_ignore_quoted_heap_identity_when_semantics_match() {
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("math.fz".to_string()), "def add(x, y), do: x + y\n".to_string());

    let first = quoted_source("math.fz", "def add(x, y), do: x + y\n");
    let second = quoted_source("math.fz", "def add(x, y), do: x + y\n");
    assert_ne!(
        first.key(),
        second.key(),
        "fresh quoted parses should prove this test is exercising cross-heap equality rather than root reuse",
    );

    let first_changed = code.index(
        source_owner,
        QuotedCodeSource {
            quoted: first,
            surface: Rc::new(empty_scope_surface()),
        },
    );
    let second_changed = code.index(
        source_owner,
        QuotedCodeSource {
            quoted: second,
            surface: Rc::new(empty_scope_surface()),
        },
    );

    assert!(first_changed, "first index should be a change");
    assert!(
        !second_changed,
        "code indexing should key on semantic quoted-source equality, not transport identity",
    );
}

#[test]
fn compiler2_function_definition_revisions_track_semantic_content_not_transport() {
    let mut functions = FunctionMap::new();
    let mut code = CodeMap::new();
    let namespaces = NamespaceStore::new();
    let source_owner = code.define(Some("math.fz".to_string()), "def add(x, y), do: 42\n".to_string());
    let namespace = namespaces.prelude_head();
    let function = functions.reference(ModuleId::GLOBAL, None, "add", 2);
    let def_ast = function_surface("add");
    let first = quoted_source("math.fz", "def add(x, y), do: 42\n");
    let second = quoted_source("math.fz", "def add(x, y), do: 42\n");
    let third = quoted_source("math.fz", "def add(x, y), do: 43\n");
    assert_ne!(
        first.key(),
        second.key(),
        "fresh quoted parses should prove this test is exercising a replacement source root",
    );

    let first_changed = functions.define(
        function,
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(first),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(x, y), do: 42\n")),
        },
        def_ast.clone(),
    );
    let second_changed = functions.define(
        function,
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(second),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(x, y), do: 42\n")),
        },
        def_ast.clone(),
    );
    let third_changed = functions.define(
        function,
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(third),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(x, y), do: 43\n")),
        },
        def_ast,
    );

    assert!(first_changed, "first define should be a change");
    assert!(
        !second_changed,
        "re-defining with semantically identical source must not signal a change — transport identity is not content",
    );
    assert!(third_changed, "a real body change (42 -> 43) must signal a change",);
}

#[test]
fn re_indexing_a_module_from_the_same_source_keeps_its_stage() {
    let mut code = CodeMap::new();
    let namespaces = NamespaceStore::new();
    let mut modules = ModuleMap::new();
    let owner = code.define(Some("m.fz".to_string()), "defmodule M do\nend\n".to_string());
    let namespace = namespaces.prelude_head();
    let module = modules.reference(crate::modules::identity::ModuleName::from_segments(vec!["M".into()]));
    let source = quoted_source("m.fz", "defmodule M do\nend\n");
    modules.index_body(
        module,
        owner,
        ModuleId::GLOBAL,
        source,
        crate::source::Span::DUMMY,
        empty_scope_surface(),
    );
    modules.scope(module, namespace);
    modules.define(module, namespace, crate::compiler2::ModuleInterface::default());

    let same_source_changed = modules.index_body(
        module,
        owner,
        ModuleId::GLOBAL,
        quoted_source("m.fz", "defmodule M do\nend\n"),
        crate::source::Span::DUMMY,
        empty_scope_surface(),
    );
    assert!(
        !same_source_changed,
        "re-indexing a module from the same source is not a change"
    );
    assert!(
        matches!(modules.get(module), ModuleState::Defined { .. }),
        "a defined module stays defined when re-indexed from the same source, got {:?}",
        modules.get(module)
    );

    let other_owner = code.define(Some("other.fz".to_string()), "defmodule M do\nend\n".to_string());
    let other_source_changed = modules.index_body(
        module,
        other_owner,
        ModuleId::GLOBAL,
        quoted_source("other.fz", "defmodule M do\nend\n"),
        crate::source::Span::DUMMY,
        empty_scope_surface(),
    );
    assert!(
        other_source_changed,
        "a module indexed from a different source is a change"
    );
    assert!(
        matches!(modules.get(module), ModuleState::Indexed { .. }),
        "a different source resets the module to indexed, got {:?}",
        modules.get(module)
    );
}

#[test]
fn compiler2_re_noting_a_defined_function_preserves_the_defined_state() {
    let mut functions = FunctionMap::new();
    let mut code = CodeMap::new();
    let namespaces = NamespaceStore::new();
    let source_owner = code.define(Some("math.fz".to_string()), "def add(), do: 42\n".to_string());
    let namespace = namespaces.prelude_head();
    let function = functions.reference(ModuleId::GLOBAL, None, "add", 0);
    let surface = function_surface("add");
    let first = quoted_source("math.fz", "def add(), do: 42\n");
    let second = quoted_source("math.fz", "def add(), do: 42\n");

    let defined_changed = functions.define(
        function,
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(first),
        },
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(quoted_source("math.fz", "def add(), do: 42\n")),
        },
        surface.clone(),
    );
    assert!(defined_changed, "first define should be a change");

    let noted_changed = functions.note(
        function,
        FunctionSource {
            owner: source_owner,
            owner_module: ModuleId::GLOBAL,
            scopes: namespace.into(),
            capture_params: Vec::new(),
            variadic: false,
            type_predicate: None,
            body: FunctionBody::Declared(second),
        },
    );
    assert!(
        !noted_changed,
        "re-noting semantically identical source must not manufacture a change"
    );
    match functions.get(function) {
        FunctionState::Defined {
            source, surface: kept, ..
        } => {
            assert_eq!(
                kept.name, surface.name,
                "the richer defined surface should stay in place"
            );
            assert!(
                source
                    .declared_root()
                    .expect("a noted source is declared")
                    .semantically_eq(&quoted_source("math.fz", "def add(), do: 42\n"), Horizon::Full),
                "the noted source should still refresh to the incoming source content"
            );
        }
        other => panic!("re-noting a defined function must preserve the defined state, got {other:?}"),
    }
}

#[test]
fn compiler2_define_function_updates_a_re_noted_surface_when_expansion_changes() {
    let mut functions = FunctionMap::new();
    let mut code = CodeMap::new();
    let namespaces = NamespaceStore::new();
    let source_owner = code.define(Some("math.fz".to_string()), "def add(), do: 42\n".to_string());
    let namespace = namespaces.prelude_head();
    let function = functions.reference(ModuleId::GLOBAL, None, "add", 0);
    let first = quoted_source("math.fz", "def add(), do: 42\n");
    let second = quoted_source("math.fz", "def add(), do: 43\n");

    assert!(
        functions.define(
            function,
            FunctionSource {
                owner: source_owner,
                owner_module: ModuleId::GLOBAL,
                scopes: namespace.into(),
                capture_params: Vec::new(),
                variadic: false,
                type_predicate: None,
                body: FunctionBody::Declared(first.clone()),
            },
            FunctionSource {
                owner: source_owner,
                owner_module: ModuleId::GLOBAL,
                scopes: namespace.into(),
                capture_params: Vec::new(),
                variadic: false,
                type_predicate: None,
                body: FunctionBody::Declared(first),
            },
            function_surface_with_int("add", 42),
        ),
        "first define should be a change",
    );

    assert!(
        functions.note(
            function,
            FunctionSource {
                owner: source_owner,
                owner_module: ModuleId::GLOBAL,
                scopes: namespace.into(),
                capture_params: Vec::new(),
                variadic: false,
                type_predicate: None,
                body: FunctionBody::Declared(second.clone()),
            },
        ),
        "re-noting a changed raw source should invalidate the definition",
    );

    assert!(
        functions.define(
            function,
            FunctionSource {
                owner: source_owner,
                owner_module: ModuleId::GLOBAL,
                scopes: namespace.into(),
                capture_params: Vec::new(),
                variadic: false,
                type_predicate: None,
                body: FunctionBody::Declared(second.clone()),
            },
            FunctionSource {
                owner: source_owner,
                owner_module: ModuleId::GLOBAL,
                scopes: namespace.into(),
                capture_params: Vec::new(),
                variadic: false,
                type_predicate: None,
                body: FunctionBody::Declared(second),
            },
            function_surface_with_int("add", 43),
        ),
        "re-defining after a raw-source refresh must still notice the changed expanded definition",
    );

    match functions.get(function) {
        FunctionState::Defined { surface, .. } => {
            assert!(
                matches!(surface.clauses[0].body.node, Expr::Int(43)),
                "re-defining should replace the stale surface after a raw-source re-note"
            );
        }
        other => panic!("function should stay defined after redefine, got {other:?}"),
    }
}

#[test]
fn compiler2_activation_key_from_inputs_results_in_addressed_result_alpha_not_none() {
    // The activation arrow's result slot is the addressed result variable `r0`
    // ("return not yet known" — an unknown to be resolved), NEVER `none()` (⊥).
    // `none`, like `any`, must be EARNED from evidence, never used as a fallback
    // for an unknown; a not-yet-computed return is a distinct cell (a var), not
    // the empty type. (fz-f98.14.10.1, [[unknown-is-not-none]].)
    use super::super::ExecutableNeed;
    use super::super::identity::{ActivationKey, FunctionMap, ModuleId, RootEntry, RootKind, RootMap};
    use super::super::types::Types;

    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "main", 0);
    let mut roots = RootMap::new();
    let root = roots.define(RootEntry {
        function,
        input: vec![int],
        need: ExecutableNeed::Value,
        kind: RootKind::Runtime,
    });

    let key = ActivationKey::from_inputs(root, function, &[int], &mut types);

    let result = types
        .arrow_result(&key.arrow)
        .expect("the activation arrow has a result slot");
    let result_alpha = types.result_alpha();
    let none = types.none();
    assert_eq!(
        result, result_alpha,
        "from_inputs must address the result slot to r0 (the unknown result var)",
    );
    assert_ne!(
        result, none,
        "the not-yet-known result must NOT be none() — none, like any, must be earned, never a fallback",
    );
}

#[test]
fn compiler2_activation_key_input_reads_the_slot_the_input_vector_holds() {
    use super::super::ExecutableNeed;
    use super::super::identity::{ActivationKey, FunctionMap, ModuleId, RootEntry, RootKind, RootMap};
    use super::super::types::Types;

    let mut types = Types::new();
    let int = types.int();
    let float = types.float();
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "main", 0);
    let mut roots = RootMap::new();
    let root = roots.define(RootEntry {
        function,
        input: vec![int, float],
        need: ExecutableNeed::Value,
        kind: RootKind::Runtime,
    });

    let key = ActivationKey::from_inputs(root, function, &[int, float], &mut types);

    let row = key
        .type_inputs(&types)
        .expect("a key without a seat states a type at every slot");
    assert_eq!(row, vec![int, float]);
    assert_eq!(key.input_len(&types), row.len());
    for (slot, expected) in row.iter().enumerate() {
        assert_eq!(key.slot(&types, slot), super::super::identity::KeySlot::Type(*expected));
    }
}

/// A declared kind is what the source says now, not what it said first.
///
/// One key is declared many times over a compile — reserving a scope's forms,
/// publishing them, and rescoping all re-declare it — and an edit that turns a
/// `def` into a `defmacro` arrives as another declaration on the same key. A
/// kind kept from the first declaration would leave a reader calling a macro
/// body. A reference that no declaration has reached keeps no kind at all: only
/// its module's interface can settle that.
#[test]
fn a_declared_callable_kind_is_the_latest_declaration() {
    let mut functions = FunctionMap::new();
    let helper = functions.reference(ModuleId::GLOBAL, None, "helper", 1);
    let untouched = functions.reference(ModuleId::GLOBAL, None, "elsewhere", 1);
    assert_eq!(
        functions.declared_kind(helper),
        None,
        "a bare reference declares nothing"
    );

    functions.declare_kind(helper, DeclaredCallableKind::Function);
    assert_eq!(functions.declared_kind(helper), Some(DeclaredCallableKind::Function));
    functions.declare_kind(helper, DeclaredCallableKind::Function);
    assert_eq!(
        functions.declared_kind(helper),
        Some(DeclaredCallableKind::Function),
        "re-declaring the same kind is the ordinary case and changes nothing"
    );

    functions.declare_kind(helper, DeclaredCallableKind::Macro);
    assert_eq!(
        functions.declared_kind(helper),
        Some(DeclaredCallableKind::Macro),
        "the source now says macro, so the id says macro"
    );
    assert_eq!(
        DeclaredCallableKind::Macro.namespace_symbol(helper),
        NamespaceSymbol::Macro(helper),
        "and a reader holding the id reads it as one"
    );
    assert_eq!(
        functions.declared_kind(untouched),
        None,
        "declaring one key says nothing about another"
    );
}

#[cfg(test)]
mod reconcile_test {
    use super::super::monotonic;

    // The reconcile contract: the stored value is always the incoming one
    // (fresh content is never dropped), and changed is true iff the new value
    // differs from the current — where `None` ("not yet computed") always counts
    // as a difference.
    #[test]
    fn monotonic_signals_changed_only_when_the_value_moves() {
        let eq = |a: &u32, b: &u32| a == b;
        assert_eq!(monotonic(None, 5, eq), (5, true), "first computation is always changed");
        assert_eq!(
            monotonic(Some(&5), 5, eq),
            (5, false),
            "an unchanged value is not changed"
        );
        assert_eq!(
            monotonic(Some(&5), 7, eq),
            (7, true),
            "a different value is changed and stores the incoming value"
        );
    }
}

#[test]
fn activations_order_by_their_entry_after_their_function_and_arrow() {
    use super::super::identity::{ActivationKey, CycleSeat};
    use super::super::param_set::ParamSet;
    use super::super::types::Types;
    use fz_engine::SemanticOrd;
    use std::cmp::Ordering;

    let mut types = Types::new();
    let int = types.int();
    let arrow = types.arrow(&[int], int);
    let mut functions = FunctionMap::new();
    let go = functions.reference(ModuleId::GLOBAL, None, "go", 1);
    let first = functions.reference(ModuleId::GLOBAL, None, "first", 1);
    let second = functions.reference(ModuleId::GLOBAL, None, "second", 1);
    let key = |seat| ActivationKey {
        root: super::super::RootId::for_test(0),
        function: go,
        arrow,
        seat,
    };
    let none = ParamSet::default();

    let own = key(None);
    let from_first = key(Some(CycleSeat {
        entry: (first, arrow),
        supplied: none,
    }));
    let from_second = key(Some(CycleSeat {
        entry: (second, arrow),
        supplied: none,
    }));
    let from_first_supplying = key(Some(CycleSeat {
        entry: (first, arrow),
        supplied: ParamSet::from_positions([0]),
    }));

    assert_eq!(own.semantic_cmp(&own, &types), Ordering::Equal);
    assert_eq!(own.semantic_cmp(&from_first, &types), Ordering::Less);
    assert_eq!(from_first.semantic_cmp(&own, &types), Ordering::Greater);
    assert_eq!(
        from_first.semantic_cmp(&from_second, &types),
        first.cmp(&second),
        "two entries order as their functions do"
    );
    assert_eq!(
        from_first.semantic_cmp(&from_first_supplying, &types),
        Ordering::Less,
        "one entry with different supplied slots is two seats, ordered by the slots"
    );
}

#[test]
fn a_seated_key_reads_a_supplied_slot_as_supplied_and_a_kept_slot_as_its_type() {
    use super::super::identity::{ActivationKey, CycleSeat, KeySlot};
    use super::super::param_set::ParamSet;
    use super::super::types::Types;

    let mut types = Types::new();
    let int = types.int();
    let float = types.float();
    let mut functions = FunctionMap::new();
    let go = functions.reference(ModuleId::GLOBAL, None, "go", 2);
    let entry = functions.reference(ModuleId::GLOBAL, None, "entry", 2);
    let entry_arrow = types.arrow(&[int, float], int);
    let root = super::super::RootId::for_test(0);
    let plain = ActivationKey::from_inputs(root, go, &[int, float], &mut types);
    let seat = CycleSeat {
        entry: (entry, entry_arrow),
        supplied: ParamSet::from_positions([1]),
    };

    let seated = plain.clone().seated(seat, &mut types);

    assert_eq!(
        seated.slot(&types, 0),
        KeySlot::Type(int),
        "a kept slot states its type"
    );
    assert_eq!(seated.slot(&types, 1), KeySlot::Supplied, "the cycle supplies slot 1");
    assert_eq!(
        seated.type_inputs(&types),
        None,
        "a key with a supplied slot has no row of types"
    );
    assert_eq!(plain.type_inputs(&types), Some(&[int, float][..]));
    let alpha = types.param_alpha(1);
    assert_eq!(
        types.arrow_params(&seated.arrow)[1],
        alpha,
        "the arrow keeps the slot's address variable where the cycle supplies it, never a type"
    );
}

#[test]
fn a_key_minted_from_inputs_holds_no_seat_in_a_cycle() {
    use super::super::ExecutableNeed;
    use super::super::identity::{ActivationKey, FunctionMap, ModuleId, RootEntry, RootKind, RootMap};
    use super::super::types::Types;

    let mut types = Types::new();
    let int = types.int();
    let mut functions = FunctionMap::new();
    let function = functions.reference(ModuleId::GLOBAL, None, "main", 0);
    let mut roots = RootMap::new();
    let root = roots.define(RootEntry {
        function,
        input: vec![int],
        need: ExecutableNeed::Value,
        kind: RootKind::Runtime,
    });

    let key = ActivationKey::from_inputs(root, function, &[int], &mut types);

    assert_eq!(key.seat, None, "an activation nobody entered holds no seat");
}

#[test]
fn a_definitions_item_reads_the_namespace_it_was_written_in() {
    let mut world = super::super::World::new();
    let first = world.prelude_head();
    let module = world.reference_module(crate::modules::identity::ModuleName::parse_dotted("App.Tools").unwrap());
    let second = world.bind_namespace(first, "Tools", NamespaceSymbol::Module(module));
    let third = world.bind_namespace(second, "Kit", NamespaceSymbol::Module(module));

    let mut scopes = ClauseScopes::from(first);
    scopes.move_to(1, first);
    assert!(
        scopes.later().next().is_none(),
        "a clause joining from the same scope moves nothing"
    );

    scopes.move_to(2, second);
    scopes.move_to(5, third);
    assert!(scopes.later().next().is_some());
    let read = (0..7).map(|item| scopes.at(item)).collect::<Vec<_>>();
    assert_eq!(read, [first, first, second, second, second, third, third]);
}
