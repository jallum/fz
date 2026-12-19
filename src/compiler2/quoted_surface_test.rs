use super::quoted_surface::{
    ProtocolForm, ScopeForm, definition_name_span, read_compiler_fragment_surface, read_module_body_surface,
    read_protocol_body_surface, read_protocol_impl_body_surface, read_scope_surface,
};
use super::{CodeMap, parse_quoted_program};
use crate::ast::Attribute;
use crate::compiler2::quoted_function::derive_function_surface;
use crate::telemetry::ConfiguredTelemetry;

fn parse_code(code: &CodeMap, owner: super::SourceOwner, tel: &ConfiguredTelemetry) -> super::QuotedSourceRoot {
    parse_quoted_program(
        &code.source_map().borrow(),
        code.version(owner).expect("defined source version"),
        tel,
    )
    .expect("quoted parse")
}

#[test]
fn compiler2_quoted_surface_groups_def_and_derives_defp_privacy_and_bare_arity() {
    let tel = ConfiguredTelemetry::new();
    let source = concat!(
        "@doc \"identity\"\n",
        "@spec alpha(integer) :: integer\n",
        "def alpha(0), do: 0\n",
        "def alpha(x), do: x\n",
        "defp hidden(x), do: x\n",
        "def zero do\n  0\nend\n",
    );
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("definition_surface.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();

    let source_surface = read_scope_surface(&root, &sources).expect("source surface");
    assert_eq!(source_surface.forms.len(), 3, "alpha clauses should be one macro call");
    assert!(
        source_surface
            .forms
            .iter()
            .all(|form| matches!(form, ScopeForm::MacroCall(_)))
    );

    let fragment = read_compiler_fragment_surface(&root, &sources).expect("compiler fragment");
    let functions = fragment
        .forms
        .iter()
        .map(|form| match form {
            ScopeForm::Function(function) => function,
            other => panic!("expected function form, got {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        functions
            .iter()
            .map(|function| (
                function.name.as_str(),
                function.arity,
                function.is_private,
                function.is_macro
            ))
            .collect::<Vec<_>>(),
        [
            ("alpha", 1, false, false),
            ("hidden", 1, true, false),
            ("zero", 0, false, false)
        ]
    );
    let alpha = derive_function_surface(&functions[0].source, &sources).expect("alpha surface");
    assert_eq!(alpha.clauses.len(), 2);
    assert_eq!(
        alpha.attrs.len(),
        1,
        "the spec stays attached to the grouped def surface; a doc is evaluated by the publisher, not carried"
    );
    assert!(
        derive_function_surface(&functions[2].source, &sources)
            .expect("bare zero-arity surface")
            .clauses[0]
            .params
            .is_empty()
    );
}

#[test]
fn compiler2_quoted_surface_rejects_mixed_def_and_defp_clauses() {
    let tel = ConfiguredTelemetry::new();
    let source = "def same(0), do: 0\ndefp same(x), do: x\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("mixed_visibility.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();

    let error =
        read_scope_surface(&root, &sources).expect_err("one function group cannot mix public and private clauses");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_MIXED_FUNCTION_VISIBILITY)
    );
    assert!(
        error.to_string().contains("mixes `def` and `defp`"),
        "diagnostic should name both conflicting heads: {error}"
    );
}

#[test]
fn compiler2_protocol_surface_rejects_a_bodyless_defp_fragment() {
    let tel = ConfiguredTelemetry::new();
    let source = "defprotocol Fold do\n  def reduce(value)\nend\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("protocol_private_callback.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();
    let protocol = root.cursor().list_items().expect("top-level items")[0]
        .ast_node(&sources)
        .expect("protocol cursor")
        .expect("protocol node");
    let protocol_args = protocol.tail.list_items().expect("protocol args");
    let body_entry = protocol_args[1].list_items().expect("protocol keywords")[0]
        .tuple_items()
        .expect("do tuple");
    let callback = body_entry[1].list_items().expect("protocol body")[0]
        .ast_node(&sources)
        .expect("callback cursor")
        .expect("callback node");
    let callback_head = callback.tail.list_items().expect("callback args")[0].root();
    let builder = root.builder();
    let private_callback_args = builder.list(&[callback_head]);
    let private_callback = builder.tuple(&[builder.atom("defp"), callback.meta.root(), private_callback_args]);
    let private_body = builder.list(&[private_callback]);
    let private_keywords = builder.list(&[builder.keyword("do", private_body)]);
    let private_protocol_args = builder.list(&[protocol_args[0].root(), private_keywords]);
    let private_protocol = builder.tuple(&[builder.atom("defprotocol"), protocol.meta.root(), private_protocol_args]);
    let form = ProtocolForm {
        source: root.subroot(private_protocol),
        name: crate::modules::identity::ModuleName::parse_dotted("Fold").expect("module name"),
        span: crate::source::Span::DUMMY,
    };

    let error = read_protocol_body_surface(&form, &sources).expect_err("defp cannot become a protocol callback");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION)
    );
    assert!(error.to_string().contains("must use `def`, got `defp`"), "{error}");
}

#[test]
fn compiler2_quoted_surface_names_a_function_by_any_atom_a_generated_definition_carries() {
    let tel = ConfiguredTelemetry::new();
    let source = "def valid(value), do: value\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("generated_definition_names.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();
    let definition = root.cursor().list_items().expect("items")[0]
        .ast_node(&sources)
        .expect("definition cursor")
        .expect("definition node");
    let definition_args = definition.tail.list_items().expect("definition args");
    let valid_head = definition_args[0]
        .ast_node(&sources)
        .expect("head cursor")
        .expect("head node");
    let builder = root.builder();

    for generated_name in ["_", "Foo", "do", "true", "a b"] {
        let generated_head = builder.tuple(&[
            builder.atom(generated_name),
            valid_head.meta.root(),
            valid_head.tail.root(),
        ]);
        let generated_args = builder.list(&[generated_head, definition_args[1].root()]);
        let generated_definition = builder.tuple(&[definition.head.root(), definition.meta.root(), generated_args]);
        let generated_root = root.interned_list_subroot(&[generated_definition]);

        let surface = read_compiler_fragment_surface(&generated_root, &sources).expect("a generated name is any atom");
        let names = surface
            .forms
            .iter()
            .map(|form| match form {
                ScopeForm::Function(function) => function.name.as_str(),
                other => panic!("expected a function, got {other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(names, [generated_name]);
    }
}

#[test]
fn compiler2_quoted_surface_admits_plus_and_minus_as_unary_and_binary_operators() {
    let tel = ConfiguredTelemetry::new();
    let read = |name: &str, source: &str| {
        let mut code = CodeMap::new();
        let owner = code.define(Some(name.to_string()), source.to_string());
        let root = parse_code(&code, owner, &tel);
        let source_map = code.source_map();
        let sources = source_map.borrow();
        read_compiler_fragment_surface(&root, &sources).map(|_| ())
    };

    read("unary_plus.fz", "def +(x), do: x\n").expect("`+` is definable with one parameter");
    read("binary_plus.fz", "def a + b, do: a\n").expect("`+` is definable with two parameters");
    read("unary_minus.fz", "def -(x), do: x\n").expect("`-` is definable with one parameter");
    read("binary_minus.fz", "def a - b, do: a\n").expect("`-` is definable with two parameters");
}

#[test]
fn compiler2_quoted_surface_rejects_nested_when_definition_heads() {
    let tel = ConfiguredTelemetry::new();
    let source = "def valid(value) when value > 0, do: value\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("nested_definition_guard.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();
    let definition = root.cursor().list_items().expect("items")[0]
        .ast_node(&sources)
        .expect("definition cursor")
        .expect("definition node");
    let definition_args = definition.tail.list_items().expect("definition args");
    let guard = definition_args[0]
        .ast_node(&sources)
        .expect("guard cursor")
        .expect("guard node");
    let guard_args = guard.tail.list_items().expect("guard args");
    let builder = root.builder();
    let nested_guard_args = builder.list(&[definition_args[0].root(), guard_args[1].root()]);
    let nested_guard = builder.tuple(&[guard.head.root(), guard.meta.root(), nested_guard_args]);
    let nested_definition_args = builder.list(&[nested_guard, definition_args[1].root()]);
    let nested_definition = builder.tuple(&[definition.head.root(), definition.meta.root(), nested_definition_args]);
    let nested_root = root.interned_list_subroot(&[nested_definition]);

    let error = read_compiler_fragment_surface(&nested_root, &sources)
        .expect_err("accepted function heads must not discard an inner guard");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION)
    );
    assert!(error.to_string().contains("nested `when` guards"), "{error}");
}

#[test]
fn compiler2_quoted_surface_reads_alias_as_keyword_value() {
    let tel = ConfiguredTelemetry::new();
    let source = "alias Utf8, as: U\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("alias_as.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface read");

    match &surface.forms[0] {
        ScopeForm::Alias(alias) => {
            assert_eq!(alias.bindings.len(), 1);
            assert_eq!(alias.bindings[0].path, vec!["Utf8"]);
            assert_eq!(alias.bindings[0].as_name, "U");
        }
        other => panic!("expected alias form, got {other:?}"),
    }
}

#[test]
fn compiler2_quoted_surface_groups_multiclause_functions_into_one_logical_form() {
    let tel = ConfiguredTelemetry::new();
    let source = "def alpha(0), do: 0\ndef beta(x), do: x\ndef alpha(x), do: x\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("surface.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface read");

    assert_eq!(
        surface.forms.len(),
        2,
        "quoted surface grouping should produce one logical form per function, not per clause",
    );
    match &surface.forms[0] {
        ScopeForm::MacroCall(form) => {
            assert_eq!(
                form.source
                    .cursor()
                    .list_items()
                    .expect("alpha grouped source items")
                    .len(),
                2,
                "source mode should still group multi-clause function macros into one quoted list",
            );
        }
        other => panic!("first grouped source form should be a macro call, got {other:?}"),
    }
    match &surface.forms[1] {
        ScopeForm::MacroCall(form) => {
            assert_eq!(
                form.source
                    .cursor()
                    .list_items()
                    .expect("beta grouped source items")
                    .len(),
                1,
                "single-clause source-mode defs should use the same grouped quoted list shape",
            );
        }
        other => panic!("second grouped source form should be a macro call, got {other:?}"),
    }

    let fragment_surface =
        read_compiler_fragment_surface(&root, &code.source_map().borrow()).expect("fragment surface read");
    assert_eq!(
        fragment_surface.forms.len(),
        2,
        "compiler fragments should preserve the same logical grouping count",
    );
    match &fragment_surface.forms[0] {
        ScopeForm::Function(form) => {
            assert_eq!(form.name, "alpha");
            assert_eq!(form.arity, 1);
            assert_eq!(
                form.source
                    .cursor()
                    .list_items()
                    .expect("alpha grouped source items")
                    .len(),
                2,
                "multi-clause function source should be one grouped quoted list carrying both clauses",
            );
        }
        other => panic!("first grouped form should be alpha/1, got {other:?}"),
    }
    match &fragment_surface.forms[1] {
        ScopeForm::Function(form) => {
            assert_eq!(form.name, "beta");
            assert_eq!(form.arity, 1);
            assert_eq!(
                form.source
                    .cursor()
                    .list_items()
                    .expect("beta grouped source items")
                    .len(),
                1,
                "single-clause functions should still use the same grouped-source shape",
            );
        }
        other => panic!("second grouped form should be beta/1, got {other:?}"),
    }

    let surface_again =
        read_compiler_fragment_surface(&root, &code.source_map().borrow()).expect("fragment surface reread");
    match (&fragment_surface.forms[0], &surface_again.forms[0]) {
        (ScopeForm::Function(first), ScopeForm::Function(second)) => {
            assert_eq!(
                first.source.key(),
                second.source.key(),
                "re-reading the same quoted source should reuse the same grouped function root",
            );
        }
        pair => panic!("expected alpha grouped function on reread, got {pair:?}"),
    }
}

#[test]
fn compiler2_quoted_surface_keeps_attached_function_attrs_inside_grouped_source() {
    let tel = ConfiguredTelemetry::new();
    let source = "@doc \"alpha\"\n@spec alpha(integer) :: integer\ndef alpha(x), do: x\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("surface.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface read");

    match &surface.forms[0] {
        ScopeForm::MacroCall(form) => {
            let items = form.source.cursor().list_items().expect("grouped source items");
            assert_eq!(
                items.len(),
                3,
                "source mode should keep attrs attached to the grouped macro-call source"
            );
            assert_eq!(
                items[0]
                    .trusted_ast_node()
                    .expect("doc cursor")
                    .expect("doc node")
                    .head
                    .atom_name()
                    .expect("doc head"),
                "@doc"
            );
            assert_eq!(
                items[1]
                    .trusted_ast_node()
                    .expect("spec cursor")
                    .expect("spec node")
                    .head
                    .atom_name()
                    .expect("spec head"),
                "@spec"
            );
            assert_eq!(
                items[2]
                    .trusted_ast_node()
                    .expect("def cursor")
                    .expect("def node")
                    .head
                    .atom_name()
                    .expect("def head"),
                "def"
            );
        }
        other => panic!("expected grouped alpha macro call in source mode, got {other:?}"),
    }

    let fragment_surface =
        read_compiler_fragment_surface(&root, &code.source_map().borrow()).expect("fragment surface read");
    match &fragment_surface.forms[0] {
        ScopeForm::Function(form) => {
            assert_eq!(form.name, "alpha");
            assert_eq!(form.arity, 1);
            let items = form
                .source
                .cursor()
                .list_items()
                .expect("grouped function source items");
            assert_eq!(
                items.len(),
                3,
                "grouped function source should carry attrs plus the clause"
            );
            assert_eq!(
                items[0]
                    .trusted_ast_node()
                    .expect("doc cursor")
                    .expect("doc node")
                    .head
                    .atom_name()
                    .expect("doc head"),
                "@doc"
            );
            assert_eq!(
                items[1]
                    .trusted_ast_node()
                    .expect("spec cursor")
                    .expect("spec node")
                    .head
                    .atom_name()
                    .expect("spec head"),
                "@spec"
            );
            assert_eq!(
                items[2]
                    .trusted_ast_node()
                    .expect("def cursor")
                    .expect("def node")
                    .head
                    .atom_name()
                    .expect("def head"),
                "def"
            );
        }
        other => panic!("expected grouped alpha function, got {other:?}"),
    }
}

#[test]
fn compiler2_quoted_surface_keeps_long_doc_payloads_inside_nested_module_function_groups() {
    let tel = ConfiguredTelemetry::new();
    let source = r#"
defmodule M do
  @doc "Removes the first matching left-side item for each item in the right list."
  @spec subtract([a], [a]) :: [a]
  def subtract(left, []), do: left
  def subtract(left, [item | rest]), do: subtract(delete_first(left, item), rest)
end
"#;
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("nested_long_doc.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let outer = read_compiler_fragment_surface(&root, &code.source_map().borrow()).expect("outer fragment surface");
    let ScopeForm::Module(module) = &outer.forms[0] else {
        panic!("expected defmodule fragment");
    };
    let body = read_module_body_surface(module, &code.source_map().borrow()).expect("nested module body surface");
    let ScopeForm::MacroCall(function) = &body.forms[0] else {
        panic!("expected grouped function macro call inside nested module body");
    };

    derive_function_surface(&function.source, &code.source_map().borrow())
        .expect("nested grouped function source should still decode long binview-backed @doc payloads");
}

#[test]
fn compiler2_quoted_surface_reads_protocol_impl_callbacks_through_grouped_source() {
    let tel = ConfiguredTelemetry::new();
    let source = "defimpl String.Chars, for: Box do\n  @doc \"box\"\n  def to_string(%Box{value: 0}), do: \"zero\"\n  def to_string(%Box{value: value}), do: value\nend\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("surface.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface read");

    match &surface.forms[0] {
        ScopeForm::MacroCall(form) => {
            let protocol_impl_head = form
                .source
                .cursor()
                .trusted_ast_node()
                .expect("protocol impl cursor")
                .expect("protocol impl node")
                .head
                .atom_name()
                .expect("protocol impl head");
            assert_eq!(
                protocol_impl_head, "defimpl",
                "source mode should surface protocol impl definitions as macro calls",
            );
        }
        other => panic!("expected source-mode protocol impl macro call, got {other:?}"),
    }

    let fragment_surface =
        read_compiler_fragment_surface(&root, &code.source_map().borrow()).expect("fragment surface read");
    match &fragment_surface.forms[0] {
        ScopeForm::ProtocolImpl(form) => {
            let body =
                read_protocol_impl_body_surface(form, &code.source_map().borrow()).expect("protocol impl body surface");
            assert_eq!(
                body.forms.len(),
                1,
                "callback clauses should group to one logical function surface"
            );
            match &body.forms[0] {
                ScopeForm::Function(function) => {
                    assert_eq!(function.name, "to_string");
                    assert_eq!(function.arity, 1);
                    let items = function.source.cursor().list_items().expect("callback grouped items");
                    assert_eq!(
                        items.len(),
                        3,
                        "grouped callback source should carry attrs plus both clauses"
                    );
                }
                other => panic!("expected grouped callback function, got {other:?}"),
            }
        }
        other => panic!("expected compiler-fragment protocol impl form, got {other:?}"),
    }
}

#[test]
fn compiler2_quoted_surface_rejects_a_trailing_dangling_spec() {
    // A @spec that no function definition ever follows used to be silently
    // dropped at end-of-scope; the missing function then surfaced much later
    // as a confusing unknown-export diagnostic. It is a source-surface
    // error, and it is reported here, where the dangling attr is visible.
    let tel = ConfiguredTelemetry::new();
    let source = "def alpha(x), do: x\n@spec beta(integer) :: integer\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("dangling_tail.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let error =
        read_scope_surface(&root, &code.source_map().borrow()).expect_err("a trailing @spec attaches to nothing");
    assert!(
        error.to_string().contains("@spec") && error.to_string().contains("does not attach"),
        "the rejection names the dangling attribute: {error}",
    );
}

#[test]
fn compiler2_quoted_surface_rejects_a_spec_followed_by_a_non_function_form() {
    let tel = ConfiguredTelemetry::new();
    let source = "@spec alpha(integer) :: integer\nalias Utf8, as: U\ndef alpha(x), do: x\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("dangling_mid.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    read_scope_surface(&root, &code.source_map().borrow())
        .expect_err("an interposed non-function form orphans the pending @spec");
}

#[test]
fn compiler2_quoted_surface_attaches_stacked_doc_and_spec_through_scope_attrs() {
    // The happy paths stay happy: stacked @doc/@spec attach to the next
    // function group, and intervening NON-function attrs (@moduledoc) do
    // not orphan them. The `@moduledoc` is a form of its own.
    let tel = ConfiguredTelemetry::new();
    let source = concat!(
        "@doc \"adds one\"\n",
        "@moduledoc \"m\"\n",
        "@spec alpha(integer) :: integer\n",
        "def alpha(x), do: x\n",
    );
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("stacked.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("stacked attrs attach to the group");
    assert_eq!(
        surface.forms.len(),
        2,
        "the moduledoc is one form and one logical function form carries the attached attrs",
    );
}

#[test]
fn compiler2_quoted_surface_reads_a_callback_as_a_type_position_attached_to_no_function() {
    // `integer` is a type, not a variable: a callback is read as a @spec is,
    // and no function follows it for it to attach to.
    let tel = ConfiguredTelemetry::new();
    let source = concat!(
        "@callback run((integer -> integer), a) :: a when a: term()\n",
        "@macrocallback expand(integer) :: integer\n",
    );
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("callbacks.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("callbacks are readable");
    let callbacks: Vec<(&str, usize)> = surface
        .attrs
        .iter()
        .map(|attr| match attr {
            Attribute::Callback(spec) => (spec.name.as_str(), spec.param_body_tokens.len()),
            other => panic!("expected a callback, got {other:?}"),
        })
        .collect();
    assert_eq!(callbacks, vec![("run", 2), ("expand", 1)]);
    assert!(
        surface.forms.is_empty(),
        "a callback is not evaluated as a value attribute"
    );
}

fn ungrouped_of(source: &str) -> Vec<(String, String, usize, bool)> {
    let tel = ConfiguredTelemetry::new();
    let mut code = CodeMap::new();
    let owner = code.define(Some("ungrouped.fz".to_string()), source.to_string());
    let root = parse_code(&code, owner, &tel);
    let source_map = code.source_map();
    let surface = read_scope_surface(&root, &source_map.borrow()).expect("source surface");
    surface
        .ungrouped
        .into_iter()
        .map(|clause| (clause.head, clause.name, clause.arity, clause.follows_same_name))
        .collect()
}

/// What each form of `source` is: `None` for a form that is not a fragment,
/// and for a fragment the function its head names, if it names one.
fn fragment_heads(source: &str) -> Vec<Option<Option<(String, usize, bool)>>> {
    let tel = ConfiguredTelemetry::new();
    let mut code = CodeMap::new();
    let owner = code.define(Some("fragments.fz".to_string()), source.to_string());
    let root = parse_code(&code, owner, &tel);
    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface");
    surface
        .forms
        .iter()
        .map(|form| match form {
            ScopeForm::Fragment(fragment) => Some(
                fragment
                    .head
                    .as_ref()
                    .map(|head| (head.name.clone(), head.arity, head.is_macro)),
            ),
            _ => None,
        })
        .collect()
}

#[test]
fn a_clause_written_after_another_functions_clause_is_ungrouped() {
    let ungrouped = ungrouped_of("def h(1), do: 1\ndef g(), do: 0\ndef h(2), do: 2\n");
    assert_eq!(ungrouped, [("def".to_string(), "h".to_string(), 1, false)]);
}

#[test]
fn a_clause_after_another_arity_of_its_own_name_is_ungrouped_by_name() {
    let ungrouped = ungrouped_of("defp a(1), do: 1\ndefp a(1, 2), do: 3\ndefp a(2), do: 2\n");
    assert_eq!(ungrouped, [("defp".to_string(), "a".to_string(), 1, true)]);
}

#[test]
fn adjacent_clauses_and_a_new_function_after_another_are_grouped() {
    assert!(ungrouped_of("def h(1), do: 1\ndef h(2), do: 2\ndef g(), do: 0\n").is_empty());
}

#[test]
fn a_statement_between_clauses_separates_nothing() {
    assert!(ungrouped_of("def h(1), do: 1\nIO.puts(\"x\")\ndef h(2), do: 2\n").is_empty());
}

#[test]
fn a_definition_with_an_unquote_outside_a_quote_is_a_fragment() {
    let heads = fragment_heads(
        "def unquote(:true)(a, b), do: a\n\
         defp unquote(:false)(a) when a, do: a\n\
         def go(x), do: unquote(x)\n\
         def with_arg(unquote(:ok)), do: 1\n\
         def unquote(:one), do: 1\n\
         def plain(x), do: x\n\
         defmacro quoted(x), do: quote(do: unquote(x))\n",
    );
    assert_eq!(
        heads,
        vec![
            Some(Some(("true".to_string(), 2, false))),
            Some(Some(("false".to_string(), 1, false))),
            Some(Some(("go".to_string(), 1, false))),
            Some(Some(("with_arg".to_string(), 1, false))),
            Some(Some(("one".to_string(), 0, false))),
            None,
            None,
        ],
        "an unquote that no quote encloses runs in the module body, so its definition is a fragment; \
         one inside a quote is the macro's own"
    );
}

#[test]
fn a_fragment_whose_name_or_parameters_compute_names_no_function_until_it_runs() {
    let heads = fragment_heads(
        "def unquote(String.to_atom(\"n\"))(), do: 1\n\
         def unquote(name)(a), do: a\n\
         def spread(unquote_splicing(parameters)), do: 1\n\
         defmacro unquote(:m)(a), do: a\n",
    );
    assert_eq!(
        heads,
        vec![
            Some(None),
            Some(None),
            Some(None),
            Some(Some(("m".to_string(), 1, true)))
        ],
    );
}

#[test]
fn a_fragment_stands_in_its_place_between_the_clauses_around_it() {
    let heads = fragment_heads(
        "def t(1), do: 1\n\
         def unquote(:t)(2), do: 2\n\
         def t(3), do: 3\n",
    );
    assert_eq!(
        heads,
        vec![None, Some(Some(("t".to_string(), 1, false))), None],
        "the clauses written before and after a fragment are separate forms, as they are around any other item"
    );
}

#[test]
fn compiler2_quoted_surface_reads_an_alias_group_and_the_import_options() {
    let tel = ConfiguredTelemetry::new();
    let source = "alias Foo.{Bar, Baz.Qux}\nimport Integer, only: :macros\nrequire Logger, as: L\n";
    let mut code = CodeMap::new();
    let source_owner = code.define(Some("directive_forms.fz".to_string()), source.to_string());
    let root = parse_code(&code, source_owner, &tel);

    let surface = read_scope_surface(&root, &code.source_map().borrow()).expect("surface read");

    let [
        ScopeForm::Alias(alias),
        ScopeForm::Import(import),
        ScopeForm::Require(require),
    ] = surface.forms.as_slice()
    else {
        panic!("expected alias, import and require forms, got {:?}", surface.forms);
    };
    let bound: Vec<_> = alias
        .bindings
        .iter()
        .map(|binding| (binding.path.join("."), binding.as_name.as_str()))
        .collect();
    assert_eq!(
        bound,
        vec![("Foo.Bar".to_string(), "Bar"), ("Foo.Baz.Qux".to_string(), "Qux")]
    );
    assert!(matches!(
        import.only,
        Some(super::quoted_surface::ImportSelection::Kind(
            super::quoted_surface::CallableKind::Macros
        ))
    ));
    assert_eq!(require.as_name.as_deref(), Some("L"));
}

#[test]
fn compiler2_quoted_surface_admits_the_range_operator_as_a_binary_definition() {
    let tel = ConfiguredTelemetry::new();
    let read = |name: &str, source: &str| {
        let mut code = CodeMap::new();
        let owner = code.define(Some(name.to_string()), source.to_string());
        let root = parse_code(&code, owner, &tel);
        let source_map = code.source_map();
        let sources = source_map.borrow();
        read_compiler_fragment_surface(&root, &sources).map(|_| ())
    };

    read("range.fz", "def a .. b, do: a\n").expect("`..` is definable with two parameters");
}

/// The value of each `@attr` and `defstruct` field default a module body
/// writes, as `is_written_literal` and `read_struct_fields` judge it.
fn module_body_values(source: &str) -> (Vec<bool>, Vec<bool>) {
    let tel = ConfiguredTelemetry::new();
    let mut code = CodeMap::new();
    let owner = code.define(Some("module_body_values.fz".to_string()), source.to_string());
    let root = parse_code(&code, owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();
    let surface = read_scope_surface(&root, &sources).expect("source surface");
    let mut attributes = Vec::new();
    let mut struct_fields = Vec::new();
    for form in &surface.forms {
        match form {
            ScopeForm::Attribute(attribute) => attributes.push(
                super::quoted_surface::is_written_literal(&attribute.value, attribute.span, &sources)
                    .expect("an attribute value reads"),
            ),
            ScopeForm::Struct(definition) => struct_fields.push(matches!(
                super::quoted_surface::read_struct_fields(&definition.fields, definition.span, &sources)
                    .expect("struct fields read"),
                super::quoted_surface::StructFields::Written(_)
            )),
            _ => {}
        }
    }
    (attributes, struct_fields)
}

#[test]
fn an_alias_whose_first_segment_is_code_is_not_a_written_literal() {
    let (attributes, struct_fields) = module_body_values(concat!(
        "@written [1, :a]\n",
        "@enclosing __MODULE__\n",
        "@sub __MODULE__.Inner\n",
        "@deep __MODULE__.Inner.Deep\n",
        "@listed [__MODULE__.Inner, __MODULE__]\n",
        "@tupled {__MODULE__.Inner, [k: __MODULE__.Inner]}\n",
        "defstruct kind: __MODULE__.Inner\n",
    ));

    assert_eq!(
        attributes,
        vec![true, false, false, false, false, false],
        "a written list is a literal; `__MODULE__` and an alias that starts with it run"
    );
    assert_eq!(
        struct_fields,
        vec![false],
        "a default that starts an alias with code is computed"
    );
}

#[test]
fn a_definitions_name_span_covers_the_name_and_not_its_parameters_or_guard() {
    let tel = ConfiguredTelemetry::new();
    let source = concat!(
        "@doc \"next\"\n",
        "def node(x) when x > 0, do: x + 1\n",
        "def left ++ right, do: {left, right}\n",
    );
    let mut code = CodeMap::new();
    let owner = code.define(Some("name_span.fz".to_string()), source.to_string());
    let root = parse_code(&code, owner, &tel);
    let source_map = code.source_map();
    let sources = source_map.borrow();
    let surface = read_compiler_fragment_surface(&root, &sources).expect("compiler fragment");
    let written = |index: usize| {
        let ScopeForm::Function(function) = &surface.forms[index] else {
            panic!("form {index} is a function");
        };
        let span = definition_name_span(&function.source, &sources).expect("name span");
        &source[span.start as usize..span.end as usize]
    };

    assert_eq!(
        written(0),
        "node",
        "the name alone, past the attribute and inside the guard"
    );
    assert_eq!(
        written(1),
        "left ++ right",
        "an operator's head is not written name first"
    );
}
