use crate::ast::{BinOp, BitSize, BitType, Expr, Pattern, PatternBitSize, Var, WithBinding};
use crate::parser::lexer::Tok;
use crate::telemetry::ConfiguredTelemetry;

use super::quoted_function::derive_function_surface;
use super::{QuotedSourceHeap, QuotedSourceMetadata, QuotedSourceRoot, parse_quoted_program};

fn grouped_function_root(source_name: &str, text: &str) -> (QuotedSourceRoot, crate::source::SourceMap) {
    let tel = ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(source_name), text);
    let root = parse_quoted_program(&sources, version, &tel).expect("quoted parse");
    let items = root.cursor().list_items().expect("top-level items");
    let item_roots = items.into_iter().map(|item| item.root()).collect::<Vec<_>>();
    let grouped = root.interned_list_subroot(&item_roots);
    (grouped, sources)
}

#[test]
fn a_module_atom_is_an_exact_target_for_calls_and_function_references() {
    use super::{QuotedSourceHeap, QuotedSourceMetadata};
    use crate::modules::identity::ModuleName;
    let heap = std::rc::Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let module = ModuleName::parse_dotted("A.B.C").unwrap();
    let empty = QuotedSourceMetadata::default();
    let atom = builder.atom(&module.atom_name());
    let target = builder.call(".", &empty, &[atom, builder.atom("val")]);
    let call = builder.call_callee(target, &empty, &[builder.int(1)]);
    let no_parens = QuotedSourceMetadata {
        no_parens: true,
        ..QuotedSourceMetadata::default()
    };
    let named = builder.call_callee(target, &no_parens, &[]);
    let quotient = builder.call("/", &empty, &[named, builder.int(1)]);
    let reference = builder.call("&", &empty, &[quotient]);
    let body = builder.call("{}", &empty, &[call, reference]);
    let head = builder.call("probe", &empty, &[]);
    let keyword = builder.list(&[builder.keyword("do", body)]);
    let function = builder.call("def", &empty, &[head, keyword]);
    let source = builder.root(builder.list(&[function]));
    let decoded = derive_function_surface(&source, &crate::source::SourceMap::new()).unwrap();
    let Expr::Tuple(items) = &decoded.clauses[0].body.node else {
        panic!("tuple body")
    };
    let Expr::Call(target, _) = &items[0].node else {
        panic!("qualified call")
    };
    let call = crate::ast::CallableName::for_call(&target.node, 1).expect("a qualified source call names its callee");
    assert_eq!(call.module, Some(crate::ast::ModuleTarget::Exact(module.clone())));
    assert_eq!(call.name, "val");
    let Expr::FnRef { name, arity } = &items[1].node else {
        panic!("explicit function reference")
    };
    assert_eq!(name.module, Some(crate::ast::ModuleTarget::Exact(module)));
    assert_eq!(name.name, "val");
    assert_eq!(*arity, 1);
}

#[test]
fn source_lambda_occurrences_survive_cloning_and_decode_retries() {
    let (root, sources) = grouped_function_root(
        "lambda_occurrences.fz",
        "def choose(0), do: {fn () -> fn () -> 1 end end, fn () -> 2 end}\ndef choose(1), do: fn () -> 3 end\n",
    );
    fn occurrences(surface: &crate::function_surface::FunctionSurface) -> [crate::ast::LambdaOccurrence; 4] {
        let Expr::Tuple(items) = &surface.clauses[0].body.node else {
            panic!("tuple body")
        };
        let Expr::Lambda {
            occurrence: outer,
            clauses,
        } = &items[0].node
        else {
            panic!("outer lambda")
        };
        let Expr::Lambda { occurrence: inner, .. } = &clauses[0].body.node else {
            panic!("nested lambda")
        };
        let Expr::Lambda {
            occurrence: sibling, ..
        } = &items[1].node
        else {
            panic!("sibling lambda")
        };
        let Expr::Lambda {
            occurrence: next_clause,
            ..
        } = &surface.clauses[1].body.node
        else {
            panic!("next clause lambda")
        };
        [*outer, *inner, *sibling, *next_clause]
    }
    let decoded = derive_function_surface(&root, &sources).expect("decode source");
    let first = occurrences(&decoded);
    assert_eq!(
        first.iter().copied().collect::<crate::fast_hash::HashSet<_>>().len(),
        4,
        "nested lambdas, siblings, and grouped clauses are distinct source occurrences"
    );
    let cloned = decoded.clone();
    assert_ne!(decoded.clauses.as_ptr(), cloned.clauses.as_ptr());
    assert_eq!(first, occurrences(&cloned), "lowering clones retain source identity");
    assert_eq!(
        first,
        occurrences(&derive_function_surface(&root, &sources).expect("retry decode")),
        "retrying unchanged source does not mint new occurrences"
    );
}

#[test]
fn compiler2_quoted_function_surface_derives_specs_and_bit_specs_without_old_parser() {
    let source = r#"
@spec pack(integer) :: binary
def pack(x) when is_integer(x), do: <<x::integer-size(16), rest::binary-size(len)-unit(8)>>
"#;
    let (root, sources) = grouped_function_root("pack.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    let spec = &surface.specs[0];
    assert_eq!(spec.name, "pack");
    assert_eq!(spec.param_body_tokens.len(), 1);
    assert!(
        matches!(spec.param_body_tokens[0].0.as_slice(), [token] if matches!(token.tok, Tok::Ident(ref name) if name == "integer"))
    );
    assert!(
        matches!(spec.result_body_tokens.0.as_slice(), [token] if matches!(token.tok, Tok::Ident(ref name) if name == "binary"))
    );

    let Expr::Bitstring(fields) = &surface.clauses[0].body.node else {
        panic!("expected bitstring body");
    };
    assert_eq!(fields.len(), 2);
    assert_eq!(fields[0].spec.ty, BitType::Integer);
    assert!(matches!(fields[0].spec.size, Some(BitSize::Literal(16))));
    assert_eq!(fields[1].spec.ty, BitType::Binary);
    assert!(matches!(fields[1].spec.size, Some(BitSize::Var(ref name)) if name.node.name == "len"));
    assert_eq!(fields[1].spec.unit, Some(8));
}

#[test]
fn compiler2_bitstring_size_written_as_an_expression_decodes_to_that_expression() {
    let (root, sources) = grouped_function_root(
        "size_expression.fz",
        "def read(<<n, body::binary-size(n * 2 - 1)>>), do: body\n",
    );
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    let Pattern::Bitstring(fields) = &surface.clauses[0].params[0].node else {
        panic!("expected bitstring parameter");
    };
    assert!(matches!(
        fields[1].spec.size,
        Some(PatternBitSize::Expr { expr: ref size, .. }) if matches!(size.node, Expr::BinOp(BinOp::Sub, _, _))
    ));
}

#[test]
fn compiler2_unsuffixed_binary_expression_field_owns_a_binary_spec() {
    let (root, sources) = grouped_function_root("binary_field.fz", "def pack(x), do: <<\"x\", x>>\n");
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    let Expr::Bitstring(fields) = &surface.clauses[0].body.node else {
        panic!("expected bitstring body");
    };
    assert_eq!(fields.len(), 2);
    assert_eq!(fields[0].spec.ty, BitType::Binary);
    assert!(fields[0].spec.size.is_none());
    assert_eq!(fields[1].spec.ty, BitType::Integer);
}

#[test]
fn compiler2_quoted_function_surface_derives_operator_specs_from_quoted_source() {
    let source = r#"
@spec integer + integer :: integer
def left + right, do: left + right
"#;
    let (root, sources) = grouped_function_root("plus.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    assert_eq!(surface.name, "+");
    let spec = &surface.specs[0];
    assert_eq!(spec.name, "+");
    assert_eq!(spec.param_body_tokens.len(), 2);
    assert!(spec.param_body_tokens.iter().all(
        |body| matches!(body.0.as_slice(), [token] if matches!(token.tok, Tok::Ident(ref name) if name == "integer"))
    ));
    assert!(
        matches!(spec.result_body_tokens.0.as_slice(), [token] if matches!(token.tok, Tok::Ident(ref name) if name == "integer"))
    );
}

#[test]
fn compiler2_quoted_function_surface_derives_a_unary_operator_spec_from_quoted_source() {
    let source = r#"
@spec +(integer) :: integer
def +(x) when is_integer(x), do: x
"#;
    let (root, sources) = grouped_function_root("unary_plus.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    assert_eq!(surface.name, "+");
    let spec = &surface.specs[0];
    assert_eq!(spec.name, "+");
    assert_eq!(
        spec.param_body_tokens.len(),
        1,
        "a unary operator spec declares one parameter"
    );
}

#[test]
fn compiler2_quoted_function_surface_derives_with_from_quoted_source() {
    let source = r#"
def pick(v) do
  with {:ok, x} <- v do x else :err -> 0 end
end
"#;
    let (root, sources) = grouped_function_root("with.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    let Expr::With(bindings, body, else_clauses) = &surface.clauses[0].body.node else {
        panic!("expected with body");
    };
    assert_eq!(bindings.len(), 1);
    let WithBinding::Match { pattern, guard, expr } = &bindings[0] else {
        panic!("expected match binding");
    };
    assert!(guard.is_none());
    assert!(matches!(&pattern.node, Pattern::Tuple(parts) if parts.len() == 2));
    assert!(matches!(&expr.node, Expr::Var(name) if name.name == "v"));
    assert!(matches!(&body.node, Expr::Var(name) if name.name == "x"));
    assert_eq!(else_clauses.len(), 1);
}

#[test]
fn compiler2_quoted_function_surface_decodes_struct_literals_before_percent_operator() {
    let source = r#"
def new(first, last, step), do: %Range{first: first, last: last, step: step}
"#;
    let (root, sources) = grouped_function_root("range.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    let Expr::Struct { module, fields } = &surface.clauses[0].body.node else {
        panic!("expected %Range{{}} to decode as a struct literal");
    };
    assert_eq!(module.to_string(), "Range");
    assert_eq!(
        fields.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
        ["first", "last", "step"]
    );
}

fn last_param_pattern(source: &str) -> Pattern {
    let (root, sources) = grouped_function_root("struct_binder.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");
    surface.clauses[0].params.last().expect("a parameter").node.clone()
}

/// The `__struct__` entry of a map pattern: the first one, then the rest.
fn struct_entry(pattern: Pattern) -> (Pattern, Pattern, usize) {
    let Pattern::Map(entries) = pattern else {
        panic!("expected a map pattern");
    };
    let (key, value) = entries[0].clone();
    assert!(matches!(&key.node, Pattern::Atom(name) if name == "__struct__"));
    (key.node, value.node, entries.len())
}

#[test]
fn a_struct_pattern_naming_its_module_with_a_variable_is_the_map_pattern_of_an_atom_struct_key() {
    let (_, value, len) = struct_entry(last_param_pattern("def f(%module{left: l}), do: module\n"));
    assert_eq!(len, 2, "the named field follows the __struct__ entry");
    let Pattern::Both(binder, atom) = value else {
        panic!("the module is bound and tested for being an atom");
    };
    assert!(matches!(&binder.node, Pattern::Var(var) if var.name == "module"));
    assert!(matches!(&atom.node, Pattern::AnyAtom));
}

#[test]
fn a_struct_pattern_naming_its_module_with_underscore_or_a_pin_still_asks_for_an_atom() {
    for (written, binder) in [("%_{}", "wildcard"), ("%^module{}", "pinned")] {
        let (_, value, _) = struct_entry(last_param_pattern(&format!("def f(module, {written}), do: module\n")));
        let Pattern::Both(inner, atom) = value else {
            panic!("{written}: the module is matched and tested for being an atom");
        };
        assert!(matches!(&atom.node, Pattern::AnyAtom), "{written}");
        match binder {
            "wildcard" => assert!(matches!(&inner.node, Pattern::Wildcard)),
            _ => assert!(matches!(&inner.node, Pattern::Pinned(var) if var.name == "module")),
        }
    }
}

#[test]
fn a_struct_expression_naming_its_module_with_a_variable_underscore_or_pin_is_refused_as_elixir_words_it() {
    for (written, named) in [("%module{}", "module"), ("%_{}", "_"), ("%^module{}", "^module")] {
        let (root, sources) = grouped_function_root("struct_expr.fz", &format!("def f(module), do: {written}\n"));
        let error = derive_function_surface(&root, &sources).expect_err("only a pattern may name a module so");
        let expected = format!("expected struct name to be a compile time atom or alias, got: {named}");
        assert!(error.to_string().contains(&expected), "{written}: {error}");
    }
}

#[test]
fn a_struct_named_by_a_call_or_a_literal_is_refused_as_elixir_words_it() {
    for (written, named) in [
        ("%g(1){}", "g(1)"),
        ("%1{}", "1"),
        ("%\"a\"{}", "\"a\""),
        ("%A.b(){}", "A.b()"),
    ] {
        let (root, sources) = grouped_function_root("struct_expr.fz", &format!("def f(), do: {written}\n"));
        let error = derive_function_surface(&root, &sources).expect_err("the name is no module");
        let expected = format!("expected struct name to be a compile time atom or alias, got: {named}");
        assert!(error.to_string().contains(&expected), "{written}: {error}");

        let (root, sources) = grouped_function_root("struct_pattern.fz", &format!("def f({written}), do: 1\n"));
        let error = derive_function_surface(&root, &sources).expect_err("the name is no module and binds none");
        let expected =
            format!("expected struct name in a match to be a compile time atom, alias or a variable, got: {named}");
        assert!(error.to_string().contains(&expected), "{written}: {error}");
    }
}

#[test]
fn source_less_ast_child_stays_source_less_under_a_spanned_parent() {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("generated-child.fz"), "def main(), do: generated\n");
    let heap = std::rc::Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let parent_meta = QuotedSourceMetadata {
        span: Some(crate::source::Span::new(version, 0, 24)),
        ..QuotedSourceMetadata::default()
    };
    let generated_meta = QuotedSourceMetadata {
        span: Some(crate::source::Span::DUMMY),
        ..QuotedSourceMetadata::default()
    };
    let head = builder.call("main", &parent_meta, &[]);
    let body = builder.variable(&Var::user("generated"), &generated_meta);
    let do_entry = builder.keyword("do", body);
    let options = builder.list(&[do_entry]);
    let function = builder.call("def", &parent_meta, &[head, options]);
    let items = builder.list(&[function]);
    let root = builder.root(items);

    let surface = derive_function_surface(&root, &sources).expect("generated child decodes");
    assert!(
        surface.clauses[0].body.span.is_dummy(),
        "missing child provenance must not be reconstructed from its parent"
    );
}

/// A macro's quoted fragment gets rematerialized into a caller's heap by
/// `world::run_macro_on_source` -- byte offsets intact -- and decoded there
/// against the World's authoritative `SourceMap`. The token tuple carries its
/// exact immutable version rather than accepting provenance from the decode
/// site. This test lexes a fragment under one real submitted `SourceVersion`
/// and asserts the decoded token span keeps that version -- there is no
/// decode-time source identity that could override it.
#[test]
fn a_decoded_token_span_retains_its_exact_source_version() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = super::Compiler2::new(tel);
    let source = "def tmpl(), do: x :: integer\n";
    let owner = compiler.submit_code(super::CodeSubmission {
        name: Some("macro_file.fz".to_string()),
        text: source.to_string(),
    });
    let version = compiler
        .world()
        .source_version(owner)
        .expect("submitted source version");

    let source_map = compiler.world().source_map();
    let root = parse_quoted_program(&source_map.borrow(), version, compiler.telemetry()).expect("quoted parse");
    let items = root.cursor().list_items().expect("top-level items");
    let item_roots = items.into_iter().map(|item| item.root()).collect::<Vec<_>>();
    let grouped = root.interned_list_subroot(&item_roots);

    let surface = derive_function_surface(&grouped, &source_map.borrow()).expect("derive function surface");

    let Expr::Ascribe(_, type_expr) = &surface.clauses[0].body.node else {
        panic!("expected an ascribed body expression");
    };
    let token = type_expr
        .0
        .first()
        .expect("type expr body should carry at least one token");
    assert_eq!(
        token.span.source_version, version,
        "a decoded token must retain the immutable source version it was lexed from"
    );
}

/// AST-node metadata carries the same exact immutable version as token
/// payloads. The decoder reads that version from the node itself; no lexical
/// publisher or caller can reattach the node to a different source.
#[test]
fn a_decoded_ast_node_meta_span_retains_its_exact_source_version() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = super::Compiler2::new(tel);
    let source = "def tmpl(), do: x :: integer\n";
    let owner = compiler.submit_code(super::CodeSubmission {
        name: Some("macro_file.fz".to_string()),
        text: source.to_string(),
    });
    let version = compiler
        .world()
        .source_version(owner)
        .expect("submitted source version");

    let source_map = compiler.world().source_map();
    let root = parse_quoted_program(&source_map.borrow(), version, compiler.telemetry()).expect("quoted parse");
    let items = root.cursor().list_items().expect("top-level items");
    let item_roots = items.into_iter().map(|item| item.root()).collect::<Vec<_>>();
    let grouped = root.interned_list_subroot(&item_roots);

    let surface = derive_function_surface(&grouped, &source_map.borrow()).expect("derive function surface");

    let body_span = surface.clauses[0].body.span;
    assert_eq!(
        body_span.source_version, version,
        "a decoded expression must retain the immutable source version it was parsed from"
    );
}

// ----- `<>` and `++` in patterns -----------------------------------------

fn surface_of(text: &str) -> crate::function_surface::FunctionSurface {
    let (root, sources) = grouped_function_root("concat_pattern.fz", text);
    derive_function_surface(&root, &sources).expect("derive function surface")
}

fn refusal_of(text: &str) -> (crate::compiler2::QuotedSourceError, String) {
    let (root, sources) = grouped_function_root("concat_pattern.fz", text);
    let error = derive_function_surface(&root, &sources).expect_err("the pattern is refused");
    let covered = error
        .span()
        .map(|span| sources.code(span.source_version).bytes[span.start as usize..span.end as usize].to_string())
        .unwrap_or_default();
    (error, covered)
}

/// A pattern rendered as text, spans left out, so two spellings can be
/// compared for being the same pattern.
fn shape(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Var(var) => var.name.clone(),
        Pattern::Pinned(var) => format!("^{}", var.name),
        Pattern::Both(left, right) => format!("{} = {}", shape(&left.node), shape(&right.node)),
        Pattern::Int(value) => value.to_string(),
        Pattern::Binary(bytes) => format!("{:?}", String::from_utf8_lossy(bytes)),
        Pattern::List(items, tail) => {
            let items = items
                .iter()
                .map(|item| shape(&item.node))
                .collect::<Vec<_>>()
                .join(", ");
            match tail {
                Some(tail) => format!("[{items} | {}]", shape(&tail.node)),
                None => format!("[{items}]"),
            }
        }
        Pattern::Bitstring(fields) => {
            let fields = fields
                .iter()
                .map(|field| {
                    format!(
                        "{}::{:?}/{:?}",
                        shape(&field.value.node),
                        field.spec.ty,
                        field.spec.size
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("<<{fields}>>")
        }
        other => format!("{other:?}"),
    }
}

fn head_shape(text: &str) -> String {
    shape(&surface_of(text).clauses[0].params[0].node)
}

fn case_shape(clause_pattern: &str) -> String {
    let surface = surface_of(&format!(
        "def f(s) do\n  case s do\n    {clause_pattern} -> 1\n  end\nend\n"
    ));
    let Expr::Case(_, clauses) = &surface.clauses[0].body.node else {
        panic!("expected a case body");
    };
    shape(&clauses[0].pattern.node)
}

#[test]
fn a_prefix_in_a_function_head_is_the_bitstring_it_stands_for() {
    assert_eq!(
        head_shape("def f(\"--\" <> r), do: r\n"),
        head_shape("def f(<<\"--\", r::binary>>), do: r\n"),
    );
}

#[test]
fn a_prefix_in_a_case_clause_is_the_bitstring_it_stands_for() {
    assert_eq!(case_shape("\"--\" <> r"), case_shape("<<\"--\", r::binary>>"));
}

#[test]
fn a_prefix_in_a_match_is_the_bitstring_it_stands_for() {
    let surface = surface_of("def f(s) do\n  \"--\" <> r = s\n  r\nend\n");
    let Expr::Block(exprs) = &surface.clauses[0].body.node else {
        panic!("expected a block body");
    };
    let Expr::Match(pattern, _) = &exprs[0].node else {
        panic!("expected a match");
    };
    assert_eq!(
        shape(&pattern.node),
        head_shape("def f(<<\"--\", r::binary>>), do: r\n")
    );
}

#[test]
fn a_chain_of_prefixes_flattens_into_one_bitstring() {
    let flat = "<<\"a\", \"b\", r::binary>>";
    assert_eq!(case_shape("\"a\" <> \"b\" <> r"), case_shape(flat));
    assert_eq!(case_shape("\"a\" <> (\"b\" <> r)"), case_shape(flat));
    assert_eq!(
        head_shape("def f(\"a\" <> \"b\" <> r), do: r\n"),
        head_shape(&format!("def f({flat}), do: r\n"))
    );
}

#[test]
fn an_empty_prefix_binds_the_whole_subject() {
    assert_eq!(case_shape("\"\" <> r"), case_shape("<<\"\", r::binary>>"));
}

#[test]
fn a_literal_alone_after_the_operator_matches_only_that_literal() {
    assert_eq!(case_shape("\"--\" <> \"\""), case_shape("<<\"--\", \"\">>"));
}

#[test]
fn a_bitstring_after_the_operator_continues_the_same_bitstring() {
    assert_eq!(
        case_shape("\"--\" <> <<c, r::binary>>"),
        case_shape("<<\"--\", c, r::binary>>")
    );
}

#[test]
fn a_pinned_prefix_is_sized_by_its_pinned_value() {
    let pinned = case_shape("^p <> r");
    assert_eq!(pinned, case_shape("<<^p::binary, r::binary>>"));
    assert!(
        pinned.contains("ByteSizeOf"),
        "the pinned segment names the value whose byte size it takes: {pinned}"
    );
}

#[test]
fn a_literal_list_before_plus_plus_is_the_list_pattern_it_stands_for() {
    assert_eq!(case_shape("[1, 2] ++ r"), case_shape("[1, 2 | r]"));
    assert_eq!(case_shape("[1] ++ [2] ++ r"), case_shape("[1, 2 | r]"));
    assert_eq!(case_shape("[a] ++ r"), case_shape("[a | r]"));
    assert_eq!(case_shape("[1] ++ [2]"), case_shape("[1, 2]"));
    assert_eq!(case_shape("[] ++ r"), case_shape("r"));
    assert_eq!(
        head_shape("def f([1, 2] ++ r), do: r\n"),
        head_shape("def f([1, 2 | r]), do: r\n")
    );
}

#[test]
fn a_user_written_kernel_concat_call_is_not_the_operator() {
    let (error, covered) = refusal_of("def f(s) do\n  case s do\n    Kernel.<>(\"a\", r) -> r\n  end\nend\n");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_CONCAT_PATTERN_OPERAND),
        "{error}"
    );
    assert!(covered.contains("Kernel.<>"), "span covers the call: {covered:?}");
}

#[test]
fn a_user_written_kernel_list_concat_call_is_not_the_operator() {
    let (error, _) = refusal_of("def f(s) do\n  case s do\n    Kernel.++([1], r) -> r\n  end\nend\n");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_CONCAT_PATTERN_OPERAND),
        "{error}"
    );
}

fn assert_refused(pattern: &str, message: &str, covered: &str) {
    let (error, text) = refusal_of(&format!("def f(s) do\n  case s do\n    {pattern} -> 1\n  end\nend\n"));
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_CONCAT_PATTERN_OPERAND),
        "{pattern}: {error}"
    );
    assert_eq!(error.to_string(), message, "{pattern}");
    assert_eq!(text, covered, "{pattern}: span");
}

#[test]
fn a_variable_before_the_binary_operator_is_refused_where_it_stands() {
    assert_refused(
        "a <> r",
        "cannot perform prefix match because the left operand of <> has unknown size. The left operand of <> inside a match should either be a literal binary or an existing variable with the pin operator (such as ^some_var). Got: a",
        "a",
    );
}

#[test]
fn an_underscore_before_the_binary_operator_is_refused_where_it_stands() {
    assert_refused(
        "_ <> r",
        "cannot perform prefix match because the left operand of <> has unknown size. The left operand of <> inside a match should either be a literal binary or an existing variable with the pin operator (such as ^some_var). Got: _",
        "_",
    );
}

#[test]
fn a_variable_inside_a_chain_is_refused_where_it_stands() {
    assert_refused(
        "\"a\" <> b <> r",
        "cannot perform prefix match because the left operand of <> has unknown size. The left operand of <> inside a match should either be a literal binary or an existing variable with the pin operator (such as ^some_var). Got: b",
        "b",
    );
}

#[test]
fn a_number_operand_of_the_binary_operator_is_refused() {
    assert_refused("1 <> r", "expected binary argument in <> operator but got: 1", "1 <> r");
}

#[test]
fn an_atom_operand_of_the_binary_operator_is_refused() {
    assert_refused(
        "\"a\" <> :b",
        "expected binary argument in <> operator but got: :b",
        "\"a\" <> :b",
    );
}

#[test]
fn a_list_operand_of_the_binary_operator_is_refused() {
    assert_refused(
        "[1] <> r",
        "expected binary argument in <> operator but got: [1]",
        "[1] <> r",
    );
}

#[test]
fn a_tuple_operand_of_the_binary_operator_is_refused_where_it_stands() {
    assert_refused(
        "{1} <> r",
        "a bitstring only accepts binaries, numbers, and variables inside a match, got: {1}",
        "{1}",
    );
}

#[test]
fn a_variable_before_plus_plus_is_refused_where_it_stands() {
    assert_refused(
        "a ++ r",
        "invalid argument for ++ operator inside a match, expected a literal proper list, got: a",
        "a",
    );
}

#[test]
fn a_binary_before_plus_plus_is_refused() {
    assert_refused(
        "\"a\" ++ r",
        "invalid argument for ++ operator inside a match, expected a literal proper list, got: \"a\"",
        "\"a\" ++ r",
    );
}

#[test]
fn an_improper_list_before_plus_plus_is_refused() {
    assert_refused(
        "[1 | t] ++ r",
        "invalid argument for ++ operator inside a match, expected a literal proper list, got: [1 | t]",
        "[1 | t] ++ r",
    );
}

#[test]
fn a_variable_inside_a_plus_plus_chain_is_refused_where_it_stands() {
    assert_refused(
        "[1] ++ a ++ r",
        "invalid argument for ++ operator inside a match, expected a literal proper list, got: a",
        "a",
    );
}

fn assert_pin_refused(pattern: &str, message: &str, covered: &str) {
    let (error, text) = refusal_of(&format!("def f(s) do\n  case s do\n    {pattern} -> 1\n  end\nend\n"));
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_INVALID_PIN),
        "{pattern}: {error}"
    );
    assert_eq!(error.to_string(), message, "{pattern}");
    assert_eq!(text, covered, "{pattern}: span");
}

#[test]
fn a_pin_of_anything_but_a_variable_is_refused_as_it_is_written() {
    for pin in [
        "^1", "^-1", "^\"s\"", "^:a", "^Foo", "^foo()", "^a.b", "^{a, b}", "^[a]", "^%{}",
    ] {
        let message = format!("invalid argument for unary operator ^, expected an existing variable, got: {pin}");
        for pattern in [pin.to_string(), format!("{{:ok, {pin}}}"), format!("%{{k: {pin}}}")] {
            assert_pin_refused(&pattern, &message, pin);
        }
    }
}

#[test]
fn a_pinned_underscore_is_refused_at_the_underscore() {
    assert_pin_refused(
        "^_",
        "invalid use of _. _ can only be used inside patterns to ignore values and cannot be used in expressions. Make sure you are inside a pattern or change it accordingly",
        "_",
    );
}

/// A function head the way the expander leaves it after rewriting the one
/// operator in its first parameter: the stamped call instead of the bare
/// operator.
fn stamped_head_shape(text: &str) -> String {
    use super::source_sugar::rewrite_source_sugar;
    let (root, sources) = grouped_function_root("stamped_concat.fz", text);
    let def = root.cursor().list_items().expect("items").remove(0);
    let def_node = def.ast_node(&sources).expect("def").expect("def node");
    let def_args = def_node.tail.list_items().expect("def args");
    let head_node = def_args[0].ast_node(&sources).expect("head").expect("head node");
    let operator = head_node.tail.list_items().expect("head args").remove(0);
    let operator_node = operator.ast_node(&sources).expect("operator").expect("operator node");
    let rewritten = rewrite_source_sugar(
        &root,
        operator.root(),
        &operator_node,
        &sources,
        super::quoted_expander::ExpansionContext::Match,
    )
    .expect("rewrite")
    .expect("the operator is source sugar");
    let builder = root.builder();
    let head = builder.tuple(&[head_node.head.root(), head_node.meta.root(), builder.list(&[rewritten])]);
    let def = builder.tuple(&[
        def_node.head.root(),
        def_node.meta.root(),
        builder.list(&[head, def_args[1].root()]),
    ]);
    let grouped = root.interned_list_subroot(&[def]);
    shape(&derive_function_surface(&grouped, &sources).expect("derive").clauses[0].params[0].node)
}

#[test]
fn the_expanders_stamped_call_is_the_operator_it_was_made_from() {
    for (stamped, bare) in [
        ("def f(\"--\" <> r), do: r\n", "def f(<<\"--\", r::binary>>), do: r\n"),
        (
            "def f(\"a\" <> \"b\" <> r), do: r\n",
            "def f(<<\"a\", \"b\", r::binary>>), do: r\n",
        ),
        ("def f(^p <> r), do: r\n", "def f(<<^p::binary, r::binary>>), do: r\n"),
        ("def f([1, 2] ++ r), do: r\n", "def f([1, 2 | r]), do: r\n"),
        ("def f([1] ++ [2] ++ r), do: r\n", "def f([1, 2 | r]), do: r\n"),
    ] {
        assert_eq!(stamped_head_shape(stamped), head_shape(bare), "{stamped}");
    }
}

/// Intent: `=` in a pattern keeps both sides as patterns, in source order,
/// whichever side is the variable.
#[test]
fn an_equals_in_a_head_pattern_decodes_both_sides_as_patterns() {
    assert_eq!(head_shape("def f(m = [h | _]), do: m\n"), "m = [h | _]");
    assert_eq!(head_shape("def f([h | _] = m), do: m\n"), "[h | _] = m");
    assert_eq!(
        head_shape("def f([h | _] = [_, x | _] = l), do: l\n"),
        "[h | _] = [_, x | _] = l"
    );
}

#[test]
fn an_equals_in_a_case_pattern_decodes_both_sides_as_patterns() {
    assert_eq!(case_shape("[h | _] = [_ | t]"), "[h | _] = [_ | t]");
}

/// The body and rescue clauses of a `try` whose rescue section is
/// `rescue_clauses`, decoded the way a function body is.
fn try_of(rescue_clauses: &str) -> (Expr, Vec<crate::ast::RescueClause>) {
    let surface = surface_of(&format!(
        "def f() do\n  try do\n    1\n  rescue\n{rescue_clauses}\n  end\nend\n"
    ));
    let Expr::Try { body, rescue, .. } = &surface.clauses[0].body.node else {
        panic!("expected a try, got {:?}", surface.clauses[0].body.node);
    };
    (body.node.clone(), rescue.clone())
}

fn rescue_shape(clause: &crate::ast::RescueClause) -> (Option<String>, Vec<String>) {
    (
        clause.binding.as_ref().map(|binding| binding.node.name.clone()),
        clause
            .exceptions
            .iter()
            .map(|exception| match &exception.node {
                crate::ast::ModuleTarget::Unresolved(name) => name.atom_name(),
                recorded => panic!("an alias as written names no module yet: {recorded}"),
            })
            .collect(),
    )
}

#[test]
fn the_five_rescue_head_shapes_decode_to_a_binding_and_an_exception_list() {
    let (body, rescue) = try_of(
        "    e -> 1\n    ArgumentError -> 2\n    [ArgumentError, RuntimeError] -> 3\n    e in ArgumentError -> 4\n    e in [ArgumentError, RuntimeError] -> 5",
    );
    assert!(matches!(body, Expr::Int(1)), "{body:?}");
    let shapes = rescue.iter().map(rescue_shape).collect::<Vec<_>>();
    let name = |alias: &str| format!("Elixir.{alias}");
    assert_eq!(
        shapes,
        vec![
            (Some("e".to_string()), vec![]),
            (None, vec![name("ArgumentError")]),
            (None, vec![name("ArgumentError"), name("RuntimeError")]),
            (Some("e".to_string()), vec![name("ArgumentError")]),
            (Some("e".to_string()), vec![name("ArgumentError"), name("RuntimeError")]),
        ]
    );
}

#[test]
fn a_wildcard_rescue_head_binds_nothing_and_catches_everything() {
    let (_, rescue) = try_of("    _ -> 1");
    assert_eq!(
        rescue.iter().map(rescue_shape).collect::<Vec<_>>(),
        vec![(None, vec![])]
    );
}

fn try_refusal(source: &str) -> (Option<crate::diag::codes::DiagCode>, String) {
    let (error, _) = refusal_of(source);
    (error.user_code(), error.to_string())
}

#[test]
fn a_rescue_head_outside_the_five_shapes_is_refused_with_elixirs_words() {
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  rescue\n    %{} -> 2\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "invalid \"rescue\" clause. The clause should match on an alias, a variable or be in the \"var in [alias]\" format. Got: %{}".to_string()
        )
    );
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  rescue\n    e in 1 -> 2\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "invalid \"rescue\" clause. The clause should match on an alias, a variable or be in the \"var in [alias]\" format. Got: e in 1".to_string()
        )
    );
}

#[test]
fn a_try_with_only_a_do_block_is_refused_with_elixirs_words() {
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "missing :catch/:rescue/:after option in \"try\"".to_string()
        )
    );
}

#[test]
fn a_try_section_given_twice_is_refused_with_elixirs_words() {
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  rescue\n    e -> 2\n  rescue\n    e -> 3\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "duplicate \"rescue\" clauses given for \"try\"".to_string()
        )
    );
}

#[test]
fn a_rescue_section_that_is_not_clauses_is_refused_with_elixirs_words() {
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  rescue\n    2\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "invalid \"rescue\" block in \"try\", it expects \"pattern -> expr\" clauses".to_string()
        )
    );
}

#[test]
fn a_catch_clause_with_one_head_is_a_throw_clause_and_with_two_names_its_kind() {
    let surface = surface_of(
        "def f() do\n  try do\n    1\n  catch\n    v -> v\n    :exit, r -> r\n    k, v when k == :error -> v\n    w when w > 1 -> w\n  end\nend\n",
    );
    let Expr::Try { catch, .. } = &surface.clauses[0].body.node else {
        panic!("expected a try, got {:?}", surface.clauses[0].body.node);
    };
    assert_eq!(catch.len(), 4);
    let kinds = catch.iter().map(|clause| &clause.kind.node).collect::<Vec<_>>();
    assert!(
        matches!(kinds[0], Pattern::Atom(kind) if kind == "throw"),
        "one head means a throw: {kinds:?}"
    );
    assert!(matches!(kinds[1], Pattern::Atom(kind) if kind == "exit"), "{kinds:?}");
    assert!(matches!(kinds[2], Pattern::Var(_)), "{kinds:?}");
    let guarded = catch.iter().map(|clause| clause.guard.is_some()).collect::<Vec<_>>();
    assert_eq!(guarded, [false, false, true, true], "a guard belongs to its clause");
}

#[test]
fn a_catch_clause_of_three_heads_is_refused_with_elixirs_words() {
    for source in [
        "def f() do\n  try do\n    1\n  catch\n    a, b, c -> 2\n  end\nend\n",
        "def f() do\n  try do\n    1\n  catch\n    a, b, c when true -> 2\n  end\nend\n",
        "def f() do\n  try do\n    1\n  catch\n    -> 2\n  end\nend\n",
    ] {
        assert_eq!(
            try_refusal(source),
            (
                Some(crate::diag::codes::PARSE_INVALID_TRY),
                "expected one or two args for :catch clauses (->) in \"try\"".to_string()
            ),
            "{source}"
        );
    }
}

#[test]
fn a_catch_section_that_is_not_clauses_is_refused_with_elixirs_words() {
    for source in [
        "def f() do\n  try do\n    1\n  catch\n    :x\n  end\nend\n",
        "def f() do\n  try do\n    1\n  catch\n  end\nend\n",
    ] {
        assert_eq!(
            try_refusal(source),
            (
                Some(crate::diag::codes::PARSE_INVALID_TRY),
                "expected -> clauses for :catch in \"try\"".to_string()
            ),
            "{source}"
        );
    }
}

#[test]
fn an_else_section_that_is_not_clauses_is_refused_with_elixirs_words() {
    assert_eq!(
        try_refusal("def f() do\n  try do\n    1\n  rescue\n    e -> 2\n  else\n    3\n  end\nend\n"),
        (
            Some(crate::diag::codes::PARSE_INVALID_TRY),
            "expected -> clauses for :else in \"try\"".to_string()
        )
    );
}

#[test]
fn an_after_or_else_section_given_twice_is_refused_with_elixirs_words() {
    for (section, clauses) in [("after", "1"), ("else", "v -> v")] {
        let source = format!(
            "def f() do\n  try do\n    1\n  {section}\n    {clauses}\n  {section}\n    {clauses}\n  end\nend\n"
        );
        assert_eq!(
            try_refusal(&source),
            (
                Some(crate::diag::codes::PARSE_INVALID_TRY),
                format!("duplicate \"{section}\" clauses given for \"try\"")
            ),
            "{section}"
        );
    }
}

#[test]
fn rescue_else_and_after_decode_beside_the_body_in_any_section_order() {
    let surface = surface_of(
        "def f() do\n  try do\n    1\n  after\n    4\n  else\n    1 -> 2\n    n -> n\n  rescue\n    e -> 3\n  end\nend\n",
    );
    let Expr::Try {
        body,
        rescue,
        else_clauses,
        after,
        ..
    } = &surface.clauses[0].body.node
    else {
        panic!("expected a try, got {:?}", surface.clauses[0].body.node);
    };
    assert!(matches!(body.node, Expr::Int(1)), "{body:?}");
    assert_eq!(rescue.len(), 1);
    assert_eq!(else_clauses.len(), 2);
    assert!(matches!(after.as_deref().map(|after| &after.node), Some(Expr::Int(4))));
}

fn decoded_var(
    build: impl FnOnce(&super::QuotedSourceBuilder) -> fz_runtime::any_value::Stored,
) -> Result<Var, super::QuotedSourceError> {
    let heap = std::rc::Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let root = builder.root(build(&builder));
    let expr =
        super::quoted_function::decode_standalone_expr(&root.cursor(), None, &crate::source::SourceMap::default())?;
    match expr.node {
        Expr::Var(var) => Ok(var),
        other => panic!("expected a variable, got {other:?}"),
    }
}

#[test]
fn every_variable_identity_survives_writing_and_reading_back() {
    use crate::ast::{AtomName, VarContext, VarCounter};
    let identities = [
        VarContext::user(),
        VarContext {
            context: Some(AtomName::from("Elixir.Main")),
            counter: None,
        },
        VarContext {
            context: Some(AtomName::from("Elixir.Gen")),
            counter: Some(VarCounter::Module {
                module: AtomName::from("Elixir.Main"),
                n: -3,
            }),
        },
        VarContext {
            context: Some(AtomName::from("Elixir.Gen")),
            counter: Some(VarCounter::Integer(41)),
        },
        VarContext::minted("fz_source_sugar", 2),
    ];
    for context in identities {
        let var = Var {
            name: "x".to_string(),
            context,
        };
        let read = decoded_var(|builder| builder.variable(&var, &QuotedSourceMetadata::default())).expect("read back");
        assert_eq!(read, var, "a variable reads back as the variable written");
    }
}

#[test]
fn a_variable_built_by_hand_reads_as_elixir_names_it() {
    use crate::ast::{AtomName, VarContext, VarCounter};
    let read = decoded_var(|b| {
        let counter = b.tuple(&[b.atom("Elixir.Main"), b.int(7)]);
        let meta = b.list(&[b.tuple(&[b.atom("counter"), counter])]);
        b.tuple(&[b.atom("x"), meta, b.atom("Elixir.Gen")])
    })
    .expect("decodes");
    assert_eq!(
        read.context,
        VarContext {
            context: Some(AtomName::from("Elixir.Gen")),
            counter: Some(VarCounter::Module {
                module: AtomName::from("Elixir.Main"),
                n: 7
            }),
        },
        "`{{:x, [counter: {{Main, 7}}], Gen}}` is Gen's x, claimed by Main's seventh expansion"
    );
    let user = decoded_var(|b| b.tuple(&[b.atom("x"), b.list(&[]), b.nil()])).expect("decodes");
    assert!(
        user.context.is_user(),
        "`{{:x, [], nil}}` is the variable the user writes"
    );
}

#[test]
fn a_counter_that_is_neither_an_integer_nor_a_module_pair_is_refused() {
    let error = decoded_var(|b| {
        let meta = b.list(&[b.tuple(&[b.atom("counter"), b.atom("bad")])]);
        b.tuple(&[b.atom("x"), meta, b.atom("Elixir.Gen")])
    })
    .unwrap_err();
    assert!(error.to_string().contains("a variable's counter must be"), "{error}");
}

#[test]
fn a_receive_with_only_an_after_clause_decodes_to_no_message_clauses_and_an_after() {
    let surface = surface_of("def f() do\n  receive do\n  after 20 -> :ok\n  end\nend\n");
    let Expr::Receive { clauses, after } = &surface.clauses[0].body.node else {
        panic!("expected a receive");
    };
    assert!(clauses.is_empty(), "no message clause was written");
    assert!(after.is_some(), "the after clause is kept");
}

#[test]
fn a_macros_caller_and_a_handlers_stacktrace_read_the_enclosing_scope_whatever_quote_wrote_them() {
    use crate::ast::{AtomName, VarContext};
    for name in [crate::ast::CALLER, crate::ast::STACKTRACE] {
        let written = Var {
            name: name.to_string(),
            context: VarContext {
                context: Some(AtomName::from("Elixir.Record")),
                counter: None,
            },
        };
        let read =
            decoded_var(|builder| builder.variable(&written, &QuotedSourceMetadata::default())).expect("read back");
        assert_eq!(read, Var::user(name), "{name} is no quote's hygienic variable");
    }
}

const NUMERIC_PREDICATE: &str = r#"
@spec numeric(integer) :: true
def numeric(x) when is_integer(x), do: true

@spec numeric(float) :: true
def numeric(x) when is_float(x), do: true

@spec numeric(any) :: false
def numeric(_), do: false
"#;

#[test]
fn a_spec_above_a_clause_is_that_clauses_spec_and_stays_in_the_functions_set() {
    let (root, sources) = grouped_function_root("numeric.fz", NUMERIC_PREDICATE);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    assert_eq!(surface.clauses.len(), 3);
    for clause in &surface.clauses {
        assert_eq!(clause.specs.len(), 1, "each clause carries the one spec above it");
    }
    let answers = surface
        .clauses
        .iter()
        .map(|clause| matches!(clause.specs[0].result_body_tokens.0.as_slice(), [token] if matches!(token.tok, Tok::True)))
        .collect::<Vec<_>>();
    assert_eq!(answers, [true, true, false]);
    assert_eq!(surface.specs.len(), 3, "the function-wide set still lists every spec");
}

#[test]
fn successive_clauses_inherit_their_groups_specs_until_the_next_declaration() {
    let source = r#"
def scale(:auto), do: 1.0
@spec scale(integer()) :: float()
def scale(0), do: 0.0
def scale(n) when is_integer(n), do: n * 1.5
@spec scale(float()) :: float()
def scale(n) when is_float(n), do: n
def scale(_), do: 0.0
"#;
    let (root, sources) = grouped_function_root("scale.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");
    let [before, zero, integer, float, fallback] = surface.clauses.as_slice() else {
        panic!("all five clauses belong to scale/1");
    };

    assert!(before.specs.is_empty(), "a later spec does not attach backwards");
    assert_eq!(zero.specs.len(), 1);
    assert_eq!(integer.specs, zero.specs);
    assert_eq!(float.specs.len(), 1);
    assert_ne!(float.specs, zero.specs);
    assert_eq!(fallback.specs, float.specs);
    assert_eq!(surface.specs.len(), 2, "each spec is declared once");
}

#[test]
fn overloaded_specs_above_one_clause_all_belong_to_it() {
    let source = "@spec twice(integer) :: integer\n@spec twice(float) :: float\ndef twice(x), do: x * 2\n";
    let (root, sources) = grouped_function_root("twice.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive function surface");

    assert_eq!(surface.clauses[0].specs.len(), 2);
}

fn predicate_of(source: &str) -> Option<crate::compiler2::identity::TypePredicate> {
    let (root, sources) = grouped_function_root("predicate.fz", source);
    super::quoted_function::type_predicate(&root, &sources).expect("the source reads")
}

#[test]
fn clauses_that_each_spec_a_literal_answer_are_a_type_predicate() {
    let predicate = predicate_of(NUMERIC_PREDICATE).expect("a type predicate");

    let answers = predicate.clauses.iter().map(|(_, answer)| *answer).collect::<Vec<_>>();
    assert_eq!(answers, [true, true, false]);
}

#[test]
fn a_function_is_not_a_type_predicate_unless_every_clause_has_its_own_literal_spec() {
    let no_negation = "@spec p(integer) :: true\ndef p(x) when is_integer(x), do: true\n@spec p(float) :: true\ndef p(x) when is_float(x), do: true\n";
    let boolean_result = "@spec p(integer) :: boolean\ndef p(x) when is_integer(x), do: true\n@spec p(any) :: boolean\ndef p(_), do: false\n";
    let last_not_any = "@spec p(integer) :: true\ndef p(x) when is_integer(x), do: true\n@spec p(float) :: false\ndef p(_), do: false\n";
    let false_first =
        "@spec p(any) :: false\ndef p(_), do: false\n@spec p(integer) :: true\ndef p(x) when is_integer(x), do: true\n";
    let one_spec_for_two_clauses =
        "@spec p(any) :: false\ndef p(x) when is_integer(x), do: true\ndef p(_), do: false\n";
    let two_parameters = "@spec p(integer, integer) :: true\ndef p(x, y), do: true\n@spec p(any, any) :: false\ndef p(_, _), do: false\n";

    for (label, source) in [
        ("no false clause", no_negation),
        ("boolean results", boolean_result),
        ("last domain is not any", last_not_any),
        ("false clause first", false_first),
        ("a clause without its own spec", one_spec_for_two_clauses),
        ("two parameters", two_parameters),
    ] {
        assert!(predicate_of(source).is_none(), "{label}");
    }
}

/// The `(name, parameter types, result)` an `@spec` line declares, each type
/// written as the space-joined spelling of its tokens.
fn spec_head(spec_line: &str, def_line: &str) -> Result<(String, Vec<String>, String), String> {
    fn spell(body: &[crate::parser::lexer::Token]) -> String {
        body.iter()
            .map(|token| match &token.tok {
                Tok::Ident(name) | Tok::Upper(name) => name.clone(),
                Tok::Int(value) => value.to_string(),
                other => crate::parser::lexer::function_name(other)
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("{other:?}")),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }
    let source = format!("{spec_line}\n{def_line}\n");
    let tel = ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("spec_head.fz"), source.as_str());
    let root = parse_quoted_program(&sources, version, &tel).map_err(|error| format!("{error:?}"))?;
    let items = root.cursor().list_items().expect("top-level items");
    let item_roots = items.into_iter().map(|item| item.root()).collect::<Vec<_>>();
    let grouped = root.interned_list_subroot(&item_roots);
    let surface = derive_function_surface(&grouped, &sources).map_err(|error| format!("{error:?}"))?;
    let spec = &surface.specs[0];
    Ok((
        spec.name.clone(),
        spec.param_body_tokens.iter().map(|body| spell(&body.0)).collect(),
        spell(&spec.result_body_tokens.0),
    ))
}

#[test]
fn a_spec_head_may_name_every_operator_elixir_accepts() {
    for operator in [
        "and", "or", "in", "+", "-", "*", "/", "++", "--", "..", "<>", "==", "!=", "===", "!==", "<", ">", "<=", ">=",
        "|>", "&&", "||", "&&&", "|||", "<<<", ">>>",
    ] {
        let (name, params, result) = spec_head(
            &format!("@spec integer {operator} atom :: boolean"),
            &format!("def a {operator} b, do: a"),
        )
        .unwrap_or_else(|error| panic!("`{operator}` is a spec head: {error}"));
        assert_eq!(name, operator);
        assert_eq!(params, ["integer", "atom"], "operands of `{operator}`");
        assert_eq!(result, "boolean");
    }
}

#[test]
fn a_spec_head_may_call_a_prefix_operator() {
    for operator in ["not", "!", "+", "-"] {
        let (name, params, _) = spec_head(
            &format!("@spec {operator}(integer) :: integer"),
            &format!("def {operator}(a), do: a"),
        )
        .unwrap_or_else(|error| panic!("`{operator}(a)` is a spec head: {error}"));
        assert_eq!(name, operator);
        assert_eq!(params, ["integer"]);
    }
}

#[test]
fn a_spec_head_may_apply_not_and_bang_without_parens() {
    for operator in ["not", "!"] {
        let (name, params, result) = spec_head(
            &format!("@spec {operator} boolean :: boolean"),
            &format!("def {operator}(a), do: a"),
        )
        .unwrap_or_else(|error| panic!("`{operator} a` is a spec head: {error}"));
        assert_eq!(name, operator);
        assert_eq!(params, ["boolean"]);
        assert_eq!(result, "boolean");
    }
}

#[test]
fn a_spec_head_refuses_what_elixir_refuses() {
    for head in [
        "integer when atom",
        "integer <- atom",
        "integer \\\\ atom",
        "integer = atom",
        "integer | atom",
        "+ integer",
        "- integer",
        "and(integer, atom)",
        "in(integer, atom)",
        "integer",
    ] {
        assert!(
            spec_head(&format!("@spec {head} :: boolean"), "def probe(a), do: a").is_err(),
            "`@spec {head} :: boolean` is no spec head"
        );
    }
}

#[test]
fn an_infix_spec_head_splits_at_the_operator_that_binds_loosest() {
    // `..` binds looser than `+`, so the range is the head and `+` is inside
    // its left operand; `|>` binds looser than `in`.
    let cases = [
        (
            "@spec integer + integer .. integer :: t",
            "..",
            ["integer + integer", "integer"],
        ),
        (
            "@spec integer .. integer + integer :: t",
            "..",
            ["integer", "integer + integer"],
        ),
        (
            "@spec integer + integer * integer :: t",
            "+",
            ["integer", "integer * integer"],
        ),
        (
            "@spec integer - integer - integer :: t",
            "-",
            ["integer - integer", "integer"],
        ),
        (
            "@spec integer ++ integer ++ integer :: t",
            "++",
            ["integer", "integer ++ integer"],
        ),
        (
            "@spec integer and integer or integer :: t",
            "or",
            ["integer and integer", "integer"],
        ),
        (
            "@spec integer |> integer in integer :: t",
            "|>",
            ["integer", "integer in integer"],
        ),
        ("@spec not integer + integer :: t", "+", ["not integer", "integer"]),
    ];
    for (line, operator, operands) in cases {
        let (name, params, _) =
            spec_head(line, &format!("def a {operator} b, do: a")).unwrap_or_else(|error| panic!("`{line}`: {error}"));
        assert_eq!(name, operator, "{line}");
        assert_eq!(params, operands, "{line}");
    }
}

#[test]
fn an_infix_spec_head_keeps_a_range_or_bracketed_type_inside_an_operand() {
    let (name, params, _) =
        spec_head("@spec (1..10) + integer :: t", "def a + b, do: a").expect("a parenthesised range operand");
    assert_eq!(name, "+");
    assert_eq!(params.len(), 2);
    assert!(
        params[0].contains(".."),
        "the range stays in the left operand: {params:?}"
    );

    let (name, params, _) = spec_head("@spec [integer] ++ [atom] :: t", "def a ++ b, do: a").expect("list operands");
    assert_eq!(name, "++");
    assert_eq!(params.len(), 2);

    let (name, params, _) =
        spec_head("@spec {integer, atom} in %{a: integer} :: t", "def a in b, do: a").expect("tuple and map operands");
    assert_eq!(name, "in");
    assert_eq!(params.len(), 2);
}

#[test]
fn a_prefix_call_head_is_read_only_when_its_parens_close_the_head() {
    let (name, params, _) =
        spec_head("@spec -(integer) + integer :: t", "def a + b, do: a").expect("a unary operand of an infix head");
    assert_eq!(name, "+");
    assert_eq!(params.len(), 2);
}

/// An anonymous function has one arity. A clause that takes a different number
/// of arguments from the first is the user's mistake, reported on that clause.
#[test]
fn an_anonymous_function_clause_of_another_arity_is_refused_where_it_stands() {
    let (error, covered) = refusal_of("def f() do\n  fn x -> x; y when y > 1 -> y; a, b -> {a, b} end\nend\n");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION),
        "{error}"
    );
    assert_eq!(
        error.to_string(),
        "cannot mix clauses with different arities in anonymous functions: the first clause takes 1, this one takes 2"
    );
    assert!(
        covered.starts_with("a, b ->"),
        "span starts at the odd clause: {covered:?}"
    );
}

/// A macro can build a `fn` with no clauses, which no source text spells. It
/// has no arity, so it is refused as the user's mistake.
#[test]
fn an_anonymous_function_without_clauses_is_refused() {
    let heap = std::rc::Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let root = builder.root(builder.call("fn", &QuotedSourceMetadata::default(), &[]));
    let error =
        super::quoted_function::decode_standalone_expr(&root.cursor(), None, &crate::source::SourceMap::default())
            .expect_err("a function needs a clause");
    assert_eq!(
        error.user_code(),
        Some(crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION),
        "{error}"
    );
    assert_eq!(error.to_string(), "an anonymous function needs at least one clause");
}

#[test]
fn a_separate_raises_clause_uses_the_guard_for_wording_and_its_own_spec_for_admission() {
    let source = r#"
@spec copy(binary(), integer()) :: binary()
def copy(subject, n) when is_binary(subject) and is_integer(n) and n >= 0, do: subject
@spec copy(any(), any()) :: no_return()
def copy(_, _), raises: ArgumentError, reason: :badarg
"#;
    let (root, sources) = grouped_function_root("copy.fz", source);
    let surface = derive_function_surface(&root, &sources).expect("derive explicit fallback");
    let [success, failure] = surface.clauses.as_slice() else {
        panic!("the fallback is the final clause");
    };
    assert_eq!(failure.specs.len(), 1);
    assert_ne!(failure.specs, success.specs);
    assert!(failure.guard.is_none());
    assert!(failure.span.start > success.span.end);
    assert!(matches!(failure.body.node, Expr::Call(..)));
}

#[test]
fn a_separate_raises_clause_must_be_the_last_clause() {
    let source = r#"
def copy(b) when is_binary(b), do: b
@spec copy(any()) :: no_return()
def copy(_), raises: ArgumentError, reason: :badarg
def copy(:late), do: :late
"#;
    let (root, sources) = grouped_function_root("copy.fz", source);
    let error = derive_function_surface(&root, &sources).unwrap_err();
    assert!(error.to_string().contains("last clause"), "{error}");
}
