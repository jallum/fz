use super::source_test::assert_quoted_mentions;
use crate::modules::runtime_library;
use crate::parser::lexer::Tok;
use crate::telemetry::ConfiguredTelemetry;
use fz_runtime::any_value::ValueKind;

#[derive(Debug)]
struct ParsedQuoted {
    root: super::QuotedSourceRoot,
    sources: crate::source::SourceMap,
    version: crate::source::SourceVersion,
}

impl std::ops::Deref for ParsedQuoted {
    type Target = super::QuotedSourceRoot;

    fn deref(&self) -> &Self::Target {
        &self.root
    }
}

fn parse_quoted_program(
    source_name: impl AsRef<str>,
    source_text: &str,
    tel: &ConfiguredTelemetry,
) -> Result<ParsedQuoted, super::FrontDoorError> {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(source_name.as_ref()), source_text);
    let root = super::parse_quoted_program(&sources, version, tel)?;
    Ok(ParsedQuoted { root, sources, version })
}

fn parse_quoted_error(
    source_name: impl AsRef<str>,
    source_text: &str,
    tel: &ConfiguredTelemetry,
) -> (super::FrontDoorError, crate::source::SourceVersion) {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(source_name.as_ref()), source_text);
    let error = super::parse_quoted_program(&sources, version, tel).expect_err("quoted parse must fail");
    (error, version)
}

fn head_name(node: &super::QuotedAstNode) -> String {
    node.head.atom_name().expect("ast head atom").to_string()
}

/// The bare `{:., meta, [target, :name]}` head under the no-parens call node
/// `target.name` quotes as.
fn no_parens_remote_head(node: &super::QuotedAstNode) -> super::QuotedAstNode {
    assert_eq!(
        node.tail.list_items().expect("call args").len(),
        0,
        "a no-parens remote call has no arguments"
    );
    assert_eq!(
        node.meta
            .meta_value(super::source::META_NO_PARENS_KEY)
            .expect("meta read")
            .expect("no_parens entry")
            .atom_name()
            .expect("no_parens value"),
        "true"
    );
    node.head
        .trusted_ast_node()
        .expect("head read")
        .expect("the head is the dot node")
}

fn map_value<'a>(
    entries: &'a [(super::QuotedSourceCursor, super::QuotedSourceCursor)],
    key: &str,
) -> &'a super::QuotedSourceCursor {
    entries
        .iter()
        .find(|(entry_key, _)| entry_key.atom_name().ok().as_deref() == Some(key))
        .map(|(_, value)| value)
        .unwrap_or_else(|| panic!("quoted map should contain `{key}`"))
}

fn token_kinds(cursor: &super::QuotedSourceCursor, sources: &crate::source::SourceMap) -> Vec<Tok> {
    super::token_payload::decode_tokens(cursor, sources)
        .expect("decode token payload")
        .into_iter()
        .map(|token| token.tok)
        .collect()
}

fn quoted_shapes(root: &ParsedQuoted) -> Vec<String> {
    root.cursor()
        .list_items()
        .expect("top-level quoted list")
        .iter()
        .map(|cursor| quoted_shape(cursor, &root.sources))
        .collect()
}

fn quoted_shape(cursor: &super::QuotedSourceCursor, sources: &crate::source::SourceMap) -> String {
    match cursor.root().value_kind() {
        ValueKind::INT => cursor.int_value().expect("quoted integer").to_string(),
        ValueKind::FLOAT => cursor.float_value().expect("quoted float").to_string(),
        ValueKind::ATOM => format!(":{}", cursor.atom_name().expect("quoted atom")),
        ValueKind::BITSTRING | ValueKind::BINVIEW => {
            format!("{:?}", cursor.utf8_binary_text().expect("quoted UTF-8 binary"))
        }
        ValueKind::LIST => format!(
            "[{}]",
            cursor
                .list_items()
                .expect("quoted list")
                .iter()
                .map(|cursor| quoted_shape(cursor, sources))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ValueKind::STRUCT => {
            if let Some(node) = cursor.ast_node(sources).expect("quoted AST probe") {
                let head = match node.head.root().value_kind() {
                    ValueKind::ATOM => node.head.atom_name().expect("quoted AST head").to_string(),
                    _ => quoted_shape(&node.head, sources),
                };
                if node.tail.root().value_kind() == ValueKind::LIST {
                    let args = node
                        .tail
                        .list_items()
                        .expect("quoted AST args")
                        .iter()
                        .map(|cursor| quoted_shape(cursor, sources))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{head}({args})")
                } else {
                    format!("${head}")
                }
            } else {
                format!(
                    "{{{}}}",
                    cursor
                        .tuple_items()
                        .expect("quoted tuple")
                        .iter()
                        .map(|cursor| quoted_shape(cursor, sources))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        ValueKind::MAP => format!(
            "%{{{}}}",
            cursor
                .map_entries()
                .expect("quoted map")
                .iter()
                .map(|(key, value)| { format!("{} => {}", quoted_shape(key, sources), quoted_shape(value, sources)) })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        other => panic!("unsupported quoted value in shape assertion: {other:?}"),
    }
}

/// Digs out the `do:` body of the first top-level `defmacro` item:
/// `{head_name, meta, [head, [{:do, body}]]}` -> `body`.
fn macro_do_body(root: &super::QuotedSourceRoot) -> super::QuotedSourceCursor {
    let items = root.cursor().list_items().expect("top-level items");
    let macro_node = items[0].trusted_ast_node().expect("macro cursor").expect("macro node");
    macro_node.tail.list_items().expect("macro args")[1]
        .list_items()
        .expect("macro kw list")[0]
        .tuple_items()
        .expect("do tuple")[1]
        .clone()
}

#[test]
fn compiler2_frontdoor_parses_alias_import_and_require_as_quoted_calls() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "surface.fz",
        "alias Helpers.Tools, as: Tools\nrequire Helpers.Tools\nimport Helpers.Tools, only: [twice: 1]\n",
        &tel,
    )
    .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 3);
    assert_eq!(
        head_name(&items[0].trusted_ast_node().expect("alias cursor").expect("alias node")),
        "alias"
    );
    assert_eq!(
        head_name(
            &items[1]
                .trusted_ast_node()
                .expect("require cursor")
                .expect("require node")
        ),
        "require"
    );
    let import = items[2]
        .trusted_ast_node()
        .expect("import cursor")
        .expect("import node");
    assert_eq!(head_name(&import), "import");

    let import_args = import.tail.list_items().expect("import args");
    let only_kw = import_args[1].list_items().expect("import kw list");
    let only_entry = only_kw[0].tuple_items().expect("only tuple");
    assert_eq!(only_entry[0].atom_name().expect("only key"), "only");
    let filters = only_entry[1].list_items().expect("only filters");
    let pair = filters[0].tuple_items().expect("filter pair");
    assert_eq!(pair[0].atom_name().expect("filter name"), "twice");
    assert_eq!(pair[1].int_value().expect("filter arity"), 1);
}

#[test]
fn compiler2_frontdoor_threads_spans_through_nested_modules() {
    let tel = ConfiguredTelemetry::new();
    let source = "defmodule App do\n  require Helpers\n  defmodule Tools do\n    import Helpers, except: [twice: 1]\n  end\nend\n";
    let root = parse_quoted_program("app.fz", source, &tel).expect("quoted parse");

    let top = root.cursor().list_items().expect("top-level items");
    let app = top[0]
        .trusted_ast_node()
        .expect("app cursor")
        .expect("app defmodule node");
    assert_eq!(head_name(&app), "defmodule");

    let app_body = app.tail.list_items().expect("app args")[1]
        .list_items()
        .expect("app kw")[0]
        .tuple_items()
        .expect("app do tuple")[1]
        .list_items()
        .expect("app body items");
    let tools = app_body[1]
        .trusted_ast_node()
        .expect("tools cursor")
        .expect("tools defmodule node");
    let tools_body = tools.tail.list_items().expect("tools args")[1]
        .list_items()
        .expect("tools kw")[0]
        .tuple_items()
        .expect("tools do tuple")[1]
        .list_items()
        .expect("tools body items");
    let import = tools_body[0]
        .trusted_ast_node()
        .expect("nested import cursor")
        .expect("nested import node");
    assert_eq!(head_name(&import), "import");
    // The span is a byte offset now; resolve it back to a line to assert the
    // nested import's position threaded through correctly (it sits on line 4).
    let start = import
        .meta
        .meta_value("__fz_span__")
        .expect("nested import span lookup")
        .expect("nested import span")
        .map_value("start")
        .expect("nested import start lookup")
        .expect("nested import start")
        .int_value()
        .expect("nested import start int") as usize;
    let line = source[..start].bytes().filter(|&byte| byte == b'\n').count() + 1;
    assert_eq!(line, 4, "nested import span should point at line 4");
}

#[test]
fn compiler2_frontdoor_encodes_a_type_ascription_as_a_token_payload() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("typed.fz", "def pack(x), do: x :: list(integer)\n", &tel).expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    let function = items[0]
        .trusted_ast_node()
        .expect("function cursor")
        .expect("function node");
    let function_args = function.tail.list_items().expect("function args");
    let body_kw = function_args[1].list_items().expect("function kw list");
    let body_expr = body_kw[0].tuple_items().expect("do keyword tuple")[1]
        .trusted_ast_node()
        .expect("body ascription cursor")
        .expect("body ascription node");
    assert_eq!(head_name(&body_expr), "::");
    let body_parts = body_expr.tail.list_items().expect("body ascription parts");
    assert_eq!(
        token_kinds(&body_parts[1], &root.sources),
        vec![
            Tok::Ident("list".to_string()),
            Tok::LParen,
            Tok::Ident("integer".to_string()),
            Tok::RParen,
        ],
        "expression ascription rhs should stay as a token payload",
    );
}

#[test]
fn compiler2_frontdoor_surface_root_is_real_quoted_source_not_old_ast() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "surface.fz",
        "require Helpers\nimport Helpers, except: [twice: 1]\ndefmodule App do\n  require Helpers\nend\n",
        &tel,
    )
    .expect("quoted parse");

    // Front-door parse should produce one quoted source graph, not old AST
    // authority.
    assert_quoted_mentions(&root, &["require", "import", "defmodule"]);
}

#[test]
fn compiler2_frontdoor_parses_function_and_macro_defs_with_quote_unquote() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("macro_inc.fz", include_str!("../../fixtures/01533_macro_inc.fz"), &tel)
        .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 3);
    assert_eq!(
        head_name(&items[0].trusted_ast_node().expect("macro cursor").expect("macro node")),
        "defmacro"
    );
    assert_eq!(
        head_name(&items[1].trusted_ast_node().expect("macro cursor").expect("macro node")),
        "defmacro"
    );
    assert_eq!(
        head_name(&items[2].trusted_ast_node().expect("def cursor").expect("def node")),
        "def"
    );

    let macro_node = items[0].trusted_ast_node().expect("macro cursor").expect("macro node");
    let macro_args = macro_node.tail.list_items().expect("macro args");
    let quote_node = macro_args[1].list_items().expect("macro kw")[0]
        .tuple_items()
        .expect("macro do tuple")[1]
        .trusted_ast_node()
        .expect("quote cursor")
        .expect("quote node");
    assert_eq!(head_name(&quote_node), "quote");
    let quote_body = quote_node.tail.list_items().expect("quote args")[0]
        .list_items()
        .expect("quote kw")[0]
        .tuple_items()
        .expect("quote do tuple")[1]
        .trusted_ast_node()
        .expect("quote body cursor")
        .expect("quote body node");
    assert_eq!(head_name(&quote_body), "+");
    let quote_args = quote_body.tail.list_items().expect("quote body args");
    assert_eq!(
        head_name(
            &quote_args[0]
                .trusted_ast_node()
                .expect("unquote cursor")
                .expect("unquote node")
        ),
        "unquote"
    );
}

#[test]
fn compiler2_frontdoor_parses_guarded_one_line_function_clauses() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "guarded_clause.fz",
        "def positive(n), do: n > 0\ndef wanted(n) when positive(n), do: n\n",
        &tel,
    )
    .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 2);
    let wanted = items[1]
        .trusted_ast_node()
        .expect("wanted cursor")
        .expect("wanted node");
    assert_eq!(head_name(&wanted), "def");
    let head = wanted.tail.list_items().expect("wanted args")[0]
        .trusted_ast_node()
        .expect("wanted head cursor")
        .expect("wanted head node");
    assert_eq!(
        head_name(&head),
        "when",
        "guarded one-line defs should keep the guard on the function head instead of letting `, do:` bleed into the guard expression",
    );
}

#[test]
fn compiler2_frontdoor_parses_when_once_at_elixir_precedence() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "general_when.fz",
        "def positive(x) when x > 0, do: x\nprobe a = b when c\nprobe a when b = c\nprobe value\n  when ready\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "def(when(positive($x), >($x, 0)), [{:do, $x}])",
            "probe(when(=($a, $b), $c))",
            "probe(when($a, =($b, $c)))",
            "probe(when($value, $ready))",
        ]
    );

    let items = root.cursor().list_items().expect("top-level items");
    let definition = items[0].ast_node(&root.sources).expect("def cursor").expect("def call");
    let guarded_head = definition.tail.list_items().expect("def args")[0]
        .ast_node(&root.sources)
        .expect("guarded head cursor")
        .expect("guarded head");
    assert_eq!(guarded_head.span, Some(crate::source::Span::new(root.version, 4, 26)));
}

#[test]
fn compiler2_frontdoor_binds_value_boolean_operators_at_elixir_precedence() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "value_boolean_precedence.fz",
        "probe a || b and c && d\nprobe !a == b\nprobe x = a || b\nprobe(not a && b)\nprobe a || b |> f\nprobe a && b or c\nprobe !!a\nprobe a || b || c\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(||($a, &&(and($b, $c), $d)))",
            "probe(==(!($a), $b))",
            "probe(=($x, ||($a, $b)))",
            "probe(&&(not($a), $b))",
            "probe(||($a, |>($b, $f)))",
            "probe(or(&&($a, $b), $c))",
            "probe(!(!($a)))",
            "probe(||(||($a, $b), $c))",
        ]
    );
}

#[test]
fn compiler2_frontdoor_takes_a_bang_argument_without_parentheses() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("bang_argument.fz", "probe !a\n", &tel).expect("quoted parse");

    assert_eq!(quoted_shapes(&root), ["probe(!($a))"]);
}

#[test]
fn compiler2_frontdoor_reads_a_defmacro_head_the_way_def_reads_one() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "defmacro_heads.fz",
        "defmacro left || right, do: left\ndefmacro !value, do: value\ndefmacro plain(x), do: x\ndefmacro defmodule(name, kw), do: name\ndefmacro head(x) when is_atom(x), do: x\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "defmacro(||($left, $right), [{:do, $left}])",
            "defmacro(!($value), [{:do, $value}])",
            "defmacro(plain($x), [{:do, $x}])",
            "defmacro(defmodule($name, $kw), [{:do, $name}])",
            "defmacro(when(head($x), is_atom($x)), [{:do, $x}])",
        ]
    );
}

#[test]
fn compiler2_frontdoor_names_the_value_boolean_operators_in_import_filters() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "operator_import.fz",
        "import Kernel, only: [||: 2, &&: 2, !: 1]\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        ["import(__aliases__(:Kernel), [{:only, [{:||, 2}, {:&&, 2}, {:!, 1}]}])"]
    );
}

#[test]
fn compiler2_frontdoor_quotes_def_and_defp_as_ordinary_calls() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "definition_calls.fz",
        "def answer do\n  42\nend\ndefp hidden(x), do: x\ndef add(left, right) when left > 0, do: left + right\ndef left + right, do: left\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "def($answer, [{:do, 42}])",
            "defp(hidden($x), [{:do, $x}])",
            "def(when(add($left, $right), >($left, 0)), [{:do, +($left, $right)}])",
            "def(+($left, $right), [{:do, $left}])",
        ]
    );
}

#[test]
fn compiler2_frontdoor_accepts_contextual_def_for_protocols_and_private_externs() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "contextual_def.fz",
        "defprotocol Fold do\n  def reduce(value)\nend\nextern \"C\" defp libc::abs(c_int) :: c_int\n",
        &tel,
    )
    .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    let protocol = items[0]
        .ast_node(&root.sources)
        .expect("protocol cursor")
        .expect("protocol call");
    let protocol_keywords = protocol.tail.list_items().expect("protocol args")[1]
        .list_items()
        .expect("protocol keywords");
    let callback = protocol_keywords[0].tuple_items().expect("do entry")[1]
        .list_items()
        .expect("protocol body")[0]
        .ast_node(&root.sources)
        .expect("callback cursor")
        .expect("callback call");
    assert_eq!(head_name(&callback), "def");
    assert_eq!(
        quoted_shape(&callback.tail.list_items().expect("callback args")[0], &root.sources),
        "reduce($value)"
    );

    let extern_form = items[1]
        .ast_node(&root.sources)
        .expect("extern cursor")
        .expect("extern call");
    assert_eq!(head_name(&extern_form), "extern");
    let details = extern_form.tail.list_items().expect("extern args")[1]
        .map_entries()
        .expect("extern details");
    assert_eq!(
        map_value(&details, "name").utf8_binary_text().expect("extern name"),
        "libc::abs"
    );
}

#[test]
fn compiler2_frontdoor_requires_private_extern_declarations() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("private_extern.fz", "extern \"C\" defp abs(c_int) :: c_int\n", &tel)
        .expect("private extern declaration should parse");
    let form = root.cursor().list_items().unwrap()[0]
        .ast_node(&root.sources)
        .unwrap()
        .unwrap();
    let details = form.tail.list_items().unwrap()[1].map_entries().unwrap();
    assert_eq!(
        map_value(&details, "private").atom_name().unwrap(),
        "true",
        "quoted extern visibility must survive as source data"
    );

    let error = parse_quoted_program("public_extern.fz", "extern \"C\" def abs(c_int) :: c_int\n", &tel)
        .expect_err("public extern syntax is not supported");
    assert!(
        error.msg.contains("expected `defp` after extern ABI string"),
        "{error:?}"
    );
}

#[test]
fn compiler2_frontdoor_extern_takes_one_well_formed_option() {
    let tel = ConfiguredTelemetry::new();
    let refusals = [
        (
            "extern \"C\" defp f(integer) :: integer, raises: ArithmeticError\n",
            "`raises:` needs a `message:` after it: fz exceptions carry no default message",
        ),
        (
            "extern \"C\" defp f(integer) :: integer, throws: ArithmeticError\n",
            "expected `borrows:`, `raises:`, `delivers:`, `projects:` or `reads:` after the extern return type, got `throws:`",
        ),
        (
            "extern \"fz\" defp f(any) :: none, delivers: :panic\n",
            "`delivers:` names the kind a handler receives, `:error`, `:throw` or `:exit`, got the atom `:panic`",
        ),
        (
            "extern \"fz\" defp f(any) :: integer, projects: :length\n",
            "`projects:` names the property the extern reads, `:arity`, `:tuple_size`, `:map_size` or `:byte_size`, got the atom `:length`",
        ),
        (
            "extern \"fz\" defp f(any) :: any, reads: :pairs\n",
            "`reads:` names what the extern returns, `:field`, `:keys`, `:values` or `:entries`, got the atom `:pairs`",
        ),
        (
            "extern \"fz\" defp f(any) :: integer, borrows: false\n",
            "`borrows:` takes `true`: an extern that does not say so may keep or pass on what it is given, got",
        ),
        (
            "extern \"fz\" defp f(any) :: none, borrows: true, delivers: :throw\n",
            "only `raises:` goes with `borrows: true`, got `delivers:`",
        ),
        (
            "extern \"fz\" defp f(any) :: none, delivers: Throw\n",
            "`delivers:` names the kind a handler receives, `:error`, `:throw` or `:exit`, got",
        ),
    ];
    for (source, message) in refusals {
        let error = parse_quoted_program("extern_option.fz", source, &tel)
            .expect_err("a malformed extern option is a parse error");
        assert!(error.msg.contains(message), "{source}: {error:?}");
    }
}

/// An extern can borrow what it is given and still fail.
#[test]
fn compiler2_frontdoor_extern_borrows_stands_alone_or_beside_raises() {
    let tel = ConfiguredTelemetry::new();
    for (tail, raises) in [("borrows: true", false), ("borrows: true, raises: ArgumentError", true)] {
        let root = parse_quoted_program(
            "extern_borrows.fz",
            &format!("extern \"fz\" defp f(any) :: any, {tail}\n"),
            &tel,
        )
        .expect("an extern that borrows parses");
        let form = root.cursor().list_items().unwrap()[0]
            .ast_node(&root.sources)
            .unwrap()
            .unwrap();
        let details = form.tail.list_items().unwrap()[1].clone();
        assert!(
            details.map_value("borrows").unwrap().is_some(),
            "{tail}: the promise rides the declaration"
        );
        assert_eq!(details.map_value("raises").unwrap().is_some(), raises, "{tail}");
    }
}

#[test]
fn compiler2_frontdoor_extern_reads_keeps_the_part_of_the_map_it_lists_with_the_declaration() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "extern_reads.fz",
        "extern \"fz\" defp fz_map_keys(map) :: any, reads: :keys\n",
        &tel,
    )
    .expect("an extern that declares what it lists parses");
    let form = root.cursor().list_items().unwrap()[0]
        .ast_node(&root.sources)
        .unwrap()
        .unwrap();
    let details = form.tail.list_items().unwrap()[1].map_entries().unwrap();
    assert_eq!(map_value(&details, "reads").atom_name().unwrap(), "keys");
}

#[test]
fn compiler2_frontdoor_extern_raises_keeps_the_exception_and_message_with_the_declaration() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "extern_raises.fz",
        "extern \"C\" defp f(integer) :: integer,\n  raises: MyApp.Oops,\n  message: \"it broke\"\n",
        &tel,
    )
    .expect("an extern that declares its failure parses");
    let form = root.cursor().list_items().unwrap()[0]
        .ast_node(&root.sources)
        .unwrap()
        .unwrap();
    let details = form.tail.list_items().unwrap()[1].map_entries().unwrap();
    assert_eq!(map_value(&details, "message").utf8_binary_text().unwrap(), "it broke");
    let exception = map_value(&details, "raises")
        .ast_node(&root.sources)
        .unwrap()
        .expect("the exception is an alias node");
    assert_eq!(exception.tail.list_atom_names().unwrap(), ["MyApp", "Oops"]);
}

#[test]
fn compiler2_frontdoor_fz_extern_raises_needs_no_message_because_it_words_its_own() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "extern_raises_unworded.fz",
        "extern \"fz\" defp f(any) :: none, raises: ArgumentError\n",
        &tel,
    )
    .expect("an fz extern that raises an exception it words itself parses");
    let form = root.cursor().list_items().unwrap()[0]
        .ast_node(&root.sources)
        .unwrap()
        .unwrap();
    let details = form.tail.list_items().unwrap()[1].map_entries().unwrap();
    let exception = map_value(&details, "raises")
        .ast_node(&root.sources)
        .unwrap()
        .expect("the exception is an alias node");
    assert_eq!(exception.tail.list_atom_names().unwrap(), ["ArgumentError"]);
    assert!(
        !details
            .iter()
            .any(|(key, _)| key.atom_name().ok().as_deref() == Some("message")),
        "no message is declared: the runtime words it"
    );
}

#[test]
fn compiler2_frontdoor_extern_delivers_keeps_the_kind_with_the_declaration() {
    let tel = ConfiguredTelemetry::new();
    for kind in ["error", "throw", "exit"] {
        let root = parse_quoted_program(
            "extern_delivers.fz",
            &format!("extern \"fz\" defp f(any) :: none, delivers: :{kind}\n"),
            &tel,
        )
        .expect("an extern that delivers its argument parses");
        let form = root.cursor().list_items().unwrap()[0]
            .ast_node(&root.sources)
            .unwrap()
            .unwrap();
        let details = form.tail.list_items().unwrap()[1].map_entries().unwrap();
        assert_eq!(map_value(&details, "delivers").atom_name().unwrap().as_str(), kind);
    }
}

#[test]
fn compiler2_frontdoor_trailing_do_belongs_to_the_outermost_unparenthesized_call() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "nested_do.fz",
        "outer inner() do\n  41\nend\nouter(inner() do\n  42\nend)\nouter (inner() do\n  43\nend)\nouter value: inner() do\n  44\nend\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "outer(inner(), [{:do, 41}])",
            "outer(inner([{:do, 42}]))",
            "outer(inner([{:do, 43}]))",
            "outer([{:value, inner()}], [{:do, 44}])",
        ]
    );
}

#[test]
fn compiler2_frontdoor_matched_boundaries_restore_nested_do_ownership() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "matched_nested_do.fz",
        "outer inner(foo() do 45 end)\nouter %{x: inner() do 46 end}\nouter {inner() do 47 end}\nouter zero, [inner() do 48 end]\nouter <<inner() do 49 end>>\nouter &(inner() do 50 end)\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "outer(inner(foo([{:do, 45}])))",
            "outer(%{}({:x, inner([{:do, 46}])}))",
            "outer({}(inner([{:do, 47}])))",
            "outer($zero, [inner([{:do, 48}])])",
            "outer(<<>>(inner([{:do, 49}])))",
            "outer(&(inner([{:do, 50}])))",
        ]
    );
}

#[test]
fn compiler2_frontdoor_keeps_anonymous_clause_packaging_outside_when_precedence() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "anonymous_when.fz",
        "probe fn x when x > 0 -> x end\nprobe fn (x, y) when x > y -> x end\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(fn(->([when($x, >($x, 0))], $x)))",
            "probe(fn(->([when($x, $y, >($x, $y))], $x)))",
        ]
    );
}

#[test]
fn compiler2_frontdoor_accepts_zero_argument_anonymous_function_clauses() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "anonymous_zero_arity.fz",
        "probe fn -> :ok end\nprobe fn () -> :ok end\n",
        &tel,
    )
    .expect("zero-argument anonymous functions should parse with and without parentheses");

    assert_eq!(
        quoted_shapes(&root),
        ["probe(fn(->([], :ok)))", "probe(fn(->([], :ok)))"],
        "bare and parenthesized zero-argument clause heads should quote identically",
    );
}

#[test]
fn compiler2_frontdoor_accepts_bare_multi_parameter_anonymous_function_clauses() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "anonymous_bare_parameters.fz",
        "probe fn x, y -> x + y end\nprobe fn x, y when x < y -> x end\n",
        &tel,
    )
    .expect("bare anonymous-function parameter lists should parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(fn(->([$x, $y], +($x, $y))))",
            "probe(fn(->([when($x, $y, <($x, $y))], $x)))",
        ],
        "bare parameter lists should retain every parameter and package one guard around the whole list",
    );
}

#[test]
fn compiler2_frontdoor_general_when_feeds_each_guarded_clause_shape() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "guarded_shapes.fz",
        "probe(case value do\n  x when x > 0 -> x\nend)\nprobe(receive do\n  x when x > 0 -> x\nend)\nprobe(with x when x > 0 <- value, do: x)\nprobe(value when ready: true)\nprobe fn x when x > 0 -> x\n  x -> 0\nend\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(case($value, [{:do, [->([when($x, >($x, 0))], $x)]}]))",
            "probe(receive([{:do, [->([when($x, >($x, 0))], $x)]}]))",
            "probe(with(<-(when($x, >($x, 0)), $value), [{:do, $x}]))",
            "probe(when($value, [{:ready, :true}]))",
            "probe(fn(->([when($x, >($x, 0))], $x), ->([$x], 0)))",
        ]
    );
}

#[test]
fn compiler2_frontdoor_do_block_sections_come_in_any_order_and_repeat_as_given() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "try_sections.fz",
        "probe(try do\n  x\nrescue\n  e -> e\ncatch\n  v -> v\nafter\n  y\nend)\nprobe(try do\n  x\nafter\n  y\nrescue\n  e -> e\nrescue\n  f -> f\nend)\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(try([{:do, $x}, {:rescue, [->([$e], $e)]}, {:catch, [->([$v], $v)]}, {:after, $y}]))",
            "probe(try([{:do, $x}, {:after, $y}, {:rescue, [->([$e], $e)]}, {:rescue, [->([$f], $f)]}]))",
        ],
        "the parser records the sections as written; the receiving form judges them",
    );
}

#[test]
fn compiler2_frontdoor_catch_clauses_take_one_or_more_heads_and_a_trailing_guard() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "catch_heads.fz",
        "probe(try do\n  x\ncatch\n  v -> v\n  :exit, r -> r\n  k, v when k == :throw -> v\nend)\nprobe(try do\n  x\ncatch\n  :exit, r -> r\n  v -> v\nend)\n",
        &tel,
    )
    .expect("quoted parse");

    assert_eq!(
        quoted_shapes(&root),
        [
            "probe(try([{:do, $x}, {:catch, [->([$v], $v), ->([:exit, $r], $r), ->([when($k, $v, ==($k, :throw))], $v)]}]))",
            "probe(try([{:do, $x}, {:catch, [->([:exit, $r], $r), ->([$v], $v)]}]))",
        ],
        "a catch clause reads its heads like a fn clause: comma-separated, with `when` last",
    );
}

#[test]
fn compiler2_frontdoor_a_clause_line_beginning_with_an_arrow_is_a_syntax_error() {
    let tel = ConfiguredTelemetry::new();
    for (section, text) in [
        ("catch", "try do\n  x\ncatch\n  v -> v\n  -> 0\nend\n"),
        ("rescue", "try do\n  x\nrescue\n  e -> e\n  -> 0\nend\n"),
        ("fn", "f = fn\n  a -> a\n  -> 0\nend\n"),
        ("case", "case x do\n  1 -> 1\n  -> 0\nend\n"),
        ("cond", "cond do\n  x -> 1\n  -> 0\nend\n"),
        ("receive", "receive do\n  1 -> 1\n  -> 0\nend\n"),
        ("else", "with {:ok, a} <- x do\n  a\nelse\n  1 -> 1\n  -> 0\nend\n"),
    ] {
        let (error, version) = parse_quoted_error("arrow_first.fz", text, &tel);
        let arrow = text.rfind("->").expect("the arrow") as u32;
        assert_eq!(error.msg, "syntax error before: `->`", "{section}");
        assert_eq!(
            error.span,
            crate::source::Span::new(version, arrow, arrow + 2),
            "{section}"
        );
    }
}

/// A `;` ends the clause before it, so the `->` after it heads a clause that
/// takes no arguments. It reads the same as that clause written with `()`.
#[test]
fn compiler2_frontdoor_an_arrow_after_a_semicolon_heads_a_clause_without_arguments() {
    for (bare, written_out) in [
        ("fn -> 0; -> 1 end", "fn () -> 0; () -> 1 end"),
        ("fn -> 0;\n  -> 1 end", "fn () -> 0;\n  () -> 1 end"),
        ("fn -> 0\n  ; -> 1 end", "fn () -> 0\n  ; () -> 1 end"),
        ("fn -> a; b; -> 1 end", "fn () -> a; b; () -> 1 end"),
        ("fn x -> ; -> 0 end", "fn x -> ; () -> 0 end"),
    ] {
        let shape = |function: &str| only_shape("headless_clause.fz", &format!("probe({function})\n"));
        assert_eq!(shape(bare), shape(written_out), "{bare}");
    }
}

/// `#{...}` holds a block, which reads the same as one in parentheses.
#[test]
fn compiler2_frontdoor_an_interpolation_holds_a_block() {
    for (block, in_parentheses) in [
        ("a; b", "(a; b)"),
        ("a\nb", "(a; b)"),
        ("\n\n a\n;\n b\n", "(a; b)"),
        ("a;", "a"),
        (";a", "a"),
        ("", "()"),
        (" \n ", "()"),
        ("hd a", "hd(a)"),
    ] {
        let shape = |held: &str| only_shape("interpolation.fz", &format!("probe(\"#{{{held}}}\")\n"));
        assert_eq!(shape(block), shape(in_parentheses), "{block:?}");
    }
}

/// What cannot go on a block is refused where it stands, not at the string
/// around it.
#[test]
fn compiler2_frontdoor_an_interpolation_is_refused_at_the_token_that_ends_it() {
    let tel = ConfiguredTelemetry::new();
    for (held, refused) in [("1, 2", ","), ("x -> 1", "->"), ("1;;2", ";2"), ("a\n 2 3", "3")] {
        let text = format!("probe(\"#{{{held}}}\")\n");
        let (error, _) = parse_quoted_error("interpolation.fz", &text, &tel);
        let start = text.rfind(refused).expect("the refused token");
        assert_eq!(error.span.start as usize, start, "{held:?}: {}", error.msg);
    }
}

/// A warning about the code in an interpolation is given, whether or not that
/// code is then refused.
#[test]
fn compiler2_frontdoor_an_interpolation_gives_its_warnings() {
    for (held, is_refused) in [("fn -> end", false), ("fn -> end, 1", true)] {
        let text = format!("probe(\"#{{{held}}}\")\n");
        let tel = ConfiguredTelemetry::new();
        let capture = crate::telemetry::Capture::new();
        capture.install(&tel, &["fz", "diag"]);
        let mut sources = crate::source::SourceMap::default();
        let version = sources.add_code(Some("interpolation.fz"), text.as_str());
        let parsed = super::parse_quoted_program(&sources, version, &tel);
        assert_eq!(parsed.is_err(), is_refused, "{held:?}");
        let warnings = capture.find(&["fz", "diag", "warning"]);
        let codes: Vec<_> = warnings
            .iter()
            .map(|event| {
                event
                    .diagnostic
                    .as_ref()
                    .expect("a warning carries its diagnostic")
                    .code
            })
            .collect();
        assert_eq!(codes, [crate::diag::codes::PARSE_EMPTY_CLAUSE_BODY], "{held:?}");
    }
}

/// An item `@name` takes a value where a call without parentheses would take
/// an argument: after a space, on the same line. Otherwise it is read.
#[test]
fn compiler2_frontdoor_an_attribute_item_is_set_only_by_a_value_beside_it() {
    let items = |body: &str| {
        let tel = ConfiguredTelemetry::new();
        let root = parse_quoted_program("attribute.fz", body, &tel).unwrap_or_else(|error| panic!("{body:?}: {error}"));
        quoted_shapes(&root)
    };
    for (item, set_to) in [
        ("@a 5", "5"),
        ("@a -1", "-(1)"),
        ("@a [:k]", "[:k]"),
        ("@a (1)", "1"),
        ("@a(1)", "1"),
        ("@a @b", "@($b)"),
        ("@a k: 1", "[{:k, 1}]"),
        ("@a not b", "not($b)"),
    ] {
        assert_eq!(items(item), [format!("@a({set_to})")], "{item:?}");
    }
    for (item, read) in [
        ("@a", "@($a)"),
        ("@a - 1", "-(@($a), 1)"),
        ("@a + b", "+(@($a), $b)"),
        ("@a |> f()", "|>(@($a), f())"),
        ("@a == 1", "==(@($a), 1)"),
    ] {
        assert_eq!(items(item), [read], "{item:?}");
    }
    for (beside, in_parentheses) in [
        ("@a %__MODULE__{}", "@a(%__MODULE__{})"),
        ("@a %Point{}", "@a(%Point{})"),
        ("@a %__MODULE__.In{}", "@a(%__MODULE__.In{})"),
        ("f %__MODULE__{}", "f(%__MODULE__{})"),
        ("f %unquote(m){x: 1}", "f(%unquote(m){x: 1})"),
        ("f @a", "f(@a)"),
    ] {
        assert_eq!(items(beside), items(in_parentheses), "{beside:?}");
    }
    assert_eq!(items("a %b"), items("a % b"), "the modulus");
    assert_eq!(items("a %b(1)"), items("a % b(1)"), "the modulus by a call");
    for beside in ["@a\nb", "@a; b", "@a\n\n# note\nb"] {
        assert_eq!(items(beside), ["@($a)", "$b"], "{beside:?}");
    }
}

/// The `{` after a struct's name is the struct's, never an argument of the name.
#[test]
fn a_space_before_a_structs_braces_changes_nothing() {
    let shapes = |body: &str| {
        let tel = ConfiguredTelemetry::new();
        let root = parse_quoted_program("struct.fz", body, &tel).unwrap_or_else(|error| panic!("{body:?}: {error}"));
        quoted_shapes(&root)
    };
    for (spaced, joined) in [
        ("%m {x: 1}", "%m{x: 1}"),
        ("%^m {x: 1}", "%^m{x: 1}"),
        ("%unquote(m) {x: 1}", "%unquote(m){x: 1}"),
        ("%A.b() {x: 1}", "%A.b(){x: 1}"),
    ] {
        assert_eq!(shapes(spaced), shapes(joined), "{spaced:?}");
    }
}

/// One `;` may stand between `fn` and its first clause, as in Elixir. It reads
/// the same as the function written without it.
#[test]
fn compiler2_frontdoor_a_semicolon_may_follow_fn() {
    for (with_semicolon, without) in [
        ("fn; -> 0 end", "fn -> 0 end"),
        ("fn; x -> x end", "fn x -> x end"),
        ("fn;\n  x -> x end", "fn\n  x -> x end"),
        ("fn\n  ; x -> x end", "fn\n  x -> x end"),
    ] {
        let shape = |function: &str| only_shape("semicolon_after_fn.fz", &format!("probe({function})\n"));
        assert_eq!(shape(with_semicolon), shape(without), "{with_semicolon}");
    }
}

/// An anonymous function has at least one clause, so an `end` in place of the
/// first one is refused where it stands.
#[test]
fn compiler2_frontdoor_a_fn_without_clauses_is_refused_at_its_end() {
    let tel = ConfiguredTelemetry::new();
    for text in ["f = fn end\n", "f = fn; end\n", "f = fn\nend\n"] {
        let (error, version) = parse_quoted_error("no_clauses.fz", text, &tel);
        let end = text.rfind("end").expect("the end") as u32;
        assert_eq!(error.msg, "syntax error before: `end`", "{text:?}");
        assert_eq!(error.span, crate::source::Span::new(version, end, end + 3), "{text:?}");
    }
}

/// A source that stops after `fn` lacks the `end`, as one that stops in a
/// clause does.
#[test]
fn compiler2_frontdoor_a_fn_cut_off_by_the_end_of_the_source_names_its_missing_end() {
    let tel = ConfiguredTelemetry::new();
    for text in ["f = fn", "f = fn;", "f = fn x -> 1"] {
        let (error, _) = parse_quoted_error("cut_off.fz", text, &tel);
        assert_eq!(error.msg, "expected `end`, got Eof", "{text:?}");
    }
}

/// A `->` directly after a `->` leaves the first one without a body, which
/// warns, and cannot itself head a clause, which refuses the program.
#[test]
fn compiler2_frontdoor_an_arrow_after_an_arrow_warns_of_the_empty_body_and_is_refused() {
    for text in [
        "f = fn -> -> 1 end\n",
        "f = fn x ->\n  -> 1 end\n",
        "case x do 1 -> -> 2 end\n",
        "try do x catch v -> -> 2 end\n",
    ] {
        let tel = ConfiguredTelemetry::new();
        let capture = crate::telemetry::Capture::new();
        capture.install(&tel, &["fz", "diag"]);
        let (error, version) = parse_quoted_error("two_arrows.fz", text, &tel);
        let first = text.find("->").expect("the first arrow") as u32;
        let second = text.rfind("->").expect("the second arrow") as u32;
        assert_eq!(error.msg, "syntax error before: `->`", "{text:?}");
        assert_eq!(
            error.span,
            crate::source::Span::new(version, second, second + 2),
            "{text:?}"
        );
        let warned = capture
            .find(&["fz", "diag", "warning"])
            .iter()
            .map(|event| {
                let diagnostic = event.diagnostic.as_ref().expect("a warning carries its diagnostic");
                (diagnostic.code, diagnostic.primary.span.start)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            warned,
            [(crate::diag::codes::PARSE_EMPTY_CLAUSE_BODY, first)],
            "{text:?}"
        );
    }
}

/// A `case` clause always has a pattern, so a `;` does not let one start with
/// its `->`.
#[test]
fn compiler2_frontdoor_a_pattern_clause_needs_its_pattern_after_a_semicolon() {
    let tel = ConfiguredTelemetry::new();
    let (error, _) = parse_quoted_error("no_pattern.fz", "case x do\n  1 -> 1; -> 0\nend\n", &tel);
    assert_eq!(error.msg, "syntax error before: `->`");
}

#[test]
fn compiler2_frontdoor_rejects_when_as_an_expression_prefix() {
    let tel = ConfiguredTelemetry::new();
    let (error, version) = parse_quoted_error("invalid_when.fz", "when ready\n", &tel);
    assert!(
        error.msg.contains("When"),
        "the diagnostic should name the rejected token: {}",
        error.msg
    );
    assert_eq!(error.span, crate::source::Span::new(version, 0, 4));
}

#[test]
fn compiler2_frontdoor_paren_call_keyword_args_plus_trailing_do_appends_second_keyword_list() {
    // Elixir never merges a trailing `do:` into a preceding keyword-list
    // argument, even when that argument came from paren-call keyword sugar:
    // `echo(label: :work) do 42 end` is `echo([label: :work], [do: 42])`,
    // arity 2 -- not `echo([label: :work, do: 42])`, arity 1. `attach_trailing_do`
    // always appends a fresh `[do: ...]` argument for a parenthesized call; it
    // never rewrites an existing argument in place.
    let tel = ConfiguredTelemetry::new();
    let root =
        parse_quoted_program("keyword_paren_do.fz", "echo(label: :work) do\n  42\nend\n", &tel).expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 1);
    let call = items[0].trusted_ast_node().expect("call cursor").expect("call node");
    assert_eq!(head_name(&call), "echo");
    let args = call.tail.list_items().expect("call args");
    assert_eq!(
        args.len(),
        2,
        "the preceding keyword-list arg and the trailing do-block are two separate arguments, not merged"
    );
    let first_kw = args[0].list_items().expect("first kw list");
    assert_eq!(
        first_kw[0].tuple_items().expect("label tuple")[0]
            .atom_name()
            .expect("label key"),
        "label"
    );
    let second_kw = args[1].list_items().expect("second kw list");
    assert_eq!(
        second_kw[0].tuple_items().expect("do tuple")[0]
            .atom_name()
            .expect("do key"),
        "do"
    );
}

#[test]
fn compiler2_frontdoor_rejects_keyword_arguments_after_a_closed_parenthesized_call() {
    let tel = ConfiguredTelemetry::new();
    let source = "test(:passes), do: true || raise(\"expected true\")\n";
    let (error, version) = parse_quoted_error("comma_after_call.fz", source, &tel);

    let comma = source.find(',').expect("comma in source") as u32;
    assert_eq!(error.msg, "unexpected item without a newline: Comma");
    assert_eq!(error.span, crate::source::Span::new(version, comma, comma + 1));
}

#[test]
fn compiler2_frontdoor_one_semicolon_between_expressions_is_an_end_of_expression() {
    let tel = ConfiguredTelemetry::new();
    for source in [
        "a; b\n",
        "a;\nb\n",
        "a\n;b\n",
        "a\n;\nb\n",
        ";a\n",
        "a;\n",
        "(a; b)\n",
        "(;)\n",
    ] {
        parse_quoted_program("one_semicolon.fz", source, &tel)
            .unwrap_or_else(|error| panic!("{source:?} must parse: {}", error.msg));
    }
}

#[test]
fn compiler2_frontdoor_a_second_semicolon_is_refused_at_the_second_semicolon() {
    let tel = ConfiguredTelemetry::new();
    for (source, second) in [("a;;b\n", 2), ("a; ;b\n", 3), ("a;\n;b\n", 3)] {
        let (error, version) = parse_quoted_error("two_semicolons.fz", source, &tel);
        assert_eq!(error.msg, "unexpected token: \";\"", "{source:?}");
        assert_eq!(
            error.span,
            crate::source::Span::new(version, second, second + 1),
            "{source:?}"
        );
    }
}

#[test]
fn compiler2_frontdoor_a_semicolon_inside_an_open_expression_is_refused() {
    let tel = ConfiguredTelemetry::new();
    for source in ["[1; 2]\n", "{1; 2}\n", "f(1; 2)\n", "1 +; 2\n"] {
        let (error, _) = parse_quoted_error("open_semicolon.fz", source, &tel);
        assert!(error.msg.contains("Semi"), "{source:?}: {}", error.msg);
    }
}

#[test]
fn compiler2_frontdoor_no_parens_call_keyword_args_plus_trailing_do_appends_second_keyword_list() {
    // Same rule as the paren-call case above, but for a no-parens call whose
    // last argument is a keyword list: `echo label: :work do 42 end` must be
    // `echo([label: :work], [do: 42])`, arity 2 -- not `echo([label: :work,
    // do: 42])`, arity 1. The no-parens path must not diverge from the paren
    // path or from Elixir, which never folds a trailing `do` block into a
    // preceding keyword-list argument.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("keyword_no_paren_do.fz", "echo label: :work do\n  42\nend\n", &tel)
        .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 1);
    let call = items[0].trusted_ast_node().expect("call cursor").expect("call node");
    assert_eq!(head_name(&call), "echo");
    let args = call.tail.list_items().expect("call args");
    assert_eq!(
        args.len(),
        2,
        "the preceding keyword-list arg and the trailing do-block are two separate arguments, not merged"
    );
    let first_kw = args[0].list_items().expect("first kw list");
    assert_eq!(
        first_kw[0].tuple_items().expect("label tuple")[0]
            .atom_name()
            .expect("label key"),
        "label"
    );
    let second_kw = args[1].list_items().expect("second kw list");
    assert_eq!(
        second_kw[0].tuple_items().expect("do tuple")[0]
            .atom_name()
            .expect("do key"),
        "do"
    );
}

#[test]
fn compiler2_frontdoor_no_parens_and_paren_call_trailing_do_parity() {
    // The crisp intent: the no-parens and parenthesized forms of the same
    // call must produce the identical argument shape once a trailing do-block
    // is attached -- arity, the keyword-list argument's keys/values, and the
    // do-block's body are all the same regardless of which surface syntax
    // was used to write the call.
    let tel = ConfiguredTelemetry::new();
    let no_parens = parse_quoted_program(
        "keyword_no_paren_do_parity.fz",
        "echo a, b: 1, c: 2 do\n  42\nend\n",
        &tel,
    )
    .expect("quoted parse (no parens)");
    let parens = parse_quoted_program(
        "keyword_paren_do_parity.fz",
        "echo(a, b: 1, c: 2) do\n  42\nend\n",
        &tel,
    )
    .expect("quoted parse (parens)");

    for (label, root) in [("no-parens", &no_parens), ("parens", &parens)] {
        let items = root.cursor().list_items().expect("top-level items");
        assert_eq!(items.len(), 1, "{label}: one top-level call");
        let call = items[0].trusted_ast_node().expect("call cursor").expect("call node");
        assert_eq!(head_name(&call), "echo", "{label}: call head");
        let args = call.tail.list_items().expect("call args");
        assert_eq!(
            args.len(),
            3,
            "{label}: positional arg, keyword-list arg, and do-block arg stay three separate arguments"
        );
        let kw = args[1].list_items().expect("keyword-list arg");
        assert_eq!(kw.len(), 2, "{label}: keyword list keeps both b: and c:");
        let b_tuple = kw[0].tuple_items().expect("b tuple");
        assert_eq!(b_tuple[0].atom_name().expect("b key"), "b");
        assert_eq!(b_tuple[1].int_value().expect("b value"), 1);
        let c_tuple = kw[1].tuple_items().expect("c tuple");
        assert_eq!(c_tuple[0].atom_name().expect("c key"), "c");
        assert_eq!(c_tuple[1].int_value().expect("c value"), 2);
        let do_kw = args[2].list_items().expect("do-block arg");
        assert_eq!(do_kw.len(), 1, "{label}: do-block arg holds only `do:`");
        let do_tuple = do_kw[0].tuple_items().expect("do tuple");
        assert_eq!(do_tuple[0].atom_name().expect("do key"), "do");
        assert_eq!(do_tuple[1].int_value().expect("do body"), 42);
    }
}

#[test]
fn compiler2_frontdoor_rejects_paren_call_comma_do_keyword() {
    let tel = ConfiguredTelemetry::new();
    let error = parse_quoted_program("keyword_comma_do.fz", "echo(:work), do: 42\n", &tel)
        .expect_err("a completed parenthesized call cannot acquire a comma keyword argument");
    assert!(
        error.msg.contains("Comma"),
        "the diagnostic should identify the unexpected comma; got `{}`",
        error.msg
    );
}

#[test]
fn compiler2_frontdoor_call_no_comma_do_keyword_is_rejected() {
    for (label, source) in [("paren", "echo(:work) do: 42\n"), ("no-parens", "echo :work do: 42\n")] {
        let tel = ConfiguredTelemetry::new();
        let error =
            parse_quoted_program(label, source, &tel).expect_err("no-comma `do:` call surface should be rejected");
        assert!(
            error.msg.contains("without a newline") && error.msg.contains("KwKey(\"do\")"),
            "{label} no-comma `do:` surface should be rejected at the sequence boundary; got `{}`",
            error.msg
        );
    }
}

#[test]
fn compiler2_frontdoor_parses_item_macro_calls_with_trailing_do() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("test_surface.fz", "test(:name) do\n  42\nend\n", &tel).expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 1);
    let test_call = items[0].trusted_ast_node().expect("test cursor").expect("test call");
    assert_eq!(head_name(&test_call), "test");
    let args = test_call.tail.list_items().expect("test args");
    assert_eq!(args[0].atom_name().expect("test name atom"), "name");
    assert_eq!(
        args[1].list_items().expect("test kw")[0]
            .tuple_items()
            .expect("test do tuple")[0]
            .atom_name()
            .expect("test do key"),
        "do"
    );
}

#[test]
fn compiler2_frontdoor_accepts_any_expression_at_the_top_level_of_a_file() {
    let tel = ConfiguredTelemetry::new();
    let source = "defmodule Greeter do\nend\n\nGreeter.main(1)\n42\n[:a]\nx\n";
    let root = parse_quoted_program("script.fz", source, &tel).expect("a script file parses");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(
        items.len(),
        5,
        "the module and four expressions are five items in source order"
    );
    assert!(
        items[1].trusted_ast_node().expect("remote call cursor").is_some(),
        "a remote call is a call node"
    );
    assert_eq!(items[2].int_value().expect("literal item"), 42);
}

/// Elixir's module body is a block of expressions: whatever is not a
/// definition form is read as the expression it is.
#[test]
fn compiler2_frontdoor_reads_any_expression_at_item_position_inside_a_module() {
    let tel = ConfiguredTelemetry::new();
    for (body, mentions) in [
        ("42", &["defmodule"][..]),
        ("x", &["x"]),
        ("_ = 1", &["="]),
        ("{a, b} = {1, 2}", &["a", "b", "="]),
        ("[1, 2] |> Enum.map(&inc/1)", &["|>", "Enum", "map"]),
        ("IO.puts(\"hi\")", &["IO", "puts"]),
        ("if true do\n 1\n end", &["if"]),
        ("for n <- [1, 2] do\n def f(), do: n\n end", &["for", "def"]),
    ] {
        let source = format!("defmodule M do\n  {body}\nend\n");
        let parsed = parse_quoted_program("module_expr.fz", &source, &tel)
            .unwrap_or_else(|error| panic!("`{body}` is an item of a module body: {}", error.msg));
        assert_quoted_mentions(&parsed, mentions);
    }
}

/// A file's top level and a module body hold the same items.
#[test]
fn compiler2_frontdoor_reads_the_same_items_at_a_file_top_level_and_in_a_module() {
    let tel = ConfiguredTelemetry::new();
    for item in ["42", "x", "{a, b} = {1, 2}", "for n <- [1] do\n n\n end"] {
        let top = parse_quoted_program("top.fz", &format!("{item}\n"), &tel);
        let body = parse_quoted_program("body.fz", &format!("defmodule M do\n {item}\nend\n"), &tel);
        assert!(top.is_ok() && body.is_ok(), "`{item}` parses in both places");
    }
}

#[test]
fn compiler2_frontdoor_reads_a_remote_macro_call_at_item_position() {
    let tel = ConfiguredTelemetry::new();
    let parsed = parse_quoted_program(
        "remote_item_macro.fz",
        "defmodule M do\n  Helpers.define(:rd, a: 1)\nend\n",
        &tel,
    )
    .expect("a remote macro call is an item, as a local one is");
    assert_quoted_mentions(&parsed, &["define", "Helpers", "."]);
}

#[test]
fn compiler2_frontdoor_parses_remote_calls_captures_and_headless_case_from_fixtures() {
    let tel = ConfiguredTelemetry::new();

    let cross = parse_quoted_program(
        "cross_module_macro.fz",
        include_str!("../../fixtures/01441_cross_module_macro.fz"),
        &tel,
    )
    .expect("cross-module macro parse");
    // Cross-module macro fixture should parse remote calls and module source
    // forms directly to quoted source.
    assert_quoted_mentions(&cross, &["defmodule", "defmacro", "import", ".", "__info__"]);

    let pipe_case = parse_quoted_program(
        "pipe_headless_case.fz",
        include_str!("../../fixtures/01571_pipe_headless_case.fz"),
        &tel,
    )
    .expect("pipe/headless-case parse");
    // Pipe/headless-case fixture should parse pipe and headless case directly
    // to quoted source.
    assert_quoted_mentions(&pipe_case, &["|>", "case", "->"]);

    let fn_ref = parse_quoted_program(
        "fn_ref.fz",
        include_str!("../../fixtures/01476_fn_ref_ampersand.fz"),
        &tel,
    )
    .expect("fn-ref parse");
    // Function-reference fixture should parse captures and closure calls
    // directly to quoted source.
    assert_quoted_mentions(&fn_ref, &["&", "/", "."]);

    let lambda_sugars = parse_quoted_program(
        "lambda_sugars.fz",
        include_str!("../../fixtures/01526_lambda_sugars.fz"),
        &tel,
    )
    .expect("lambda sugar parse");
    // Capture placeholders and capture expressions are represented directly in
    // compiler-owned quoted source.
    assert_quoted_mentions(&lambda_sugars, &["&", "+", "fn", "when", "->"]);
}

#[test]
fn compiler2_frontdoor_parses_multiline_call_args_and_newline_pipe() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "multiline-call.fz",
        "def main() do\n  finish(loop(\n    [1, 2, 3],\n    {:cont, 0},\n    fn (entry, inner) -> {:cont, entry + inner} end\n  ))\n  |> dbg()\nend\n",
        &tel,
    )
    .expect("multiline call args and newline pipe parse");
    assert_quoted_mentions(&root, &["finish", "loop", "|>", "dbg"]);
}

#[test]
fn compiler2_frontdoor_parses_assignment_rhs_after_newline() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "assignment-newline.fz",
        "def main() do\n  x =\n    41\n  x + 1\nend\n",
        &tel,
    )
    .expect("assignment rhs after newline parse");
    assert_quoted_mentions(&root, &["def", "=", "+"]);
}

#[test]
fn compiler2_frontdoor_reads_a_list_tail_across_lines_as_on_one_line() {
    // Elixir lets a list's `| tail` begin a line, end one, and close on the
    // next: each spelling below is the list `[[a, b] | rest]`, as on one line.
    let tel = ConfiguredTelemetry::new();
    let shape = |name: &str, list: &str| {
        quoted_shapes(&parse_quoted_program(name, &format!("x = {list}\n"), &tel).expect(name))
    };
    let one_line = shape("one-line.fz", "[[a, b] | rest]");
    for (name, list) in [
        ("bar-starts-line.fz", "[\n  [a, b]\n  | rest\n]"),
        ("bar-ends-line.fz", "[[a, b] |\n  rest]"),
        ("closer-on-own-line.fz", "[[a, b] | rest\n]"),
    ] {
        assert_eq!(shape(name, list), one_line, "{name} reads as the one-line list");
    }
}

#[test]
fn compiler2_frontdoor_reads_a_map_update_bar_starting_a_line_as_on_one_line() {
    let tel = ConfiguredTelemetry::new();
    let shape =
        |name: &str, map: &str| quoted_shapes(&parse_quoted_program(name, &format!("x = {map}\n"), &tel).expect(name));
    assert_eq!(
        shape("map-bar-starts-line.fz", "%{\n  m\n  | a: 1\n}"),
        shape("map-one-line.fz", "%{m | a: 1}"),
    );
}

/// `%{m |+ k => v}` is the map write that may add its key: the same update
/// with the `|+` operator, where the plus touches the bar. A plus after a
/// space is a unary plus on the first key, as before.
#[test]
fn compiler2_frontdoor_reads_a_bar_plus_as_the_map_write_that_may_add_its_key() {
    let tel = ConfiguredTelemetry::new();
    let shape =
        |name: &str, map: &str| quoted_shapes(&parse_quoted_program(name, &format!("x = {map}\n"), &tel).expect(name));
    let update = shape("update.fz", "%{m | a: 1}");
    let adds = shape("adds.fz", "%{m |+ a: 1}");
    assert_eq!(adds, vec![update[0].replacen("|($m", "|+($m", 1)]);
    assert!(
        shape("unary-key.fz", "%{m | +x => 1}")[0].contains("%{}(|($m"),
        "a spaced plus is the key's"
    );
}

// The four cases below pin the grammar-owned eol/eoe model: newline
// continuation falls out of which token follows a run of physical
// newlines (infix-only tokens swallow it at tokenize time; the parser
// never peeks past a newline to decide). No test-only lexer/parser hooks
// are used — each asserts the real parse tree `parse_quoted_program`
// produces.

#[test]
fn compiler2_frontdoor_continues_expr_across_newline_after_operator() {
    // A binary operator at the END of a line (`+` here) continues onto the
    // next line: this must parse as the single call `1 + 2`, not as two
    // statements `1` followed by a dangling `+ 2`.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "operator-trailing-newline.fz",
        "def main() do\n  1 +\n    2\nend\n",
        &tel,
    )
    .expect("trailing operator newline parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "+", "newline after `+` must continue the expression");
    let args = body.tail.list_items().expect("+ args");
    assert_eq!(args.len(), 2);
    assert_eq!(args[0].int_value().expect("lhs"), 1);
    assert_eq!(args[1].int_value().expect("rhs"), 2);
}

#[test]
fn compiler2_frontdoor_continues_expr_across_newline_after_dot() {
    // `.` at the end of a line continues onto the next: `cfg.\n  value`
    // must parse as the single remote-access node `cfg.value`, not error
    // out looking for a field name and hit a newline instead.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "dot-trailing-newline.fz",
        "def main() do\n  cfg.\n    value\nend\n",
        &tel,
    )
    .expect("trailing dot newline parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    let body = no_parens_remote_head(&body);
    assert_eq!(
        head_name(&body),
        ".",
        "newline after `.` must continue the remote access"
    );
    let tail = body.tail.list_items().expect(". tail");
    assert_eq!(tail.len(), 2);
    let target = tail[0].trusted_ast_node().expect("target cursor").expect("target node");
    assert_eq!(head_name(&target), "cfg");
    assert_eq!(tail[1].atom_name().expect("field atom"), "value");
}

#[test]
fn compiler2_frontdoor_continues_alias_path_across_newline_after_dot() {
    // Verified against ../elixir: `x = Foo.\n  Bar` binds `x` to the alias
    // `Foo.Bar`, same as `x = Foo.Bar` on one line (elixirc'd a two-segment
    // alias module and referenced it split across a dot-trailing newline;
    // it resolved). Alias-path dots consume trailing eol just like value
    // access, so `Foo.\n  Bar` must parse as the single `__aliases__` node
    // `[Foo, Bar]`, not error out looking for an uppercase segment.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "alias-path-trailing-newline.fz",
        "def main() do\n  Foo.\n    Bar\nend\n",
        &tel,
    )
    .expect("trailing dot newline in alias path parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(
        head_name(&body),
        "__aliases__",
        "newline after `.` must continue the alias path"
    );
    let segments: Vec<String> = body
        .tail
        .list_items()
        .expect("alias segments")
        .iter()
        .map(|item| item.atom_name().expect("alias segment atom").to_string())
        .collect();
    assert_eq!(segments, vec!["Foo".to_string(), "Bar".to_string()]);
}

#[test]
fn compiler2_frontdoor_lowercase_field_after_dotted_newline_is_remote_access_not_alias_chain() {
    // The disambiguation the alias-chain guard must preserve across a dotted
    // newline: an UPPERCASE segment after `Foo.` continues the alias path
    // (`Foo.Bar` -> `__aliases__[Foo, Bar]`), but a LOWERCASE field must NOT
    // be absorbed into the alias chain — it is remote access on the alias
    // (`Foo.bar` -> `.`-node `[__aliases__[Foo], :bar]`). The guard uses
    // `peek_non_newline_from(1)` and only stays in the alias loop for a
    // `Tok::Upper`, so `Foo.\n  bar` must fall through to `finish_remote_target`
    // and produce a remote-access node, exactly like `Foo.bar` on one line.
    // This pins that the newline-tolerant guard did not widen the alias chain
    // to swallow lowercase fields.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "lowercase-field-after-dotted-newline.fz",
        "def main() do\n  Foo.\n    bar\nend\n",
        &tel,
    )
    .expect("lowercase field after dotted newline parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    let body = no_parens_remote_head(&body);
    assert_eq!(
        head_name(&body),
        ".",
        "a lowercase field after a dotted newline is remote access, not an alias chain"
    );
    let tail = body.tail.list_items().expect(". tail");
    assert_eq!(tail.len(), 2);
    let receiver = tail[0]
        .trusted_ast_node()
        .expect("receiver cursor")
        .expect("receiver node");
    assert_eq!(
        head_name(&receiver),
        "__aliases__",
        "the remote-access receiver is the alias `Foo`, not a two-segment alias path"
    );
    let receiver_segments: Vec<String> = receiver
        .tail
        .list_items()
        .expect("receiver alias segments")
        .iter()
        .map(|item| item.atom_name().expect("receiver alias segment atom").to_string())
        .collect();
    assert_eq!(
        receiver_segments,
        vec!["Foo".to_string()],
        "`bar` must NOT be folded into the alias path as `[Foo, bar]`"
    );
    assert_eq!(tail[1].atom_name().expect("field atom"), "bar");
}

#[test]
fn compiler2_frontdoor_continues_capture_target_across_newline_after_dot() {
    // Verified against ../elixir: `f = &Foo.\n  bar/1` captures the same
    // `&Foo.bar/1` function reference as writing it on one line (elixir
    // printed `&Foo.bar/1` from an interactive session split across a
    // dot-trailing newline). The capture-target dot chain consumes trailing
    // eol just like value access and alias paths, so `&Foo.\n  bar/1` must
    // parse as `&(Foo.bar / 1)`, not error out looking for a field name.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "capture-target-trailing-newline.fz",
        "def main() do\n  &Foo.\n    bar/1\nend\n",
        &tel,
    )
    .expect("trailing dot newline in capture target parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "&", "capture wraps the `/` arity node");
    let capture_args = body.tail.list_items().expect("& args");
    assert_eq!(capture_args.len(), 1);
    let slash = capture_args[0]
        .trusted_ast_node()
        .expect("slash cursor")
        .expect("slash node");
    assert_eq!(head_name(&slash), "/");
    let slash_args = slash.tail.list_items().expect("/ args");
    assert_eq!(slash_args.len(), 2);
    let call = slash_args[0]
        .trusted_ast_node()
        .expect("call cursor")
        .expect("call node");
    let dot = no_parens_remote_head(&call);
    assert_eq!(
        head_name(&dot),
        ".",
        "newline after `.` must continue the capture target's remote-access chain"
    );
    let dot_tail = dot.tail.list_items().expect(". tail");
    assert_eq!(dot_tail.len(), 2);
    let target = dot_tail[0]
        .trusted_ast_node()
        .expect("target cursor")
        .expect("target node");
    assert_eq!(head_name(&target), "__aliases__");
    assert_eq!(dot_tail[1].atom_name().expect("field atom"), "bar");
    assert_eq!(slash_args[1].int_value().expect("arity"), 1);
}

#[test]
fn compiler2_frontdoor_continues_upper_path_across_newline_after_dot() {
    // Verified against ../elixir: `import Foo.\n  Bar` (with `Foo.Bar`
    // predefined and on the code path) imports the same module as
    // `import Foo.Bar` on one line — elixirc'd it split across a
    // dot-trailing newline and it compiled with only the expected "unused
    // import" warning, no syntax error. `parse_upper_path` backs
    // `alias`/`import`/`require`/`defmodule`/protocol module paths, so its
    // dots must consume trailing eol like every other dot-consuming site:
    // `import Foo.\n  Bar` must parse as the single alias path `[Foo, Bar]`.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("upper-path-trailing-newline.fz", "import Foo.\n  Bar\n", &tel)
        .expect("trailing dot newline in upper path parse");
    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 1);
    let import = items[0]
        .trusted_ast_node()
        .expect("import cursor")
        .expect("import node");
    assert_eq!(head_name(&import), "import");
    let import_args = import.tail.list_items().expect("import args");
    let alias = import_args[0]
        .trusted_ast_node()
        .expect("alias cursor")
        .expect("alias node");
    assert_eq!(
        head_name(&alias),
        "__aliases__",
        "newline after `.` must continue the import's module path"
    );
    let segments: Vec<String> = alias
        .tail
        .list_items()
        .expect("alias segments")
        .iter()
        .map(|item| item.atom_name().expect("alias segment atom").to_string())
        .collect();
    assert_eq!(segments, vec!["Foo".to_string(), "Bar".to_string()]);
}

#[test]
fn compiler2_frontdoor_separates_statements_at_a_bare_newline() {
    // Two expressions on separate lines with no continuing operator are
    // two statements (`eoe`-separated), not one: the block wraps them as
    // `__block__` with two independent children.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("block-separation.fz", "def main() do\n  a\n  b\nend\n", &tel)
        .expect("block separation parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "__block__");
    let stmts = body.tail.list_items().expect("block items");
    assert_eq!(stmts.len(), 2);
    assert_eq!(
        head_name(&stmts[0].trusted_ast_node().expect("first cursor").expect("first node")),
        "a"
    );
    assert_eq!(
        head_name(
            &stmts[1]
                .trusted_ast_node()
                .expect("second cursor")
                .expect("second node")
        ),
        "b"
    );
}

#[test]
fn compiler2_frontdoor_rejects_a_second_expression_without_a_statement_separator() {
    let tel = ConfiguredTelemetry::new();
    let error = parse_quoted_program(
        "juxtaposed-expressions.fz",
        "def main() do\n  a = 1 2\n  dbg(a)\nend\n",
        &tel,
    )
    .expect_err("two expressions without a newline between them must be rejected");

    assert!(
        error.msg.contains("unexpected second expression"),
        "the diagnostic should explain that a second expression needs a separator; got `{}`",
        error.msg
    );
    assert!(
        error.msg.contains("Int(2)"),
        "the diagnostic should name the token that begins the unexpected expression; got `{}`",
        error.msg
    );
    assert_eq!(
        (error.span.start, error.span.end),
        (22, 23),
        "the diagnostic should underline the unexpected `2`, not the expression before it"
    );
}

#[test]
fn compiler2_frontdoor_keeps_a_newline_after_no_parens_keyword_arguments_as_the_statement_separator() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "keyword-statement-separation.fz",
        "def main() do\n  echo x: 1\n  echo y: 2\nend\n",
        &tel,
    )
    .expect("a no-parens keyword call must leave its trailing newline for the block grammar");

    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "__block__");
    let statements = body.tail.list_items().expect("block statements");
    assert_eq!(statements.len(), 2);
    for statement in statements {
        assert_eq!(
            head_name(
                &statement
                    .trusted_ast_node()
                    .expect("statement cursor")
                    .expect("statement node")
            ),
            "echo"
        );
    }
}

#[test]
fn compiler2_frontdoor_leading_operator_starts_a_new_expression() {
    // The tricky disambiguation the old lookahead heuristic got wrong: a
    // `-` that LEADS a fresh line is a unary prefix starting a NEW
    // statement, never a continuation of the previous one. `a\n-b` is two
    // statements — `a`, then the unary call `-(b)` — not the single binary
    // expression `a - b`.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "leading-operator-new-statement.fz",
        "def main() do\n  a\n  -b\nend\n",
        &tel,
    )
    .expect("leading operator new-statement parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(
        head_name(&body),
        "__block__",
        "a bare newline before a leading `-` must not fuse the two statements into one binary expression"
    );
    let stmts = body.tail.list_items().expect("block items");
    assert_eq!(stmts.len(), 2);
    assert_eq!(
        head_name(&stmts[0].trusted_ast_node().expect("first cursor").expect("first node")),
        "a"
    );
    let second = stmts[1]
        .trusted_ast_node()
        .expect("second cursor")
        .expect("second node");
    assert_eq!(head_name(&second), "-", "leading `-` parses as the unary operator");
    let unary_args = second.tail.list_items().expect("unary - args");
    assert_eq!(
        unary_args.len(),
        1,
        "unary `-` takes exactly one argument, not `a` and `b`"
    );
    assert_eq!(
        head_name(
            &unary_args[0]
                .trusted_ast_node()
                .expect("operand cursor")
                .expect("operand node")
        ),
        "b"
    );
}

#[test]
fn compiler2_frontdoor_prefix_plus_parses_as_a_one_argument_call() {
    // Unary plus is the call `+(n)`, the way unary minus is `-(n)`; the binary
    // `+` between two operands stays a two-argument call.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("prefix-plus.fz", "def main(n), do: +n\n", &tel).expect("prefix plus parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "+", "prefix `+` parses as the operator call");
    let operands = body.tail.list_items().expect("unary + args");
    assert_eq!(operands.len(), 1, "unary `+` takes exactly one argument");
}

#[test]
fn compiler2_frontdoor_leading_struct_literal_starts_a_new_expression() {
    // `%` is fz's OTHER dual prefix/infix token (like `-`): prefix it opens
    // a `%Foo{...}` struct literal, infix it is modulo. A `%` that LEADS a
    // fresh line is the struct-literal prefix starting a NEW statement, not
    // a modulo continuation of the previous line. `a\n%Foo{x: 1}` must parse
    // as two statements — `a`, then the struct `%Foo{x: 1}` — not the infix
    // `a % Foo` with a dangling `{x: 1}`.
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "leading-struct-new-statement.fz",
        "def main() do\n  a\n  %Foo{x: 1}\nend\n",
        &tel,
    )
    .expect("leading struct-literal new-statement parse");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(
        head_name(&body),
        "__block__",
        "a bare newline before a leading `%` must not fuse the two statements into infix modulo"
    );
    let stmts = body.tail.list_items().expect("block items");
    assert_eq!(stmts.len(), 2);
    assert_eq!(
        head_name(&stmts[0].trusted_ast_node().expect("first cursor").expect("first node")),
        "a"
    );
    let second = stmts[1]
        .trusted_ast_node()
        .expect("second cursor")
        .expect("second node");
    assert_eq!(
        head_name(&second),
        "%",
        "leading `%` parses as the struct-literal prefix"
    );
    let struct_args = second.tail.list_items().expect("% args");
    assert_eq!(
        struct_args.len(),
        2,
        "struct node is `%(alias, map)`, not infix `%(a, Foo)`"
    );
    let alias = struct_args[0]
        .trusted_ast_node()
        .expect("alias cursor")
        .expect("alias node");
    assert_eq!(head_name(&alias), "__aliases__");
    assert_eq!(
        alias.tail.list_items().expect("alias segments")[0]
            .atom_name()
            .expect("alias segment atom"),
        "Foo"
    );
    assert_eq!(
        head_name(
            &struct_args[1]
                .trusted_ast_node()
                .expect("map cursor")
                .expect("map node")
        ),
        "%{}"
    );
}

#[test]
fn compiler2_frontdoor_parses_keyword_list_macro_heads() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "macro-heads.fz",
        "defmacro test(name_atom, [do: body]) do\n  {:def, [], [{name_atom, [], []}, [{:do, body}]]}\nend\n\ndefmacro switching_macro(list, a, do: block) do\n  block\nend\n",
        &tel,
    )
    .expect("keyword list macro heads parse");
    assert_quoted_mentions(&root, &["defmacro", "test", "switching_macro", "do"]);
}

#[test]
fn compiler2_frontdoor_parses_with_expressions() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "with.fz",
        "def main(v) do\n  with {:ok, x} <- v do x else :err -> 0 end\nend\n",
        &tel,
    )
    .expect("quoted with parse");

    // Front door should quote `with` directly, including match bindings and
    // ordinary else clauses, instead of relying on the old parser AST.
    assert_quoted_mentions(&root, &["with", "<-", "else", "->"]);
}

#[test]
fn compiler2_frontdoor_parses_cond_and_remote_operator_capture_refs() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "cond_capture.fz",
        "def main() do\n  cond do\n    false -> &Kernel.+/2\n    true -> &+/2\n  end\nend\n",
        &tel,
    )
    .expect("quoted parse");

    // Front door should quote cond arms and both remote and bare operator
    // capture refs directly.
    assert_quoted_mentions(&root, &["cond", "&", "/", "+", "Kernel"]);
}

#[test]
fn compiler2_frontdoor_a_reserved_word_after_a_dot_is_the_name_of_a_remote_call() {
    // Elixir turns keyword lexing off right after a `.`, so every reserved
    // word names a function there, as `Kernel.not(x)` does.
    let tel = ConfiguredTelemetry::new();
    for word in ["not", "and", "or", "in", "when", "do", "end", "fn", "true", "nil"] {
        let source = format!("def main(x), do: Kernel.{word}(x)\n");
        let root = parse_quoted_program("keyword_after_dot.fz", &source, &tel)
            .unwrap_or_else(|_| panic!("`Kernel.{word}(x)` should parse"));
        assert_quoted_mentions(&root, &[word, "Kernel"]);
    }
}

#[test]
fn compiler2_frontdoor_a_percent_after_a_dot_is_not_a_name() {
    // In Elixir `%` only opens a map or struct, so `Kernel.%(1, 2)` is a
    // syntax error, though every other operator can follow a `.`.
    let tel = ConfiguredTelemetry::new();
    let source = "def main(), do: Kernel.%(1, 2)\n";
    let (error, version) = parse_quoted_error("percent_after_dot.fz", source, &tel);

    let percent = source.find('%').expect("percent in source") as u32;
    assert_eq!(error.msg, "expected %{ to define a map, got: %(");
    assert_eq!(error.span, crate::source::Span::new(version, percent, percent + 1));
}

#[test]
fn compiler2_frontdoor_a_percent_after_a_dot_not_followed_by_a_paren_is_a_plain_syntax_error() {
    // Elixir names a map opener only when `(` follows the `%`; any other
    // continuation is a plain syntax error before the `%`.
    let tel = ConfiguredTelemetry::new();
    for source in [
        "def main(), do: &Kernel.%/2\n",
        "def main(), do: Kernel.% 1, 2\n",
        "def main(x), do: Kernel.%.x\n",
    ] {
        let (error, _) = parse_quoted_error("percent_after_dot.fz", source, &tel);
        assert_eq!(error.msg, "syntax error before: `%`", "{source:?}");
    }
}

#[test]
fn compiler2_frontdoor_a_percent_is_not_an_operator_capture() {
    // Elixir reads `&%/2` as a syntax error before the `/`: `%` is not a
    // function name, so there is nothing to capture.
    let tel = ConfiguredTelemetry::new();
    let (error, _) = parse_quoted_error("percent_capture.fz", "def main(), do: &%/2\n", &tel);

    assert!(
        error.msg.contains("got Slash"),
        "a captured `%` should be read as a map opener, not a function name; got `{}`",
        error.msg
    );
}

#[test]
fn compiler2_frontdoor_parses_attributes_protocols_impls_and_structs() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "surface.fz",
        "@moduledoc \"docs\"\n@type t :: integer\n@spec run(integer) :: integer\ndefstruct [name, age]\ndefprotocol Enumerable do\n  @doc \"reduce docs\"\n  def reduce(xs, acc)\nend\ndefimpl Enumerable, for: List do\n  def reduce(xs, acc), do: acc\nend\n",
        &tel,
    )
    .expect("quoted parse");

    // Front door should parse attribute/protocol/source-declaration forms
    // directly to quoted source.
    assert_quoted_mentions(
        &root,
        &["@moduledoc", "@type", "@spec", "defstruct", "defprotocol", "defimpl"],
    );
}

#[test]
fn compiler2_frontdoor_parses_maps_structs_bitstrings_and_patterns() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "shapes.fz",
        "def shapes(x, ref) do\n  literal = %{2 => x, a: 1}\n  updated = %{literal | a: 2, b: 3}\n  point = %Point{x: x, y: 1}\n  bytes = <<104, 105>>\n  case x do\n    %{name: n} -> n\n    {:ok, s} when s == \"hi\" -> s\n    [h | _] -> h\n    ^ref -> ref\n    <<len, payload::binary-size(len), rest::binary>> -> len\n  end\nend\n",
        &tel,
    )
    .expect("quoted parse");

    // Front door should parse maps, structs, bitstrings, and
    // pattern forms directly to quoted source.
    assert_quoted_mentions(&root, &["::", "%{}", "%", "<<>>", "|", "^", "when", "binary", "size"]);
}

#[test]
fn compiler2_frontdoor_quotes_postfix_bracket_access_as_access_get() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program("map_access.fz", "def main(), do: m[:a]\n", &tel).expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    let main = items[0].trusted_ast_node().expect("main cursor").expect("main node");
    let body = main.tail.list_items().expect("main args")[1]
        .list_items()
        .expect("main kw")[0]
        .tuple_items()
        .expect("main do tuple")[1]
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    let callee = body
        .head
        .trusted_ast_node()
        .expect("callee cursor")
        .expect("callee node");

    assert_eq!(
        head_name(&callee),
        ".",
        "postfix bracket access should quote through an Access.get remote callee, like Elixir",
    );
    let callee_tail = callee.tail.list_items().expect("callee tail");
    let access = callee_tail[0]
        .trusted_ast_node()
        .expect("access cursor")
        .expect("access alias");
    assert_eq!(head_name(&access), "__aliases__");
    assert_eq!(
        access.tail.list_atom_names().expect("access segments"),
        vec!["Access".to_string()]
    );
    assert_eq!(callee_tail[1].atom_name().expect("callee field"), "get");
    let args = body.tail.list_items().expect("access args");
    assert_eq!(args.len(), 2);
    assert_eq!(
        head_name(&args[0].trusted_ast_node().expect("base cursor").expect("base var")),
        "m"
    );
    assert_eq!(args[1].atom_name().expect("map key"), "a");
}

#[test]
fn compiler2_frontdoor_parses_runtime_bootstrap_sources_directly() {
    let tel = ConfiguredTelemetry::new();

    let prelude = parse_quoted_program("runtime:runtime.fz", runtime_library::prelude_source(), &tel)
        .expect("runtime prelude quoted parse");
    // Runtime prelude should quote operator import filters directly.
    assert_quoted_mentions(&prelude, &["import", "+", "dbg"]);

    for (name, source) in runtime_library::module_sources() {
        let root = parse_quoted_program(format!("runtime:{name}.fz"), source, &tel)
            .unwrap_or_else(|error| panic!("runtime module `{name}` should quote directly: {error}"));
        let module = root.cursor().list_items().expect("runtime module top-level items")[0]
            .trusted_ast_node()
            .expect("runtime module cursor")
            .expect("runtime module node");
        let head = head_name(&module);
        assert!(
            head == "defmodule" || head == "defprotocol",
            "runtime module `{name}` should still be ordinary module/protocol source"
        );
        let module_name = &module.tail.list_items().expect("module head args")[0];
        let declared = match module_name.atom_name() {
            Ok(atom) => format!(":{atom}"),
            Err(_) => module_name
                .trusted_ast_node()
                .expect("module name cursor")
                .expect("module name node")
                .tail
                .list_items()
                .expect("module name segments")
                .iter()
                .map(|segment| segment.atom_name().expect("module name segment atom").to_string())
                .collect::<Vec<_>>()
                .join("."),
        };
        assert_eq!(
            name, declared,
            "registry name must equal the name its source declares, or the module never loads"
        );
    }

    parse_quoted_program(
        "receive_selective_refs.fz",
        include_str!("../../fixtures/00247_selective_refs_stress.fz"),
        &tel,
    )
    .expect("receive selective refs quoted parse");
}

#[test]
fn compiler2_frontdoor_quotes_bootstrap_control_and_ffi_forms() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "bootstrap_surface.fz",
        "extern \"C\" defp libc::open(path :: c_string, flags :: c_int, ...) :: c_int\ndef run(pred) do\n  if pred.(1) do\n    receive do\n      {:ok, value} -> (fn (x) -> x end).(value)\n    after\n      500 -> nil\n    end\n  else\n    nil\n  end\nend\n",
        &tel,
    )
    .expect("quoted parse");
    // Bootstrap-shaped surface should quote extern/control/lambda forms
    // directly.
    assert_quoted_mentions(&root, &["extern", "if", "receive", "fn"]);

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 2);

    let extern_node = items[0]
        .trusted_ast_node()
        .expect("extern cursor")
        .expect("extern node");
    assert_eq!(head_name(&extern_node), "extern");
    let extern_args = extern_node.tail.list_items().expect("extern args");
    assert_eq!(extern_args[0].utf8_binary_text().expect("extern abi text"), "C");
    let extern_options = extern_args[1].map_entries().expect("extern options");
    assert_eq!(
        extern_options
            .iter()
            .find(|(key, _)| key.atom_name().ok().as_deref() == Some("name"))
            .expect("extern name entry")
            .1
            .utf8_binary_text()
            .expect("extern name text"),
        "libc::open"
    );
    assert_eq!(
        extern_options
            .iter()
            .find(|(key, _)| key.atom_name().ok().as_deref() == Some("variadic"))
            .expect("extern variadic entry")
            .1
            .atom_name()
            .expect("extern variadic atom"),
        "true"
    );

    let run_node = items[1].trusted_ast_node().expect("run cursor").expect("run node");
    let run_args = run_node.tail.list_items().expect("run args");
    let if_node = run_args[1].list_items().expect("run kw")[0]
        .tuple_items()
        .expect("run do tuple")[1]
        .trusted_ast_node()
        .expect("if cursor")
        .expect("if node");
    assert_eq!(head_name(&if_node), "if");

    let if_args = if_node.tail.list_items().expect("if args");
    let cond_call = if_args[0]
        .trusted_ast_node()
        .expect("if cond cursor")
        .expect("if cond node");
    let cond_head = cond_call
        .head
        .trusted_ast_node()
        .expect("closure-call head cursor")
        .expect("closure-call head");
    assert_eq!(head_name(&cond_head), ".");
    let if_kw = if_args[1].list_items().expect("if kw list");
    let do_branch = if_kw[0].tuple_items().expect("if do tuple")[1]
        .trusted_ast_node()
        .expect("receive cursor")
        .expect("receive node");
    assert_eq!(head_name(&do_branch), "receive");

    let receive_args = do_branch.tail.list_items().expect("receive args");
    let receive_kw = receive_args[0].list_items().expect("receive kw");
    let do_clauses = receive_kw[0].tuple_items().expect("receive do tuple")[1]
        .list_items()
        .expect("receive clauses");
    let clause = do_clauses[0]
        .trusted_ast_node()
        .expect("receive clause cursor")
        .expect("receive clause");
    assert_eq!(head_name(&clause), "->");
    let lambda_call = clause.tail.list_items().expect("receive clause args")[1]
        .trusted_ast_node()
        .expect("lambda call cursor")
        .expect("lambda call");
    let lambda_dot = lambda_call
        .head
        .trusted_ast_node()
        .expect("lambda callee cursor")
        .expect("lambda callee");
    assert_eq!(head_name(&lambda_dot), ".");
    let lambda = lambda_dot.tail.list_items().expect("lambda dot args")[0]
        .trusted_ast_node()
        .expect("lambda root cursor")
        .expect("lambda root");
    assert_eq!(head_name(&lambda), "fn");
}

#[test]
fn compiler2_frontdoor_preserves_extern_symbol_calls_distinct_from_ascription() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "extern_call.fz",
        "def main(), do: libc::open(path, flags, mode :: integer)\n",
        &tel,
    )
    .expect("quoted parse");

    let items = root.cursor().list_items().expect("top-level items");
    assert_eq!(items.len(), 1);

    let main_node = items[0].trusted_ast_node().expect("main cursor").expect("main node");
    let main_args = main_node.tail.list_items().expect("main args");
    let body = main_args[1].list_items().expect("main kw")[0]
        .tuple_items()
        .expect("main do tuple")[1]
        .trusted_ast_node()
        .expect("call cursor")
        .expect("call node");
    assert_eq!(head_name(&body), "libc::open");

    let call_args = body.tail.list_items().expect("call args");
    assert_eq!(call_args.len(), 3);
    let typed_arg = call_args[2]
        .trusted_ast_node()
        .expect("typed arg cursor")
        .expect("typed arg node");
    assert_eq!(
        head_name(&typed_arg),
        "::",
        "call-arg ascription should survive while the extern symbol itself stays a direct call head",
    );
}

#[test]
fn compiler2_frontdoor_parses_operator_headed_function_defs() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "operator_head.fz",
        "def left + right, do: left + right\ndef left <> right, do: left\ndef main(), do: {&<>/2, &Kernel.<>/2}\n",
        &tel,
    )
    .expect("quoted parse");
    // Operator-headed function definitions should quote directly.
    assert_quoted_mentions(&root, &["def", "+", "<>", "&", "Kernel"]);
}

#[test]
fn compiler2_frontdoor_parses_complex_extern_signatures() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "extern_surface.fz",
        "extern \"C\" defp fz_spawn((-> any)) :: pid\nextern \"C\" defp fz_make_resource(t, (t -> nil)) :: resource(t) when t: integer | c_pointer\n",
        &tel,
    )
    .expect("quoted parse");
    let items = root.cursor().list_items().expect("top-level externs");
    assert_eq!(items.len(), 2);

    let first = items[0]
        .trusted_ast_node()
        .expect("first extern cursor")
        .expect("first extern");
    let first_args = first.tail.list_items().expect("first extern args");
    let first_options = first_args[1].map_entries().expect("first extern options");
    let first_params = map_value(&first_options, "params").list_items().expect("first params");
    assert_eq!(
        token_kinds(&first_params[0], &root.sources),
        vec![Tok::LParen, Tok::Arrow, Tok::Ident("any".to_string()), Tok::RParen],
        "extern parameter signatures should be quoted as token payloads"
    );

    let second = items[1]
        .trusted_ast_node()
        .expect("second extern cursor")
        .expect("second extern");
    let second_args = second.tail.list_items().expect("second extern args");
    let second_options = second_args[1].map_entries().expect("second extern options");
    assert_eq!(
        token_kinds(map_value(&second_options, "return"), &root.sources),
        vec![
            Tok::Ident("resource".to_string()),
            Tok::LParen,
            Tok::Ident("t".to_string()),
            Tok::RParen,
        ],
        "extern return signatures should be quoted as token payloads"
    );
    let constraints = map_value(&second_options, "when")
        .list_items()
        .expect("second constraints");
    let constraint = constraints[0].tuple_items().expect("constraint keyword");
    assert_eq!(constraint[0].atom_name().expect("constraint name"), "t");
    assert_eq!(
        token_kinds(&constraint[1], &root.sources),
        vec![
            Tok::Ident("integer".to_string()),
            Tok::Bar,
            Tok::Ident("c_pointer".to_string()),
        ],
        "extern constraints should be quoted as token payloads"
    );
}

fn only_shape(name: &str, source: &str) -> String {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(name, source, &tel).expect("multi-line clause bodies should parse");
    let mut shapes = quoted_shapes(&root);
    assert_eq!(shapes.len(), 1, "one top-level form expected");
    shapes.remove(0)
}

#[test]
fn compiler2_frontdoor_fn_clause_body_may_span_lines() {
    assert_eq!(
        only_shape("fn_lines.fz", "probe fn ss ->\n  counts = ss\n  counts\nend\n"),
        "probe(fn(->([$ss], __block__(=($counts, $ss), $counts))))",
        "a line that is not `head ->` joins the body of the clause above it",
    );
}

#[test]
fn compiler2_frontdoor_case_clause_body_may_span_lines() {
    assert_eq!(
        only_shape("case_lines.fz", "probe(case v do\n  x ->\n    y = x\n    y\nend)\n"),
        "probe(case($v, [{:do, [->([$x], __block__(=($y, $x), $y))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_receive_clause_body_may_span_lines() {
    assert_eq!(
        only_shape("receive_lines.fz", "probe(receive do\n  x ->\n    y = x\n    y\nend)\n"),
        "probe(receive([{:do, [->([$x], __block__(=($y, $x), $y))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_cond_clause_body_may_span_lines() {
    assert_eq!(
        only_shape("cond_lines.fz", "probe(cond do\n  c ->\n    y = c\n    y\nend)\n"),
        "probe(cond([{:do, [->([$c], __block__(=($y, $c), $y))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_with_else_clause_body_may_span_lines() {
    assert_eq!(
        only_shape(
            "with_else_lines.fz",
            "probe(with {:ok, a} <- v do\n  a\nelse\n  e ->\n    y = e\n    y\nend)\n"
        ),
        "probe(with(<-({:ok, $a}, $v), [{:do, $a}, {:else, [->([$e], __block__(=($y, $e), $y))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_parenthesised_clause_body_may_span_lines() {
    assert_eq!(
        only_shape("paren_lines.fz", "probe(case v, do: (x ->\n  y = x\n  y))\n"),
        "probe(case($v, [{:do, [->([$x], __block__(=($y, $x), $y))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_clause_list_assigns_each_line_to_the_clause_above() {
    assert_eq!(
        only_shape(
            "multi_clause_lines.fz",
            "probe fn 0 ->\n  a = 1\n  a\n  1 ->\n  :one\n  n ->\n  b = n\n  c = b\n  c\nend\n"
        ),
        "probe(fn(->([0], __block__(=($a, 1), $a)), ->([1], :one), ->([$n], __block__(=($b, $n), =($c, $b), $c))))",
        "each `head ->` line starts a clause; every other line extends the clause above",
    );
    assert_eq!(
        only_shape(
            "multi_case_lines.fz",
            "probe(case v do\n  0 ->\n    a = 1\n    a\n  1 -> :one\n  n ->\n    b = n\n    b\nend)\n"
        ),
        "probe(case($v, [{:do, [->([0], __block__(=($a, 1), $a)), ->([1], :one), ->([$n], __block__(=($b, $n), $b))]}]))",
    );
}

#[test]
fn compiler2_frontdoor_clause_body_line_may_itself_be_fn_or_case() {
    assert_eq!(
        only_shape(
            "nested_body_lines.fz",
            "probe fn x ->\n  f = fn y -> y end\n  fn z -> z end\n  case x do\n    1 -> :a\n  end\nend\n"
        ),
        "probe(fn(->([$x], __block__(=($f, fn(->([$y], $y))), fn(->([$z], $z)), case($x, [{:do, [->([1], :a)]}])))))",
        "a nested clause list does not claim the enclosing clause's lines",
    );
}

#[test]
fn compiler2_frontdoor_when_head_follows_a_multi_line_body() {
    assert_eq!(
        only_shape(
            "when_after_lines.fz",
            "probe fn x when x > 0 ->\n  y = x\n  y\n  x, z when z ->\n  z\n  (a) when a ->\n  a\n  (b) + 1\n  b\nend\n"
        ),
        "probe(fn(->([when($x, >($x, 0))], __block__(=($y, $x), $y)), ->([when($x, $z, $z)], $z), ->([when($a, $a)], __block__($a, +($b, 1), $b))))",
        "`head when guard ->` lines, bare or parenthesised, start clauses; `(b) + 1` extends the clause above",
    );
}

#[test]
fn compiler2_frontdoor_line_that_is_neither_head_nor_body_is_reported_at_that_line() {
    let tel = ConfiguredTelemetry::new();
    let (error, _) = parse_quoted_error("stray_line.fz", "probe fn x ->\n  y = x\n  a, b\nend\n", &tel);
    assert_eq!(error.msg, "expected `->`, got Newline");
    let (error, _) = parse_quoted_error(
        "stray_case_line.fz",
        "probe(case v do\n  x ->\n    y\n  1 2\nend)\n",
        &tel,
    );
    assert!(error.msg.contains("without a newline"), "{}", error.msg);
}

#[test]
fn compiler2_frontdoor_expression_start_set_is_what_the_prefix_parser_accepts() {
    // `Tok::starts_expression` is the one answer to "may this token begin an
    // expression", and a no-parens call argument reads it. If the prefix
    // parser gained or lost a token without the predicate following, the
    // predicate and the parser would disagree here.
    let starters = [
        "1",
        "1.5",
        "\"s\"",
        ":a",
        "true",
        "false",
        "nil",
        "_",
        "y",
        "Foo",
        "(1)",
        "[1]",
        "{1}",
        "%{}",
        "%Foo{}",
        "<<1>>",
        "-1",
        "+1",
        "not true",
        "!true",
        "fn -> 1 end",
        "&y/1",
        "^y",
        "defstruct",
    ];
    let non_starters = [")", "]", "}", ",", "*", "/", "==", "|>", "when", "->", ">>", "|", "end"];
    let tel = ConfiguredTelemetry::new();
    for (snippet, starts) in starters
        .iter()
        .map(|s| (*s, true))
        .chain(non_starters.iter().map(|s| (*s, false)))
    {
        let source = format!("x = {snippet}\n");
        let mut sources = crate::source::SourceMap::default();
        let version = sources.add_code(Some("expression-start.fz"), source.as_str());
        let tokens = crate::parser::lexer::Lexer::with_source_version_and_name(&source, version, "expression-start.fz")
            .tokenize(&tel)
            .expect("snippet lexes");
        assert_eq!(
            tokens[2].tok.starts_expression(),
            starts,
            "starts_expression disagrees with the expected set for `{snippet}`"
        );
        let refused_as_prefix = match super::parse_quoted_program(&sources, version, &tel) {
            Err(error) => error.to_string().contains("expected an expression, got"),
            Ok(_) => false,
        };
        assert_eq!(
            !refused_as_prefix, starts,
            "the prefix parser and starts_expression disagree for `{snippet}`"
        );
    }
}

#[test]
fn compiler2_frontdoor_no_parens_argument_may_start_with_any_expression_token() {
    // A token that is also an infix operator starts an argument only where
    // the spacing says so: `n % 4` and `n - 1` are binary, `f %Point{}` and
    // `f -1` are calls.
    let tel = ConfiguredTelemetry::new();
    for source in [
        "def main() do\n  for _ <- 1..3 do f(:x) end\nend\n",
        "def main() do\n  f not true\nend\n",
        "def main() do\n  f %Point{}\nend\n",
        "def main() do\n  f ^x\nend\n",
    ] {
        let root = parse_quoted_program("no-parens-argument.fz", source, &tel).expect("program parses");
        let body = macro_do_body(&root)
            .trusted_ast_node()
            .expect("body cursor")
            .expect("body node");
        assert!(
            matches!(head_name(&body).as_str(), "for" | "f"),
            "`{source}` parses to a single call"
        );
    }
    let root = parse_quoted_program("modulus.fz", "def main() do\n  n % 4\nend\n", &tel).expect("modulus parses");
    let body = macro_do_body(&root)
        .trusted_ast_node()
        .expect("body cursor")
        .expect("body node");
    assert_eq!(head_name(&body), "%", "`n % 4` stays the modulus");
}

#[test]
fn compiler2_frontdoor_alias_import_and_require_are_expressions_in_a_body() {
    assert_eq!(
        only_shape(
            "body_directives.fz",
            "probe fn ->\n  alias A.B, as: C\n  import Integer, only: [is_even: 1]\n  require Logger\n  C\nend\n"
        ),
        "probe(fn(->([], __block__(alias(__aliases__(:A, :B), [{:as, __aliases__(:C)}]), import(__aliases__(:Integer), [{:only, [{:is_even, 1}]}]), require(__aliases__(:Logger)), __aliases__(:C)))))",
        "the three directives read in a body as the calls they are at module level",
    );
}

#[test]
fn compiler2_frontdoor_reads_the_options_alias_import_and_require_take() {
    assert_eq!(
        only_shape(
            "directive_options.fz",
            "probe fn ->\n  import Integer, only: :macros, warn: false\n  require Logger, as: L\n  alias Foo, warn: false\nend\n"
        ),
        "probe(fn(->([], __block__(import(__aliases__(:Integer), [{:only, :macros}, {:warn, :false}]), require(__aliases__(:Logger), [{:as, __aliases__(:L)}]), alias(__aliases__(:Foo), [{:warn, :false}])))))",
        "each option is a keyword entry of the one options list",
    );
}

#[test]
fn compiler2_frontdoor_defmacro_is_an_expression_in_a_body() {
    assert_eq!(
        only_shape(
            "body_defmacro.fz",
            "probe fn ->\n  defmacro f(x) when is_integer(x), do: x\n  defmacro g(y) do\n    y\n  end\nend\n"
        ),
        "probe(fn(->([], __block__(defmacro(when(f($x), is_integer($x)), [{:do, $x}]), defmacro(g($y), [{:do, $y}])))))",
        "defmacro reads in a body as the call it is at module level",
    );
}

/// The sign decides whether the magnitude 2^63 is a number: `-2^63` is the
/// integer `i64::MIN`, in an expression and as a bitstring segment's value;
/// `2^63` alone is too large.
#[test]
fn compiler2_frontdoor_reads_the_most_negative_integer_literal_only_when_negated() {
    let tel = ConfiguredTelemetry::new();
    let root = parse_quoted_program(
        "min_int.fz",
        "-9223372036854775808\n<<-9223372036854775808::signed-64>>\n- 9223372036854775808 + 1\n",
        &tel,
    )
    .expect("parse");
    assert_eq!(
        quoted_shapes(&root),
        vec![
            "-9223372036854775808".to_string(),
            "<<>>(::(-9223372036854775808, -($signed, 64)))".to_string(),
            "+(-9223372036854775808, 1)".to_string(),
        ]
    );

    let (error, version) = parse_quoted_error("too_large.fz", "9223372036854775808\n", &tel);
    assert!(error.msg.contains("too large"), "{}", error.msg);
    assert_eq!(error.span, crate::source::Span::new(version, 0, 19));
}

fn empty_clause_body_warning_starts(tel_source: &str) -> (Vec<String>, Vec<u32>) {
    let tel = ConfiguredTelemetry::new();
    let capture = crate::telemetry::Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let root = parse_quoted_program("empty_clause_body.fz", tel_source, &tel)
        .expect("an empty clause body is not a syntax error");
    let warnings = capture.find(&["fz", "diag", "warning"]);
    let starts = warnings
        .iter()
        .map(|event| {
            let diagnostic = event.diagnostic.as_ref().expect("a warning carries its diagnostic");
            assert_eq!(diagnostic.code, crate::diag::codes::PARSE_EMPTY_CLAUSE_BODY);
            assert_eq!(
                diagnostic.message,
                "an expression is always required on the right side of ->. Please provide a value after ->",
            );
            diagnostic.primary.span.start
        })
        .collect();
    (quoted_shapes(&root), starts)
}

#[test]
fn compiler2_frontdoor_reads_an_empty_clause_body_as_the_empty_block_and_warns_at_the_arrow() {
    let (shapes, starts) = empty_clause_body_warning_starts("probe fn -> end\n");
    assert_eq!(shapes, ["probe(fn(->([], __block__())))"]);
    assert_eq!(starts, [9], "one warning, spanned on the `->`");
}

#[test]
fn compiler2_frontdoor_warns_once_per_empty_clause_and_keeps_the_next_clause() {
    let (shapes, starts) = empty_clause_body_warning_starts("probe fn 1 -> ; 2 -> :b end\n");
    assert_eq!(shapes, ["probe(fn(->([1], __block__()), ->([2], :b)))"]);
    assert_eq!(starts, [11], "only the empty first clause warns, at its `->`");
}
