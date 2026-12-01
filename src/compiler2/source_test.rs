use std::rc::Rc;

use fz_runtime::any_value::{AnyValueRef, ValueKind, map_count, map_values_ptr};
use fz_runtime::heap::Schema;

use super::source::{
    META_FROM_OPERATOR_KEY, META_SPAN_KEY, META_SPAN_LENGTH_KEY, META_SPAN_START_KEY, META_SPAN_VERSION_KEY,
    any_value_from_ref,
};
use super::{
    Horizon, QuotedSourceCursor, QuotedSourceError, QuotedSourceHeap, QuotedSourceMetadata, QuotedSourceRoot,
    parse_quoted_program,
};
use crate::ast::Var;
use crate::modules::runtime_library;
use crate::source::{SourceVersion, Span};
use crate::telemetry::ConfiguredTelemetry;

/// A heap struct `%module{field: value, ..}` whose fields are `fields`: the
/// STRUCT-tagged value a macro returns when it forgets to escape a struct.
pub(super) fn named_struct(heap: &Rc<QuotedSourceHeap>, module: &str, fields: &[(&str, AnyValueRef)]) -> AnyValueRef {
    heap.lend_process(|mut process| {
        let schema = Schema::named_struct(
            fz_runtime::module_name::ModuleName::from_segments(vec![module.into()]),
            fields.iter().map(|(name, _)| name.to_string()),
        );
        let schema_id = process.heap.register_schema(schema);
        let ptr = process.heap.alloc_struct(schema_id);
        for (index, (_, value)) in fields.iter().enumerate() {
            unsafe {
                process.heap.write_field_slot(
                    ptr,
                    (index * 8) as u32,
                    any_value_from_ref(*value).expect("field value"),
                )
            };
        }
        let value = AnyValueRef::from_heap_object(ValueKind::STRUCT, ptr).expect("struct value");
        (process, Ok::<_, QuotedSourceError>(value))
    })
    .expect("struct allocated")
}

/// Every atom name and UTF-8 binary payload reachable in a quoted graph, in
/// traversal order. Tests use this to assert a parse carried specific forms
/// without re-inventing a canonical rendering of the graph. The operator stamp's
/// value is metadata about a call, not a form in the program, so it is not a token.
pub(super) fn quoted_tokens(root: &QuotedSourceRoot) -> Vec<String> {
    let mut tokens = Vec::new();
    collect_tokens(&root.cursor(), &mut tokens);
    tokens
}

fn collect_tokens(cursor: &QuotedSourceCursor, tokens: &mut Vec<String>) {
    match cursor.root().tag() {
        ValueKind::ATOM => tokens.push(cursor.atom_name().expect("atom name").to_string()),
        ValueKind::LIST => {
            for item in cursor.list_items().expect("list items") {
                collect_tokens(&item, tokens);
            }
        }
        ValueKind::STRUCT => {
            let items = cursor.tuple_items().expect("tuple items");
            let operator_stamp =
                matches!(items.as_slice(), [key, _] if key.atom_name().as_deref() == Ok(META_FROM_OPERATOR_KEY));
            let items = if operator_stamp { &items[..1] } else { &items[..] };
            for item in items {
                collect_tokens(item, tokens);
            }
        }
        ValueKind::MAP => {
            for (key, value) in cursor.map_entries().expect("map entries") {
                collect_tokens(&key, tokens);
                collect_tokens(&value, tokens);
            }
        }
        ValueKind::BITSTRING | ValueKind::BINVIEW => {
            if let Ok(text) = cursor.utf8_binary_text() {
                tokens.push(text);
            }
        }
        _ => {}
    }
}

pub(super) fn assert_quoted_mentions(root: &QuotedSourceRoot, expected: &[&str]) {
    let tokens = quoted_tokens(root);
    for name in expected {
        assert!(
            tokens.iter().any(|token| token == name),
            "quoted source should mention `{name}`; tokens: {tokens:?}"
        );
    }
}

// `_source_name` and `line` are arbitrary span noise: the byte-offset `Span`
// carries no source name, and these tests assert spans are not semantic content,
// so the helper just needs to vary the span by its `line` input.
fn meta(_source_name: &str, line: u32) -> QuotedSourceMetadata {
    let mut sources = crate::source::SourceMap::new();
    let version = sources.add_code(Some("quoted-structural-test.fz"), " ".repeat(256));
    QuotedSourceMetadata {
        from_brackets: false,
        no_parens: false,
        span: Some(Span::new(
            version,
            line,
            line.checked_add(3).expect("test span end fits in u32"),
        )),
        counter: None,
    }
}

fn encoded_ast_with_span(start: i64, length: i64, source_version: i64) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let span = builder
        .map(&[
            (builder.atom(META_SPAN_START_KEY), builder.int(start)),
            (builder.atom(META_SPAN_LENGTH_KEY), builder.int(length)),
            (builder.atom(META_SPAN_VERSION_KEY), builder.int(source_version)),
        ])
        .expect("encoded span map");
    let meta = builder
        .keyword_list(&[(builder.atom(META_SPAN_KEY), span)])
        .expect("encoded metadata");
    let node = builder
        .tuple(&[builder.atom("node"), meta, builder.nil()])
        .expect("encoded AST node");
    builder.root(node).expect("encoded AST root")
}

fn encoded_token(start: i64, end: i64, source_version: i64) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let token = builder
        .tuple(&[
            builder.atom("ident"),
            builder.utf8_binary("integer").expect("token payload"),
            builder.int(start),
            builder.int(end),
            builder.bool(false),
            builder.int(source_version),
        ])
        .expect("encoded token");
    let tokens = builder.list(&[token]).expect("encoded token list");
    builder.root(tokens).expect("encoded token root")
}

#[test]
fn quoted_span_decoder_rejects_overflow_and_explicit_absence() {
    let sources = crate::source::SourceMap::default();
    let overflow = encoded_ast_with_span(i64::from(u32::MAX), 1, 0);
    assert!(
        overflow
            .cursor()
            .ast_node(&sources)
            .unwrap_err()
            .to_string()
            .contains("overflows u32")
    );

    let absent = encoded_ast_with_span(0, 0, i64::from(SourceVersion::NONE.as_u32()));
    assert!(
        absent
            .cursor()
            .ast_node(&sources)
            .unwrap_err()
            .to_string()
            .contains("does not resolve in the source map")
    );
}

#[test]
fn absent_quoted_span_metadata_is_not_malformed() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = builder.list(&[]).expect("empty metadata");
    let node = builder
        .tuple(&[builder.atom("node"), meta, builder.nil()])
        .expect("source-less AST node");
    let root = builder.root(node).expect("source-less AST root");
    assert_eq!(
        root.cursor()
            .ast_node(&crate::source::SourceMap::default())
            .expect("absence is valid")
            .expect("AST node")
            .span,
        None
    );
}

#[test]
fn quoted_token_decoder_rejects_unregistered_source_versions() {
    let sources = crate::source::SourceMap::default();
    let encoded = encoded_token(0, 1, i64::from(u32::MAX - 1));
    assert!(
        super::token_payload::decode_tokens(&encoded.cursor(), &sources).is_err(),
        "token provenance must resolve through the authoritative source map"
    );
}

fn build_simple_def(source_name: &str, line: u32, literal: i64) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let fn_meta = meta(source_name, line);
    let head_meta = meta(source_name, line + 1);
    let var_meta = meta(source_name, line + 2);
    let body_meta = meta(source_name, line + 3);

    let x = builder.variable(&Var::user("x"), &var_meta).expect("x var");
    let head = builder.call("foo", &head_meta, &[x]).expect("foo head");
    let body = builder
        .call("+", &body_meta, &[x, builder.int(literal)])
        .expect("body expression");
    let do_kw = builder.keyword("do", body).expect("do keyword");
    let kw = builder.list(&[do_kw]).expect("keyword list");
    let def = builder.call("def", &fn_meta, &[head, kw]).expect("def form");

    builder.root(def).expect("quoted source root")
}

#[test]
fn heap_and_root_form_the_stable_source_key() {
    let left = build_simple_def("left.fz", 10, 1);
    let right = build_simple_def("right.fz", 90, 1);

    assert_ne!(
        left.key(),
        right.key(),
        "equivalent quoted source on different heaps should still be distinct source keys"
    );
    assert_eq!(
        left.key(),
        left.key(),
        "{{heap, root}} should be a stable handle for one source root"
    );
}

// Builder-constructed graphs (as opposed to parsed ones) carry hand-placed
// span metadata; spans are still not semantic content.
#[test]
fn built_graphs_compare_semantically_across_span_noise() {
    let left = build_simple_def("left.fz", 10, 1);
    let right = build_simple_def("right.fz", 90, 1);

    assert!(
        left.semantically_eq(&right, Horizon::Full),
        "semantic equality should follow source shape, not span metadata"
    );
    assert!(
        left.semantically_eq(&right, Horizon::Surface),
        "span noise should not move the surface horizon either"
    );
}

#[test]
fn worked_surface_examples_fit_in_one_quoted_source_model() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = meta("surface.fz", 5);

    let x = builder.variable(&Var::user("x"), &meta).expect("x var");
    let inc_head = builder.call("inc", &meta, &[x]).expect("inc head");
    let inc_body = builder.call("+", &meta, &[x, builder.int(1)]).expect("inc body");
    let inc_kw = builder
        .list(&[builder.keyword("do", inc_body).expect("inc do")])
        .expect("inc kw");
    let defmacro_inc = builder
        .call("defmacro", &meta, &[inc_head, inc_kw])
        .expect("defmacro inc");

    let helpers_alias = builder.alias(&meta, &["Helpers"]).expect("Helpers alias");
    let module_body = builder
        .list(&[builder.call("double", &meta, &[builder.int(1)]).expect("double body")])
        .expect("module body");
    let defmodule_helpers = builder
        .call(
            "defmodule",
            &meta,
            &[
                helpers_alias,
                builder
                    .list(&[builder.keyword("do", module_body).expect("module do")])
                    .expect("module kw"),
            ],
        )
        .expect("defmodule");

    let import_helpers = builder
        .call(
            "import",
            &meta,
            &[
                builder.alias(&meta, &["Helpers"]).expect("import alias"),
                builder
                    .list(&[builder
                        .keyword(
                            "only",
                            builder
                                .list(&[builder
                                    .tuple(&[builder.atom("twice"), builder.int(1)])
                                    .expect("only entry")])
                                .expect("only list"),
                        )
                        .expect("only keyword")])
                    .expect("import kw"),
            ],
        )
        .expect("import");

    let test_call = builder
        .call(
            "test",
            &meta,
            &[
                builder.atom("name"),
                builder
                    .list(&[builder.keyword("do", builder.int(42)).expect("test do")])
                    .expect("test kw"),
            ],
        )
        .expect("test form");

    let root = builder
        .root(
            builder
                .list(&[defmacro_inc, defmodule_helpers, import_helpers, test_call])
                .expect("surface list"),
        )
        .expect("surface root");

    // One quoted-source graph should carry macro defs, module defs, imports,
    // and item-level macro surfaces.
    assert_quoted_mentions(&root, &["defmacro", "defmodule", "import", "test"]);
}

fn build_bulk_ast_list(last: i64) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let node_meta = meta("bulk.fz", 1);
    let mut items = Vec::new();
    for n in 0..64 {
        let value = if n == 63 { last } else { n };
        items.push(
            builder
                .call("dbg", &node_meta, &[builder.int(value)])
                .expect("bulk dbg call"),
        );
    }
    builder
        .root(builder.list(&items).expect("bulk root list"))
        .expect("bulk root")
}

// Equality with an independently built copy can only hold if the walk visits
// every node; a difference confined to the final leaf proves it gets there.
#[test]
fn semantic_walk_reaches_the_last_leaf_of_long_ast_lists() {
    let first = build_bulk_ast_list(63);
    let second = build_bulk_ast_list(63);
    let tail_changed = build_bulk_ast_list(999);

    assert!(
        first.semantically_eq(&second, Horizon::Full),
        "independently built copies of a long quoted list should compare equal"
    );
    assert!(
        !first.semantically_eq(&tail_changed, Horizon::Full),
        "a difference in the final list item must be seen — the walk reaches the last leaf"
    );
}

#[test]
fn semantic_walk_handles_runtime_sized_quoted_roots() {
    let tel = ConfiguredTelemetry::new();
    for (name, source) in runtime_library::module_sources() {
        let mut left_sources = crate::source::SourceMap::default();
        let left_version = left_sources.add_code(Some(format!("runtime:{name}.fz")), source);
        let left = parse_quoted_program(&left_sources, left_version, &tel)
            .unwrap_or_else(|error| panic!("runtime source `{name}` should parse to quoted root: {error}"));
        let mut right_sources = crate::source::SourceMap::default();
        let right_version = right_sources.add_code(Some(format!("runtime:{name}.fz")), source);
        let right = parse_quoted_program(&right_sources, right_version, &tel)
            .unwrap_or_else(|error| panic!("runtime source `{name}` should re-parse to quoted root: {error}"));
        assert!(
            left.semantically_eq(&right, Horizon::Full),
            "runtime source `{name}` should walk to the leaves and compare equal across re-parse"
        );
        assert!(
            left.semantically_eq(&right, Horizon::Surface),
            "runtime source `{name}` should compare equal at the surface horizon across re-parse"
        );
    }
}

fn build_bitstring_heavy_list(last_payload: &str) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let node_meta = meta("bulk_bits.fz", 1);
    let payload = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(8);
    let mut items = Vec::new();
    for n in 0..48 {
        let text = if n == 47 { last_payload } else { payload.as_str() };
        let node = builder
            .call(
                "@spec",
                &node_meta,
                &[builder.utf8_binary(text).expect("payload binary")],
            )
            .expect("bitstring-heavy node");
        items.push(node);
    }
    builder
        .root(builder.list(&items).expect("bitstring-heavy root list"))
        .expect("bitstring-heavy root")
}

#[test]
fn semantic_walk_compares_bitstring_payloads_in_long_lists() {
    let payload = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(8);
    let first = build_bitstring_heavy_list(&payload);
    let second = build_bitstring_heavy_list(&payload);
    let tail_changed = build_bitstring_heavy_list("different payload");

    assert!(
        first.semantically_eq(&second, Horizon::Full),
        "independently built bitstring-heavy lists should compare equal"
    );
    assert!(
        !first.semantically_eq(&tail_changed, Horizon::Full),
        "a payload difference in the final bitstring must be seen — bitstrings compare by content"
    );
}

/// Intent: two quoted binaries that differ only in the padding bits past their
/// last bit are the same bits, so they compare equal; a differing bit does not.
#[test]
fn semantic_walk_ignores_padding_bits_of_a_partial_last_byte() {
    let root = |bytes: &[u8]| {
        let heap = Rc::new(QuotedSourceHeap::new());
        let builder = heap.builder();
        builder
            .root(builder.bitstring(bytes, 11).expect("11-bit binary"))
            .expect("bitstring root")
    };
    let clean = root(&[0xff, 0b1010_0000]);
    let padded = root(&[0xff, 0b1011_1111]);
    let different = root(&[0xff, 0b1000_0000]);
    assert!(clean.semantically_eq(&padded, Horizon::Full));
    assert!(!clean.semantically_eq(&different, Horizon::Full));
}

fn parse_src(name: &str, text: &str) -> QuotedSourceRoot {
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some(name), text);
    parse_quoted_program(&sources, version, &ConfiguredTelemetry::new()).expect("parse quoted program")
}

// Spans and source positions are not semantic content: the same code parsed
// under a different name or shifted by blank lines is semantically equal at
// every horizon.
#[test]
fn semantically_eq_ignores_span_and_position() {
    let a = parse_src("a.fz", "def foo(x), do: x + 1\n");
    let b = parse_src("b.fz", "\n\ndef foo(x), do: x + 1\n");
    assert!(
        a.semantically_eq(&b, Horizon::Full),
        "position is not semantic content (full)"
    );
    assert!(
        a.semantically_eq(&b, Horizon::Surface),
        "position is not semantic content (surface)"
    );
}

#[test]
fn semantic_map_keys_ignore_metadata_that_changes_runtime_order() {
    fn graph(reverse_spans: bool) -> QuotedSourceRoot {
        let mut sources = crate::source::SourceMap::new();
        let version = sources.add_code(Some("metadata-order.fz"), "ab");
        let heap = Rc::new(QuotedSourceHeap::new());
        let builder = heap.builder();
        let entries = ["a", "b"].into_iter().enumerate().map(|(index, name)| {
            let position = if reverse_spans { 1 - index } else { index } as u32;
            let metadata = builder
                .meta(&QuotedSourceMetadata {
                    span: Some(Span::new(version, position, position + 1)),
                    ..Default::default()
                })
                .unwrap();
            let key = builder.tuple(&[metadata, builder.atom(name)]).unwrap();
            (key, builder.int(index as i64))
        });
        let map = builder.map(&entries.collect::<Vec<_>>()).unwrap();
        builder.root(map).unwrap()
    }
    let left = graph(false);
    let right = graph(true);
    assert_eq!(left.cursor().map_entries().unwrap()[0].1.int_value(), Ok(0));
    assert_eq!(right.cursor().map_entries().unwrap()[0].1.int_value(), Ok(1));
    assert!(left.semantically_eq(&right, Horizon::Full));
}

// The function body is part of its definition (Full) but below the module
// surface (Surface): a body-only edit is a function change, not a module change.
#[test]
fn semantically_eq_full_sees_body_changes_but_surface_does_not() {
    let a = parse_src("f.fz", "def foo(x), do: x + 1\n");
    let b = parse_src("f.fz", "def foo(x), do: x + 2\n");
    assert!(
        !a.semantically_eq(&b, Horizon::Full),
        "the body is part of the function definition"
    );
    assert!(
        a.semantically_eq(&b, Horizon::Surface),
        "the do: body is below the module surface"
    );
}

// Signatures (name, arity, guards) are surface — they are above the do: body,
// so the surface horizon sees them change.
#[test]
fn semantically_eq_surface_sees_signature_changes() {
    let base = parse_src("f.fz", "def foo(x), do: x + 1\n");
    let renamed = parse_src("f.fz", "def bar(x), do: x + 1\n");
    let widened = parse_src("f.fz", "def foo(x, y), do: x + 1\n");
    let guarded = parse_src("f.fz", "def foo(x) when x > 0, do: x + 1\n");
    assert!(
        !base.semantically_eq(&renamed, Horizon::Surface),
        "the function name is surface"
    );
    assert!(!base.semantically_eq(&widened, Horizon::Surface), "arity is surface");
    assert!(!base.semantically_eq(&guarded, Horizon::Surface), "guards are surface");
}

// A multi-clause module re-parsed verbatim is equal at both horizons — the
// walk handles guards, multiple clauses, and patterns without false negatives.
#[test]
fn semantically_eq_is_stable_across_reparse_of_multi_clause_source() {
    let src = "def foo(x) when x > 0, do: x + 1\ndef foo(_), do: 0\n";
    let a = parse_src("a.fz", src);
    let b = parse_src("b.fz", src);
    assert!(a.semantically_eq(&b, Horizon::Full));
    assert!(a.semantically_eq(&b, Horizon::Surface));
}

#[test]
#[should_panic(expected = "on loan to a running macro")]
fn lending_the_process_twice_at_once_fails_loudly() {
    let heap = QuotedSourceHeap::new();
    let _ = heap.lend_process(|process| {
        let nested: Result<(), ()> = heap.lend_process(|inner| (inner, Ok(())));
        (process, nested)
    });
}

#[test]
fn a_lent_process_is_returned_to_the_heap() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let result: Result<(), ()> = heap.lend_process(|process| (process, Ok(())));
    assert!(result.is_ok());
    assert_eq!(heap.builder().int(7).tag(), ValueKind::INT);
}

/// A map lookup answers from the entries up to its match. An entry the heap
/// holds malformed after the match is not read by that lookup, and is still
/// reported by a lookup that reaches it and by a full entry read.
#[test]
fn map_value_reads_entries_only_up_to_the_match() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let payload = builder.utf8_binary("payload").unwrap();
    let map = builder
        .map(&[
            (builder.atom("a"), payload),
            (builder.atom("b"), payload),
            (builder.atom("c"), payload),
        ])
        .unwrap();
    let root = builder.root(map).unwrap();
    let cursor = root.cursor();
    let position = |name: &str| {
        cursor
            .map_entries()
            .unwrap()
            .iter()
            .position(|(key, _)| key.atom_name().as_deref() == Ok(name))
            .unwrap()
    };
    let (first, last) = ("a", "c");
    assert!(position(first) < position(last), "entries are read in map order");
    let addr = map.map_addr().unwrap();
    unsafe {
        let count = map_count(addr as *const u8);
        let values = map_values_ptr(addr as *const u8, count);
        values.add(position(last)).write(0);
    }

    let reads = |read: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(read)).is_err();
    assert!(cursor.map_value(first).unwrap().is_some());
    assert!(
        reads(&|| drop(cursor.map_value(last))),
        "a lookup that reaches the entry reads it"
    );
    assert!(reads(&|| drop(cursor.map_entries())), "a full read reads it");
}

#[test]
fn list_and_tuple_iterators_read_the_items_the_vec_accessors_collect() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let numbers = [3, 1, 4, 1, 5].map(|n| builder.int(n));
    let list = builder.root(builder.list(&numbers).expect("list")).expect("list root");
    let tuple = builder
        .root(builder.tuple(&numbers).expect("tuple"))
        .expect("tuple root");
    let ints = |items: Vec<QuotedSourceCursor>| -> Vec<i64> {
        items.iter().map(|item| item.int_value().expect("int")).collect()
    };

    let streamed_list = list
        .cursor()
        .list_iter()
        .collect::<Result<Vec<_>, _>>()
        .expect("list_iter");
    let streamed_tuple = tuple
        .cursor()
        .tuple_iter()
        .expect("tuple_iter")
        .collect::<Result<Vec<_>, _>>()
        .expect("tuple fields");

    assert_eq!(
        ints(streamed_list),
        ints(list.cursor().list_items().expect("list_items"))
    );
    assert_eq!(
        ints(streamed_tuple),
        ints(tuple.cursor().tuple_items().expect("tuple_items"))
    );
    assert_eq!(tuple.cursor().tuple_arity(), Some(5));
    assert_eq!(
        list.cursor().list_len().expect("list_len"),
        list.cursor().list_items().expect("list_items").len()
    );
}

#[test]
fn list_pair_answers_only_for_two_items_and_call_args_is_empty_for_a_bare_name() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let items = |count: i64| {
        let numbers = (0..count).map(|n| builder.int(n)).collect::<Vec<_>>();
        builder.root(builder.list(&numbers).expect("list")).expect("list root")
    };

    for count in 0..4 {
        let pair = items(count).cursor().list_pair().expect("list_pair");
        assert_eq!(pair.is_some(), count == 2, "pair of {count} items");
    }
    let (first, second) = items(2).cursor().list_pair().expect("list_pair").expect("two items");
    assert_eq!((first.int_value().unwrap(), second.int_value().unwrap()), (0, 1));

    let bare_name_context = builder.root(builder.int(7)).expect("int root");
    assert_eq!(bare_name_context.cursor().call_args().count(), 0);
    assert_eq!(items(3).cursor().call_args().count(), 3);
}

#[test]
fn list_iterator_reports_a_non_list_once_and_stops() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let not_a_list = builder.root(builder.int(7)).expect("int root");

    let mut items = not_a_list.cursor().list_iter();

    assert!(items.next().is_some_and(|item| item.is_err()));
    assert!(items.next().is_none());
}

/// A map of `count` atom keys `k00`, `k01`, ... bound to their index, plus a
/// `meta` entry whose metadata carries the span `span`, big enough that the
/// runtime publishes it as a trie.
fn wide_map_root(count: i64, span: i64, last_value: i64) -> QuotedSourceRoot {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let mut entries: Vec<_> = (0..count)
        .map(|index| {
            let value = if index == count - 1 { last_value } else { index };
            (builder.atom(&format!("k{index:02}")), builder.int(value))
        })
        .collect();
    let meta = builder
        .keyword_list(&[(builder.atom(META_SPAN_KEY), builder.int(span))])
        .expect("metadata");
    entries.push((builder.atom("meta"), meta));
    let map = builder.map(&entries).expect("wide map");
    assert!(
        unsafe { fz_runtime::any_value::map_header_is_trie(map.map_addr().expect("map") as *const u8) },
        "the map under test is a trie"
    );
    builder.root(map).expect("wide map root")
}

#[test]
fn a_map_wider_than_one_array_reads_every_entry_once_and_by_atom_key() {
    let root = wide_map_root(40, 7, 39);
    let cursor = root.cursor();
    let entries = cursor.map_entries().expect("map entries");
    assert_eq!(entries.len(), 41);
    let mut read: Vec<_> = entries
        .iter()
        .filter(|(key, _)| key.atom_name().as_deref() != Ok("meta"))
        .map(|(key, value)| {
            (
                key.atom_name().expect("atom key").to_string(),
                value.int_value().expect("int"),
            )
        })
        .collect();
    read.sort();
    let expected: Vec<_> = (0..40).map(|index| (format!("k{index:02}"), index)).collect();
    assert_eq!(read, expected, "the trie yields each entry exactly once");
    let found = cursor.map_value("k39").expect("lookup").expect("k39 is present");
    assert_eq!(found.int_value().expect("int"), 39);
    assert!(cursor.map_value("k40").expect("lookup").is_none());
}

#[test]
fn semantic_equality_of_wide_maps_ignores_spans_in_their_values_and_sees_a_changed_value() {
    let a = wide_map_root(40, 7, 39);
    let b = wide_map_root(40, 900, 39);
    let c = wide_map_root(40, 7, -1);
    assert!(a.semantically_eq(&b, Horizon::Full), "a span is not semantic");
    assert!(!a.semantically_eq(&c, Horizon::Full), "a value is");
}

#[test]
fn metadata_is_a_keyword_list_in_the_order_the_builder_writes_it() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let mut sources = crate::source::SourceMap::new();
    let version = sources.add_code(Some("keyword-meta.fz"), "abc");
    let meta = builder
        .meta(&QuotedSourceMetadata {
            span: Some(Span::new(version, 0, 2)),
            counter: Some(crate::ast::VarCounter::Integer(3)),
            ..Default::default()
        })
        .unwrap();
    let root = builder.root(meta).unwrap();
    let keys: Vec<String> = root
        .cursor()
        .meta_entries()
        .unwrap()
        .iter()
        .map(|(key, _)| key.atom_name().unwrap().to_string())
        .collect();
    assert_eq!(keys, [META_SPAN_KEY, super::source::META_COUNTER_KEY]);
    let nothing = builder
        .root(builder.meta(&QuotedSourceMetadata::default()).unwrap())
        .unwrap();
    assert!(
        nothing.cursor().root().is_empty_list(),
        "no metadata is `[]`, as in Elixir"
    );
}

#[test]
fn meta_put_replaces_the_key_and_puts_it_first_as_keyword_put_does() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = builder
        .keyword_list(&[(builder.atom("a"), builder.int(1)), (builder.atom("b"), builder.int(2))])
        .unwrap();
    let meta = builder.root(meta).unwrap();
    let put = builder.meta_put(&meta.cursor(), "b", builder.int(3)).unwrap();
    let put = builder.root(put).unwrap();
    let entries: Vec<(String, i64)> = put
        .cursor()
        .meta_entries()
        .unwrap()
        .iter()
        .map(|(key, value)| (key.atom_name().unwrap().to_string(), value.int_value().unwrap()))
        .collect();
    assert_eq!(entries, [("b".to_string(), 3), ("a".to_string(), 1)]);
    assert_eq!(put.cursor().meta_value("a").unwrap().unwrap().int_value(), Ok(1));
    assert!(put.cursor().meta_value("c").unwrap().is_none());
}

#[test]
fn metadata_that_is_not_a_keyword_list_is_refused_not_read_as_empty() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let map = builder.map(&[]).unwrap();
    let not_a_pair = builder.list(&[builder.atom("a")]).unwrap();
    for meta in [map, not_a_pair] {
        let node = builder.tuple(&[builder.atom("node"), meta, builder.nil()]).unwrap();
        let root = builder.root(node).unwrap();
        let error = root
            .cursor()
            .ast_node(&crate::source::SourceMap::default())
            .unwrap_err();
        assert!(
            error.to_string().contains("quoted metadata must be a keyword list"),
            "{error}"
        );
        assert!(builder.root(meta).unwrap().cursor().var_counter().is_err());
    }
}

#[test]
fn a_metadata_lookup_reads_entries_up_to_the_one_it_asks_for() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let pair = |key: &str, value: i64| builder.tuple(&[builder.atom(key), builder.int(value)]).unwrap();
    let stray = builder.atom("stray");
    let meta = builder.list(&[pair("a", 1), stray, pair("b", 2)]).unwrap();
    let meta = builder.root(meta).unwrap();
    assert_eq!(
        meta.cursor().meta_value("a").unwrap().unwrap().int_value(),
        Ok(1),
        "the first `a` entry answers; nothing after it is read"
    );
    assert!(
        meta.cursor().meta_value("b").is_err(),
        "reaching `b` means reading the entry that is not a pair"
    );
    assert!(
        meta.cursor().meta_entries().is_err(),
        "asking for every entry reads every entry"
    );
}

#[test]
fn two_nodes_that_differ_only_in_span_are_equal_and_in_another_entry_are_not() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let mut sources = crate::source::SourceMap::new();
    let version = sources.add_code(Some("keyword-meta-eq.fz"), "abcdef");
    let node = |start: u32, counter: i64| {
        let meta = builder
            .meta(&QuotedSourceMetadata {
                span: Some(Span::new(version, start, start + 1)),
                counter: Some(crate::ast::VarCounter::Integer(counter)),
                ..Default::default()
            })
            .unwrap();
        builder
            .root(builder.tuple(&[builder.atom("x"), meta, builder.nil()]).unwrap())
            .unwrap()
    };
    assert!(
        node(0, 1).semantically_eq(&node(4, 1), Horizon::Full),
        "a span is provenance"
    );
    assert!(
        !node(0, 1).semantically_eq(&node(0, 2), Horizon::Full),
        "a counter is meaning"
    );
}

/// Metadata with `context:` and `imports:` entries, as a node of quoted code
/// carries them.
fn import_meta(entries: &[(&str, bool)]) -> QuotedSourceCursor {
    let root = parse_src("imports.fz", "1\n");
    let builder = root.builder();
    let pair = |arity: i64, module: &str| builder.tuple(&[builder.int(arity), builder.atom(module)]).unwrap();
    let imports = builder.list(&[pair(1, "Kernel"), pair(2, "String")]).unwrap();
    let mut meta = Vec::new();
    for &(key, present) in entries {
        if present {
            let value = if key == "imports" {
                imports
            } else {
                builder.atom("Main")
            };
            meta.push(builder.tuple(&[builder.atom(key), value]).unwrap());
        }
    }
    root.interned_list_subroot(&meta).unwrap().cursor()
}

#[test]
fn a_call_is_imported_from_the_module_listing_its_arity_when_context_is_present() {
    let meta = import_meta(&[("context", true), ("imports", true)]);
    assert_eq!(meta.imported_from(1).unwrap().unwrap().as_str(), "Kernel");
    assert_eq!(meta.imported_from(2).unwrap().unwrap().as_str(), "String");
    assert_eq!(
        meta.imported_from(3).unwrap(),
        None,
        "an arity the list omits is not imported"
    );
}

#[test]
fn imports_without_a_context_name_no_import() {
    assert_eq!(import_meta(&[("imports", true)]).imported_from(1).unwrap(), None);
    assert_eq!(import_meta(&[("context", true)]).imported_from(1).unwrap(), None);
}

#[test]
fn a_struct_is_not_a_tuple_to_the_cursor_though_both_carry_the_struct_tag() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let two_fields = named_struct(&heap, "S", &[("a", builder.int(1)), ("b", builder.int(2))]);
    let tuple = builder.tuple(&[builder.int(1), builder.int(2)]).unwrap();
    let list = builder.list(&[builder.int(1)]).unwrap();

    assert_eq!(two_fields.tag(), tuple.tag(), "the two share one heap tag");
    assert_eq!(heap.cursor(tuple).tuple_arity(), Some(2));
    assert_eq!(heap.cursor(two_fields).tuple_arity(), None);
    assert_eq!(
        heap.cursor(list).tuple_arity(),
        None,
        "a value that is no heap struct is no tuple"
    );
    assert!(heap.cursor(two_fields).tuple_items().is_err());
}
