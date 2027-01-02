use super::*;
use crate::source::SourceMap;

fn test_lexer(src: &str) -> Lexer<'_> {
    let mut sources = SourceMap::new();
    let version = sources.add_code(Some("<test>"), src);
    Lexer::with_source_version_and_name(src, version, "<test>")
}

#[test]
fn when_at_the_start_of_a_line_continues_the_previous_expression() {
    let tokens = test_lexer("value\n  when ready\nnext\n")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    let kinds = tokens.into_iter().map(|token| token.tok).collect::<Vec<_>>();

    assert_eq!(
        kinds,
        vec![
            Tok::Ident("value".to_string()),
            Tok::When,
            Tok::Ident("ready".to_string()),
            Tok::Newline,
            Tok::Ident("next".to_string()),
            Tok::Newline,
            Tok::Eof,
        ]
    );
}

/// `|`, `=>` and `<-` never begin an expression, so a line that starts with
/// one continues the line before, as a union type's `| t` lines do.
#[test]
fn a_line_starting_with_an_infix_only_operator_continues_the_previous_expression() {
    for (source, operator) in [
        ("integer()\n  | float()\n", Tok::Bar),
        ("k\n  => v\n", Tok::FatArrow),
        ("p\n  <- e\n", Tok::LArrow),
    ] {
        let tokens = test_lexer(source)
            .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
            .expect("lex");
        let kinds = tokens.into_iter().map(|token| token.tok).collect::<Vec<_>>();
        let operator_at = kinds.iter().position(|tok| *tok == operator).expect("operator lexed");
        assert_ne!(
            kinds[operator_at - 1],
            Tok::Newline,
            "{source:?}: the line end before the operator is dropped"
        );
    }
}

/// `type` is an ordinary name, as in Elixir: only the attribute `@type` gives
/// it a meaning, and that is the attribute's name, not a keyword.
#[test]
fn type_is_an_ordinary_name() {
    assert_eq!(
        toks_of("type = 1"),
        vec![Tok::Ident("type".into()), Tok::Eq, Tok::Int(1)]
    );
    assert_eq!(toks_of("@type"), vec![Tok::At, Tok::Ident("type".into())]);
}

#[test]
fn rescue_and_catch_are_block_keywords() {
    let tokens = test_lexer("try do\n  x\nrescue\n  e -> e\ncatch\n  v -> v\nafter\n  y\nend\n")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    let keywords = tokens
        .into_iter()
        .filter(|token| matches!(token.tok, Tok::Do | Tok::Rescue | Tok::Catch | Tok::After | Tok::End))
        .map(|token| token.tok)
        .collect::<Vec<_>>();

    assert_eq!(keywords, vec![Tok::Do, Tok::Rescue, Tok::Catch, Tok::After, Tok::End]);
}

#[test]
fn def_and_defp_are_ordinary_identifiers() {
    let tokens = test_lexer("def public(), do: 1\ndefp private(), do: 2\n")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    let heads = tokens
        .into_iter()
        .filter_map(|token| match token.tok {
            Tok::Ident(name) if name == "def" || name == "defp" => Some(name),
            _ => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(heads, ["def", "defp"]);
}

// DROP: lexer infrastructure — span accuracy, no language semantics
#[test]
fn tokens_carry_accurate_byte_spans() {
    let src = "def foo(x), do: x + 1";
    let toks = test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    // Every non-Eof token's span text matches the lexeme we expect.
    for t in &toks {
        let slice = &src[t.span.start as usize..t.span.end as usize];
        match &t.tok {
            Tok::Ident(n) if n == "def" => assert_eq!(slice, "def"),
            Tok::Ident(n) if n == "foo" => assert_eq!(slice, "foo"),
            Tok::Ident(n) if n == "x" => assert_eq!(slice, "x"),
            Tok::Int(1) => assert_eq!(slice, "1"),
            Tok::Plus => assert_eq!(slice, "+"),
            Tok::KwKey(k) if k == "do" => assert_eq!(slice, "do:"),
            _ => {}
        }
    }
}

// DROP: SourceMap line-resolution, pure infrastructure
#[test]
fn locate_resolves_to_correct_line() {
    let src = "def a(), do: 1\ndef b(), do: 2\n";
    let mut sm = SourceMap::new();
    let f = sm.add_code(Some("t.fz"), src);
    let toks = Lexer::with_source_version_and_name(src, f, "<test>")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    // Find the `b` ident; verify it locates to line 2.
    let b = toks
        .iter()
        .find(|t| matches!(&t.tok, Tok::Ident(n) if n == "b"))
        .expect("found b");
    let loc = sm.locate(b.span);
    assert_eq!(loc.line, 2);
    assert_eq!(loc.col, 5);
}

// DROP: multi-file span bookkeeping, pure infrastructure
#[test]
fn multi_file_spans_keep_their_source_versions() {
    let mut sm = SourceMap::new();
    let a = sm.add_code(Some("a.fz"), "def foo()");
    let b = sm.add_code(Some("b.fz"), "def bar()");
    let toks_a = Lexer::with_source_version_and_name("def foo()", a, "<test>")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .unwrap();
    let toks_b = Lexer::with_source_version_and_name("def bar()", b, "<test>")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .unwrap();
    let foo = toks_a
        .iter()
        .find(|t| matches!(&t.tok, Tok::Ident(n) if n == "foo"))
        .unwrap();
    let bar = toks_b
        .iter()
        .find(|t| matches!(&t.tok, Tok::Ident(n) if n == "bar"))
        .unwrap();
    assert_eq!(foo.span.source_version, a);
    assert_eq!(bar.span.source_version, b);
    assert_eq!(
        &sm.code(foo.span.source_version).bytes[foo.span.start as usize..foo.span.end as usize],
        "foo"
    );
    assert_eq!(
        &sm.code(bar.span.source_version).bytes[bar.span.start as usize..bar.span.end as usize],
        "bar"
    );
}

// fz-axu.9 (L1) — byte-oriented quoted binary literals.

// DROP: token payload encoding, lexer infrastructure
#[test]
fn binary_literal_carries_raw_bytes() {
    let toks = test_lexer(r#""hi""#)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, &b"hi".to_vec()),
        _ => panic!("expected Tok::Binary, got {:?}", toks[0].tok),
    }
}

// DROP: UTF-8 byte passthrough in lexer, infrastructure
#[test]
fn binary_literal_preserves_non_ascii_utf8_bytes() {
    // "héllo" — `é` is 0xC3 0xA9 in UTF-8. Pre-L1 the lexer was
    // pushing each byte as a `char` via `c as char`, which
    // re-encoded into UTF-8 multi-byte garbage. Post-L1 the bytes
    // pass through unchanged.
    let toks = test_lexer(r#""héllo""#)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, "héllo".as_bytes()),
        _ => panic!("expected Tok::Binary"),
    }
}

// DROP: escape-sequence decoding in lexer, infrastructure
#[test]
fn binary_literal_handles_canonical_escapes() {
    let toks = test_lexer(r#""a\nb\tc\\d\"e""#)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, b"a\nb\tc\\d\"e"),
        _ => panic!("expected Tok::Binary"),
    }
}

// DROP: lexer error on bad escape, infrastructure
#[test]
fn binary_literal_rejects_unknown_escape() {
    let err = test_lexer(r#""bad\q""#)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect_err("unknown escape must fail");
    assert!(err.msg.contains("unknown escape"), "msg={}", err.msg);
}

/// A string written with characters and character escapes lexes to valid
/// UTF-8; `\xHH` is the one escape that can store a byte that is not.
// DROP: Tok::Binary UTF-8 invariant, lexer infrastructure
#[test]
fn str_tokens_are_invariantly_utf8() {
    let inputs = [
        r#""""#,              // empty
        r#""hello""#,         // ASCII
        r#""héllo""#,         // multi-byte UTF-8 codepoint
        r#""日本語""#,        // three-byte CJK
        r#""a\nb\tc\\d\"e""#, // all canonical escapes
    ];
    for src in inputs {
        let toks = test_lexer(src)
            .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
            .expect("lex");
        match &toks[0].tok {
            Tok::Binary(bytes) => {
                from_utf8(bytes).unwrap_or_else(|_| panic!("Tok::Binary must be UTF-8 for {}", src));
            }
            _ => panic!("expected Tok::Binary for {}", src),
        }
    }
}

// fz-g58.1.1 — Elixir-aligned operator tokens.

/// Collect the non-Eof token kinds for a source, for compact assertions.
fn toks_of(src: &str) -> Vec<Tok> {
    test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex")
        .into_iter()
        .map(|t| t.tok)
        .filter(|t| !matches!(t, Tok::Eof))
        .collect()
}

// DROP: token shape for new binary operators, pure lexer
#[test]
fn lexes_new_binary_operators() {
    assert_eq!(toks_of("a ++ b"), vec![id("a"), Tok::PlusPlus, id("b")]);
    assert_eq!(toks_of("a -- b"), vec![id("a"), Tok::MinusMinus, id("b")]);
    assert_eq!(toks_of("a <> b"), vec![id("a"), Tok::Concat, id("b")]);
}

/// Intent: the three-character bitwise operators are single tokens, and the
/// two-character operators they extend (`&&`, `||`, `<<`, `>>`) still lex as before.
#[test]
fn lexes_the_bitwise_operators_as_single_tokens() {
    assert_eq!(toks_of("a &&& b"), vec![id("a"), Tok::AndAndAnd, id("b")]);
    assert_eq!(toks_of("a ||| b"), vec![id("a"), Tok::OrOrOr, id("b")]);
    assert_eq!(toks_of("a <<< b"), vec![id("a"), Tok::LtLtLt, id("b")]);
    assert_eq!(toks_of("a >>> b"), vec![id("a"), Tok::GtGtGt, id("b")]);
    assert_eq!(
        toks_of("a && b || c"),
        vec![id("a"), Tok::AndAnd, id("b"), Tok::OrOr, id("c")]
    );
    assert_eq!(toks_of("<<a>>"), vec![Tok::LBitstr, id("a"), Tok::RBitstr]);
}

#[test]
fn lexes_the_value_boolean_operators() {
    assert_eq!(toks_of("a || b"), vec![id("a"), Tok::OrOr, id("b")]);
    assert_eq!(toks_of("a && b"), vec![id("a"), Tok::AndAnd, id("b")]);
    assert_eq!(toks_of("!a"), vec![Tok::Bang, id("a")]);
    assert_eq!(toks_of("!!a"), vec![Tok::Bang, Tok::Bang, id("a")]);
}

#[test]
fn bang_does_not_steal_from_the_inequality_operators() {
    assert_eq!(toks_of("a != b"), vec![id("a"), Tok::NotEq, id("b")]);
    assert_eq!(toks_of("a !== b"), vec![id("a"), Tok::NotEqEq, id("b")]);
    assert_eq!(toks_of("!a != b"), vec![Tok::Bang, id("a"), Tok::NotEq, id("b")]);
}

#[test]
fn the_value_boolean_operators_stay_apart_from_pipe_bar_and_capture() {
    assert_eq!(toks_of("a |> b"), vec![id("a"), Tok::Pipe, id("b")]);
    assert_eq!(
        toks_of("[h | t]"),
        vec![Tok::LBrack, id("h"), Tok::Bar, id("t"), Tok::RBrack]
    );
    assert_eq!(toks_of("&foo/1"), vec![Tok::Amp, id("foo"), Tok::Slash, Tok::Int(1)]);
}

#[test]
fn a_line_starting_with_a_value_boolean_infix_continues_the_previous_expression() {
    assert_eq!(
        toks_of("a\n  || b\n  && c\n"),
        vec![id("a"), Tok::OrOr, id("b"), Tok::AndAnd, id("c"), Tok::Newline]
    );
}

// DROP: range and step token shapes, pure lexer
#[test]
fn lexes_range_and_step() {
    // `..` is its own token, distinct from `.` and `...`.
    assert_eq!(toks_of("1..10"), vec![Tok::Int(1), Tok::DotDot, Tok::Int(10)]);
    // `first..last//step` lexes as `..` then `//`.
    assert_eq!(
        toks_of("1..10//2"),
        vec![Tok::Int(1), Tok::DotDot, Tok::Int(10), Tok::SlashSlash, Tok::Int(2)]
    );
}

// DROP: `..` vs `...` vs float disambiguation, pure lexer
#[test]
fn dotdot_does_not_steal_from_ellipsis_or_float() {
    // `...` stays a single Ellipsis (more specific arm wins).
    assert_eq!(toks_of("..."), vec![Tok::Ellipsis]);
    // A decimal point with a following digit is still a float.
    assert_eq!(toks_of("1.5"), vec![Tok::Float(1.5)]);
    // A range over floats: `1.0..2.0`.
    assert_eq!(toks_of("1.0..2.0"), vec![Tok::Float(1.0), Tok::DotDot, Tok::Float(2.0)]);
}

// DROP: `<>` vs `<<`/`>>` token disambiguation, pure lexer
#[test]
fn concat_does_not_collide_with_bitstring_delimiters() {
    // `<>` is concat; `<<` / `>>` remain bitstring delimiters.
    assert_eq!(toks_of("<<>>"), vec![Tok::LBitstr, Tok::RBitstr]);
    assert_eq!(toks_of("a <> b"), vec![id("a"), Tok::Concat, id("b")]);
}

// DROP: `//` vs `/` token disambiguation, pure lexer
#[test]
fn slashslash_distinct_from_slash() {
    assert_eq!(toks_of("a / b"), vec![id("a"), Tok::Slash, id("b")]);
    assert_eq!(toks_of("a // b"), vec![id("a"), Tok::SlashSlash, id("b")]);
}

// DROP: `in` / `not in` token shapes, pure lexer
#[test]
fn lexes_membership_keywords() {
    assert_eq!(toks_of("x in xs"), vec![id("x"), Tok::In, id("xs")]);
    assert_eq!(toks_of("x not in xs"), vec![id("x"), Tok::Not, Tok::In, id("xs")]);
}

// DROP: `require` keyword token shape, pure lexer
#[test]
fn lexes_require_as_a_first_class_keyword() {
    assert_eq!(
        toks_of("require Helpers"),
        vec![Tok::Require, Tok::Upper("Helpers".to_string())]
    );
}

fn id(s: &str) -> Tok {
    Tok::Ident(s.to_string())
}

// fz-g58.1.2 — dual-op space sensitivity. The lexer records, per token,
// whether trivia immediately precedes it. The parser (no-parens calls)
// reads "space before the op, none before the following operand" as a
// unary prefix.

/// (tok, space_before) for each non-Eof token.
fn spacing_of(src: &str) -> Vec<(Tok, bool)> {
    test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex")
        .into_iter()
        .map(|t| (t.tok, t.space_before))
        .filter(|(t, _)| !matches!(t, Tok::Eof))
        .collect()
}

/// Given `<head> <op> <operand>`, the op is unary-positioned iff it has a
/// space before and the operand has none — the rule the parser applies.
fn op_is_unary_positioned(src: &str) -> bool {
    let s = spacing_of(src);
    let op = s
        .iter()
        .position(|(t, _)| matches!(t, Tok::Minus | Tok::Plus))
        .expect("an op");
    s[op].1 && !s[op + 1].1
}

// DROP: space_before metadata recording, lexer infrastructure
#[test]
fn records_space_before_for_each_token() {
    // Leading token has no space before it; the rest are space-separated.
    assert_eq!(
        spacing_of("a - b"),
        vec![(id("a"), false), (Tok::Minus, true), (id("b"), true)]
    );
}

// DROP: space-sensitive unary/binary disambiguation, lexer metadata
#[test]
fn dual_op_spacing_distinguishes_unary_from_binary() {
    // `foo -1`: space before `-`, none before `1` → unary (the call foo(-1)).
    assert!(op_is_unary_positioned("foo -1"));
    // `foo - 1`: spaces on both sides → binary subtraction.
    assert!(!op_is_unary_positioned("foo - 1"));
    // `foo-1`: no space either side → binary.
    assert!(!op_is_unary_positioned("foo-1"));
    // `+` behaves the same as `-`.
    assert!(op_is_unary_positioned("foo +1"));
    assert!(!op_is_unary_positioned("foo + 1"));
}

// DROP: adjacency flag for call heads, lexer metadata
#[test]
fn adjacency_visible_for_call_and_access_heads() {
    // `foo(` — no space before `(` marks a call head; `foo (` has space.
    let call = spacing_of("foo(x)");
    let lp = call.iter().position(|(t, _)| matches!(t, Tok::LParen)).unwrap();
    assert!(!call[lp].1, "call-head `(` is adjacent to the identifier");
    let spaced = spacing_of("foo (x)");
    let lp2 = spaced.iter().position(|(t, _)| matches!(t, Tok::LParen)).unwrap();
    assert!(spaced[lp2].1, "spaced `(` is not a call head");
}

// DROP: lex error span position, pure infrastructure
#[test]
fn lex_error_carries_span_at_offending_byte() {
    let src = "fn `";
    let mut sources = SourceMap::new();
    let version = sources.add_code(Some("<test>"), src);
    let err = Lexer::with_source_version_and_name(src, version, "<test>")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect_err("should fail");
    // Backtick is at offset 3; err span points at it (or just after).
    assert!(err.span.start <= 3 && err.span.end >= 3, "span={:?}", err.span);
    assert_eq!(err.span.source_version, version);
}

// -- Telemetry integration (fz-ndf.8) --

// DROP: lexer telemetry span and token count, infrastructure
#[test]
fn telemetry_emits_pass_span_and_token_count() {
    use crate::telemetry::{Capture, ConfiguredTelemetry, EventKind};

    let tel = ConfiguredTelemetry::new();
    let cap = Capture::new();
    cap.install(&tel, &[]);
    let observed = std::rc::Rc::new(std::cell::Cell::new(None));
    let sink = std::rc::Rc::clone(&observed);
    tel.attach_raw_event3::<crate::source::SourceVersion, Option<std::rc::Rc<str>>, Vec<Token>, _>(
        &["fz", "lexer", "tokens_built"],
        move |_, _, _, _, _, tokens| sink.set(Some(tokens.len())),
    );

    let src = "def foo(x), do: x + 1";
    let toks = test_lexer(src).tokenize(&tel).expect("lex");
    let expected_count = toks.len();

    // Span lifecycle: SpanStart + SpanStop bracketing the user event.
    assert_eq!(cap.count_by_kind(EventKind::SpanStart), 1);
    assert_eq!(cap.count_by_kind(EventKind::SpanStop), 1);
    assert_eq!(cap.count(&["fz", "lexer", "pass"]), 2); // start + stop

    assert_eq!(observed.get(), Some(expected_count));
}

// DROP: lexer telemetry span_id inheritance, infrastructure
#[test]
fn telemetry_user_event_inherits_span_id() {
    use crate::telemetry::{Capture, ConfiguredTelemetry, EventKind};

    let tel = ConfiguredTelemetry::new();
    let cap = Capture::new();
    cap.install(&tel, &[]);

    let _ = test_lexer("def x() do, :ok end").tokenize(&tel).expect("lex");

    // Find the SpanStart and the tokens_built event; same span_id.
    let start = cap
        .find(&["fz", "lexer", "pass"])
        .into_iter()
        .find(|e| e.kind == EventKind::SpanStart)
        .unwrap();
    let built = cap.last(&["fz", "lexer", "tokens_built"]).unwrap();
    assert_eq!(start.span_id, built.span_id);
    assert!(start.span_id > 0);
}

// DROP: null telemetry no-op, pure infrastructure
#[test]
fn null_telemetry_is_a_silent_no_op() {
    // Same call path; just verifies the null impl compiles + runs.
    let toks = test_lexer("def x(), do: :ok")
        .tokenize(&crate::telemetry::sink::NullTelemetry)
        .expect("lex");
    assert!(!toks.is_empty());
}

/// Elixir's float-literal grammar requires a fractional part before any
/// exponent: `1e10` is a SyntaxError there, not a float, so accepting it here
/// would be a divergence rather than a convenience.
#[test]
fn float_literals_take_an_exponent_only_after_a_fraction() {
    for (source, expected) in [
        ("1.0e14", 1.0e14f64),
        ("1.0e-7", 1.0e-7),
        ("1.0E3", 1000.0),
        ("1.5e+3", 1500.0),
        ("1_000.5e-3", 1.0005),
        ("5.0e-324", 5.0e-324),
        ("1.7976931348623157e308", 1.7976931348623157e308),
    ] {
        assert_eq!(toks_of(source), vec![Tok::Float(expected)], "`{source}`");
    }
}

/// The exponent is taken only when a digit actually follows, so an `e` that
/// begins the next token is left alone -- `1.0end` must keep its `end`.
#[test]
fn a_trailing_e_without_digits_is_not_an_exponent() {
    assert_eq!(toks_of("1.0e"), vec![Tok::Float(1.0), Tok::Ident("e".to_string())]);
    // `end` is a keyword, so this also shows the number stopping cleanly at a
    // token boundary rather than at a character class.
    assert_eq!(toks_of("1.0end"), vec![Tok::Float(1.0), Tok::End]);
    assert_eq!(toks_of("1.0 e5"), vec![Tok::Float(1.0), Tok::Ident("e5".to_string())],);
}

// DROP: heredoc lexing, lexer infrastructure
#[test]
fn heredoc_is_one_token_holding_its_lines() {
    // `"""` used to be three quote characters: an empty string, then an
    // opening quote. The whole heredoc lexed as several tokens and the
    // content was silently dropped (fz-5xp.78).
    let toks = test_lexer("\"\"\"\nhello\n\"\"\"")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, b"hello\n", "a heredoc keeps each content line's newline"),
        other => panic!("expected one Tok::Binary, got {:?}", other),
    }
    assert!(
        matches!(toks[1].tok, Tok::Eof | Tok::Newline),
        "the heredoc should consume its closing delimiter, leaving nothing behind: {:?}",
        toks[1].tok
    );
}

// DROP: heredoc indentation rule, lexer infrastructure
#[test]
fn heredoc_strips_the_closing_delimiters_indentation() {
    // Elixir measures indentation from the closing `"""`, so text indented
    // further than the delimiter keeps the difference.
    let toks = test_lexer("\"\"\"\n  indented\n    deeper\n  \"\"\"")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, b"indented\n  deeper\n"),
        other => panic!("expected Tok::Binary, got {:?}", other),
    }
}

// DROP: heredoc edge case, lexer infrastructure
#[test]
fn heredoc_with_no_lines_is_the_empty_binary() {
    let toks = test_lexer("\"\"\"\n\"\"\"")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert!(b.is_empty(), "an empty heredoc is the empty binary, not a newline"),
        other => panic!("expected Tok::Binary, got {:?}", other),
    }
}

// DROP: heredoc escapes, lexer infrastructure
#[test]
fn heredoc_decodes_escapes_like_any_other_string() {
    let toks = test_lexer("\"\"\"\na\\tb\n\"\"\"")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    match &toks[0].tok {
        Tok::Binary(b) => assert_eq!(b, b"a\tb\n"),
        other => panic!("expected Tok::Binary, got {:?}", other),
    }
}

// DROP: heredoc opening-line rule, lexer infrastructure
#[test]
fn heredoc_refuses_content_on_its_opening_line() {
    // Elixir rejects this outright rather than guessing what the author
    // meant, and so does fz: the text after `"""` has no defined indentation.
    let err = test_lexer("\"\"\"oops\nx\n\"\"\"")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect_err("content on the opening line should not lex");
    assert!(
        err.msg.contains("heredoc"),
        "the diagnostic should name the construct it is rejecting: {}",
        err.msg
    );
}

#[test]
fn an_unexpected_non_ascii_character_is_named_whole_and_spanned_exactly() {
    let src = "caf€ = 1";
    let mut sources = SourceMap::new();
    let version = sources.add_code(Some("<test>"), src);
    let err = Lexer::with_source_version_and_name(src, version, "<test>")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect_err("`€` is not an identifier character");
    assert_eq!(err.msg, "unexpected character '€'");
    assert_eq!(&src[err.span.start as usize..err.span.end as usize], "€");
}

fn lex_kinds(src: &str) -> Result<Vec<Tok>, LexError> {
    test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .map(|tokens| tokens.into_iter().map(|token| token.tok).collect())
}

/// A lowercase letter outside ASCII starts a variable, as it does in Elixir.
#[test]
fn a_variable_may_start_with_a_non_ascii_lowercase_letter() {
    assert_eq!(lex_kinds("éa").unwrap(), vec![Tok::Ident("éa".to_string()), Tok::Eof]);
}

/// A letter with no case, such as a CJK ideograph, starts a variable.
#[test]
fn a_variable_may_start_with_a_caseless_letter() {
    assert_eq!(
        lex_kinds("日本").unwrap(),
        vec![Tok::Ident("日本".to_string()), Tok::Eof]
    );
}

/// Non-ASCII XID_Continue characters continue a name, and `?` and `!` still end it.
#[test]
fn a_name_continues_through_non_ascii_letters_and_ends_with_a_mark() {
    assert_eq!(
        lex_kinds("café? naïve!").unwrap(),
        vec![
            Tok::Ident("café?".to_string()),
            Tok::Ident("naïve!".to_string()),
            Tok::Eof
        ]
    );
}

/// An atom spells its name by the same classes as a variable.
#[test]
fn an_atom_may_hold_non_ascii_letters() {
    assert_eq!(
        lex_kinds(":café").unwrap(),
        vec![Tok::Atom("café".to_string()), Tok::Eof]
    );
}

/// An atom may start with an uppercase letter outside ASCII, as in Elixir's `:Élixir`.
#[test]
fn an_atom_may_start_with_a_non_ascii_uppercase_letter() {
    assert_eq!(
        lex_kinds(":Élixir").unwrap(),
        vec![Tok::Atom("Élixir".to_string()), Tok::Eof]
    );
}

/// The titlecase letter U+01C5 is restricted by UTS 39, so it cannot start an atom.
#[test]
fn an_atom_cannot_start_with_a_titlecase_letter() {
    let error = lex_kinds(":ǅa").unwrap_err();
    assert_eq!(error.msg, "unexpected character 'ǅ'");
}

/// A keyword key is a name followed by a colon, so it takes non-ASCII letters too.
#[test]
fn a_keyword_key_may_hold_non_ascii_letters() {
    assert_eq!(lex_kinds("[café: 1]").unwrap()[1], Tok::KwKey("café".to_string()));
}

/// An uppercase letter outside ASCII cannot start a variable and is named whole.
#[test]
fn a_non_ascii_uppercase_letter_cannot_start_a_variable() {
    let error = lex_kinds("Élan").unwrap_err();
    assert_eq!(error.msg, "unexpected character 'É'");
}

/// A restricted titlecase letter cannot start a variable either.
#[test]
fn a_titlecase_letter_cannot_start_a_variable() {
    let error = lex_kinds("ǅa").unwrap_err();
    assert_eq!(error.msg, "unexpected character 'ǅ'");
}

/// An alias is ASCII only; the first other character is named with its code point.
#[test]
fn an_alias_with_a_non_ascii_character_is_rejected() {
    let error = lex_kinds("Abé").unwrap_err();
    assert_eq!(
        error.msg,
        "invalid character 'é' (code point U+00E9) in alias (only ASCII characters are allowed): Abé"
    );
}

/// A keyword key is not an alias, so `Abé: 1` lexes as a key.
#[test]
fn a_capitalised_keyword_key_may_hold_non_ascii_letters() {
    assert_eq!(lex_kinds("[Abé: 1]").unwrap()[1], Tok::KwKey("Abé".to_string()));
}

/// The macro surface and the lexer answer "is this one source word" identically.
#[test]
fn source_word_classifies_non_ascii_names_as_the_lexer_does() {
    assert!(matches!(source_word("café"), Some(SourceWord::Ident)));
    assert!(source_word("Élan").is_none());
    assert!(source_word("Abé").is_none());
    assert!(matches!(source_word("Ab"), Some(SourceWord::Upper)));
    assert!(source_word("a€").is_none());
}

/// A keyword key may start with an uppercase letter outside ASCII, which a variable may not.
#[test]
fn a_keyword_key_may_start_with_a_non_ascii_uppercase_letter() {
    assert_eq!(lex_kinds("[Élan: 1]").unwrap()[1], Tok::KwKey("Élan".to_string()));
}

/// An unquoted name spelled with a combining accent lexes to the composed (NFC) spelling.
#[test]
fn an_unquoted_name_is_normalized_to_nfc() {
    assert_eq!(
        lex_kinds("cafe\u{301}").unwrap(),
        vec![Tok::Ident("caf\u{e9}".to_string()), Tok::Eof]
    );
}

/// An unquoted atom is normalized, so both spellings are one atom.
#[test]
fn an_unquoted_atom_is_normalized_to_nfc() {
    assert_eq!(
        lex_kinds(":cafe\u{301}").unwrap(),
        vec![Tok::Atom("caf\u{e9}".to_string()), Tok::Eof]
    );
}

/// A keyword key is normalized like any other unquoted name.
#[test]
fn a_keyword_key_is_normalized_to_nfc() {
    assert_eq!(
        lex_kinds("[cafe\u{301}: 1]").unwrap()[1],
        Tok::KwKey("caf\u{e9}".to_string())
    );
}

/// A quoted atom keeps the spelling it was written with, as in Elixir.
#[test]
fn a_quoted_atom_is_not_normalized() {
    assert_eq!(
        lex_kinds(":\"cafe\u{301}\"").unwrap(),
        vec![Tok::Atom("cafe\u{301}".to_string()), Tok::Eof]
    );
}

/// A piece as a test reads it: text as its bytes, an interpolation as the
/// kinds of its tokens.
#[derive(Debug, PartialEq)]
enum Piece {
    Text(Vec<u8>),
    Interpolation(Vec<Tok>),
}

fn pieces_of(pieces: &[StringPiece]) -> Vec<Piece> {
    pieces
        .iter()
        .map(|piece| match piece {
            StringPiece::Text(bytes) => Piece::Text(bytes.clone()),
            StringPiece::Interpolation(tokens) => {
                Piece::Interpolation(tokens.iter().map(|token| token.tok.clone()).collect())
            }
        })
        .collect()
}

/// The pieces of `"a#{x}"`, `:"a#{x}"` and `"a#{x}":`: the text, then the
/// tokens written between the braces and an `Eof`.
fn a_then_x() -> Vec<Piece> {
    vec![
        Piece::Text(b"a".to_vec()),
        Piece::Interpolation(vec![Tok::Ident("x".into()), Tok::Eof]),
    ]
}

/// A string that interpolates is one token: the text as written and, for
/// each `#{...}`, the tokens between the braces. The lexer writes no call
/// and no operator of its own.
#[test]
fn an_interpolated_string_is_one_token_of_its_pieces() {
    let found = lex_kinds("\"a#{x}\"").unwrap();
    let [Tok::Interpolated(pieces), Tok::Eof] = found.as_slice() else {
        panic!("expected one interpolated string, got {found:?}");
    };
    assert_eq!(pieces_of(pieces), a_then_x());
}

/// The tokens of an interpolation are read where they stand, at any depth: each
/// has its own position, the space before it and the line ends between them.
#[test]
fn an_interpolations_tokens_keep_their_places_in_the_source() {
    fn placed(src: &str, tokens: &[Token], out: &mut Vec<(String, bool)>) {
        for token in tokens {
            match &token.tok {
                Tok::Interpolated(pieces) => {
                    for piece in pieces {
                        if let StringPiece::Interpolation(inner) = piece {
                            placed(src, inner, out);
                        }
                    }
                }
                Tok::Eof => {}
                _ => {
                    let text = &src[token.span.start as usize..token.span.end as usize];
                    out.push((text.to_string(), token.space_before));
                }
            }
        }
    }
    let src = "\"é#{hd x\n\"b#{ y }\"}\"";
    let tokens = test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .unwrap();
    let mut found = Vec::new();
    placed(src, &tokens, &mut found);
    let expected = [("hd", false), ("x", true), ("\n", false), ("y", true)];
    assert_eq!(found, expected.map(|(text, space)| (text.to_string(), space)));
}

/// Empty text beside an interpolation is no piece, so `"#{x}"` is the
/// interpolation alone.
#[test]
fn a_string_that_is_one_interpolation_has_one_piece() {
    let found = lex_kinds("\"#{x}\"").unwrap();
    let [Tok::Interpolated(pieces), Tok::Eof] = found.as_slice() else {
        panic!("expected one interpolated string, got {found:?}");
    };
    assert_eq!(
        pieces_of(pieces),
        vec![Piece::Interpolation(vec![Tok::Ident("x".into()), Tok::Eof])]
    );
}

/// A heredoc that interpolates is the same token as a string that does.
#[test]
fn an_interpolated_heredoc_is_one_token_of_its_pieces() {
    let found = lex_kinds("\"\"\"\na#{x}\n\"\"\"").unwrap();
    let [Tok::Interpolated(pieces), Tok::Eof] = found.as_slice() else {
        panic!("expected one interpolated string, got {found:?}");
    };
    assert_eq!(
        pieces_of(pieces),
        vec![
            Piece::Text(b"a".to_vec()),
            Piece::Interpolation(vec![Tok::Ident("x".into()), Tok::Eof]),
            Piece::Text(b"\n".to_vec()),
        ]
    );
}

/// A quoted atom that interpolates is one token holding the pieces of the
/// string that names it.
#[test]
fn an_interpolated_quoted_atom_holds_the_pieces_of_its_name() {
    let found = lex_kinds(":\"a#{x}\"").unwrap();
    let [Tok::InterpolatedAtom(pieces), Tok::Eof] = found.as_slice() else {
        panic!("expected one interpolated atom, got {found:?}");
    };
    assert_eq!(pieces_of(pieces), a_then_x());
}

/// An escaped `#{` interpolates nothing, so the atom is named outright.
#[test]
fn a_quoted_atom_with_an_escaped_interpolation_is_an_atom() {
    assert_eq!(
        lex_kinds(":\"a\\#{x}\"").unwrap(),
        vec![Tok::Atom("a#{x}".to_string()), Tok::Eof]
    );
}

/// A quoted key that interpolates is one token holding the pieces of the
/// string that names it, so the parser still sees a key where it expects one.
#[test]
fn an_interpolated_quoted_key_holds_the_pieces_of_its_name() {
    let found = lex_kinds("[\"a#{x}\": 1]").unwrap();
    let Tok::ComputedKwKey(pieces) = &found[1] else {
        panic!("expected a computed key, got {:?}", found[1]);
    };
    assert_eq!(pieces_of(pieces), a_then_x());
    assert_eq!(found[2..], [Tok::Int(1), Tok::RBrack, Tok::Eof]);
}

/// An interpolated key needs the space after its colon, as a plain one does.
#[test]
fn an_interpolated_quoted_key_without_a_space_after_its_colon_is_refused() {
    let error = lex_kinds("[\"a#{x}\":1]").unwrap_err();
    assert_eq!(error.msg, "keyword argument must be followed by space after quoted key");
}

/// A string literal keeps its bytes; only names are normalized.
#[test]
fn a_string_is_not_normalized() {
    assert_eq!(
        lex_kinds("\"cafe\u{301}\"").unwrap(),
        vec![Tok::Binary("cafe\u{301}".as_bytes().to_vec()), Tok::Eof]
    );
}

/// A diagnostic span names the source as written, so normalization does not move it.
#[test]
fn a_normalized_name_keeps_the_span_of_its_source_text() {
    let tokens = test_lexer("cafe\u{301} = 1")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .unwrap();
    assert_eq!((tokens[0].span.start, tokens[0].span.end), (0, 6));
}

/// The macro surface rejects a spelling the lexer would have normalized,
/// because source text cannot produce a word token with that spelling.
#[test]
fn source_word_accepts_only_the_normalized_spelling() {
    assert!(matches!(source_word("caf\u{e9}"), Some(SourceWord::Ident)));
    assert!(source_word("cafe\u{301}").is_none());
}

/// A name mixing Latin and Cyrillic letters is rejected with Elixir's headline.
#[test]
fn a_name_mixing_latin_and_cyrillic_is_rejected() {
    let error = lex_kinds("a\u{430} = 1").unwrap_err();
    assert_eq!(error.msg, "invalid mixed-script identifier found: a\u{430}");
    assert_eq!((error.span.start, error.span.end), (0, 3));
}

/// The rule applies to atoms and keyword keys as to variables.
#[test]
fn an_atom_and_a_keyword_key_mixing_scripts_are_rejected() {
    assert!(
        lex_kinds(":a\u{430}")
            .unwrap_err()
            .msg
            .starts_with("invalid mixed-script")
    );
    assert!(
        lex_kinds("[a\u{430}: 1]")
            .unwrap_err()
            .msg
            .starts_with("invalid mixed-script")
    );
}

/// A quoted atom and a string may mix scripts: only names are checked.
#[test]
fn quoted_atoms_and_strings_may_mix_scripts() {
    assert!(lex_kinds(":\"a\u{430}\"").is_ok());
    assert!(lex_kinds("\"a\u{430}\"").is_ok());
}

/// A name wholly in one script, with digits and underscores, is accepted.
#[test]
fn a_single_script_name_with_digits_and_underscores_is_accepted() {
    assert!(lex_kinds("\u{43f}\u{440}\u{438}\u{432}\u{435}\u{442}_1").is_ok());
    assert!(lex_kinds("_\u{430}").is_ok());
    assert!(lex_kinds("a1_b").is_ok());
}

/// Han, Hiragana and Katakana together are one writing system (Japanese).
#[test]
fn han_hiragana_and_katakana_may_share_a_name() {
    assert!(lex_kinds("\u{65e5}\u{3042}\u{30a2}").is_ok());
    assert!(lex_kinds("\u{65e5}\u{ac00}").is_ok());
}

/// Han with Latin is mixed, as in Elixir.
#[test]
fn han_with_latin_is_rejected() {
    assert!(lex_kinds("\u{65e5}a").is_err());
}

/// Each underscore-separated chunk is checked alone, so scripts may be
/// separated by an underscore.
#[test]
fn scripts_separated_by_an_underscore_are_accepted() {
    assert!(lex_kinds("a_\u{430}").is_ok());
    assert!(lex_kinds("\u{430}_a_\u{3b1}").is_ok());
}

/// Non-ASCII digits belong to a script and do not mix with Latin letters.
#[test]
fn a_non_ascii_digit_belongs_to_its_script() {
    assert!(lex_kinds("a\u{661}").is_err());
    assert!(lex_kinds("\u{430}\u{661}").is_err());
}

/// The check follows normalization: a decomposed name is judged in its NFC spelling.
#[test]
fn the_script_check_sees_the_normalized_name() {
    assert!(lex_kinds("cafe\u{301}").is_ok());
}

/// The macro surface rejects a mixed-script word as the lexer does.
#[test]
fn source_word_rejects_a_mixed_script_name() {
    assert!(source_word("a\u{430}").is_none());
    assert!(matches!(source_word("\u{43f}\u{440}"), Some(SourceWord::Ident)));
}

/// Greek small mu mixes with any script, as Elixir allows because it folds `µ` into it.
#[test]
fn greek_small_mu_mixes_with_any_script() {
    assert!(lex_kinds("a\u{3bc}").is_ok());
    assert!(lex_kinds("\u{3bc}\u{65e5}").is_ok());
    assert!(lex_kinds("\u{3b1}\u{3bc}a").is_err());
}

fn string_bytes(src: &str) -> Vec<u8> {
    match lex_kinds(src).unwrap().remove(0) {
        Tok::Binary(bytes) => bytes,
        other => panic!("expected a binary, got {other:?}"),
    }
}

/// `\uHHHH` with exactly four hex digits is that code point, UTF-8 encoded.
#[test]
fn a_four_digit_unicode_escape_is_utf8_encoded() {
    assert_eq!(string_bytes(r#""\u00e9""#), "é".as_bytes());
    assert_eq!(string_bytes(r#""\u00E9""#), "é".as_bytes());
    assert_eq!(string_bytes(r#""\u0041""#), b"A");
}

/// `\u{H...}` with one to six hex digits is that code point, up to four bytes.
#[test]
fn a_braced_unicode_escape_is_utf8_encoded() {
    assert_eq!(string_bytes(r#""\u{e9}""#), "é".as_bytes());
    assert_eq!(string_bytes(r#""\u{1F600}""#), "😀".as_bytes());
    assert_eq!(string_bytes(r#""\u{000041}""#), b"A");
    assert_eq!(string_bytes(r#""\u{10FFFF}""#), "\u{10FFFF}".as_bytes());
    assert_eq!(string_bytes(r#""\u{0}""#), vec![0]);
}

/// Escapes and ordinary text interleave, and the last digit of a four-digit escape ends it.
#[test]
fn a_unicode_escape_sits_among_other_text() {
    assert_eq!(string_bytes(r#""a\u00e9b\u{42}\n""#), "aébB\n".as_bytes());
    assert_eq!(string_bytes(r#""\u00e9e""#), "ée".as_bytes());
}

/// A heredoc reads the same escapes as a string.
#[test]
fn a_heredoc_accepts_unicode_escapes() {
    assert_eq!(string_bytes("\"\"\"\n\\u00e9\\u{1F600}\n\"\"\"\n"), "é😀\n".as_bytes());
}

/// A quoted atom reads the same escapes as a string, so the two spellings name one atom.
#[test]
fn a_quoted_atom_accepts_unicode_escapes() {
    assert_eq!(
        lex_kinds(r#":"\u00e9""#).unwrap(),
        vec![Tok::Atom("é".to_string()), Tok::Eof]
    );
}

fn escape_error(src: &str) -> String {
    lex_kinds(src).unwrap_err().msg
}

const MALFORMED: &str = "invalid Unicode escape character, expected \\uHHHH or \\u{H*} where H is a hexadecimal digit";

/// A malformed `\u` escape is one error, whatever is wrong with it.
#[test]
fn a_malformed_unicode_escape_is_rejected() {
    for src in [
        r#""\u""#,
        r#""\u12""#,
        r#""\u12g4""#,
        r#""\u{}""#,
        r#""\u{ }""#,
        r#""\u{41 }""#,
        r#""\u{41""#,
        r#""\u{4g}""#,
        r#""\u{0000041}""#,
        r#""\u{-1}""#,
        r#""\u{41,42}""#,
    ] {
        assert_eq!(escape_error(src), MALFORMED, "{src}");
    }
}

/// A surrogate or a value above U+10FFFF is not a code point.
#[test]
fn a_unicode_escape_must_be_a_code_point() {
    assert_eq!(
        escape_error(r#""\ud800""#),
        "invalid or reserved Unicode code point \\u{d800}"
    );
    assert_eq!(
        escape_error(r#""\u{DFFF}""#),
        "invalid or reserved Unicode code point \\u{DFFF}"
    );
    assert_eq!(
        escape_error(r#""\u{110000}""#),
        "invalid or reserved Unicode code point \\u{110000}"
    );
}

/// A bad escape is underlined from its backslash to the end of what was read.
#[test]
fn a_bad_unicode_escape_underlines_the_escape() {
    let error = lex_kinds(r#""ab\u{110000}""#).unwrap_err();
    assert_eq!((error.span.start, error.span.end), (3, 13));
}

/// Code points that are legal but unassigned or non-characters are accepted, as in Elixir.
#[test]
fn a_non_character_code_point_is_accepted() {
    assert_eq!(string_bytes(r#""\uFFFF""#), "\u{FFFF}".as_bytes());
    assert_eq!(string_bytes(r#""\uD7FF""#), "\u{D7FF}".as_bytes());
    assert_eq!(string_bytes(r#""\uE000""#), "\u{E000}".as_bytes());
}

const HEX_MALFORMED: &str = "invalid hex escape character, expected \\xHH where H is a hexadecimal digit";

/// `\xHH` is one raw byte, so a byte above 0x7F stays a single byte instead of becoming a character.
#[test]
fn a_hex_escape_is_one_raw_byte() {
    assert_eq!(string_bytes(r#""\xFF""#), [255]);
    assert_eq!(string_bytes(r#""\xe9""#), [233]);
    assert_eq!(string_bytes(r#""\x41""#), [65]);
    assert_eq!(string_bytes(r#""A\xFFB""#), [65, 255, 66]);
    assert_eq!(string_bytes(r#""\x00""#), [0]);
}

/// Exactly two digits are read, so a third is an ordinary character; a lone digit is the byte it spells.
#[test]
fn a_hex_escape_reads_at_most_two_digits() {
    assert_eq!(string_bytes(r#""\x414""#), [65, 52]);
    assert_eq!(string_bytes(r#""\x4""#), [4]);
    assert_eq!(string_bytes(r#""\x4g""#), [4, b'g']);
}

/// `\x{H...}` is a code point stored as its UTF-8 encoding, as `\u{H...}` is.
#[test]
fn a_braced_hex_escape_is_a_code_point() {
    assert_eq!(string_bytes(r#""\x{e9}""#), [195, 169]);
    assert_eq!(string_bytes(r#""\x{FF}""#), [195, 191]);
    assert_eq!(string_bytes(r#""\x{1F600}""#), "\u{1F600}".as_bytes());
}

/// A heredoc reads the same escapes as a string.
#[test]
fn a_heredoc_reads_hex_escapes() {
    assert_eq!(
        string_bytes("\"\"\"\n\\xFF \\x{e9}\n\"\"\"\n"),
        [255, b' ', 195, 169, b'\n']
    );
}

/// A malformed `\x` escape is one error, whatever is wrong with it.
#[test]
fn a_malformed_hex_escape_is_rejected() {
    for src in [
        r#""\x""#,
        r#""\xg1""#,
        r#""\x{}""#,
        r#""\x{ }""#,
        r#""\x{41""#,
        r#""\x{4g}""#,
        r#""\x{0000041}""#,
    ] {
        assert_eq!(escape_error(src), HEX_MALFORMED, "{src}");
    }
}

/// A braced hex escape names a code point, so a surrogate or a value above U+10FFFF is rejected.
#[test]
fn a_braced_hex_escape_must_be_a_code_point() {
    assert_eq!(
        escape_error(r#""\x{D800}""#),
        "invalid or reserved Unicode code point \\x{D800}"
    );
    assert_eq!(
        escape_error(r#""\x{110000}""#),
        "invalid or reserved Unicode code point \\x{110000}"
    );
}

/// A name is text: a byte that breaks UTF-8 is an error in a quoted atom and in a keyword key.
#[test]
fn a_hex_escape_that_breaks_utf8_is_rejected_in_a_name() {
    let atom = "invalid encoding in atom: invalid encoding starting at <<255, 98>>";
    assert_eq!(escape_error(r#":"a\xFFb""#), atom);
    assert_eq!(
        escape_error(r#"[a: 1, "a\xFF": 2]"#),
        "invalid encoding in atom: invalid encoding starting at <<255>>"
    );
}

/// Bytes that together spell UTF-8 are a valid name, and an ASCII byte always is.
#[test]
fn hex_escapes_that_spell_utf8_are_accepted_in_a_name() {
    assert_eq!(
        lex_kinds(r#":"caf\xc3\xa9""#).unwrap(),
        vec![Tok::Atom("caf\u{e9}".to_string()), Tok::Eof]
    );
    assert_eq!(
        lex_kinds(r#":"\x41""#).unwrap(),
        vec![Tok::Atom("A".to_string()), Tok::Eof]
    );
}

/// `?\x41` is an error: a character literal names a character, and `\x` names a byte.
#[test]
fn a_hex_escape_in_a_character_literal_is_rejected() {
    assert_eq!(
        escape_error(r#"?\x41"#),
        "`?\\x` is not an escape in a character literal; write the character itself"
    );
}

fn char_literal(src: &str) -> Tok {
    let mut kinds = lex_kinds(src).unwrap();
    assert_eq!(kinds.pop(), Some(Tok::Eof), "{src}");
    assert_eq!(kinds.len(), 1, "{src}");
    kinds.remove(0)
}

/// `?` followed by a character is that character's code point.
#[test]
fn a_character_literal_is_the_code_point() {
    assert_eq!(char_literal("?a"), Tok::Int(97));
    assert_eq!(char_literal("?A"), Tok::Int(65));
    assert_eq!(char_literal("?0"), Tok::Int(48));
    assert_eq!(char_literal("?\u{e9}"), Tok::Int(233));
    assert_eq!(char_literal("?\u{1F600}"), Tok::Int(128512));
}

/// Punctuation, including `?` and the quote and comment marks, is a literal too.
#[test]
fn punctuation_is_a_character_literal() {
    for (src, code) in [
        ("??", 63),
        ("?\"", 34),
        ("?'", 39),
        ("?#", 35),
        ("?(", 40),
        ("?:", 58),
        ("?_", 95),
    ] {
        assert_eq!(char_literal(src), Tok::Int(code), "{src}");
    }
}

/// A backslash escape inside a literal is the code point the escape names.
#[test]
fn an_escaped_character_literal_is_the_escape_code_point() {
    for (src, code) in [
        ("?\\n", 10),
        ("?\\t", 9),
        ("?\\r", 13),
        ("?\\s", 32),
        ("?\\0", 0),
        ("?\\a", 7),
        ("?\\b", 8),
        ("?\\d", 127),
        ("?\\e", 27),
        ("?\\f", 12),
        ("?\\v", 11),
        ("?\\\\", 92),
        ("?\\\"", 34),
        ("?\\'", 39),
        ("?\\#", 35),
    ] {
        assert_eq!(char_literal(src), Tok::Int(code), "{src}");
    }
}

/// The escapes `\s \0 \a \b \d \e \f \v \'` are Elixir's, in strings as in literals.
#[test]
fn a_string_accepts_the_same_named_escapes() {
    assert_eq!(
        string_bytes("\"\\s\\0\\a\\b\\d\\e\\f\\v\\'\""),
        vec![32, 0, 7, 8, 127, 27, 12, 11, 39]
    );
}

/// `?\u` is not an escape in Elixir; the unicode forms belong to strings.
#[test]
fn a_character_literal_has_no_unicode_escape() {
    assert_eq!(
        lex_kinds("?\\u{e9}").unwrap_err().msg,
        "`?\\u` is not an escape in a character literal; write the character itself"
    );
}

/// An escape fz does not know is rejected, as in a string.
#[test]
fn an_unknown_escape_in_a_character_literal_is_rejected() {
    assert!(lex_kinds("?\\z").unwrap_err().msg.contains("unknown escape"));
}

/// A literal is an ordinary integer token, so it sits in expressions and patterns.
#[test]
fn a_character_literal_lexes_among_other_tokens() {
    assert_eq!(
        lex_kinds("?a + ?b").unwrap(),
        vec![Tok::Int(97), Tok::Plus, Tok::Int(98), Tok::Eof]
    );
    assert_eq!(
        lex_kinds("[?a, ?b]").unwrap()[1..4],
        [Tok::Int(97), Tok::Comma, Tok::Int(98)]
    );
}

/// A name that ends in `?` keeps it; the literal needs the `?` to start a token.
#[test]
fn a_name_ending_in_a_question_mark_is_not_a_literal() {
    assert_eq!(
        lex_kinds("ready? ?a").unwrap(),
        vec![Tok::Ident("ready?".to_string()), Tok::Int(97), Tok::Eof]
    );
}

/// A `?` with nothing after it is not a literal.
#[test]
fn a_question_mark_at_the_end_of_input_is_rejected() {
    assert_eq!(
        lex_kinds("x = ?").unwrap_err().msg,
        "a character literal needs a character after `?`"
    );
}

/// Whitespace after `?` is rejected where Elixir only warns, naming the escape to write.
#[test]
fn whitespace_after_a_question_mark_names_its_escape() {
    assert_eq!(
        lex_kinds("? ").unwrap_err().msg,
        "write the space character literal as `?\\s`"
    );
    assert_eq!(
        lex_kinds("?\n").unwrap_err().msg,
        "write the newline character literal as `?\\n`"
    );
    assert_eq!(
        lex_kinds("?\t").unwrap_err().msg,
        "write the tab character literal as `?\\t`"
    );
    assert_eq!(
        lex_kinds("?\r").unwrap_err().msg,
        "write the carriage return character literal as `?\\r`"
    );
}

/// A combining mark after the literal is its own (unexpected) token, as in Elixir.
#[test]
fn a_combining_mark_after_a_literal_is_not_part_of_it() {
    assert!(lex_kinds("?e\u{301}").is_err());
}

/// The span of a literal covers the `?` and its character or escape.
#[test]
fn a_character_literal_spans_the_question_mark_and_its_character() {
    let tokens = test_lexer("?\u{e9} ?\\n")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .unwrap();
    assert_eq!((tokens[0].span.start, tokens[0].span.end), (0, 3));
    assert_eq!((tokens[1].span.start, tokens[1].span.end), (4, 7));
}

/// A name takes `?` or `!` only as its last character, so the name ends at the first mark.
#[test]
fn a_name_ends_at_its_first_mark() {
    assert_eq!(
        lex_kinds("a?b a!b").unwrap(),
        vec![
            Tok::Ident("a?".to_string()),
            Tok::Ident("b".to_string()),
            Tok::Ident("a!".to_string()),
            Tok::Ident("b".to_string()),
            Tok::Eof
        ]
    );
}

/// A second mark is not part of the name: `a??` is the name `a?` and a `?` with nothing to quote.
#[test]
fn a_second_mark_is_not_part_of_the_name() {
    assert!(lex_kinds("a??").is_err());
    assert_eq!(
        lex_kinds("a?!").unwrap(),
        vec![Tok::Ident("a?".to_string()), Tok::Bang, Tok::Eof]
    );
    assert!(lex_kinds("a!?").is_err());
}

#[test]
fn an_atom_and_a_keyword_key_may_hold_an_at_sign() {
    for name in ["nonode@nohost", "a@", "a@@b", "_@x", "A@b", "a@b?", "é@b"] {
        assert_eq!(kinds_of(&format!(":{name}")), vec![Tok::Atom(name.into())]);
        assert_eq!(
            kinds_of(&format!("{name}: 1")),
            vec![Tok::KwKey(name.into()), Tok::Int(1)]
        );
    }
}

#[test]
fn a_name_that_is_no_atom_cannot_hold_an_at_sign() {
    for (source, kind) in [("a@b", "identifier"), ("do@b", "identifier"), ("A@b", "alias")] {
        let error = lex_kinds(source).expect_err("only an atom may hold an `@`");
        assert_eq!(
            error.msg,
            format!("invalid character \"@\" (code point U+0040) in {kind}: {source}")
        );
        assert_eq!((error.span.start, error.span.end), (0, source.len() as u32));
    }
}

#[test]
fn an_at_sign_after_an_operator_begins_an_attribute() {
    assert_eq!(
        kinds_of("a+@b"),
        vec![Tok::Ident("a".into()), Tok::Plus, Tok::At, Tok::Ident("b".into())]
    );
}

/// An atom ends at its first mark too, as in Elixir where `:a?b` is `:a?` and `b`.
#[test]
fn an_atom_ends_at_its_first_mark() {
    assert_eq!(
        lex_kinds(":a?b").unwrap(),
        vec![Tok::Atom("a?".to_string()), Tok::Ident("b".to_string()), Tok::Eof]
    );
}

/// A keyword key ends at its first mark: `[a?b: 1]` is the name `a?` and the key `b`.
#[test]
fn a_keyword_key_ends_at_its_first_mark() {
    assert_eq!(
        lex_kinds("[a?b: 1]").unwrap()[1..3],
        [Tok::Ident("a?".to_string()), Tok::KwKey("b".to_string())]
    );
    assert_eq!(lex_kinds("[a?: 1]").unwrap()[1], Tok::KwKey("a?".to_string()));
}

/// A mark ends a name before the operator that follows it.
#[test]
fn a_name_with_a_trailing_mark_precedes_an_operator() {
    assert_eq!(
        lex_kinds("x!=y").unwrap(),
        vec![
            Tok::Ident("x!".to_string()),
            Tok::Eq,
            Tok::Ident("y".to_string()),
            Tok::Eof
        ]
    );
}

/// An alias takes neither mark, and the error names the mark.
#[test]
fn an_alias_with_a_mark_is_rejected() {
    assert_eq!(
        lex_kinds("Ab?").unwrap_err().msg,
        "invalid character '?' (code point U+003F) in alias (only ASCII characters are allowed): Ab?"
    );
    assert_eq!(
        lex_kinds("Ab!").unwrap_err().msg,
        "invalid character '!' (code point U+0021) in alias (only ASCII characters are allowed): Ab!"
    );
    assert!(lex_kinds("Ab?c").is_err());
}

/// An atom or keyword key spelled like an alias may end in a mark.
#[test]
fn a_capitalised_atom_or_keyword_key_may_end_in_a_mark() {
    assert_eq!(lex_kinds(":Ab?").unwrap()[0], Tok::Atom("Ab?".to_string()));
    assert_eq!(lex_kinds("[Ab?: 1]").unwrap()[1], Tok::KwKey("Ab?".to_string()));
}

/// A quoted name is one source word only when a mark, if any, is its last character.
#[test]
fn source_word_accepts_a_mark_only_at_the_end() {
    assert!(matches!(source_word("a?"), Some(SourceWord::Ident)));
    assert!(matches!(source_word("a!"), Some(SourceWord::Ident)));
    assert!(source_word("a?b").is_none());
    assert!(source_word("a??").is_none());
    assert!(source_word("Ab?").is_none());
}

/// Elixir builds its name characters from general categories and drops every
/// character UTS 39 does not allow in identifiers, so the ligature U+FB01, the
/// ordinal indicator U+00AA and Bopomofo U+3105 are not name characters although
/// they are `XID_Start` or `XID_Continue`.
#[test]
fn a_character_uts39_restricts_cannot_start_a_name() {
    for restricted in ["\u{fb01}", "\u{aa}", "\u{3105}", "\u{115}"] {
        assert!(lex_kinds(restricted).is_err(), "{restricted:?} starts a variable");
        assert!(
            lex_kinds(&format!(":{restricted}")).is_err(),
            "{restricted:?} starts an atom"
        );
        assert!(
            lex_kinds(&format!("[{restricted}: 1]")).is_err(),
            "{restricted:?} starts a key"
        );
    }
}

/// A restricted character does not continue a name either.
#[test]
fn a_character_uts39_restricts_cannot_continue_a_name() {
    for restricted in ["\u{fb01}", "\u{aa}", "\u{3105}", "\u{115}"] {
        assert!(
            lex_kinds(&format!("a{restricted}")).is_err(),
            "{restricted:?} continues a name"
        );
        assert!(
            lex_kinds(&format!("_{restricted}")).is_err(),
            "{restricted:?} continues `_`"
        );
    }
}

/// An allowed character outside ASCII still starts and continues a name.
#[test]
fn an_allowed_character_outside_ascii_still_starts_and_continues_a_name() {
    assert_eq!(
        lex_kinds("\u{e9}a_\u{e9}").unwrap(),
        vec![Tok::Ident("\u{e9}a_\u{e9}".to_string()), Tok::Eof]
    );
}

/// Elixir folds the micro sign U+00B5 to Greek small mu U+03BC wherever it
/// appears in a name, so both spellings are one variable, atom and keyword key.
#[test]
fn the_micro_sign_is_folded_to_greek_small_mu() {
    assert_eq!(
        lex_kinds("\u{b5} x\u{b5}y \u{3bc}").unwrap(),
        vec![
            Tok::Ident("\u{3bc}".to_string()),
            Tok::Ident("x\u{3bc}y".to_string()),
            Tok::Ident("\u{3bc}".to_string()),
            Tok::Eof
        ]
    );
    assert_eq!(lex_kinds(":\u{b5}").unwrap()[0], Tok::Atom("\u{3bc}".to_string()));
    assert_eq!(lex_kinds("[\u{b5}: 1]").unwrap()[1], Tok::KwKey("\u{3bc}".to_string()));
}

/// A folded micro sign takes Greek small mu's place in the script check, so it
/// mixes with Latin letters as the Greek letter does.
#[test]
fn a_folded_micro_sign_mixes_with_latin_letters() {
    assert_eq!(
        lex_kinds("x\u{b5}").unwrap(),
        vec![Tok::Ident("x\u{3bc}".to_string()), Tok::Eof]
    );
}

/// A word spelled with the micro sign is never produced by the lexer, so a
/// quoted name holding one is not a source word.
#[test]
fn source_word_rejects_the_micro_sign() {
    assert!(source_word("x\u{b5}").is_none());
    assert!(matches!(source_word("x\u{3bc}"), Some(SourceWord::Ident)));
}

/// The titlecase letters UTS 39 allows, U+1FA8 to U+1FAF, start an atom or a
/// keyword key as uppercase letters do, and cannot start a variable.
#[test]
fn an_allowed_titlecase_letter_starts_an_atom_and_a_key_but_not_a_variable() {
    assert_eq!(lex_kinds(":\u{1fa8}").unwrap()[0], Tok::Atom("\u{1fa8}".to_string()));
    assert_eq!(
        lex_kinds("[\u{1fa8}: 1]").unwrap()[1],
        Tok::KwKey("\u{1fa8}".to_string())
    );
    assert_eq!(
        lex_kinds("\u{1fa8}").unwrap_err().msg,
        "unexpected character '\u{1fa8}'"
    );
}

/// A name that NFC composes into a restricted character is accepted, as in
/// Elixir 1.19: `e` and a combining breve become U+0115.
#[test]
fn a_name_may_compose_into_a_restricted_character() {
    assert_eq!(
        lex_kinds("e\u{306}").unwrap(),
        vec![Tok::Ident("\u{115}".to_string()), Tok::Eof]
    );
}

/// A word is an alias when its first source character is an ASCII capital, even
/// if NFC composes it into a character outside ASCII, so Elixir's alias error
/// names the composed character.
#[test]
fn a_capital_that_composes_outside_ascii_is_an_alias() {
    assert_eq!(
        lex_kinds("E\u{301}").unwrap_err().msg,
        "invalid character '\u{c9}' (code point U+00C9) in alias (only ASCII characters are allowed): \u{c9}"
    );
}

fn kinds_of(src: &str) -> Vec<Tok> {
    test_lexer(src)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex")
        .into_iter()
        .map(|token| token.tok)
        .filter(|tok| !matches!(tok, Tok::Newline | Tok::Eof))
        .collect()
}

fn atom(name: &str) -> Tok {
    Tok::Atom(name.to_string())
}

/// Every spelling Elixir accepts after a colon with no quotes.
const ELIXIR_OPERATOR_ATOMS: &[&str] = &[
    "+", "-", "*", "/", "=", "!", "<", ">", "&", "|", "^", "@", "%", ".", "++", "--", "->", "**", "==", "=~", "!=",
    "<-", "<=", "<>", "<~", ">=", "&&", "|>", "||", "~>", "..", "\\\\", "+++", "---", "===", "!==", "<<<", "<<~",
    "<|>", "<~>", ">>>", "&&&", "|||", "^^^", "~>>", "~~~", "...", "%{}", "{}", "<<>>", "..//",
];

#[test]
fn an_operator_after_a_colon_is_one_atom() {
    for name in ELIXIR_OPERATOR_ATOMS {
        assert_eq!(kinds_of(&format!(":{name}")), vec![atom(name)], "operator atom :{name}");
    }
}

#[test]
fn an_operator_atom_takes_the_longest_operator_that_follows_the_colon() {
    assert_eq!(kinds_of(":===="), vec![atom("==="), Tok::Eq]);
    assert_eq!(kinds_of(":..//"), vec![atom("..//")]);
    assert_eq!(kinds_of(":<<>>"), vec![atom("<<>>")]);
}

#[test]
fn operator_atoms_stand_as_values_in_lists_tuples_and_comparisons() {
    assert_eq!(
        kinds_of("[:+, :-]"),
        vec![Tok::LBrack, atom("+"), Tok::Comma, atom("-"), Tok::RBrack]
    );
    assert_eq!(
        kinds_of("{:+, 1}"),
        vec![Tok::LBrace, atom("+"), Tok::Comma, Tok::Int(1), Tok::RBrace]
    );
    assert_eq!(kinds_of(":+ == :+"), vec![atom("+"), Tok::EqEq, atom("+")]);
}

#[test]
fn a_keyword_key_before_an_operator_is_not_an_operator_atom() {
    assert_eq!(kinds_of("a: -1"), vec![Tok::KwKey("a".into()), Tok::Minus, Tok::Int(1)]);
    assert_eq!(
        kinds_of("[a: +x]"),
        vec![
            Tok::LBrack,
            Tok::KwKey("a".into()),
            Tok::Plus,
            Tok::Ident("x".into()),
            Tok::RBrack
        ]
    );
}

#[test]
fn a_double_colon_is_never_an_operator_atom() {
    assert_eq!(
        kinds_of("x :: integer"),
        vec![Tok::Ident("x".into()), Tok::ColonColon, Tok::Ident("integer".into())]
    );
    assert_eq!(
        kinds_of("<<x::8>>"),
        vec![
            Tok::LBitstr,
            Tok::Ident("x".into()),
            Tok::ColonColon,
            Tok::Int(8),
            Tok::RBitstr
        ]
    );
    assert_eq!(
        kinds_of("x::-1"),
        vec![Tok::Ident("x".into()), Tok::ColonColon, Tok::Minus, Tok::Int(1)]
    );
}

#[test]
fn a_colon_before_a_space_stays_a_bare_colon() {
    assert_eq!(kinds_of("+: 2"), vec![Tok::Plus, Tok::Colon, Tok::Int(2)]);
}

/// The one sigil a source is, or the error lexing it raised.
fn sigil(src: &str) -> Sigil {
    match lex_kinds(src).expect("lex").as_slice() {
        [Tok::Sigil(sigil), Tok::Eof] => sigil.clone(),
        other => panic!("expected one sigil, got {other:?}"),
    }
}

/// The text of a sigil that has no interpolation.
fn sigil_text(src: &str) -> Vec<u8> {
    match sigil(src).pieces.as_slice() {
        [StringPiece::Text(bytes)] => bytes.clone(),
        other => panic!("expected one text piece, got {other:?}"),
    }
}

/// A sigil is one token: the name, the body and the modifiers, with no loose
/// delimiter tokens beside it.
#[test]
fn a_sigil_is_one_token_with_its_name_body_and_modifiers() {
    let found = sigil("~w(a b)ac");
    assert_eq!(found.name, "w");
    assert_eq!(found.pieces, vec![StringPiece::Text(b"a b".to_vec())]);
    assert_eq!(found.modifiers, "ac");
}

/// Eight delimiters close a body, each ending at its own closing character.
#[test]
fn every_sigil_delimiter_closes_at_its_own_character() {
    for src in ["~s(a)", "~s[a]", "~s{a}", "~s<a>", "~s|a|", "~s/a/", "~s\"a\"", "~s'a'"] {
        assert_eq!(sigil_text(src), b"a", "{src}");
    }
}

/// A body does not nest: the first closing delimiter ends it, and an opening
/// delimiter inside it is text.
#[test]
fn a_sigil_body_ends_at_the_first_closing_delimiter() {
    assert_eq!(sigil_text("~s(a(b)"), b"a(b");
    assert_eq!(sigil_text("~s<a<b>"), b"a<b");
}

/// A name is one lowercase letter, or an uppercase letter followed by
/// uppercase letters and digits.
#[test]
fn a_sigil_name_is_a_lowercase_letter_or_an_uppercase_word() {
    for name in ["s", "S", "HTML", "A1", "ABC123"] {
        assert_eq!(sigil(&format!("~{name}(x)")).name, name);
    }
}

/// A lowercase letter after the name's first letter is refused rather than
/// read as a modifier of a shorter name.
#[test]
fn a_sigil_name_with_a_lowercase_tail_is_rejected() {
    for src in ["~sigil(x)", "~Ab(x)", "~HTMLx(x)"] {
        let error = lex_kinds(src).unwrap_err();
        assert!(error.msg.starts_with("invalid sigil name"), "{src}: {}", error.msg);
    }
}

#[test]
fn a_sigil_with_no_delimiter_is_rejected() {
    for src in ["~s", "~s x", "~s1", "~S;"] {
        let error = lex_kinds(src).unwrap_err();
        assert!(error.msg.starts_with("invalid sigil delimiter"), "{src}: {}", error.msg);
    }
}

#[test]
fn an_unclosed_sigil_names_the_delimiter_it_wants() {
    assert_eq!(
        lex_kinds("~s(abc").unwrap_err().msg,
        "missing terminator `)` for sigil ~s"
    );
    assert_eq!(
        lex_kinds("~S\"abc").unwrap_err().msg,
        "missing terminator `\"` for sigil ~S"
    );
}

/// Modifiers are the letters and digits right after the closing delimiter; a
/// space or a symbol ends them.
#[test]
fn sigil_modifiers_are_the_letters_and_digits_after_the_closing_delimiter() {
    assert_eq!(sigil("~r/x/iU1").modifiers, "iU1");
    assert_eq!(sigil("~w(x)").modifiers, "");
    assert_eq!(
        lex_kinds("~w(x)a b").unwrap(),
        vec![
            Tok::Sigil(Sigil {
                name: "w".into(),
                pieces: vec![StringPiece::Text(b"x".to_vec())],
                modifiers: "a".into()
            }),
            Tok::Ident("b".into()),
            Tok::Eof
        ]
    );
}

/// The lexer does not unescape: the body keeps every escape as written, for
/// the `sigil_x` macro to read.
#[test]
fn a_sigil_body_keeps_its_escapes_as_written() {
    assert_eq!(sigil_text(r"~s(a\nb\x41\\)"), br"a\nb\x41\\");
    assert_eq!(sigil_text(r"~S(a\nb)"), br"a\nb");
}

/// An escaped closing delimiter lets the delimiter into the text, without its
/// backslash, as Elixir's tokenizer does.
#[test]
fn an_escaped_closing_delimiter_is_the_delimiter_in_the_text() {
    assert_eq!(sigil_text(r#"~c"a\"b""#), b"a\"b");
    assert_eq!(sigil_text(r"~s(a\)b)"), b"a)b");
    assert_eq!(sigil_text(r"~S|a\|b|"), b"a|b");
}

/// A backslash and the character after it are a pair, so an escaped backslash
/// does not escape the delimiter that follows.
#[test]
fn an_escaped_backslash_does_not_escape_the_delimiter_after_it() {
    assert_eq!(sigil_text(r#"~c"\\""#), br"\\");
}

/// A lowercase sigil splits its `#{...}` out of the text; the interpolation is
/// the tokens between the braces and an `Eof`.
#[test]
fn a_lowercase_sigil_splits_out_its_interpolations() {
    assert_eq!(
        pieces_of(&sigil("~s(a#{x}b)").pieces),
        vec![
            Piece::Text(b"a".to_vec()),
            Piece::Interpolation(vec![Tok::Ident("x".into()), Tok::Eof]),
            Piece::Text(b"b".to_vec()),
        ]
    );
}

/// An uppercase sigil keeps `#{...}` as text.
#[test]
fn an_uppercase_sigil_keeps_its_interpolation_as_text() {
    assert_eq!(sigil_text("~S(a#{x}b)"), b"a#{x}b");
    assert_eq!(sigil_text("~HTML(#{1})"), b"#{1}");
}

/// A backslash before `#{` keeps the text `\#{`, so the macro's unescape turns
/// it into `#{` and nothing is interpolated.
#[test]
fn an_escaped_interpolation_stays_text_with_its_backslash() {
    assert_eq!(sigil_text(r"~s(a\#{x})"), br"a\#{x}");
}

/// A braced interpolation holds nested braces and strings whose braces are
/// not its own.
#[test]
fn a_sigil_interpolation_may_hold_braces_and_strings() {
    let found = sigil("~s(#{%{a: \"}\"}})");
    assert_eq!(found.pieces.len(), 1);
    assert!(matches!(found.pieces[0], StringPiece::Interpolation(_)));
}

/// A body with nothing in it is one empty text piece, and a body that is only
/// interpolations has no text pieces.
#[test]
fn a_sigil_with_no_text_has_one_empty_piece_and_interpolations_alone_have_none() {
    assert_eq!(sigil("~s()").pieces, vec![StringPiece::Text(Vec::new())]);
    let found = sigil("~s(#{a}#{b})");
    assert_eq!(found.pieces.len(), 2);
    assert!(
        found
            .pieces
            .iter()
            .all(|piece| matches!(piece, StringPiece::Interpolation(_)))
    );
}

/// A heredoc sigil takes the closing line's indentation off every line, in
/// either quote, and keeps its escapes as written.
#[test]
fn a_sigil_heredoc_is_dedented_and_raw() {
    assert_eq!(sigil_text("~S\"\"\"\n  a\\n\n    b\n  \"\"\""), b"a\\n\n  b\n");
    assert_eq!(sigil_text("~s'''\n  a\n  '''"), b"a\n");
    assert_eq!(sigil("~s\"\"\"\n\"\"\"").pieces, vec![StringPiece::Text(Vec::new())]);
}

/// A heredoc ends at its closing line, so a lone quote inside is text; a
/// backslash before the three quotes lets them into the text.
#[test]
fn a_sigil_heredoc_may_hold_quotes() {
    assert_eq!(sigil_text("~S\"\"\"\na \" b\n\"\"\""), b"a \" b\n");
    assert_eq!(sigil_text("~S\"\"\"\na \\\"\"\" b\n\"\"\""), b"a \"\"\" b\n");
}

/// A lowercase heredoc sigil splits interpolations too, and takes modifiers
/// after its closing quotes.
#[test]
fn a_lowercase_sigil_heredoc_interpolates_and_takes_modifiers() {
    let found = sigil("~w\"\"\"\na #{x}\n\"\"\"c");
    assert_eq!(found.modifiers, "c");
    assert_eq!(found.pieces.len(), 3);
    assert!(matches!(found.pieces[1], StringPiece::Interpolation(_)));
}

/// A sigil may begin an expression, so a call without parentheses takes one as
/// an argument.
#[test]
fn a_sigil_starts_an_expression() {
    assert!(Tok::Sigil(sigil("~s(a)")).starts_expression());
}

/// A sigil's span covers the `~` through the modifiers.
#[test]
fn a_sigil_span_runs_from_its_tilde_through_its_modifiers() {
    let tokens = test_lexer("x ~w(a b)c y")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    assert_eq!((tokens[1].span.start, tokens[1].span.end), (2, 10));
}

/// The integer 2^63 is no `i64`, yet `-2^63` is `i64::MIN`: the lexer keeps the
/// magnitude as its own token, in every radix, so the parser can apply the sign.
#[test]
fn the_magnitude_of_the_most_negative_integer_is_its_own_token() {
    for source in [
        "9223372036854775808",
        "9_223_372_036_854_775_808",
        "0x8000000000000000",
        "0b1000000000000000000000000000000000000000000000000000000000000000",
        "0o1000000000000000000000",
    ] {
        let tokens = test_lexer(source)
            .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
            .expect("lex");
        assert_eq!(tokens[0].tok, Tok::MinIntMagnitude, "{source}");
    }
}

/// A magnitude beyond 2^63 has no integer to be: it stays a lexical error.
#[test]
fn an_integer_beyond_the_magnitude_of_the_most_negative_integer_is_an_error() {
    for source in ["9223372036854775809", "0x8000000000000001", "18446744073709551616"] {
        let error = test_lexer(source)
            .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
            .expect_err(source);
        assert!(error.msg.contains("too large"), "{source}: {}", error.msg);
    }
}

/// The largest `i64` is still an ordinary integer token.
#[test]
fn the_largest_integer_is_an_ordinary_token() {
    let tokens = test_lexer("9223372036854775807")
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    assert_eq!(tokens[0].tok, Tok::Int(i64::MAX));
}

/// Lexes `spelling` alone and answers its one token.
fn lex_one(spelling: &str) -> Tok {
    let tokens = test_lexer(spelling)
        .tokenize(&crate::telemetry::ConfiguredTelemetry::new())
        .expect("lex");
    let toks = tokens
        .into_iter()
        .map(|token| token.tok)
        .filter(|tok| !matches!(tok, Tok::Newline | Tok::Eof))
        .collect::<Vec<_>>();
    assert_eq!(toks.len(), 1, "`{spelling}` lexes to one token: {toks:?}");
    toks.into_iter().next().unwrap()
}

#[test]
fn a_token_names_the_function_its_spelling_calls() {
    for spelling in [
        "not", "and", "or", "in", "when", "+", "-", "*", "/", "<>", "++", "--", "..", "==", "!=", "===", "!==", "<",
        "<=", ">", ">=", "&&", "||", "&&&", "|||", "<<<", ">>>", "|>", "!", "::", "<-", "=", "|", "^", "@", "&", "//",
    ] {
        assert_eq!(function_name(&lex_one(spelling)), Some(spelling), "`{spelling}`");
    }
}

#[test]
fn a_token_that_is_not_a_name_names_no_function() {
    for spelling in ["foo", "Foo", "1", "(", ",", "->", "=>", ":", "."] {
        assert_eq!(function_name(&lex_one(spelling)), None, "`{spelling}`");
    }
}

/// The atoms after a colon are a wider question than the names tokens spell
/// (`:**` and `:=~` are atoms with no token), and `::` and `//` are never
/// atoms; every other spelling is one.
#[test]
fn every_operator_spelling_but_the_two_syntax_ones_is_an_operator_atom() {
    for (_, spelling) in OPERATOR_SPELLINGS {
        let never_an_atom = matches!(*spelling, "::" | "//");
        assert_eq!(OPERATOR_ATOMS.contains(spelling), !never_an_atom, "`:{spelling}`");
    }
}
