use std::rc::Rc;

use super::super::quoted_expander::ExpansionContext;
use super::super::source_sugar::rewrite_source_sugar;
use super::super::{QuotedSourceHeap, QuotedSourceMetadata};

#[test]
fn successful_source_sugar_rewrites_are_stable_within_the_quoted_heap() {
    let sources = crate::source::SourceMap::default();
    for (name, source) in [("pipe", "41 |> outer()"), ("capture", "&outer(&1)")] {
        let heap = Rc::new(QuotedSourceHeap::new());
        let builder = heap.builder();
        let meta = QuotedSourceMetadata::default();
        let outer = builder.call("outer", &meta, &[]);
        let source = match source {
            "41 |> outer()" => builder.call("|>", &meta, &[builder.int(41), outer]),
            "&outer(&1)" => {
                let arg = builder.call("&", &meta, &[builder.int(1)]);
                let outer = builder.call("outer", &meta, &[arg]);
                builder.call("&", &meta, &[outer])
            }
            _ => unreachable!(),
        };
        let root = builder.root(source);
        let node = root
            .cursor()
            .ast_node(&sources)
            .expect("quoted AST read")
            .expect("source sugar AST");

        let first = rewrite_source_sugar(&root, root.root(), &node, &sources, ExpansionContext::Expression)
            .expect("first rewrite")
            .expect("recognized source sugar");
        let second = rewrite_source_sugar(&root, root.root(), &node, &sources, ExpansionContext::Expression)
            .expect("second rewrite")
            .expect("memoized source sugar");

        assert_eq!(
            first, second,
            "{name} rewriting must retain one root identity for every retry"
        );
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use fz_runtime::any_value::Stored;

    use super::super::{capture_arg_index, lambda_source_sugar_shape, range_parts};
    use crate::compiler2::{QuotedSourceHeap, QuotedSourceMetadata};
    use crate::source::SourceMap;

    #[test]
    fn sugar_shape_probes_propagate_invalid_atom_payloads() {
        let heap = Rc::new(QuotedSourceHeap::new());
        let builder = heap.builder();
        let unknown_atom = Stored::of(fz_runtime::any_value::AnyValue::atom(u32::MAX));
        let node = builder.ast_node(unknown_atom, &QuotedSourceMetadata::default(), builder.empty_list());
        let root = builder.root(node);
        let cursor = root.cursor();
        let sources = SourceMap::new();

        for error in [
            range_parts(&cursor, &sources).expect_err("range probe must propagate invalid atom"),
            lambda_source_sugar_shape(std::slice::from_ref(&cursor), &sources)
                .expect_err("lambda probe must propagate invalid atom"),
            capture_arg_index(&cursor, &sources).expect_err("capture probe must propagate invalid atom"),
        ] {
            assert!(error.to_string().contains("unknown atom id"), "{error}");
        }
    }
}

fn stamp_after_rewriting(text: &str, context: ExpansionContext) -> Option<String> {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("operator.fz"), text);
    let root = super::super::parse_quoted_program(&sources, version, &tel).expect("quoted parse");
    let operator = root.cursor().list_items().expect("items").remove(0);
    let node = operator.ast_node(&sources).expect("node").expect("operator node");
    let rewritten = rewrite_source_sugar(&root, operator.root(), &node, &sources, context)
        .expect("rewrite")
        .expect("operator sugar");
    let call = root.builder().root(rewritten);
    let rewritten_node = call.cursor().ast_node(&sources).expect("node").expect("call");
    rewritten_node
        .meta
        .meta_value(super::super::source::META_FROM_OPERATOR_KEY)
        .expect("meta is a keyword list")
        .map(|stamp| stamp.atom_name().expect("the stamp is an atom").to_string())
}

/// The operators a later decoder has to recognize again carry their stamp:
/// the concatenations read as patterns, and `in`, read as a rescue head.
#[test]
fn a_rewritten_operator_a_decoder_recognizes_carries_the_operator_it_came_from() {
    let stamp = |text| stamp_after_rewriting(text, ExpansionContext::Match);
    assert_eq!(stamp("a <> b\n").as_deref(), Some("<>"));
    assert_eq!(stamp("a ++ b\n").as_deref(), Some("++"));
    assert_eq!(stamp("a in b\n").as_deref(), Some("in"));
}

#[test]
fn the_other_rewritten_operators_carry_no_stamp() {
    assert_eq!(stamp_after_rewriting("a -- b\n", ExpansionContext::Match), None);
}

fn rewritten_shape(text: &str, context: ExpansionContext) -> String {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("operator.fz"), text);
    let root = super::super::parse_quoted_program(&sources, version, &tel).expect("quoted parse");
    let operator = root.cursor().list_items().expect("items").remove(0);
    let node = operator.ast_node(&sources).expect("node").expect("operator node");
    let rewritten = rewrite_source_sugar(&root, operator.root(), &node, &sources, context)
        .expect("rewrite")
        .expect("operator sugar");
    let rewritten = root.builder().root(rewritten);
    show(&rewritten.cursor(), &sources)
}

/// In an expression a chain of `<>` is one construction of all its operands, as
/// Elixir expands it, so a failing operand is reported by its place in the
/// chain; a literal operand is a literal field.
#[test]
fn a_chain_of_concatenation_in_an_expression_is_one_construction() {
    let shape = |text| rewritten_shape(text, ExpansionContext::Expression);
    assert_eq!(shape("a <> b\n"), "<<>>(::(a, :binary), ::(b, :binary))");
    assert_eq!(
        shape("a <> \"-\" <> b <> c\n"),
        "<<>>(::(a, :binary), \"-\", ::(b, :binary), ::(c, :binary))"
    );
    assert_eq!(
        shape("(a <> b) <> (c <> \"!\")\n"),
        "<<>>(::(a, :binary), ::(b, :binary), ::(c, :binary), \"!\")"
    );
}

/// An operand that is itself a construction of whole binaries, as an
/// interpolated string is, gives the chain its fields: the string and the
/// chain it stands in are one construction, not one inside another.
#[test]
fn an_interpolated_string_in_a_chain_gives_the_chain_its_fields() {
    let shape = |text| rewritten_shape(text, ExpansionContext::Expression);
    assert_eq!(
        shape("w <> \"a#{x}b\"\n"),
        "<<>>(::(w, :binary), \"a\", ::(:Elixir.Kernel.to_string(x), binary), \"b\")"
    );
    assert_eq!(
        shape("w <> <<a::binary, \"-\">> <> v\n"),
        "<<>>(::(w, :binary), ::(a, binary), \"-\", ::(v, :binary))"
    );
}

/// A construction with a field that is not a whole binary stays one operand:
/// its fields have sizes and types the chain's fields do not.
#[test]
fn a_construction_with_a_sized_field_stays_one_operand_of_the_chain() {
    assert_eq!(
        rewritten_shape("w <> <<a::8, b::binary>>\n", ExpansionContext::Expression),
        "<<>>(::(w, :binary), ::(<<>>(::(a, 8), ::(b, binary)), :binary))"
    );
}

/// A pattern keeps the operator: it reads the call as the bitstring pattern it
/// stands for.
#[test]
fn concatenation_in_a_pattern_stays_the_operator_call() {
    assert_eq!(
        rewritten_shape("a <> b <> c\n", ExpansionContext::Match),
        "Kernel.<>(a, <>(b, c))"
    );
}

/// The quoted form as one line: calls as `head(args)`, remote calls as
/// `Mod.fun(args)`, closure calls as `(var.)(args)`, lists as `[..]`, tuples
/// as `{..}`, and a variable with a counter as `name#counter`.
fn show(cursor: &crate::compiler2::QuotedSourceCursor, sources: &crate::source::SourceMap) -> String {
    use fz_runtime::any_value::ValueKind;
    let Some(node) = cursor.ast_node(sources).expect("node read") else {
        return match cursor.root().value_kind() {
            ValueKind::INT => cursor.int_value().expect("int").to_string(),
            ValueKind::ATOM => format!(":{}", cursor.atom_name().expect("atom")),
            ValueKind::BITSTRING | ValueKind::BINVIEW => {
                format!("{:?}", cursor.utf8_binary_text().expect("binary text"))
            }
            ValueKind::LIST => format!(
                "[{}]",
                cursor
                    .list_items()
                    .expect("list")
                    .iter()
                    .map(|item| show(item, sources))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ValueKind::STRUCT => format!(
                "{{{}}}",
                cursor
                    .tuple_items()
                    .expect("tuple")
                    .iter()
                    .map(|item| show(item, sources))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            other => format!("<{other:?}>"),
        };
    };
    if !node.tail.is_list_like() {
        let name = node.head.atom_name().expect("variable name").to_string();
        return match node.meta.var_counter().expect("counter") {
            Some(crate::ast::VarCounter::Integer(k)) => format!("{name}#{k}"),
            Some(crate::ast::VarCounter::Module { module, n }) => format!("{name}#{module}.{n}"),
            None => name,
        };
    }
    let args = node
        .tail
        .list_items()
        .expect("args")
        .iter()
        .map(|arg| show(arg, sources))
        .collect::<Vec<_>>()
        .join(", ");
    if node.head.root().value_kind() == ValueKind::ATOM {
        let head = node.head.atom_name().expect("head");
        if head == "__aliases__" {
            return args.replace(", ", ".").replace(':', "");
        }
        return format!("{head}({args})");
    }
    let head = node.head.ast_node(sources).expect("head node").expect("head is a node");
    let head_args = head.tail.list_items().expect("head args");
    match head_args.as_slice() {
        [module, function] => format!(
            "{}.{}({args})",
            show(module, sources),
            show(function, sources).trim_start_matches(':')
        ),
        [fun] => format!("({}.)({args})", show(fun, sources)),
        _ => unreachable!("a call head is a dot over one or two parts"),
    }
}

/// A range whose ends and step are all integer literals is the `%Range{}` it
/// names, as Elixir's `..` macros build it; `first..last` steps down when
/// `last` is below `first`.
#[test]
fn a_range_of_integer_literals_is_the_range_struct() {
    let shape = |text| rewritten_shape(text, ExpansionContext::Expression);
    assert_eq!(shape("1..5\n"), "%(Range, %{}({:first, 1}, {:last, 5}, {:step, 1}))");
    assert_eq!(shape("5..1\n"), "%(Range, %{}({:first, 5}, {:last, 1}, {:step, -1}))");
    assert_eq!(shape("3..3\n"), "%(Range, %{}({:first, 3}, {:last, 3}, {:step, 1}))");
    assert_eq!(
        shape("-2..-5\n"),
        "%(Range, %{}({:first, -2}, {:last, -5}, {:step, -1}))"
    );
    assert_eq!(
        shape("1..10//3\n"),
        "%(Range, %{}({:first, 1}, {:last, 10}, {:step, 3}))"
    );
    assert_eq!(
        shape("10..1//-3\n"),
        "%(Range, %{}({:first, 10}, {:last, 1}, {:step, -3}))"
    );
    assert_eq!(
        shape("1..10//-1\n"),
        "%(Range, %{}({:first, 1}, {:last, 10}, {:step, -1}))"
    );
}

/// A range with a run-time end or step calls `Range.new`, which picks the step
/// and checks the arguments when it runs.
#[test]
fn a_range_with_a_run_time_end_or_step_calls_range_new() {
    let shape = |text| rewritten_shape(text, ExpansionContext::Expression);
    assert_eq!(shape("a..b\n"), "Range.new(a, b)");
    assert_eq!(shape("1..b\n"), "Range.new(1, b)");
    assert_eq!(shape("a..5\n"), "Range.new(a, 5)");
    assert_eq!(shape("a..b//2\n"), "Range.new(a, b, 2)");
    assert_eq!(shape("1..5//s\n"), "Range.new(1, 5, s)");
    assert_eq!(shape("1..b//s\n"), "Range.new(1, b, s)");
}

/// Elixir refuses a literal zero step at compile time, whatever the ends are.
#[test]
fn a_literal_zero_step_is_refused_as_elixir_refuses_it() {
    for text in ["1..2//0\n", "a..b//0\n", "1..b//0\n"] {
        assert_eq!(
            rewrite_for(text).unwrap_err(),
            "ranges (first..last//step) expect the step to be a non-zero integer, got: 0",
            "{text}"
        );
    }
}

fn rewrite_for(text: &str) -> Result<String, String> {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("comprehension.fz"), text);
    let root = super::super::parse_quoted_program(&sources, version, &tel).expect("quoted parse");
    let form = root.cursor().list_items().expect("items").remove(0);
    let node = form.ast_node(&sources).expect("node").expect("for node");
    let rewritten = rewrite_source_sugar(&root, form.root(), &node, &sources, ExpansionContext::Expression)
        .map_err(|error| error.to_string())?;
    let rewritten = rewritten.expect("a for is source sugar");
    let rewritten = root.builder().root(rewritten);
    Ok(show(&rewritten.cursor(), &sources))
}

#[test]
fn a_plain_comprehension_reverses_a_reduce_that_conses_the_body() {
    assert_eq!(
        rewrite_for("for x <- xs, do: x\n").unwrap(),
        "Enum.reverse(Enum.reduce(xs, [], fn(->([x, __fz_for_acc#0], [|(x, __fz_for_acc#0)]))))"
    );
}

#[test]
fn a_refutable_generator_pattern_skips_what_does_not_match() {
    assert_eq!(
        rewrite_for("for {a, b} <- xs, do: a\n").unwrap(),
        "Enum.reverse(Enum.reduce(xs, [], fn(->([__fz_for_elem#0, __fz_for_acc#0], \
         case(__fz_for_elem#0, [{:do, [->([{a, b}], [|(a, __fz_for_acc#0)]), ->([_], __fz_for_acc#0)]}])))))"
    );
}

#[test]
fn an_irrefutable_generator_pattern_has_no_skip_arm() {
    for text in ["for x <- xs, do: x\n", "for _x <- xs, do: 1\n", "for(_ <- xs, do: 1)\n"] {
        let rewritten = rewrite_for(text).unwrap();
        assert!(
            !rewritten.contains("case("),
            "{text} would carry a redundant clause: {rewritten}"
        );
        assert!(
            !rewritten.contains("->([_]"),
            "{text} would carry a skip arm: {rewritten}"
        );
    }
}

#[test]
fn a_filter_guards_the_step_and_keeps_the_accumulator_otherwise() {
    assert_eq!(
        rewrite_for("for x <- xs, x > 1, do: x\n").unwrap(),
        "Enum.reverse(Enum.reduce(xs, [], fn(->([x, __fz_for_acc#0], \
         if(>(x, 1), [{:do, [|(x, __fz_for_acc#0)]}, {:else, __fz_for_acc#0}])))))"
    );
}

#[test]
fn each_generator_threads_the_enclosing_accumulator_into_the_next_reduce() {
    assert_eq!(
        rewrite_for("for {k, v} <- m, v > 1, w <- ws, do: {k, w}\n").unwrap(),
        "Enum.reverse(Enum.reduce(m, [], fn(->([__fz_for_elem#0, __fz_for_acc#0], \
         case(__fz_for_elem#0, [{:do, [->([{k, v}], if(>(v, 1), [{:do, \
         Enum.reduce(ws, __fz_for_acc#0, fn(->([w, __fz_for_acc#1], [|({k, w}, __fz_for_acc#1)])))}, \
         {:else, __fz_for_acc#0}])), ->([_], __fz_for_acc#0)]}])))))"
    );
}

#[test]
fn into_collects_under_a_try_that_finishes_with_done_and_halts_on_a_raise() {
    assert_eq!(
        rewrite_for("for x <- xs, into: c, do: x\n").unwrap(),
        "__block__(=({__fz_for_init#0, __fz_for_fun#0}, Collectable.into(c)), \
         try([{:do, Enum.reduce(xs, __fz_for_init#0, \
         fn(->([x, __fz_for_acc#0], (__fz_for_fun#0.)(__fz_for_acc#0, {:cont, x}))))}, \
         {:catch, [->([__fz_for_kind#0, __fz_for_reason#0], \
         __block__((__fz_for_fun#0.)(__fz_for_init#0, :halt), \
         __reraise__()))]}, \
         {:else, [->([__fz_for_acc#0], (__fz_for_fun#0.)(__fz_for_acc#0, :done))]}]))"
    );
}

#[test]
fn reduce_starts_from_its_value_and_matches_the_accumulator_against_the_clauses() {
    assert_eq!(
        rewrite_for("for x <- xs, reduce: 0 do\n  acc -> acc + x\nend\n").unwrap(),
        "Enum.reduce(xs, 0, fn(->([x, __fz_for_acc#0], \
         case(__fz_for_acc#0, [{:do, [->([acc], +(acc, x))]}]))))"
    );
}

#[test]
fn the_variables_a_comprehension_generates_carry_their_counters() {
    let rewritten = rewrite_for("for x <- xs, y <- ys, do: x + y\n").unwrap();
    for generated in ["__fz_for_acc#0", "__fz_for_acc#1"] {
        assert!(rewritten.contains(generated), "{generated} missing from {rewritten}");
    }
    assert!(
        !rewritten.contains("__fz_for_acc,") && !rewritten.contains("__fz_for_acc)"),
        "a generated variable lost its counter: {rewritten}"
    );
}

#[test]
fn a_comprehension_that_cannot_be_built_is_refused_naming_the_form() {
    for (text, message) in [
        ("for x <- xs, uniq: true, do: x\n", "comprehension `uniq:` is not built"),
        (
            "for <<c <- bin>>, do: c\n",
            "comprehension bitstring generators are not built",
        ),
        ("for 1, do: 2\n", "comprehension must start with a generator"),
        ("for 1, x <- xs, do: x\n", "comprehension must start with a generator"),
        (
            "for x <- xs, into: [], reduce: 0, do: x\n",
            "comprehension takes `into:` or `reduce:`, not both",
        ),
        (
            "for x <- xs, reduce: 0, do: x\n",
            "comprehension `reduce:` takes a `do` block of `->` clauses",
        ),
        ("for x <- xs\n", "comprehension needs a `do` body"),
    ] {
        assert_eq!(rewrite_for(text).unwrap_err(), message, "{text}");
    }
}

fn rewritten_call_shape(text: &str, in_guard: bool) -> Option<(String, usize)> {
    let tel = crate::telemetry::ConfiguredTelemetry::new();
    let mut sources = crate::source::SourceMap::default();
    let version = sources.add_code(Some("pipe.fz"), text);
    let root = super::super::parse_quoted_program(&sources, version, &tel).expect("quoted parse");
    let form = root.cursor().list_items().expect("items").remove(0);
    let node = form.ast_node(&sources).expect("node").expect("form node");
    let context = if in_guard {
        ExpansionContext::Guard
    } else {
        ExpansionContext::Expression
    };
    let rewritten = rewrite_source_sugar(&root, form.root(), &node, &sources, context).expect("rewrite")?;
    let call = root.builder().root(rewritten);
    let call = call.cursor().ast_node(&sources).expect("node").expect("call");
    Some((
        call.head.atom_name().expect("call head").to_string(),
        call.tail.list_len().expect("call arguments"),
    ))
}

/// A bare name on the right of `|>` is a call whose only argument is the piped
/// value, as `Macro.pipe/3` reads `{call, line, atom}`.
#[test]
fn a_pipe_into_a_bare_name_is_a_call_with_the_piped_value_alone() {
    assert_eq!(rewritten_call_shape("1 |> hd", false), Some(("hd".to_string(), 1)));
    assert_eq!(rewritten_call_shape("1 |> hd()", false), Some(("hd".to_string(), 1)));
}

/// A guard desugars `|>` and nothing else: the other sugars build calls a guard
/// may not make.
#[test]
fn a_guard_desugars_a_pipe_and_leaves_the_other_sugar() {
    assert_eq!(
        rewritten_call_shape("x |> is_integer", true),
        Some(("is_integer".to_string(), 1))
    );
    assert_eq!(rewritten_call_shape("a ++ b", true), None);
}

/// A negated number literal is left for the decoder to fold into a negative
/// literal, so unary minus over a bare number is not rewritten and there is
/// nothing to remember for it.
#[test]
fn unary_minus_over_a_bare_number_is_not_rewritten() {
    let sources = crate::source::SourceMap::default();
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let meta = QuotedSourceMetadata::default();
    let negated = builder.call("-", &meta, &[builder.float(2.5)]);
    let root = builder.root(negated);
    let node = root.cursor().ast_node(&sources).unwrap().unwrap();
    let rewritten = rewrite_source_sugar(&root, root.root(), &node, &sources, ExpansionContext::Expression).unwrap();
    assert_eq!(rewritten, None);
}
