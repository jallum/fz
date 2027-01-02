use std::rc::Rc;

use fz_runtime::any_value::Stored;

use super::{ExpansionClaim, first_invalid_quoted_expr, is_remote_dot_callee, stamp_expansion_counter};
use crate::compiler2::{QuotedSourceHeap, QuotedSourceMetadata};
use crate::source::SourceMap;

#[test]
fn remote_callee_probe_propagates_an_invalid_atom_payload() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let unknown_atom = Stored::of(fz_runtime::any_value::AnyValue::atom(u32::MAX));
    let encoded = builder.ast_node(unknown_atom, &QuotedSourceMetadata::default(), builder.empty_list());
    let root = builder.root(encoded);
    let node = root
        .cursor()
        .ast_node(&SourceMap::new())
        .expect("structural read")
        .expect("AST node");

    let error = is_remote_dot_callee(&node).expect_err("remote callee probe must propagate invalid atom");
    assert!(error.to_string().contains("unknown atom id"), "{error}");
}

#[test]
fn an_expansion_claims_exactly_its_modules_unclaimed_variables() {
    use crate::ast::{AtomName, Var, VarContext, VarCounter};
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let var = |name: &str, context: Option<&str>, counter: Option<VarCounter>| {
        let var = Var {
            name: name.to_string(),
            context: VarContext {
                context: context.map(AtomName::from),
                counter,
            },
        };
        builder.variable(&var, &QuotedSourceMetadata::default())
    };
    let earlier = VarCounter::Module {
        module: AtomName::from("Elixir.Other"),
        n: 4,
    };
    let tree = builder.list(&[
        var("x", Some("Elixir.Gen"), None),
        var("x", Some("Elixir.Gen"), Some(earlier.clone())),
        var("x", Some("Elixir.Other"), None),
        var("x", None, None),
        var("_", Some("Elixir.Gen"), None),
    ]);
    let root = builder.root(tree);
    let ours = VarCounter::Module {
        module: AtomName::from("Elixir.Main"),
        n: 2,
    };
    let claim = ExpansionClaim {
        receiver: AtomName::from("Elixir.Gen"),
        counter: ours.clone(),
    };
    let sources = SourceMap::new();
    let stamped = root.subroot(stamp_expansion_counter(&root, &root.cursor(), &claim, &sources).unwrap());
    let counters = stamped
        .cursor()
        .list_items()
        .unwrap()
        .iter()
        .map(|item| item.ast_node(&sources).unwrap().unwrap().meta.var_counter().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        counters,
        [Some(ours), Some(earlier), None, None, None],
        "only Gen's counterless `x` is claimed; a kept counter, another context, the user's x and `_` are left alone"
    );
}

#[test]
fn an_expansion_claims_every_module_name_and_directive_it_returns() {
    use crate::ast::{AtomName, VarCounter};
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let node = |head: &str, meta| {
        let arguments = builder.list(&[builder.atom("In")]);
        builder.tuple(&[builder.atom(head), meta, arguments])
    };
    let fresh = builder.empty_list();
    let claimed = builder.keyword_list(&[(builder.atom("counter"), builder.var_counter(&VarCounter::Integer(4)))]);
    let root = builder.root(builder.list(&[
        node("__aliases__", fresh),
        node("alias", fresh),
        node("import", fresh),
        node("require", fresh),
        node("__aliases__", claimed),
        node("call", fresh),
    ]));
    let ours = VarCounter::Integer(9);
    let claim = ExpansionClaim {
        receiver: AtomName::from("Elixir.Gen"),
        counter: ours.clone(),
    };
    let sources = SourceMap::new();
    let stamped = root.subroot(stamp_expansion_counter(&root, &root.cursor(), &claim, &sources).unwrap());
    let counters = stamped
        .cursor()
        .list_items()
        .unwrap()
        .iter()
        .map(|item| item.ast_node(&sources).unwrap().unwrap().meta.var_counter().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        counters,
        [
            Some(ours.clone()),
            Some(ours.clone()),
            Some(ours.clone()),
            Some(ours),
            Some(VarCounter::Integer(4)),
            None,
        ],
        "an alias the macro made is matched to its names by the counter both carry"
    );
}

/// What a macro that answers with the context it was expanded in becomes at
/// each position that binds a pattern, guards, or tests. A match yields
/// `:match`, a guard `true`, and an expression `nil`; the program returns 1
/// only when the macro saw the context its position has.
const EACH_POSITION_SEES_ITS_CONTEXT: &[(&str, &str)] = &[
    (
        "a function head",
        "def head(ctx()), do: 1\ndef main(), do: head(:match)",
    ),
    (
        "a guard",
        "def guarded(_x) when ctx(), do: 1\ndef main(), do: guarded(0)",
    ),
    ("the left of =", "def main() do\n ctx() = :match\n 1\nend"),
    (
        "a generator",
        "def main(), do: length(for ctx() <- [:match, :other], do: 1)",
    ),
    ("a with clause", "def main(), do: with(ctx() <- :match, do: 1)"),
    ("a case clause", "def main(), do: case(:match, do: (ctx() -> 1))"),
    ("a fn clause", "def main(), do: (fn ctx() -> 1 end).(:match)"),
    (
        "a receive clause",
        "def main() do\n send(self(), :match)\n receive do\n ctx() -> 1\n end\nend",
    ),
    (
        "a try else clause",
        "def main(), do: try(do: :match, else: (ctx() -> 1))",
    ),
    (
        "a catch clause",
        "def main(), do: try(do: throw(:match), catch: (ctx() -> 1))",
    ),
    (
        "a with else clause",
        "def main(), do: with(:a <- :match, do: 0, else: (ctx() -> 1))",
    ),
    (
        "a for reduce clause",
        "def main(), do: for(_ <- [1], reduce: :match, do: (ctx() -> 1))",
    ),
    (
        "an ordinary expression",
        "def main(), do: if(ctx() == nil, do: 1, else: 0)",
    ),
    ("a cond test", "def main(), do: cond(do: (ctx() == nil -> 1))"),
    (
        "a receive after timeout",
        "def main(), do: receive(do: (:never -> 0), after: ((if ctx() == nil, do: 0, else: 1000) -> 1))",
    ),
];

#[test]
fn a_macro_sees_the_context_of_the_position_it_is_expanded_in() {
    use crate::compiler2::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
    use crate::telemetry::ConfiguredTelemetry;

    let context_macro =
        "defmacro ctx() do\n case __CALLER__.context do\n :match -> :match\n :guard -> true\n nil -> nil\n end\nend\n";
    for (position, body) in EACH_POSITION_SEES_ITS_CONTEXT {
        let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
        compiler.submit_code(CodeSubmission {
            name: Some("context_positions.fz".into()),
            text: format!("{context_macro}{body}\n"),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        assert_eq!(compiler.run_root_interp(root), Ok(1), "in {position}");
    }
}

#[test]
fn a_value_that_is_not_quoted_syntax_is_found_where_it_sits_in_the_expression() {
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let sources = SourceMap::new();
    let meta = QuotedSourceMetadata::default();
    let map = builder.map(&[(builder.atom("a"), builder.int(1))]);
    let four = builder.tuple(&[builder.int(1), builder.int(2), builder.int(3), builder.int(4)]);
    let not_a_node = builder.tuple(&[builder.int(1), builder.int(2), builder.int(3)]);
    let pair = builder.tuple(&[builder.atom("ok"), builder.int(1)]);
    let call = |args: &[Stored]| builder.ast_node(builder.atom("f"), &meta, builder.list(args));

    for valid in [call(&[pair, builder.int(2)]), builder.list(&[pair]), builder.nil()] {
        let root = builder.root(valid);
        assert!(first_invalid_quoted_expr(&root.cursor(), &sources).unwrap().is_none());
    }
    for invalid in [map, four, not_a_node] {
        let root = builder.root(call(&[builder.int(0), pair, invalid]));
        let found = first_invalid_quoted_expr(&root.cursor(), &sources)
            .unwrap()
            .expect("the invalid argument is found");
        assert_eq!(
            found.root(),
            invalid,
            "the report names the offending value, not the call around it"
        );
    }
}

#[test]
fn a_struct_is_not_quoted_syntax_whatever_its_shape_or_where_it_sits() {
    use crate::compiler2::source_test::named_struct;
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let sources = SourceMap::new();
    let meta = QuotedSourceMetadata::default();
    let int = |n| builder.int(n);
    let pair_shaped = named_struct(&heap, "S", &[("a", int(1)), ("b", int(2))]);
    let call_shaped = named_struct(
        &heap,
        "S3",
        &[
            ("a", builder.atom("hd")),
            ("b", builder.empty_list()),
            ("c", builder.list(&[builder.list(&[int(1)])])),
        ],
    );
    let in_list = builder.list(&[pair_shaped]);
    let in_tuple = builder.tuple(&[builder.atom("ok"), pair_shaped]);
    let in_call = builder.ast_node(builder.atom("f"), &meta, builder.list(&[int(0), pair_shaped]));

    for (invalid, wanted) in [
        (pair_shaped, pair_shaped),
        (call_shaped, call_shaped),
        (in_list, pair_shaped),
        (in_tuple, pair_shaped),
        (in_call, pair_shaped),
    ] {
        let root = builder.root(invalid);
        let found = first_invalid_quoted_expr(&root.cursor(), &sources)
            .unwrap()
            .expect("a struct is refused");
        assert_eq!(found.root(), wanted, "the report names the struct");
    }
}

#[test]
fn a_define_call_may_carry_its_env_struct_while_every_other_struct_is_refused() {
    use crate::compiler2::source_test::named_struct;
    let heap = Rc::new(QuotedSourceHeap::new());
    let builder = heap.builder();
    let sources = SourceMap::new();
    let meta = QuotedSourceMetadata::default();
    let env = named_struct(&heap, "Env", &[("line", builder.int(1))]);
    let callee = builder.call_callee(
        builder.atom("."),
        &meta,
        &[builder.alias(&meta, &["Fz", "Compiler"]), builder.atom("define")],
    );
    let define = |env| builder.call_callee(callee, &meta, &[builder.atom("name"), env]);

    let root = builder.root(define(env));
    assert!(
        first_invalid_quoted_expr(&root.cursor(), &sources).unwrap().is_none(),
        "the env argument of Fz.Compiler.define is the compiler's own value"
    );
    let root = builder.root(define(builder.int(1)));
    assert!(first_invalid_quoted_expr(&root.cursor(), &sources).unwrap().is_none());
    let other = builder.call_callee(builder.atom("g"), &meta, &[builder.atom("name"), env]);
    let root = builder.root(other);
    let found = first_invalid_quoted_expr(&root.cursor(), &sources)
        .unwrap()
        .expect("refused elsewhere");
    assert_eq!(found.root(), env);
}
