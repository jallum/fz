//! A `defstruct` field list is evaluated only when it computes, and then once.

use std::cell::RefCell;
use std::rc::Rc;

use crate::telemetry::ConfiguredTelemetry;

use super::definition_time::is_evaluator_name;
use super::{CodeSubmission, Compiler2, ExecutableNeed, FunctionId, QuotedSourceRoot, RootSubmission, World};

/// Runs `source`'s `main/0` and gives back its value with how many times a
/// definition-time evaluator ran.
fn run_counting_evaluations(source: &str) -> (i64, usize) {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = crate::telemetry::Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let expansions = Rc::new(RefCell::new(Vec::<FunctionId>::new()));
    let observed = Rc::clone(&expansions);
    tel.attach_raw_event3::<World, FunctionId, QuotedSourceRoot, _>(
        &["fz", "compiler2", "macro", "expanded"],
        move |_, _, _, _, function, _| observed.borrow_mut().push(*function),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("definition_time.fz".into()),
        text: source.into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let value = compiler
        .run_root_interp(root)
        .unwrap_or_else(|failure| panic!("{failure:?}: {:?}", diagnostics.events()));
    let evaluations = expansions
        .borrow()
        .iter()
        .filter(|function| is_evaluator_name(compiler.world().function_ref(**function).name()))
        .count();
    (value, evaluations)
}

#[test]
fn a_computed_field_list_is_evaluated_once_however_many_literals_read_it() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule Helper do\n def n(), do: 7\nend\n\
         defmodule Tally do\n defstruct count: Helper.n()\nend\n\
         def main(), do: %Tally{}.count + %Tally{}.count + %Tally{count: 1}.count\n",
    );
    assert_eq!(
        value, 15,
        "each literal that omits the field starts from the evaluated default"
    );
    assert_eq!(
        evaluations, 1,
        "the field list runs while its module is defined, not where a literal reads it"
    );
}

#[test]
fn a_field_list_written_as_literals_evaluates_nothing() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule Tally do\n defstruct [:name, count: 7, seen: {1, [2]}]\nend\n\
         def main(), do: %Tally{}.count + %Tally{}.count\n",
    );
    assert_eq!(value, 14);
    assert_eq!(evaluations, 0, "a written field list is the definition as it stands");
}

/// What compiling `source` and running its `main/0` fails with, as the
/// diagnostics it reports.
fn refusals(source: &str) -> crate::telemetry::Capture {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = crate::telemetry::Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("fragment.fz".into()),
        text: source.into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect_err("the program is refused");
    diagnostics
}

/// The last diagnostic `source` is refused with: its code and message.
fn refusal(source: &str) -> (String, String) {
    let diagnostics = refusals(source);
    let event = diagnostics
        .last(&["fz", "diag", "error"])
        .expect("the refusal is a diagnostic");
    (
        super::drive_harness::metadata_str(&event, "code").to_string(),
        super::drive_harness::metadata_str(&event, "message").to_string(),
    )
}

#[test]
fn an_unquote_fragment_refuses_a_value_that_is_not_quoted_code() {
    let (code, message) = refusal("defmodule M do\n def m(), do: unquote(%{a: 1})\nend\ndef main(), do: M.m()\n");
    assert_eq!(code, "macro/invalid-quoted-expr");
    assert!(
        message.starts_with("invalid quoted expression: %{a: 1}"),
        "Elixir refuses a map the same way: {message}"
    );
}

const STRUCT_NOT_YET_DEFINED: &str = "cannot access struct";

/// A module `M` that defines `In` inside itself and then runs `body_form`.
fn module_with_body(body_form: &str) -> String {
    format!(
        "defmodule M do\n defmodule In do\n defstruct a: 1\n end\n {body_form}\n def f(), do: 1\nend\ndef main(), do: M.f()\n"
    )
}

/// Elixir runs a module's body before the module exists, so a struct of that
/// module, or of one defined inside it, cannot be built there, whether or not
/// anything reads the value.
#[test]
fn a_body_that_builds_a_struct_of_its_own_module_is_refused_however_it_names_it() {
    for (spelling, name) in [
        ("@attr %M{}", "M"),
        ("@attr %__MODULE__{}", "M"),
        ("@attr [x: {1, %M{a: 1}}]", "M"),
        ("@attr fn -> %M{} end", "M"),
        ("@attr fn %M{} -> 1 end", "M"),
        ("@doc %M{}", "M"),
        ("defstruct a: %M{}", "M"),
        ("defstruct a: %__MODULE__{}", "M"),
        ("@attr %In{}", "M.In"),
        ("@attr %M.In{}", "M.In"),
        ("@attr %__MODULE__.In{}", "M.In"),
        ("alias M.In, as: Inner\n @attr %Inner{}", "M.In"),
        ("defstruct a: %In{}", "M.In"),
        ("defstruct a: %M.In{}", "M.In"),
    ] {
        for used in [false, true] {
            let reads = if used { "\n def g(), do: @attr" } else { "" };
            let (code, message) = refusal(&module_with_body(&format!("{spelling}{reads}")));
            assert_eq!(code, "resolve/module-not-loaded", "{spelling} (used: {used})");
            assert!(
                message.starts_with(&format!("{STRUCT_NOT_YET_DEFINED} {name},")),
                "{spelling} (used: {used}): {message}"
            );
        }
    }
}

#[test]
fn a_used_attribute_that_builds_a_struct_of_its_own_module_is_one_error() {
    let diagnostics = refusals(&module_with_body("@attr %M{}\n def g(), do: @attr"));
    assert_eq!(diagnostics.count(&["fz", "diag", "error"]), 1);
    let event = diagnostics.last(&["fz", "diag", "error"]).expect("a diagnostic");
    assert_eq!(
        super::drive_harness::metadata_str(&event, "code"),
        "resolve/module-not-loaded"
    );
}

#[test]
fn the_refusal_stands_at_the_struct_literal() {
    let source = module_with_body("@attr [1, %M{}]");
    let diagnostics = refusals(&source);
    let event = diagnostics.last(&["fz", "diag", "error"]).expect("a diagnostic");
    let literal = source.find("%M{}").expect("the literal is in the source");
    let span = event.diagnostic.as_ref().expect("a diagnostic payload").primary.span;
    assert_eq!(
        (span.start as usize, span.end as usize),
        (literal, literal + "%M{}".len()),
        "Elixir points at the literal, not at the attribute"
    );
}

#[test]
fn a_body_may_build_structs_that_exist_and_function_bodies_may_build_any() {
    let (value, _) = run_counting_evaluations(
        "defmodule O do\n defstruct a: 7\nend\n\
         defmodule Outer do\n defmodule A do\n defstruct x: 1\n end\n\
          defmodule B do\n @from_sibling %Outer.A{x: 20}\n def get(), do: @from_sibling\n end\nend\n\
         defmodule M do\n defmodule In do\n defstruct b: 1\n end\n\
         defstruct a: %O{}\n\
         @attr %O{a: 2}\n\
         @quoted quote(do: %__MODULE__{})\n\
         @type t :: %__MODULE__{}\n\
         defmacro made(), do: %M{a: 3} |> Macro.escape()\n\
         defp first(%__MODULE__{a: a}), do: a\n\
         @spec f() :: {%M{}, %M{}, %In{}, %O{}}\n\
         def f(), do: {%M{}, %__MODULE__{}, %In{}, @attr}\n\
         def g(%M{} = m), do: first(m)\n\
         end\n\
         def main() do\n {m, m2, i, attr} = M.f()\n m.a.a + m2.a.a + i.b + attr.a + M.g(m).a + Outer.B.get().x\n end\n",
    );
    assert_eq!(value, 7 + 7 + 1 + 2 + 7 + 20);
}

/// The top level is a script, not a module body: every module its source
/// defines is already built when a top-level attribute is read.
#[test]
fn a_top_level_attribute_may_build_a_struct_of_a_module_defined_above_it() {
    let (value, _) = run_counting_evaluations("defmodule O do\n defstruct a: 1\nend\n@x %O{}\ndef main(), do: 1\n");
    assert_eq!(value, 1);
}

/// Until a module body runs its expressions, one that is not a definition is
/// refused at the walk, not at the parser.
#[test]
fn a_module_body_expression_is_read_and_then_refused_as_no_macro() {
    for body in ["42", "IO.puts(\"hi\")", "{a, b} = {1, 2}"] {
        let (code, _) = refusal(&format!(
            "defmodule M do\n {body}\n def f(), do: 1\nend\ndef main(), do: M.f()\n"
        ));
        assert_eq!(code, "macro/not-a-defmacro", "`{body}`");
    }
}
