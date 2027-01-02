//! A `defstruct` field list is evaluated only when it computes, and then once.

use std::cell::RefCell;
use std::rc::Rc;

use crate::exec::runtime::DbgCapture;
use crate::telemetry::ConfiguredTelemetry;

use super::definition_time::is_evaluator_name;
use super::identity::FunctionSource;
use super::{CodeSubmission, Compiler2, ExecutableNeed, FunctionId, QuotedSourceRoot, RootSubmission, World};

/// A compiler whose telemetry counts the definition-time evaluators that ran.
struct CountingCompiler {
    compiler: Compiler2<ConfiguredTelemetry>,
    diagnostics: crate::telemetry::Capture,
    expansions: Rc<RefCell<Vec<FunctionId>>>,
    sources_noted: Rc<RefCell<Vec<FunctionId>>>,
    discarded: Rc<RefCell<Vec<FunctionId>>>,
    printed: DbgCapture,
}

impl CountingCompiler {
    fn new() -> Self {
        let tel = ConfiguredTelemetry::new();
        let diagnostics = crate::telemetry::Capture::new();
        diagnostics.install(&tel, &["fz", "diag"]);
        let expansions = Rc::new(RefCell::new(Vec::<FunctionId>::new()));
        let observed = Rc::clone(&expansions);
        tel.attach_raw_event3::<World, FunctionId, QuotedSourceRoot, _>(
            &["fz", "compiler2", "macro", "expanded"],
            move |_, _, _, _, function, _| observed.borrow_mut().push(*function),
        );
        let sources_noted = Rc::new(RefCell::new(Vec::<FunctionId>::new()));
        let noted = Rc::clone(&sources_noted);
        tel.attach_raw_event3::<World, FunctionId, FunctionSource, _>(
            &["fz", "compiler2", "compiler_service", "define"],
            move |_, _, _, _, function, _| noted.borrow_mut().push(*function),
        );
        let discarded = Rc::new(RefCell::new(Vec::<FunctionId>::new()));
        let observed_discarded = Rc::clone(&discarded);
        tel.attach_raw_event2::<World, FunctionId, _>(
            &["fz", "compiler2", "macro", "run_discarded"],
            move |_, _, _, _, function| observed_discarded.borrow_mut().push(*function),
        );
        let printed = DbgCapture::new();
        let mut compiler = Compiler2::new(tel);
        compiler.set_output(printed.sink());
        Self {
            compiler,
            diagnostics,
            expansions,
            sources_noted,
            discarded,
            printed,
        }
    }

    fn submit(&mut self, source: &str) {
        self.submit_file("definition_time.fz", source);
    }

    fn submit_file(&mut self, name: &str, source: &str) {
        self.compiler.submit_code(CodeSubmission {
            name: Some(name.into()),
            text: source.into(),
        });
    }

    fn run_main(&mut self, root: super::RootId) -> i64 {
        self.compiler
            .run_root_interp(root)
            .unwrap_or_else(|failure| panic!("{failure:?}: {:?}", self.diagnostics.events()))
    }

    fn main_root(&mut self) -> super::RootId {
        self.compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        })
    }

    /// How many times the source of any definition-time evaluator has been
    /// noted as changed: each is a new revision of the evaluator function.
    fn evaluator_revisions(&self) -> usize {
        self.sources_noted
            .borrow()
            .iter()
            .filter(|function| is_evaluator_name(self.compiler.world().function_ref(**function).name()))
            .count()
    }

    /// How many times a definition-time evaluator has run so far; a run the
    /// macro memo answers is not one.
    fn evaluations(&self) -> usize {
        self.expansions
            .borrow()
            .iter()
            .filter(|function| is_evaluator_name(self.compiler.world().function_ref(**function).name()))
            .count()
    }
}

/// Runs `source`'s `main/0` and gives back its value with how many times a
/// definition-time evaluator ran.
fn run_counting_evaluations(source: &str) -> (i64, usize) {
    let mut counting = CountingCompiler::new();
    counting.submit(source);
    let root = counting.main_root();
    let value = counting.run_main(root);
    (value, counting.evaluations())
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

/// The walk of a module body runs again from its start when an item waits on
/// another module, and the `defstruct` above that item is reached again: its
/// computed field list is the one evaluation it was, and its default is the
/// value that evaluation gave.
#[test]
fn a_computed_field_list_is_evaluated_once_though_a_later_item_makes_the_walk_wait() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule Helper do\n def twice(n), do: n * 2\nend\n\
         defmodule Tally do\n defstruct count: Helper.twice(2)\n @later Later.twice(2)\n\
          def later(), do: @later\nend\n\
         defmodule Later do\n def twice(n), do: n * 2\nend\n\
         def main(), do: %Tally{}.count + Tally.later()\n",
    );
    assert_eq!(
        value, 8,
        "the default is `Helper.twice(2)` and the attribute is `Later.twice(2)`"
    );
    assert_eq!(
        evaluations, 2,
        "one run for the field list and one for `@later`, though the walk ran again to wait for `Later`"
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
        ("alias M.In, as: Inner\n defstruct a: %Inner{}", "M.In"),
        ("IO.inspect(%M{})", "M"),
        ("made = %__MODULE__{}", "M"),
        ("case 1 do\n %M{} -> 1\n _ -> 2\n end", "M"),
        ("IO.inspect(%In{})", "M.In"),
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

/// A module body's expressions are code, run once each, top to bottom, while
/// the module is defined; what they evaluate to is dropped.
#[test]
fn a_module_body_expression_that_is_not_a_definition_runs_once_and_its_value_is_dropped() {
    for body in [
        "%{a: 1}",
        "fn x -> x end",
        "_ = 1",
        "{a, b} = {1, 2}",
        "Helper.twice(21)",
    ] {
        let (value, evaluations) = run_counting_evaluations(&format!(
            "defmodule Helper do\n def twice(n), do: n * 2\nend\n\
             defmodule M do\n {body}\n def f(), do: 7\nend\ndef main(), do: M.f()\n"
        ));
        assert_eq!(value, 7, "`{body}`");
        assert_eq!(evaluations, 1, "`{body}` runs once");
    }
}

/// A number or a string is its own value, so nothing runs for one.
#[test]
fn a_number_or_string_in_a_module_body_has_nothing_to_run() {
    for body in ["42", "1.5", "\"a note\""] {
        let (value, evaluations) = run_counting_evaluations(&format!(
            "defmodule M do\n {body}\n def f(), do: 7\nend\ndef main(), do: M.f()\n"
        ));
        assert_eq!(value, 7, "`{body}`");
        assert_eq!(evaluations, 0, "`{body}` runs no code");
    }
}

/// A bare variable does nothing, but one that nothing binds is still an error,
/// so a module body runs it.
#[test]
fn a_variable_in_a_module_body_must_be_bound() {
    let (value, _) =
        run_counting_evaluations("defmodule M do\n y = 5\n y\n def f(), do: 7\nend\ndef main(), do: M.f()\n");
    assert_eq!(value, 7);
    let (code, message) = refusal("defmodule M do\n zz\n def f(), do: 7\nend\ndef main(), do: M.f()\n");
    assert_eq!(code, "lower/unbound");
    assert!(message.contains("`zz`"), "the error names the variable: {message}");
}

/// A body expression that waits on a module defined later makes the walk run
/// again; it still runs once.
#[test]
fn a_body_expression_that_waits_on_another_module_runs_once() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule M do\n Helper.twice(21)\n @a Helper.twice(4)\n def get(), do: @a\nend\n\
         defmodule Helper do\n def twice(n), do: n * 2\nend\n\
         def main(), do: M.get()\n",
    );
    assert_eq!(value, 8);
    assert_eq!(evaluations, 2, "one run for the expression and one for the attribute");
}

/// A body expression that fails fails the module, as it fails Elixir's compile.
#[test]
fn a_module_body_expression_that_raises_refuses_the_module() {
    let diagnostics = refusals("defmodule M do\n raise \"boom\"\n def f(), do: 1\nend\ndef main(), do: M.f()\n");
    assert!(
        diagnostics.last(&["fz", "diag", "error"]).is_some(),
        "the raise is a reported error"
    );
}

/// Elixir runs each expression of a module body once. The walk that reaches an
/// expression runs again whenever a fact it waited on arrives, so the run is
/// the one thing that must not repeat: `@a` is evaluated before `@b` waits on
/// a module defined later in the file.
#[test]
fn an_attribute_runs_once_though_a_later_one_makes_the_walk_wait() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule M do\n @a Helper.twice(1)\n @b Later.twice(2)\n def get(), do: @a + @b\nend\n\
         defmodule Helper do\n def twice(n), do: n * 2\nend\n\
         defmodule Later do\n def twice(n), do: n * 2\nend\n\
         def main(), do: M.get()\n",
    );
    assert_eq!(value, 6);
    assert_eq!(evaluations, 2, "one run for `@a` and one for `@b`");
}

/// A kept compiler never answers a body from an earlier text of it: after the
/// module's attribute is edited, the body runs again and the new value is seen.
#[test]
fn an_edited_module_body_runs_again_and_its_new_value_is_seen() {
    let program = |attribute: i64| {
        format!(
            "defmodule Helper do\n def twice(n), do: n * 2\nend\n\
             defmodule M do\n @a Helper.twice({attribute})\n def get(), do: @a\nend\n\
             def main(), do: M.get()\n"
        )
    };
    let mut counting = CountingCompiler::new();
    counting.submit(&program(4));
    let root = counting.main_root();
    assert_eq!(counting.run_main(root), 8);
    assert_eq!(counting.evaluations(), 1);

    counting.submit(&program(5));
    assert_eq!(counting.run_main(root), 10);
    assert_eq!(counting.evaluations(), 2);
}

/// An evaluator is published once however often the walk reaches it: its
/// source is a new revision only the first time, so its macro program is never
/// rebuilt by a rerun.
#[test]
fn an_evaluator_is_one_revision_however_often_the_walk_reruns() {
    let mut counting = CountingCompiler::new();
    counting.submit(
        "defmodule M do\n @a Helper.twice(1)\n @b Later.twice(2)\n @c Later.twice(3)\n\
         def get(), do: @a + @b + @c\nend\n\
         defmodule Helper do\n def twice(n), do: n * 2\nend\n\
         defmodule Later do\n def twice(n), do: n * 2\nend\n\
         def main(), do: M.get()\n",
    );
    let root = counting.main_root();
    assert_eq!(counting.run_main(root), 12);
    assert_eq!(
        counting.evaluator_revisions(),
        3,
        "one revision for each of the three evaluators"
    );
    assert_eq!(counting.evaluations(), 3);
}

/// What an evaluator remembers lives exactly as long as its macro memo: when
/// the macro's products are retired, nothing of the source it ran on is kept.
#[test]
fn retiring_an_evaluators_macro_releases_what_the_walk_remembered() {
    let mut counting = CountingCompiler::new();
    counting.submit("defmodule M do\n @a 1 + 1\n def get(), do: @a\nend\ndef main(), do: M.get()\n");
    let root = counting.main_root();
    assert_eq!(counting.run_main(root), 2);
    assert_eq!(counting.compiler.world().definition_time_evaluator_count(), 1);
    let evaluators: Vec<FunctionId> = counting.expansions.borrow().clone();
    for function in evaluators {
        let macro_root = counting.compiler.world_mut().macro_root(function);
        counting.compiler.retire_root_products(macro_root);
    }
    assert_eq!(counting.compiler.world().definition_time_evaluator_count(), 0);
}

/// A body expression whose macro run must wait for another module's macro:
/// the run is discarded with its output and run again once the wait ends, so
/// its side effect is delivered once, with the run that finishes.
#[test]
fn a_side_effect_before_a_wait_inside_one_body_expression_happens_once() {
    let mut counting = CountingCompiler::new();
    counting.submit(
        "defmodule M do\n require Later\n @a (IO.puts(\"before\"); Macro.expand_once(quote(do: Later.m()), __ENV__))\n\
         def get(), do: 1\nend\n\
         defmodule Later do\n defmacro m(), do: 1\nend\n\
         def main(), do: M.get()\n",
    );
    let root = counting.main_root();
    assert_eq!(counting.run_main(root), 1);
    assert!(
        !counting.discarded.borrow().is_empty(),
        "the run waited for `Later.m` before it could finish"
    );
    assert_eq!(counting.evaluations(), 1);
    assert_eq!(counting.printed.lines(), ["before"]);
}

/// A macro of the module being defined does not exist yet while its body
/// runs, as in Elixir: a body statement or an attribute value that calls it
/// is refused the way the module's own item-position macro call is, and the
/// module's function bodies, which are compiled afterwards, can call it.
#[test]
fn a_macro_of_the_module_is_not_callable_from_its_body_code_but_from_its_functions() {
    for definition in ["defmacro", "defmacrop"] {
        for body in ["IO.inspect(mm())", "@a mm()"] {
            let source = format!(
                "defmodule M do\n {definition} mm(), do: 1\n {body}\n def get(), do: 1\nend\ndef main(), do: M.get()\n"
            );
            let (code, message) = refusal(&source);
            assert_eq!(code, "macro/own-module-item-call", "{definition} {body}: {message}");
            assert!(message.contains("mm/0"), "{message}");
        }
    }
    let (value, _) = run_counting_evaluations(
        "defmodule M do\n defmacro mm(), do: 1\n def get(), do: mm() + 1\nend\ndef main(), do: M.get()\n",
    );
    assert_eq!(value, 2);
}

/// A variable the body binds is a variable of the body code after it: of the
/// next statement, of an attribute, of an `unquote` in a definition, and of a
/// guard, as in Elixir. A rebinding replaces the earlier value.
#[test]
fn a_body_variable_reaches_later_statements_attributes_and_unquotes() {
    let (value, _) = run_counting_evaluations(
        "defmodule M do\n x = 3\n x = x + 1\n {y, z} = {x * 2, 10}\n @a y + z\n\
         def f(n) when n > unquote(x), do: @a\n def f(_), do: 0\nend\n\
         def main(), do: M.f(5) + M.f(1)\n",
    );
    assert_eq!(value, 18, "x is 4, @a is 8 + 10");
}

/// Elixir's body variables are not variables of a function: `x` in a `def`
/// body is unbound there too.
#[test]
fn a_body_variable_is_not_a_variable_of_a_function_body() {
    let (code, _) = refusal("defmodule M do\n x = 1\n def f(), do: x\nend\ndef main(), do: M.f()\n");
    assert_eq!(code, "lower/unbound");
}

/// A body binding is carried by what the expression that made it computed, so
/// an expression that ran is not run again to read its variable.
#[test]
fn a_body_variable_does_not_run_its_expression_again_for_each_reader() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule Helper do\n def twice(n), do: n * 2\nend\n\
         defmodule M do\n x = Helper.twice(21)\n @a x\n @b x + 1\n def f(), do: @a + @b\nend\n\
         def main(), do: M.f()\n",
    );
    assert_eq!(value, 85);
    assert_eq!(evaluations, 3, "`x = ..`, `@a` and `@b` run once each");
}

/// A body whose walk waits on a later module runs the expression that bound a
/// variable once, and the variable still reaches what follows it.
#[test]
fn a_body_variable_survives_a_walk_that_runs_again() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule M do\n x = 5\n @a x\n @b Later.twice(2)\n def f(), do: @a + @b\nend\n\
         defmodule Later do\n def twice(n), do: n * 2\nend\n\
         def main(), do: M.f()\n",
    );
    assert_eq!(value, 9);
    assert_eq!(evaluations, 3, "`x = 5`, `@a` and `@b` run once each");
}

/// An item macro may expand to an expression that reads a body variable the
/// call site wrote; the match fails the module unless the variable holds 4.
#[test]
fn a_body_variable_reaches_the_expression_an_item_macro_expands_to() {
    let (value, evaluations) = run_counting_evaluations(
        "defmodule Macros do\n defmacro assert_four(n), do: quote(do: 4 = unquote(n))\nend\n\
         defmodule M do\n require Macros\n x = 4\n Macros.assert_four(x)\n def f(), do: 1\nend\n\
         def main(), do: M.f()\n",
    );
    assert_eq!(value, 1);
    assert_eq!(evaluations, 2, "`x = 4` and the expanded match");
}

/// A body variable's value is part of what the expressions that read it run
/// on: when the module the variable's expression called is edited, the
/// variable has a new value and the attribute computed from it follows.
#[test]
fn an_edited_callee_of_a_body_variable_changes_the_attribute_computed_from_it() {
    let later = |value: i64| format!("defmodule Later do\n def f(), do: {value}\nend\n");
    let mut counting = CountingCompiler::new();
    counting.submit_file("later.fz", &later(1));
    counting.submit_file(
        "m.fz",
        "defmodule M do\n x = Later.f()\n @y x + 1\n def get(), do: @y\nend\n\
         def main(), do: M.get()\n",
    );
    let root = counting.main_root();
    assert_eq!(counting.run_main(root), 2);
    counting.submit_file("later.fz", &later(10));
    assert_eq!(counting.run_main(root), 11, "`@y` is computed from the new `x`");
}

/// A body variable is carried as the code that rebuilds its value. A value no
/// code can rebuild (an anonymous function) is refused where it is read, with
/// the words of `Macro.escape`. A remote capture can be written as code.
#[test]
fn a_body_variable_holding_an_anonymous_function_is_refused_where_it_is_read() {
    let module = |body: &str| format!("defmodule M do\n{body}\n def get(), do: @x\nend\ndef main(), do: M.get()\n");
    let (code, message) = refusal(&module(" f = fn x -> x + 1 end\n @x f.(1)"));
    assert_eq!(code, "lower/unsupported");
    assert!(message.contains("cannot escape #"), "{message}");
    for held in ["fn x -> x + 1 end", "self()", "make_ref()", "{1, [fn -> 2 end]}"] {
        let (value, _) = run_counting_evaluations(&module(&format!(" f = {held}\n @x 7")));
        assert_eq!(value, 7, "nothing reads `f = {held}`");
    }
    let (value, _) = run_counting_evaluations(
        "defmodule M do\n f = &Integer.to_string/1\n @x f.(7)\n def get(), do: @x\nend\ndef main(), do: byte_size(M.get())\n",
    );
    assert_eq!(value, 1);
}

fn using_macros(quoted: &str, body: &str) -> String {
    format!(
        "defmodule Macros do\n defmacro m() do\n  quote do\n{quoted}\n  end\n end\n\
         defmacro four(n), do: quote(do: 4 = unquote(n))\n defmacro read(), do: quote(do: 4 = y)\nend\n\
         defmodule M do\n require Macros\n{body}\n def f(), do: 1\nend\ndef main(), do: M.f()\n"
    )
}

/// A variable a macro's `quote` binds in a module body is a variable of the
/// rest of that quote. Each match fails the module unless it reads 4.
#[test]
fn a_macros_variable_reaches_the_body_code_of_the_same_expansion() {
    for quoted in [
        "y = 4\n 4 = y",
        "y = 1\n y = y + 3\n 4 = y",
        "{y, z} = {1, 3}\n 4 = y + z",
        "y = 4\n if y do\n 4 = y\n end",
        "y = 4\n Macros.four(y)",
        "y = 4\n y",
    ] {
        let (value, _) = run_counting_evaluations(&using_macros(quoted, " Macros.m()"));
        assert_eq!(value, 1, "{quoted}");
    }
}

/// A macro's variable is its expansion's own: the caller's variable of the
/// same name keeps its value, and nothing outside the expansion reads it.
#[test]
fn a_macros_variable_is_not_the_callers_nor_another_expansions() {
    let (value, _) = run_counting_evaluations(&using_macros(
        "y = 4\n 4 = y",
        " y = 50\n Macros.m()\n Macros.m()\n 50 = y",
    ));
    assert_eq!(value, 1);
    for reader in ["4 = y", "Macros.read()"] {
        let (code, message) = refusal(&using_macros("y = 4\n 4 = y", &format!(" Macros.m()\n {reader}")));
        assert_eq!(code, "lower/unbound", "{reader}: {message}");
    }
}
