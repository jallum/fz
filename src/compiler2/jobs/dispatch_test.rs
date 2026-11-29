//! A helper that cannot be reified as a guard is refused with the diagnostic
//! that names what in it is wrong, at the span of that thing.

use super::super::{CodeSubmission, Compiler2, ExecutableNeed, RootSubmission};
use crate::telemetry::{Capture, ConfiguredTelemetry};

struct Refusal {
    code: &'static str,
    message: String,
    spanned: String,
}

/// The one error diagnostic compiling `source` raises.
fn refusal_of(source: &str) -> Refusal {
    let tel = ConfiguredTelemetry::new();
    let diagnostics = Capture::new();
    diagnostics.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("refused_guard_helper.fz".to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler.run_root_interp(root).expect_err("the program is refused");

    let events = diagnostics.events();
    let [event] = events.as_slice() else {
        panic!("exactly one diagnostic: {events:?}")
    };
    let diagnostic = event.diagnostic.as_ref().expect("a diagnostic event");
    let span = diagnostic.primary.span;
    Refusal {
        code: diagnostic.code.0,
        message: diagnostic.message.clone(),
        spanned: source[span.start as usize..span.end as usize].to_string(),
    }
}

#[test]
fn a_helper_called_by_a_helper_is_refused_for_what_it_holds_that_a_guard_cannot_evaluate() {
    let refusal = refusal_of(
        "defmodule Main do
  def inner(x), do: {x} == {x}
  defguardp outer(x) when inner(x)

  def f(x) when outer(x), do: :yes
  def f(_), do: :no
end

def main(), do: Main.f(\"a\")
",
    );

    assert_eq!(refusal.code, "lower/unsupported");
    assert_eq!(
        refusal.message,
        "compiler2 helper `inner/1` is not dispatch-pure and cannot be reified into guard dispatch"
    );
    assert_eq!(refusal.spanned, "{x}");
}

#[test]
fn helpers_that_call_each_other_are_refused_with_the_cycle_they_make() {
    let refusal = refusal_of(
        "defmodule Main do
  def ping(x) when pong(x), do: true
  def ping(_), do: false
  def pong(x) when ping(x), do: true
  def pong(_), do: false

  def f(x) when ping(x), do: :yes
  def f(_), do: :no
end

def main(), do: Main.f(1)
",
    );

    assert_eq!(refusal.code, "lower/unsupported");
    assert_eq!(
        refusal.message,
        "compiler2 guard helper cycle detected: ping/1 -> pong/1 -> ping/1"
    );
    assert_eq!(
        refusal.spanned,
        "def ping(x) when pong(x), do: true\n  def ping(_), do: false"
    );
}

#[test]
fn a_helper_that_calls_an_unbound_name_is_refused_at_the_call() {
    let refusal = refusal_of(
        "defmodule Main do
  defguardp outer(x) when missing_helper(x)

  def f(x) when outer(x), do: :yes
  def f(_), do: :no
end

def main(), do: Main.f(\"a\")
",
    );

    assert_eq!(refusal.code, "lower/unbound");
    assert_eq!(
        refusal.message,
        "compiler2 guard call `missing_helper/1` is unresolved in this namespace"
    );
    assert_eq!(refusal.spanned, "missing_helper(x)");
}
