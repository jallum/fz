use super::super::drive_harness::{Drive, try_module_function_id};
use crate::diag::{Diagnostic, codes};
use crate::telemetry::Capture;

/// A guard that calls a type predicate asks its type directly, so the callee is
/// published as a guard callee and its definition is never demanded.
#[test]
fn a_guard_on_a_kernel_type_predicate_publishes_it_without_defining_it() {
    let settled = Drive::fixture(615).settle();

    let is_integer = try_module_function_id(settled.functions(), "Kernel", "is_integer", 1)
        .expect("a guard names Kernel.is_integer");
    assert!(
        settled.world().has_guard_callee(is_integer),
        "the predicate is published as a guard callee"
    );
    assert!(
        settled.world().function_defined_revision(is_integer).is_none(),
        "nothing in the program calls it as a function, so it is never defined"
    );
}

/// A user's function is read the same way: its clause specs, not its
/// definition, are what a guard needs.
#[test]
fn a_user_function_written_as_clause_specs_is_published_as_a_guard_callee() {
    let settled = Drive::fixture(2241).settle();

    let numeric = settled.function("numeric", 1);
    assert!(settled.world().has_guard_callee(numeric));
}

/// The refusal of a predicate whose `true` clause is `clause`, specced to take
/// `domain`, when the program does nothing but `use_it`.
fn refusal(domain: &str, clause: &str, use_it: &str) -> Diagnostic {
    let text = format!(
        "defmodule Point do\n  defstruct [:x, :y]\nend\n\
         @spec p?({domain}) :: true\n{clause}\n\
         @spec p?(any) :: false\ndef p?(_), do: false\n\
         def read(v) when p?(v), do: v\ndef read(_), do: :no\n\
         def main(), do: {use_it}\n"
    );
    let drive = Drive::source("refused_predicate.fz", &text);
    let errors = Capture::new();
    errors.install(drive.telemetry(), &["fz", "diag", "error"]);
    drive.drive();
    errors
        .last(&["fz", "diag", "error"])
        .and_then(|event| event.diagnostic)
        .expect("the predicate is refused")
}

/// A clause and its `@spec` disagree whoever calls the predicate. No call is at
/// fault, since the last spec takes `any`, so every use meets the same refusal,
/// at the clause, naming the two types that differ.
#[test]
fn a_clause_that_disagrees_with_its_spec_is_refused_the_same_way_at_every_use() {
    let clause = "def p?(%Point{}), do: true";
    for use_it in [
        "p?(%Point{x: :a})",
        "p?(%Point{x: 1})",
        "p?(7)",
        "read(%Point{x: :a})",
        "read(%Point{x: 1})",
    ] {
        let error = refusal("%Point{x: integer}", clause, use_it);
        assert_eq!(error.code, codes::SPEC_TYPE_PREDICATE_CLAUSE, "{use_it}");
        assert_eq!(
            error.message, "a clause of `p?/1` admits %Point{}, but its `@spec` says %Point{:x: int}",
            "{use_it}"
        );
        assert_eq!(
            (error.primary.span.end - error.primary.span.start) as usize,
            clause.len(),
            "{use_it}: the error underlines the clause, not the call"
        );
    }
}

/// One number is not a type, so the refusal has only the spec's type
/// to name.
#[test]
fn a_clause_no_type_describes_is_refused_by_what_its_spec_says() {
    let error = refusal("integer", "def p?(1), do: true", "p?(1)");

    assert_eq!(
        error.message,
        "no type says what a clause of `p?/1` admits, but its `@spec` says int"
    );
}
