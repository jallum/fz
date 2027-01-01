//! What a guard that asks whether a value is one of several integers compiles
//! to. Such a guard is an `or` of `===` tests of one value, however it is
//! written: out in full, through a `defguardp`, or as `in` a literal list. It
//! is one question however many integers it names, as BEAM's `select_val` is:
//! a byte guard over 93 values costs what one over 8 values costs.

#[path = "support/clif.rs"]
mod clif;
mod support;
use clif::{dump_of, functions};

/// The program whose `plain/1` admits `values`, written with `guard` over
/// `byte`, and prints how many bytes it admits.
fn program(guard: &str) -> String {
    format!(
        r#"defmodule Main do
  defguardp is_plain(byte) when {guard}
  def plain(byte) when is_plain(byte), do: 1
  def plain(_), do: 0

  def main() do
    IO.inspect(Enum.sum(Enum.map(0..255, &plain/1)))
  end
end
Main.main()
"#
    )
}

fn or_of_equalities(values: &[i64]) -> String {
    values
        .iter()
        .map(|value| format!("byte === {value}"))
        .collect::<Vec<_>>()
        .join(" or ")
}

/// The printable bytes json.erl's `is_ascii_plain` admits: 32..126 but the
/// quote and the backslash.
fn json_plain_bytes() -> Vec<i64> {
    (32..=126).filter(|byte| *byte != 34 && *byte != 92).collect()
}

/// How many comparisons and conditional branches `plain/1` compiles to.
fn plain_cost(values: &[i64]) -> (usize, usize) {
    let dump = dump_of(
        "integer_set_guard",
        &program(&or_of_equalities(values)),
        &values.len().to_string(),
    );
    functions(&dump, |name| name.starts_with("plain__"))
        .iter()
        .fold((0, 0), |(compares, branches), (_, clif)| {
            (
                compares + clif.matches(" icmp").count(),
                branches + clif.matches(" brif ").count(),
            )
        })
}

/// A byte is at most 255, so a set of bytes spans at most four windows of 64
/// values: a comparison that the value is in the window and one that its bit
/// is set, for each, beside the dispatch's own tests.
const BYTE_SET_COMPARES: usize = 10;
const BYTE_SET_BRANCHES: usize = 6;

#[test]
fn a_byte_guard_over_93_integers_costs_what_one_over_8_costs() {
    let few = plain_cost(&[32, 33, 35, 40, 64, 90, 100, 126]);
    let many = plain_cost(&json_plain_bytes());
    assert_eq!(few, many, "(compares, branches) of the 8-value and the 93-value guard");
    assert!(
        many.0 <= BYTE_SET_COMPARES && many.1 <= BYTE_SET_BRANCHES,
        "the 93-value guard compiles to {} compares and {} branches; a byte set is at most \
         {BYTE_SET_COMPARES} and {BYTE_SET_BRANCHES}",
        many.0,
        many.1
    );
}
