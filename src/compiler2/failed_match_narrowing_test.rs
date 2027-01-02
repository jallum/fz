//! A value that fails a match is not what the match asks for, as Elixir's
//! type checker reads it: a `with` clause's `else` sees the value that failed
//! `p <- e` as `e`'s type less `p`'s when `p` says exactly which values
//! match, and as `e`'s type when it does not. A guard on `p` is part of what
//! `p` asks: the value it refuses reaches `else`. Each test passes a caller's
//! union through a `with` into helpers and reads the rows the helpers are
//! keyed at, which is where the proof shows.

use super::drive_harness::{Drive, Settled};

/// `result/1` returns `{:ok, int} | {:error, :e} | :none` and `fallback/1`
/// `{:ok, int} | :bad`.
fn settled() -> Settled {
    Drive::source(
        "failed_match.fz",
        r#"defmodule Main do
  def result(0), do: {:ok, 1}
  def result(1), do: {:error, :e}
  def result(_), do: :none

  def fallback(0), do: {:ok, 2}
  def fallback(_), do: :bad

  def plain(x) do
    with {:ok, v} <- x do
      plain_hit(v)
    else
      other -> plain_miss(other)
    end
  end

  def literal(x) do
    with {:ok, 1} <- x do
      :one
    else
      other -> literal_miss(other)
    end
  end

  def chained(x, y) do
    with {:ok, a} <- x, {:ok, b} <- y do
      {a, b}
    else
      other -> chained_miss(other)
    end
  end

  def guarded(x) do
    with {:ok, v} when is_integer(v) <- x do
      guarded_hit(v)
    else
      other -> guarded_miss(other)
    end
  end

  def unhandled(x) do
    unhandled_result(with {:ok, v} <- x, do: [v])
  end

  def plain_hit(v), do: v
  def plain_miss(x), do: x
  def literal_miss(x), do: x
  def chained_miss(x), do: x
  def unhandled_result(x), do: x
  def guarded_hit(v), do: v
  def guarded_miss(x), do: x

  def mixed(0), do: {:ok, 1}
  def mixed(1), do: {:ok, :a}
  def mixed(_), do: :none

  def main() do
    n = length(System.argv())
    {plain(result(n)), literal(result(n)), chained(result(n), fallback(n)), unhandled(result(n)), guarded(mixed(n))}
  end
end

def main(), do: Main.main()
"#,
    )
    .settle()
}

#[test]
fn a_with_else_sees_the_failed_value_without_what_the_pattern_matches() {
    let settled = settled();
    settled.assert_keyed_only_at(&["plain_hit"], "int", "{:ok, v} binds the integer");
    settled.assert_keyed_only_at(
        &["plain_miss"],
        ":none | {:error, :e}",
        "a value of {:ok, int} | {:error, :e} | :none that fails {:ok, v} is {:error, :e} or :none",
    );
}

#[test]
fn a_with_else_keeps_every_value_a_pattern_of_one_integer_can_refuse() {
    let settled = settled();
    settled.assert_keyed_only_at(
        &["literal_miss"],
        ":none | {:error, :e} | {:ok, int}",
        "{:ok, 1} refuses {:ok, 2}, so a value that fails it may still be any {:ok, int}",
    );
}

#[test]
fn each_failed_clause_of_a_chained_with_reaches_else_without_what_its_pattern_matches() {
    let settled = settled();
    let rows = settled.rows_keyed_at("chained_miss");
    let refused = std::collections::BTreeSet::from([":none | {:error, :e}".to_string(), ":bad".to_string()]);
    assert_eq!(
        rows, refused,
        "x fails {{:ok, a}} as {{:error, :e}} | :none and y fails {{:ok, b}} as :bad; no {{:ok, _}} reaches else"
    );
}

#[test]
fn a_with_without_else_answers_the_failed_value_without_what_the_pattern_matches() {
    let settled = settled();
    let answers = std::collections::BTreeSet::from(["[int, ...]".to_string(), ":none | {:error, :e}".to_string()]);
    assert_eq!(
        settled.rows_keyed_at("unhandled_result"),
        answers,
        "the with answers [v] on a match and the value that failed {{:ok, v}} otherwise"
    );
}

#[test]
fn a_with_guard_narrows_the_hit_and_sends_what_it_refuses_to_else() {
    let settled = settled();
    settled.assert_keyed_only_at(&["guarded_hit"], "int", "is_integer(v) holds on the hit edge");
    settled.assert_keyed_only_at(
        &["guarded_miss"],
        ":none | {:ok, :a}",
        "Elixir 1.20.4 types this else as :none | ({:ok, :a or int} and not {:ok, int}): the guard refuses {:ok, :a}, the pattern :none",
    );
}
