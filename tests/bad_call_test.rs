//! A call through a value that is no function, or through a function of
//! another arity, raises as Elixir's does, on every door.
//!
//! Elixir raises `BadFunctionError` and `BadArityError`; the Erlang reasons
//! behind them are `{:badfun, value}` and `{:badarity, {function, args}}`. fz
//! has no module for either exception, so a `rescue` sees the `ErlangError`
//! that holds the reason, and a `catch :error` sees the reason itself, as
//! Elixir's does. Each value here arrives in a message, a value the compiler
//! knows nothing of, so the call is made through the value itself.

#[path = "support/every_door.rs"]
mod every_door;
use every_door::on_every_door;

const CALLS: &str = r#"
defmodule M do
  @spec take(term(), (term(), map() -> iodata())) :: iodata()
  def take(x, _f) when is_binary(x), do: x
  def take(_x, f), do: f.(1, %{})

  @spec go(term()) :: iodata()
  def go(x), do: take(x, fn a -> [a] end)
end

def arrive(value) do
  send(self(), value)
  receive do
    message -> message
  end
end

def tail_one(f, a), do: f.(a)
def tail_two(f, a, b), do: f.(a, b)

def one(f, a) do
  result = f.(a)
  {:answered, result}
end

def two(f, a, b) do
  result = f.(a, b)
  {:answered, result}
end

def rescued(call) do
  try do
    {:returned, call.()}
  rescue
    error -> {:rescued, error}
  end
end

def caught(call) do
  try do
    {:returned, call.()}
  catch
    :error, {:badfun, value} -> {:badfun, value}
    :error, {:badarity, {function, args}} -> {:badarity, is_function(function), args}
  end
end

def spawned(value) do
  try do
    {pid, ref} = spawn_monitor(value)
    receive do
      {:DOWN, ^ref, :process, ^pid, reason} -> {:spawned, reason}
    end
  rescue
    _error -> :refused
  end
end

def choose(1), do: fn a -> {:one, a} end
def choose(_), do: fn a, b -> {:two, a, b} end

def call_chosen(n) do
  f = choose(n)
  f.(:x)
end

def arity_error(n) do
  try do
    {:returned, call_chosen(n)}
  rescue
    error ->
      %ErlangError{original: {:badarity, {_function, args}}} = error
      {:rescued_badarity, args}
  end
end
"#;

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Run `main_body` after `CALLS` on every door, and require each door to exit
/// cleanly with exactly `expected` on stdout.
fn prints(main_body: &str, expected: &[&str]) {
    let program = format!("{CALLS}\ndef main() do\n{main_body}\n  IO.inspect(:continued)\nend\n");
    let expected = expected.iter().map(|line| format!("{line}\n")).collect::<String>() + ":continued\n";
    for (door, out) in on_every_door(&program, None) {
        assert_eq!(
            (out.status.code(), text(&out.stdout)),
            (Some(0), expected.clone()),
            "{door}: stderr {}",
            text(&out.stderr)
        );
    }
}

/// A number that arrived by message is called: `{:badfun, 12}`, rescued, and
/// the program carries on, whether the call is the function's last act or not.
#[test]
fn calling_a_number_that_arrived_in_a_message_raises_badfun_and_the_program_carries_on() {
    prints(
        r#"
  IO.inspect(rescued(fn -> tail_one(arrive(12), "12") end))
  IO.inspect(rescued(fn -> one(arrive(12), "12") end))
  IO.inspect(caught(fn -> tail_one(arrive(1.5), 1) end))
  IO.inspect(caught(fn -> one(arrive(1.5), 1) end))"#,
        &[
            "{:rescued, %ErlangError{original: {:badfun, 12}, reason: nil}}",
            "{:rescued, %ErlangError{original: {:badfun, 12}, reason: nil}}",
            "{:badfun, 1.5}",
            "{:badfun, 1.5}",
        ],
    );
}

/// An atom that arrived by message is called.
#[test]
fn calling_an_atom_that_arrived_in_a_message_raises_badfun_and_the_program_carries_on() {
    prints(
        r#"
  IO.inspect(rescued(fn -> tail_one(arrive(:bad), 1) end))
  IO.inspect(rescued(fn -> one(arrive(:bad), 1) end))
  IO.inspect(caught(fn -> tail_two(arrive(:bad), 1, 2) end))
  IO.inspect(caught(fn -> two(arrive(nil), 1, 2) end))
  IO.inspect(caught(fn -> tail_one(arrive([1]), 1) end))
  IO.inspect(caught(fn -> one(arrive({:a, 1}), 1) end))"#,
        &[
            "{:rescued, %ErlangError{original: {:badfun, :bad}, reason: nil}}",
            "{:rescued, %ErlangError{original: {:badfun, :bad}, reason: nil}}",
            "{:badfun, :bad}",
            "{:badfun, nil}",
            "{:badfun, [1]}",
            "{:badfun, {:a, 1}}",
        ],
    );
}

/// A function that arrived by message is called with more or fewer arguments
/// than it takes: `{:badarity, {function, args}}` holds the arguments in order.
#[test]
fn calling_a_function_that_arrived_in_a_message_with_another_number_of_arguments_raises_badarity_with_the_arguments() {
    prints(
        r#"
  IO.inspect(caught(fn -> tail_two(arrive(fn a -> a end), 1, 2) end))
  IO.inspect(caught(fn -> two(arrive(fn a -> a end), :x, "y") end))
  IO.inspect(caught(fn -> tail_one(arrive(fn a, b -> {a, b} end), :only) end))
  IO.inspect(caught(fn -> one(arrive(fn a, b -> {a, b} end), [:only]) end))
  IO.inspect(caught(fn -> one(arrive(fn -> :none end), 1.5) end))
  {:rescued, %ErlangError{original: {:badarity, {_function, args}}}} =
    rescued(fn -> tail_two(arrive(fn a -> a end), 1, 2) end)
  IO.inspect(args)
  IO.inspect(caught(fn -> tail_one(arrive(fn a -> a end), :fine) end))
  IO.inspect(caught(fn -> two(arrive(fn a, b -> {a, b} end), 1, 2) end))"#,
        &[
            "{:badarity, true, [1, 2]}",
            "{:badarity, true, [:x, \"y\"]}",
            "{:badarity, true, [:only]}",
            "{:badarity, true, [[:only]]}",
            "{:badarity, true, [1.5]}",
            "[1, 2]",
            "{:returned, :fine}",
            "{:returned, {:answered, {1, 2}}}",
        ],
    );
}

/// `Enum.map` of a list that arrived by message with an atom for its function
/// calls the atom for each element: the raise is the atom's.
#[test]
fn mapping_a_list_that_arrived_in_a_message_with_an_atom_raises_badfun_for_the_atom() {
    prints(
        r#"
  IO.inspect(rescued(fn -> Enum.map(arrive([1, 2]), :bad) end))
  IO.inspect(caught(fn -> Enum.map(arrive([1, 2]), :bad) end))
  IO.inspect(caught(fn -> Enum.map(arrive([1, 2]), fn a, b -> {a, b} end) end))"#,
        &[
            "{:rescued, %ErlangError{original: {:badfun, :bad}, reason: nil}}",
            "{:badfun, :bad}",
            "{:badarity, true, [1]}",
        ],
    );
}

/// A value the compiler has typed as a number, and a function it has typed as
/// taking one argument that is called with two, raise too: they are rescued
/// where they were once a fault of the compiler or of the process.
#[test]
fn a_call_the_compiler_can_see_is_wrong_raises_instead_of_faulting() {
    prints(
        r#"
  f = elem({:a, 1}, 1)
  IO.inspect(caught(fn -> f.("12") end))
  IO.inspect(caught(fn -> M.go(:b) end))
  IO.inspect(caught(fn -> M.go("a") end))"#,
        &["{:badfun, 1}", "{:badarity, true, [1, %{}]}", "{:returned, \"a\"}"],
    );
}

/// A bad call that nothing rescues ends the process as any uncaught error
/// does: the error line on stderr and exit status 1, never a fault. The line
/// is the one `:erlang.error/1` of the same reason prints.
#[test]
fn an_uncaught_bad_call_ends_the_process_as_an_uncaught_error_does() {
    let cases = [
        (
            "a number",
            "tail_one(arrive(12), 1)",
            "** (ErlangError) Erlang error: {:badfun, 12}",
            "",
        ),
        (
            "an atom",
            "one(arrive(:bad), 1)",
            "** (ErlangError) Erlang error: {:badfun, :bad}",
            "",
        ),
        (
            "too many arguments",
            "tail_two(arrive(fn a -> a end), 1, 2)",
            "** (ErlangError) Erlang error: {:badarity, {#fn<",
            "/1>, [1, 2]}}",
        ),
    ];
    for (what, call, begins, ends) in cases {
        let program = format!("{CALLS}\ndef main() do\n  IO.inspect(:before)\n  {call}\n  IO.inspect(:after)\nend\n");
        for (door, out) in on_every_door(&program, None) {
            let stderr = text(&out.stderr);
            assert_eq!(
                (out.status.code(), text(&out.stdout)),
                (Some(1), ":before\n".to_string()),
                "{what} on {door}: stderr {stderr}"
            );
            assert!(
                stderr
                    .lines()
                    .any(|line| line.starts_with(begins) && line.ends_with(ends)),
                "{what} on {door}: expected `{begins}...{ends}` in stderr {stderr}"
            );
        }
    }
}

/// A value that is one of two functions, of one parameter and of two, chosen
/// while the program runs, is called with one argument: the call names a
/// target, yet the other function is no target of it, and the call raises
/// `{:badarity, ...}` where it is that one.
#[test]
fn calling_one_of_two_functions_of_different_arities_raises_badarity_for_the_one_that_does_not_fit() {
    prints(
        r#"
  IO.inspect(arity_error(arrive(1)))
  IO.inspect(arity_error(arrive(2)))"#,
        &["{:returned, {:one, :x}}", "{:rescued_badarity, [:x]}"],
    );
}

/// A function value reaches the runtime without a compiled call when a process
/// is spawned from it. A function of no arguments that arrived in a message
/// runs and ends normally; a value that is no function, or a function that
/// takes an argument, is refused by the caller with an error it can rescue,
/// and nothing is started. (Elixir refuses with `ArgumentError`; fz's refusal
/// is the spawn function's own parameter check, the same on every door.)
#[test]
fn spawning_a_value_that_arrived_in_a_message_runs_a_function_of_no_arguments_and_refuses_the_rest() {
    prints(
        r#"
  IO.inspect(spawned(arrive(fn -> :ok end)))
  IO.inspect(spawned(arrive(5)))
  IO.inspect(spawned(arrive(:bad)))
  IO.inspect(spawned(arrive(fn x -> x end)))"#,
        &["{:spawned, :normal}", ":refused", ":refused", ":refused"],
    );
}

/// Asking a value that arrived in a message whether it is a function of some
/// arity answers a boolean for every kind of value, as Elixir does, and calls
/// nothing.
#[test]
fn asking_a_value_that_arrived_in_a_message_for_its_function_arity_answers_a_boolean() {
    prints(
        r#"
  IO.inspect(is_function(arrive(5), 1))
  IO.inspect(is_function(arrive(:a), 0))
  IO.inspect(is_function(arrive(fn x -> x end), 1))
  IO.inspect(is_function(arrive(fn x -> x end), 2))"#,
        &["false", "false", "true", "false"],
    );
}
