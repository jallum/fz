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
    prints_after(CALLS, main_body, expected);
}

/// Run `main_body` after `prelude` on every door, and require each door to
/// exit cleanly with exactly `expected` on stdout.
fn prints_after(prelude: &str, main_body: &str, expected: &[&str]) {
    let program = format!("{prelude}\ndef main() do\n{main_body}\n  IO.inspect(:continued)\nend\n");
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
/// where they were once a fault of the compiler or of the process. `M.take/2`
/// has no callback contract, so the test reaches the invocation itself.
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

/// A function the compiler can see no call of its own arity for is called with
/// another number of arguments. The program is its own: each shape below is
/// the whole of what the compiler knows about the function it calls.
const WRONG_ARITY: &str = r#"
defmodule W do
  @spec made() :: (integer, integer -> integer)
  def made(), do: fn x, y -> x + y end

  @spec made_over(integer) :: (integer, integer -> integer)
  def made_over(y), do: fn x, z -> x + z + y end

  def add(a, b), do: a + b

  def apply_to_one(f, x), do: f.(x)
end

def refused(call) do
  try do
    {:returned, call.()}
  catch
    :error, {:badarity, {function, args}} -> {:refused, args, function}
  end
end
"#;

/// A function literal of one parameter is called with two, in the body that
/// made it: the raise names the arguments, and the function is still the
/// function it was.
#[test]
fn calling_a_function_literal_with_another_number_of_arguments_raises_badarity_and_the_function_still_works() {
    prints_after(
        WRONG_ARITY,
        r#"
  f = fn a -> {:got, a} end
  {:refused, args, function} = refused(fn -> f.(1, 2) end)
  IO.inspect({args, function.(:real)})
  g = fn a -> {:got, a} end
  try do
    g.(3, 4)
  catch
    :error, {:badarity, {h, args}} -> IO.inspect({args, h.(:real)})
  end"#,
        &["{[1, 2], {:got, :real}}", "{[3, 4], {:got, :real}}"],
    );
}

/// A function that a specified producer returns is called with too few
/// arguments, with a function of the declared arity in hand afterwards.
#[test]
fn calling_a_function_a_specified_producer_returned_with_too_few_arguments_raises_badarity() {
    prints_after(
        WRONG_ARITY,
        r#"
  f = W.made()
  {:refused, args, function} = refused(fn -> f.(1) end)
  IO.inspect({args, function.(1, 2)})"#,
        &["{[1], 3}"],
    );
}

/// A function that closes over a value is called with too few arguments.
#[test]
fn calling_a_capturing_function_with_too_few_arguments_raises_badarity_and_the_function_still_works() {
    prints_after(
        WRONG_ARITY,
        r#"
  f = W.made_over(3)
  {:refused, args, function} = refused(fn -> f.(1) end)
  IO.inspect({args, function.(1, 2)})
  try do
    f.(5)
  catch
    :error, {:badarity, {g, args}} -> IO.inspect({args, g.(5, 5)})
  end"#,
        &["{[1], 6}", "{[5], 13}"],
    );
}

/// A captured named function is called with too few arguments.
#[test]
fn calling_a_captured_named_function_with_too_few_arguments_raises_badarity() {
    prints_after(
        WRONG_ARITY,
        r#"
  f = &W.add/2
  {:refused, args, function} = refused(fn -> f.(1) end)
  IO.inspect({args, function.(1, 2)})"#,
        &["{[1], 3}"],
    );
}

/// A function held in a tuple is called with the wrong number of arguments.
#[test]
fn calling_a_function_taken_from_a_tuple_with_another_number_of_arguments_raises_badarity() {
    prints_after(
        WRONG_ARITY,
        r#"
  t = {fn a -> a + 1 end, 5}
  {:refused, args, function} = refused(fn -> elem(t, 0).(1, 2) end)
  IO.inspect({args, function.(1)})"#,
        &["{[1, 2], 2}"],
    );
}

/// A higher-order function nothing declares a spec for calls its argument with
/// one argument, and the argument takes two.
#[test]
fn a_higher_order_function_with_no_spec_calling_its_argument_with_too_few_arguments_raises_badarity() {
    prints_after(
        WRONG_ARITY,
        r#"
  {:refused, args, function} = refused(fn -> W.apply_to_one(fn a, b -> a + b end, 1) end)
  IO.inspect({args, function.(1, 2)})"#,
        &["{[1], 3}"],
    );
}

/// `Enum.map` calls a function of two parameters with each element.
#[test]
fn mapping_with_a_function_of_two_parameters_raises_badarity_for_the_first_element() {
    prints_after(
        WRONG_ARITY,
        r#"
  {:refused, args, function} = refused(fn -> Enum.map([1, 2], fn a, b -> a + b end) end)
  IO.inspect({args, function.(1, 2)})"#,
        &["{[1], 3}"],
    );
}

/// The raise a call of the wrong arity makes is an error `rescue` takes, with
/// the term Elixir's `BadArityError` stands for inside it.
#[test]
fn rescuing_a_call_of_the_wrong_arity_yields_an_error_holding_the_badarity_term() {
    prints_after(
        WRONG_ARITY,
        r#"
  f = fn a -> a end
  try do
    f.(1, 2)
  rescue
    error ->
      %ErlangError{original: {:badarity, {function, args}}} = error
      IO.inspect({args, function.(9)})
  end"#,
        &["{[1, 2], 9}"],
    );
}

/// A function that is called with its own number of arguments on one path and
/// another on a path guarded by `is_function` keeps working: no call of the
/// wrong arity is made.
#[test]
fn a_function_called_at_its_arity_only_where_is_function_says_so_still_answers() {
    prints_after(
        r#"
defmodule G do
  def ap(f, x) do
    if is_function(f, 1), do: f.(x), else: f.(x, 1)
  end
end
"#,
        "  IO.inspect(G.ap(fn a -> a + 1 end, 1))",
        &["2"],
    );
}

/// Run `call` in `main` after `prelude`, where nothing rescues it, and
/// require every door to print what came before it, report the error Elixir's
/// uncaught `BadArityError` reports and exit with status 1.
fn ends_the_process_as_an_uncaught_error_does(prelude: &str, call: &str) {
    let program = format!("{prelude}\ndef main() do\n  IO.inspect(:before)\n  {call}\n  IO.inspect(:after)\nend\n");
    for (door, out) in on_every_door(&program, None) {
        let stderr = text(&out.stderr);
        assert_eq!(
            (out.status.code(), text(&out.stdout)),
            (Some(1), ":before\n".to_string()),
            "{door}: stderr {stderr}"
        );
        assert!(
            stderr
                .lines()
                .any(|line| line.starts_with("** (ErlangError) Erlang error: {:badarity, {")),
            "{door}: expected the badarity report in stderr {stderr}"
        );
    }
}

/// An uncaught call of a function literal with the wrong number of arguments.
#[test]
fn an_uncaught_call_of_a_function_literal_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does() {
    ends_the_process_as_an_uncaught_error_does(WRONG_ARITY, "f = fn a -> a end\n  f.(1, 2)");
}

/// An uncaught call of a specified producer's function with too few arguments.
#[test]
fn an_uncaught_call_of_a_specified_producers_function_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does()
{
    ends_the_process_as_an_uncaught_error_does(WRONG_ARITY, "f = W.made()\n  f.(1)");
}

/// An uncaught call of a captured named function with too few arguments.
#[test]
fn an_uncaught_call_of_a_captured_function_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does() {
    ends_the_process_as_an_uncaught_error_does(WRONG_ARITY, "f = &W.add/2\n  f.(1)");
}

/// An uncaught call, through a function with no spec, of a function of another
/// arity.
#[test]
fn an_uncaught_call_through_an_unspecified_higher_order_function_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does()
 {
    ends_the_process_as_an_uncaught_error_does(
        "defmodule W do\n  def apply_to_one(f, x), do: f.(x)\nend",
        "W.apply_to_one(fn a, b -> a + b end, 1)",
    );
}

/// An uncaught call of a function taken from a tuple with too many arguments.
#[test]
fn an_uncaught_call_of_a_function_from_a_tuple_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does() {
    ends_the_process_as_an_uncaught_error_does("", "t = {fn a -> a end, 5}\n  elem(t, 0).(1, 2)");
}

/// An uncaught `Enum.map` with a function of two parameters.
#[test]
fn an_uncaught_map_with_a_function_of_two_parameters_ends_the_process_as_an_uncaught_error_does() {
    ends_the_process_as_an_uncaught_error_does("", "Enum.map([1, 2], fn a, b -> a + b end)");
}

/// An uncaught call of a function that closes over a value, with too few
/// arguments.
#[test]
fn an_uncaught_call_of_a_capturing_function_with_the_wrong_arity_ends_the_process_as_an_uncaught_error_does() {
    ends_the_process_as_an_uncaught_error_does(WRONG_ARITY, "f = W.made_over(3)\n  f.(1)");
}
