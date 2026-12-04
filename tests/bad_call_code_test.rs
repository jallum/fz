//! What a call through a value emits. A call the compiler names the callee of
//! is a direct call and carries no test. A call through a value it knows
//! nothing of, one that arrived in a message, tests that the value is a
//! function taking as many arguments as the call passes before it reads the
//! value's code address, and raises when it is not. The kind is read off the
//! word the value is held as, so no reference is asked of the runtime for a
//! value that may be a number.

#[path = "support/clif.rs"]
mod clif;
mod support;
use clif::{dump_of, functions};

const KNOWN: &str = r#"def twice(f, a), do: f.(f.(a))
IO.inspect(twice(fn x -> x + 1 end, 1))
"#;

const UNKNOWN: &str = r#"def arrive(value) do
  send(self(), value)
  receive do
    message -> message
  end
end

def unknown(f, a), do: f.(a)

IO.inspect(unknown(arrive(fn x -> x end), 1))
"#;

const CHOSEN: &str = r#"def arrive(value) do
  send(self(), value)
  receive do
    message -> message
  end
end

def choose(1), do: fn a -> {:one, a} end
def choose(_), do: __SECOND__

def call_chosen(n) do
  f = choose(n)
  f.(:x)
end

IO.inspect(call_chosen(arrive(1)))
"#;

fn chosen(second: &str) -> String {
    CHOSEN.replace("__SECOND__", second)
}

/// The closure's code is called directly, so there is neither a test of the
/// callee nor a raise: the call costs what it did before calls were tested.
#[test]
fn a_call_of_a_closure_the_compiler_names_carries_no_test_and_no_raise() {
    let dump = dump_of("bad_call_known", KNOWN, "3");
    for (name, clif) in functions(&dump, |name| name.starts_with("twice__e")) {
        assert!(
            !clif.contains("= fz_raise_bad_call"),
            "{name} can raise a bad call:\n{clif}"
        );
        assert!(!clif.contains("uload32"), "{name} reads a callee's header:\n{clif}");
    }
}

/// The value's kind (a closure's is 4) is tested, then its arity (the header's bits from 20) is read
/// and compared with the count of arguments, and a failure of either calls the
/// raise. Nothing on the path asks the runtime for a reference to the value.
#[test]
fn a_call_of_a_value_the_compiler_knows_nothing_of_tests_its_kind_and_its_arity() {
    let dump = dump_of("bad_call_unknown", UNKNOWN, "1");
    for (name, clif) in functions(&dump, |name| name.starts_with("unknown__e")) {
        for wanted in ["iconst.i64 4", "iconst.i64 20", "= fz_raise_bad_call"] {
            assert!(clif.contains(wanted), "{name} lacks `{wanted}`:\n{clif}");
        }
        assert!(
            clif.contains("uload32 notrap aligned") || clif.contains("uload32.i64 notrap aligned"),
            "{name} lacks an aligned arity load:\n{clif}"
        );
        assert!(
            !clif.contains("= fz_refuse_number_ref"),
            "{name} asks the runtime for the reference of a value it tested the kind of:\n{clif}"
        );
    }
}

/// A callee that is one of two closures of the call's arity is called through
/// its own word, since no one function is the target, and nothing is tested:
/// the type proves what the test would ask.
#[test]
fn a_call_of_a_value_that_is_one_of_two_closures_of_its_arity_carries_no_test() {
    let program = chosen("fn a -> {:two, a} end");
    let dump = dump_of("bad_call_proven_seam", &program, "{:one, :x}");
    for (name, clif) in functions(&dump, |name| name.starts_with("call_chosen__e")) {
        assert!(
            clif.contains("return_call_indirect"),
            "{name} calls through the value:\n{clif}"
        );
        assert!(
            !clif.contains("= fz_raise_bad_call"),
            "{name} can raise a bad call:\n{clif}"
        );
        assert!(!clif.contains("uload32"), "{name} reads a callee's header:\n{clif}");
    }
}

/// A callee that is a function of one arity or of another is known to be a
/// function, so only its arity is tested.
#[test]
fn a_call_of_a_value_known_to_be_a_function_of_unproven_arity_tests_the_arity_alone() {
    let program = chosen("fn a, b -> {:two, a, b} end");
    let dump = dump_of("bad_call_arity_only", &program, "{:one, :x}");
    for (name, clif) in functions(&dump, |name| name.starts_with("call_chosen__e")) {
        for wanted in ["uload32 notrap aligned", "= iconst.i64 20\n", "= fz_raise_bad_call"] {
            assert!(clif.contains(wanted), "{name} lacks `{wanted}`:\n{clif}");
        }
        assert!(
            !clif.contains("= iconst.i64 4\n"),
            "{name} tests the kind of a value the type says is a function:\n{clif}"
        );
    }
}
