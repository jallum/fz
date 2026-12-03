use super::super::body_test_support::read_var_as;
use super::*;

/// What `checked_callee` answers for a callee held as `held` under `check`:
/// the compile error's message, or `None` when lowering went on.
fn refusal(
    check: CalleeCheck,
    held: impl FnOnce(&mut cranelift_frontend::FunctionBuilder<'_>) -> CodegenValue,
) -> Option<String> {
    let mut answer = None;
    read_var_as(held, |body, env| {
        let lowered = checked_callee(body, env, &Var(0), &[], check);
        answer = lowered.err().map(|error| error.message);
    });
    answer
}

fn a_number(b: &mut cranelift_frontend::FunctionBuilder<'_>) -> CodegenValue {
    CodegenValue::RawInt(b.ins().iconst(types::I64, 7))
}

fn an_atom(b: &mut cranelift_frontend::FunctionBuilder<'_>) -> CodegenValue {
    CodegenValue::RawAtom(b.ins().iconst(types::I64, 3))
}

/// The type proved the callee a closure of the call's arity, and the callee
/// is held as a number or an atom. The two authorities contradict each other,
/// so lowering stops with a compile error instead of emitting a call through
/// the number.
#[test]
fn a_callee_proven_to_be_a_closure_but_held_as_no_function_is_a_compile_error() {
    for held in [a_number, an_atom] {
        let message = refusal(CalleeCheck::Proven, held).expect("lowering refuses");
        assert_eq!(
            message,
            "a call checked as Proven holds its callee as a value that is no function"
        );
    }
}

/// A callee known to be a function whose arity alone is tested is refused the
/// same way when it is held as no function.
#[test]
fn a_callee_known_to_be_a_function_but_held_as_no_function_is_a_compile_error() {
    for held in [a_number, an_atom] {
        let message = refusal(CalleeCheck::Arity, held).expect("lowering refuses");
        assert_eq!(
            message,
            "a call checked as Arity holds its callee as a value that is no function"
        );
    }
}

/// A callee nothing is known of may be held as no function: that is the
/// raise, which is not a compile error.
#[test]
fn a_callee_nothing_is_known_of_held_as_no_function_lowers_to_the_raise() {
    assert_eq!(refusal(CalleeCheck::KindAndArity, a_number), None);
}
