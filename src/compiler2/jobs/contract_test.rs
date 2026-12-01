use super::{checked_return, extern_param_wire, extern_return_wire, number_safe_wire, worded_failure};
use crate::ast::TypeExprBody;
use crate::compiler2::Types;
use crate::dispatch_matrix::pattern::LastResort;
use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};

fn failure() -> LastResort {
    LastResort::declared("Elixir.ArithmeticError".to_string(), "bad argument", None)
}

#[test]
fn a_declared_failure_checks_an_integer_or_a_float_result_of_a_c_extern() {
    for lane in [ExternTy::I64, ExternTy::F64] {
        assert_eq!(
            checked_return(ExternReturn::Scalar(lane), ExternAbi::C, failure()),
            Ok(ExternReturn::Checked(lane, failure()))
        );
    }
}

#[test]
fn a_declared_failure_needs_the_c_abi_because_only_a_c_function_returns_the_pair() {
    let refusal = checked_return(ExternReturn::Scalar(ExternTy::I64), ExternAbi::Fz, failure())
        .expect_err("an fz-ABI extern has no value-and-flag pair to return");
    assert!(refusal.starts_with("`raises:` needs the `C` ABI"), "{refusal}");
}

#[test]
fn a_declared_failure_refuses_every_result_that_is_not_an_integer_or_a_float() {
    for wire in [
        ExternReturn::Scalar(ExternTy::Bool),
        ExternReturn::Scalar(ExternTy::I32),
        ExternReturn::Scalar(ExternTy::Any),
        ExternReturn::Scalar(ExternTy::Binary),
    ] {
        let refusal = checked_return(wire.clone(), ExternAbi::C, failure())
            .expect_err("only an integer or a float can be the value of a checked return");
        assert!(refusal.contains("declared `integer` or `float`"), "{wire:?}: {refusal}");
    }
}

#[test]
fn an_unworded_failure_is_an_fz_extern_that_never_returns() {
    assert_eq!(
        worded_failure(&ExternReturn::Scalar(ExternTy::Never), ExternAbi::Fz),
        Ok(())
    );
}

#[test]
fn an_unworded_failure_refuses_a_c_extern_because_only_the_runtime_words_a_message() {
    let refusal = worded_failure(&ExternReturn::Scalar(ExternTy::Never), ExternAbi::C)
        .expect_err("a C extern declares its message");
    assert!(refusal.contains("needs the `fz` ABI"), "{refusal}");
}

#[test]
fn an_unworded_failure_refuses_a_result_because_a_returning_extern_leaves_its_caller_to_unwind() {
    for wire in [ExternReturn::Scalar(ExternTy::Any), ExternReturn::Scalar(ExternTy::I64)] {
        let refusal = worded_failure(&wire, ExternAbi::Fz).expect_err("only a `none` extern never returns");
        assert!(refusal.contains("declared `none`"), "{wire:?}: {refusal}");
    }
}

#[test]
fn a_one_word_reference_wire_is_refused_for_a_type_that_admits_a_number() {
    let mut types = Types::new();
    let integer = types.int();
    let atom = types.atom();
    let integer_or_atom = types.union(integer, atom);
    let float = types.float();
    let float_or_atom = types.union(float, atom);
    let any = types.any();
    for ty in [integer_or_atom, float_or_atom, any] {
        let refusal = number_safe_wire(&mut types, &ty, ExternTy::Any, || "parameter 2".to_string())
            .expect_err("an `any` wire is one reference word, which cannot carry a number");
        assert!(refusal.starts_with("parameter 2 is declared `"), "{refusal}");
        assert!(refusal.contains("declare it `stored_value`"), "{refusal}");
    }
}

#[test]
fn a_one_word_reference_wire_is_kept_for_a_type_that_admits_no_number() {
    let mut types = Types::new();
    let atom = types.atom();
    assert_eq!(
        number_safe_wire(&mut types, &atom, ExternTy::Any, || "the result".to_string()),
        Ok(ExternTy::Any)
    );
}

#[test]
fn a_stored_value_wire_carries_a_number_so_it_is_kept_for_any_type() {
    let mut types = Types::new();
    let any = types.any();
    assert_eq!(
        number_safe_wire(&mut types, &any, ExternTy::StoredValue, || "parameter 1".to_string()),
        Ok(ExternTy::StoredValue)
    );
}

#[test]
fn an_any_result_is_refused_for_either_abi_since_its_one_word_wire_cannot_carry_a_number() {
    let mut types = Types::new();
    let any = types.any();
    for abi in [ExternAbi::C, ExternAbi::Fz] {
        let refusal = extern_return_wire(&mut types, &TypeExprBody(Vec::new()), &any, &Default::default(), abi)
            .expect_err("an `any` result is one reference word, which cannot carry a number");
        assert!(refusal.starts_with("the result is declared `"), "{abi:?}: {refusal}");
        assert!(refusal.contains("declare it `stored_value`"), "{abi:?}: {refusal}");
    }
}

#[test]
fn an_any_parameter_is_refused_for_either_abi_naming_its_position() {
    let mut types = Types::new();
    let any = types.any();
    for abi in [ExternAbi::C, ExternAbi::Fz] {
        let refusal = extern_param_wire(&mut types, 1, &TypeExprBody(Vec::new()), &any, &Default::default(), abi)
            .expect_err("an `any` parameter is one reference word, which cannot carry a number");
        assert!(refusal.starts_with("parameter 2 is declared `"), "{abi:?}: {refusal}");
    }
}
