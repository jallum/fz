//! What each processor answers for a C pair return and a variadic call, and
//! the CLIF it emits for the kind and tag of a ref word.

use super::{Aarch64, CodeTarget, X86_64};
use crate::fz_ir::ExternTy;
use cranelift_codegen::ir::{self, Function, InstBuilder, Signature, UserFuncName, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use std::str::FromStr;
use target_lexicon::Triple;

fn triple(target: &str) -> Triple {
    Triple::from_str(target).expect("valid target triple")
}

fn lanes(lanes: &[ir::Type]) -> Vec<(ir::Value, ir::Type)> {
    lanes.iter().map(|lane| (ir::Value::from_u32(0), *lane)).collect()
}

#[test]
fn x86_64_uses_each_field_natural_return_bank_on_linux_and_darwin() {
    for target in ["x86_64-unknown-linux-gnu", "x86_64-apple-darwin"] {
        let classify = |fields| X86_64::c_pair_return_types(&triple(target), fields).unwrap();
        assert_eq!(classify([ExternTy::I64, ExternTy::Bool]), [types::I64, types::I64]);
        assert_eq!(classify([ExternTy::I64, ExternTy::F64]), [types::I64, types::F64]);
        assert_eq!(classify([ExternTy::F64, ExternTy::Bool]), [types::F64, types::I64]);
        assert_eq!(classify([ExternTy::F64, ExternTy::F64]), [types::F64, types::F64]);
    }
}

#[test]
fn aarch64_only_uses_float_banks_for_a_float_hfa() {
    for target in ["aarch64-unknown-linux-gnu", "aarch64-apple-darwin"] {
        let classify = |fields| Aarch64::c_pair_return_types(&triple(target), fields).unwrap();
        assert_eq!(classify([ExternTy::F64, ExternTy::F64]), [types::F64, types::F64]);
        assert_eq!(classify([ExternTy::I64, ExternTy::F64]), [types::I64, types::I64]);
        assert_eq!(classify([ExternTy::F64, ExternTy::Bool]), [types::I64, types::I64]);
    }
}

#[test]
fn an_unverified_operating_system_is_refused_before_emitting_a_call() {
    let fields = [ExternTy::I64, ExternTy::F64];
    assert!(X86_64::c_pair_return_types(&triple("x86_64-pc-windows-msvc"), fields).is_err());
    assert!(X86_64::c_pair_return_types(&triple("x86_64-unknown-freebsd"), fields).is_err());
    assert!(Aarch64::c_pair_return_types(&triple("aarch64-pc-windows-msvc"), fields).is_err());
}

/// Apple AArch64 reads variadic arguments from the stack, so the call has
/// to consume every integer argument register before naming them. The
/// count is what is left of x0..x7 after the fixed prefix.
#[test]
fn apple_aarch64_fills_the_integer_argument_registers() {
    let triple = triple("aarch64-apple-darwin");
    assert_eq!(Aarch64::variadic_integer_padding(&triple, &lanes(&[])), 8);
    assert_eq!(Aarch64::variadic_integer_padding(&triple, &lanes(&[types::I64])), 7);
    assert_eq!(
        Aarch64::variadic_integer_padding(&triple, &lanes(&[types::I64, types::I64])),
        6
    );
}

/// A fixed float parameter rides the float bank, so it leaves the integer
/// registers untouched and the padding unchanged.
#[test]
fn a_fixed_float_parameter_does_not_consume_an_integer_register() {
    let triple = triple("aarch64-apple-darwin");
    assert_eq!(
        Aarch64::variadic_integer_padding(&triple, &lanes(&[types::F64, types::I64])),
        7
    );
}

/// A fixed prefix long enough to spill already places its tail on the
/// stack, so the variadic values follow it with nothing added.
#[test]
fn a_long_fixed_prefix_needs_no_padding() {
    let triple = triple("aarch64-apple-darwin");
    assert_eq!(Aarch64::variadic_integer_padding(&triple, &lanes(&[types::I64; 9])), 0);
}

/// Everywhere else a variadic argument is passed exactly like an ordinary
/// one, so the call is the ordinary call and nothing is added.
#[test]
fn other_targets_pass_variadic_arguments_like_ordinary_ones() {
    let one = lanes(&[types::I64]);
    assert_eq!(
        Aarch64::variadic_integer_padding(&triple("aarch64-unknown-linux-gnu"), &one),
        0
    );
    assert_eq!(
        X86_64::variadic_integer_padding(&triple("x86_64-unknown-linux-gnu"), &one),
        0
    );
    assert_eq!(
        X86_64::variadic_integer_padding(&triple("x86_64-apple-darwin"), &one),
        0
    );
}

/// The CLIF of one function of a ref word that applies `emit`.
fn clif_of(emit: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value) -> ir::Value) -> String {
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.push(ir::AbiParam::new(types::I64));
    signature.returns.push(ir::AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), signature);
    let mut context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut context);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let word = b.block_params(entry)[0];
    let answer = emit(&mut b, word);
    b.ins().return_(&[answer]);
    b.func.display().to_string()
}

fn has(clif: &str, op: &str) -> bool {
    clif.contains(&format!(" = {op} "))
}

/// On aarch64 the shift that brings the kind down discards the literal bit
/// below it: the kind is one shift. On x86-64 the bit sits above the kind, so
/// it is cleared first.
#[test]
fn the_kind_of_a_ref_word_is_read_with_the_literal_bit_dropped_where_it_sits_above() {
    let aarch64 = clif_of(Aarch64::kind_field);
    assert!(has(&aarch64, "ushr") && !has(&aarch64, "band"), "{aarch64}");
    let x86_64 = clif_of(X86_64::kind_field);
    assert!(has(&x86_64, "band") && has(&x86_64, "ushr"), "{x86_64}");
}

/// A fresh address is already below the kind bits on aarch64, whose hardware
/// ignores them; x86-64 clears the high bits first.
#[test]
fn a_fresh_address_is_cleared_before_tagging_only_on_x86_64() {
    let aarch64 = clif_of(|b, word| Aarch64::tag_fresh_address(b, word, 1 << 56));
    assert!(has(&aarch64, "bor") && !has(&aarch64, "ishl"), "{aarch64}");
    let x86_64 = clif_of(|b, word| X86_64::tag_fresh_address(b, word, 1 << 57));
    assert!(
        has(&x86_64, "ishl") && has(&x86_64, "ushr") && has(&x86_64, "bor"),
        "{x86_64}"
    );
}

/// The tuple-width budget is the same count on both processors.
#[test]
fn the_tuple_lane_budget_is_eight_on_both_processors() {
    assert_eq!(<Aarch64 as CodeTarget>::TUPLE_LANE_BUDGET, 8);
    assert_eq!(<X86_64 as CodeTarget>::TUPLE_LANE_BUDGET, 8);
}
