//! What each processor answers for a C pair return and a variadic call, and
//! the CLIF it emits for the kind and tag of a ref word.

use super::{Aarch64, CodeTarget, X86_64};
use crate::fz_ir::ExternTy;
use cranelift_codegen::ir::{self, Function, InstBuilder, Signature, UserFuncName, types};
use cranelift_codegen::isa::{self, CallConv};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, control::ControlPlane};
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

/// The CLIF function of a ref word that applies `emit`.
fn function_of(emit: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value) -> ir::Value) -> Function {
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
    func
}

/// The CLIF of one function of a ref word that applies `emit`.
fn clif_of(emit: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value) -> ir::Value) -> String {
    function_of(emit).display().to_string()
}

/// The instructions `target` compiles the function of a ref word that applies
/// `emit` to, as the optimizing compiler produces them.
fn machine_code_of(target: &str, emit: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value) -> ir::Value) -> Vec<String> {
    let mut flags = settings::builder();
    flags.set("opt_level", "speed").unwrap();
    let isa = isa::lookup(triple(target))
        .expect("a compiler for the target")
        .finish(settings::Flags::new(flags))
        .expect("an isa");
    let mut context = Context::for_function(function_of(emit));
    context.set_disasm(true);
    context
        .compile(&*isa, &mut ControlPlane::default())
        .expect("the function compiles");
    let listing = context
        .compiled_code()
        .and_then(|code| code.vcode.clone())
        .expect("a listing");
    listing
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('$') && !line.ends_with(':') && !line.starts_with('/'))
        .map(str::to_owned)
        .collect()
}

fn has(clif: &str, op: &str) -> bool {
    clif.contains(&format!(" = {op} "))
}

/// The literal bit sits above the kind on both processors, so reading the kind
/// drops it. On aarch64 the field is four bits wide at bit 56, and a shift up
/// and a shift down compile to one bit-field extract (`ubfx x0, x0, #56, #4`,
/// which the compiler lists by its encoding, `ubfm`).
#[test]
fn the_kind_of_a_ref_word_is_read_with_the_literal_bit_dropped() {
    let aarch64 = machine_code_of("aarch64-unknown-linux-gnu", Aarch64::kind_field);
    assert_eq!(
        aarch64
            .iter()
            .filter(|line| !line.starts_with("ret"))
            .collect::<Vec<_>>(),
        ["ubfm x0, x0, #56, #59"],
        "{aarch64:#?}"
    );
    let x86_64 = clif_of(X86_64::kind_field);
    assert!(has(&x86_64, "band") && has(&x86_64, "ushr"), "{x86_64}");
}

/// A processor whose hardware ignores the top byte loads through a ref word as
/// it is; one that faults on a non-canonical address loads through the address
/// alone. A number made of an address is the address alone on both.
#[test]
fn only_x86_64_clears_a_ref_word_before_reading_through_it() {
    let aarch64 = machine_code_of("aarch64-unknown-linux-gnu", Aarch64::access_pointer);
    assert_eq!(aarch64, ["ret"], "the word is the pointer");
    let x86_64 = clif_of(X86_64::access_pointer);
    assert!(has(&x86_64, "band"), "{x86_64}");
    for clif in [clif_of(Aarch64::address_value), clif_of(X86_64::address_value)] {
        assert!(has(&clif, "band"), "{clif}");
    }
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
