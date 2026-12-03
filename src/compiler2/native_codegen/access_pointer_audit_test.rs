use super::*;
use crate::compiler2::native_codegen::{access_pointer, address_value};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MemFlagsData, Signature, UserFuncName, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::FunctionBuilderContext;

/// The function that `build` writes, given a ref word, and the audit's findings.
fn audited(build: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value)) -> Vec<String> {
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.push(ir::AbiParam::new(types::I64));
    signature.returns.push(ir::AbiParam::new(types::I64));
    let mut func = ir::Function::with_name_signature(UserFuncName::default(), signature);
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let word = b.block_params(entry)[0];
    build(&mut b, word);
    misuses(b.func)
}

/// A pointer exists to be read or written through, with an offset or a
/// run-time index added, in the block that made it or one it was passed to.
#[test]
fn a_pointer_that_is_only_dereferenced_is_not_a_misuse() {
    let found = audited(|b, word| {
        let flags = MemFlagsData::trusted();
        let pointer = access_pointer(b, word);
        let slot = b.ins().iadd_imm_s(pointer, 16);
        let value = b.ins().load(types::I64, flags, slot, 8);
        b.ins().store(flags, value, pointer, 0);
        let next = b.create_block();
        let received = b.append_block_param(next, types::I64);
        b.ins().jump(next, &[BlockArg::Value(pointer)]);
        b.switch_to_block(next);
        b.seal_block(next);
        let byte = b.ins().uload8(types::I64, flags, received, 0);
        b.ins().return_(&[byte]);
    });
    assert!(found.is_empty(), "{found:?}");
}

/// The audit sees the pointers: a function that makes one and compares it is
/// reported, so a clean answer above is not an audit that looks at nothing.
#[test]
fn a_pointer_that_is_compared_is_a_misuse() {
    let found = audited(|b, word| {
        let pointer = access_pointer(b, word);
        let is_null = b.ins().icmp_imm_s(IntCC::Equal, pointer, 0);
        let widened = b.ins().uextend(types::I64, is_null);
        b.ins().return_(&[widened]);
    });
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("icmp"), "{found:?}");
}

#[test]
fn a_pointer_that_is_stored_as_a_value_is_a_misuse() {
    let found = audited(|b, word| {
        let pointer = access_pointer(b, word);
        let other = access_pointer(b, word);
        b.ins().store(MemFlagsData::trusted(), pointer, other, 0);
        b.ins().return_(&[word]);
    });
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("store"), "{found:?}");
}

#[test]
fn a_pointer_that_is_returned_is_a_misuse() {
    let found = audited(|b, word| {
        let pointer = access_pointer(b, word);
        b.ins().return_(&[pointer]);
    });
    assert_eq!(found.len(), 1, "{found:?}");
}

/// An offset added to a pointer, and a block parameter that receives it, are
/// the pointer: the compare that follows them is a misuse.
#[test]
fn a_pointer_compared_after_an_add_and_a_block_is_a_misuse() {
    let found = audited(|b, word| {
        let pointer = access_pointer(b, word);
        let moved = b.ins().iadd_imm_s(pointer, 8);
        let next = b.create_block();
        let received = b.append_block_param(next, types::I64);
        b.ins().jump(next, &[BlockArg::Value(moved)]);
        b.switch_to_block(next);
        b.seal_block(next);
        let is_null = b.ins().icmp_imm_s(IntCC::Equal, received, 0);
        let widened = b.ins().uextend(types::I64, is_null);
        b.ins().return_(&[widened]);
    });
    assert_eq!(found.len(), 1, "{found:?}");
}

/// An address read as a number is free to be compared, stored and returned.
#[test]
fn an_address_value_may_be_used_as_a_number() {
    let found = audited(|b, word| {
        let address = address_value(b, word);
        let is_null = b.ins().icmp_imm_s(IntCC::Equal, address, 0);
        let widened = b.ins().uextend(types::I64, is_null);
        b.ins().store(MemFlagsData::trusted(), address, address, 0);
        b.ins().return_(&[widened]);
    });
    assert!(found.is_empty(), "{found:?}");
}
