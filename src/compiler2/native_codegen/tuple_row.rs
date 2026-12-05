//! The tuple primitives, computed in place.
//!
//! A struct's first word holds its field count, a tuple's arity
//! (`StructShape::header_word`), and a named struct is told by its named bit. With
//! the arity a field's raw word and its kind
//! byte lie at fixed distances from the object's start (`SlotLayout`), so:
//!
//! - `fz_tuple_size` is the arity itself (-1 for any other value);
//! - `fz_tuple_elem` loads the field's word and its kind byte and answers
//!   them as the stored value they are, `nil` outside the tuple;
//! - `fz_tuple_put` copies the tuple with `fz_struct_copy` and stores the
//!   value's word and kind byte in place, `nil` outside the tuple.
//!
//! All three are total over what they are handed, as the runtime functions
//! are, so the rows test the value's kind and the index before they read.

use super::clif::{access_pointer, kind_field, word_at};
use super::recipe::Emitted;
use super::struct_field::{FieldAt, KindsAt, header_count, load_stored};
use super::*;
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::{AnyValueRef, NIL_ATOM_ID, STRUCT_HEADER_NAMED_MASK, SlotLayout, ValueKind};
use fz_runtime::ir_runtime::fz_struct_copy;
use fz_runtime::reuse_site::ReuseKind;

/// The arity of the tuple `word` names, or -1 when it names anything else.
/// A struct's header holds its field count, and its named bit tells a named
/// struct, which is no tuple.
fn arity_of(b: &mut FunctionBuilder<'_>, word: ir::Value) -> ir::Value {
    let [read, done] = std::array::from_fn(|_| b.create_block());
    b.append_block_param(done, types::I64);
    let kind = kind_field(b, word);
    let is_struct = b
        .ins()
        .icmp_imm_s(IntCC::Equal, kind, i64::from(ValueKind::STRUCT.tag()));
    let not_a_tuple = b.ins().iconst(types::I64, -1);
    b.ins()
        .brif(is_struct, read, &[], done, &[BlockArg::Value(not_a_tuple)]);

    b.switch_to_block(read);
    b.seal_block(read);
    let address = access_pointer(b, word);
    let header = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
    let fields = header_count(b, header);
    let named = b.ins().band_imm_u(header, STRUCT_HEADER_NAMED_MASK as i64);
    let arity = b.ins().select(named, not_a_tuple, fields);
    b.ins().jump(done, &[BlockArg::Value(arity)]);

    b.switch_to_block(done);
    b.seal_block(done);
    b.block_params(done)[0]
}

/// Whether `index` lies inside a tuple of `arity` fields; false for the -1 of
/// a value that is no tuple.
fn in_tuple(b: &mut FunctionBuilder<'_>, index: ir::Value, arity: ir::Value) -> ir::Value {
    let not_negative = b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, index, 0);
    let below = b.ins().icmp(IntCC::SignedLessThan, index, arity);
    b.ins().band(not_negative, below)
}

/// `fz_tuple_size(process, word)`.
pub(super) fn emit_tuple_size<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    args: &[ir::Value],
) -> Emitted {
    let &[_process, word] = args else {
        panic!("`fz_tuple_size` takes 2 arguments, got {}", args.len());
    };
    Emitted::Value(arity_of(body.b, word))
}

/// `fz_tuple_elem(process, word, index)`, answered as the field's stored
/// word and kind.
pub(super) fn emit_tuple_elem<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    args: &[ir::Value],
) -> Emitted {
    let &[_process, word, index] = args else {
        panic!("`fz_tuple_elem` takes 3 arguments, got {}", args.len());
    };
    let read = body.b.create_block();
    let done = body.b.create_block();
    body.b.append_block_param(done, types::I64);
    body.b.append_block_param(done, types::I64);
    let arity = arity_of(body.b, word);
    let b = &mut *body.b;
    let inside = in_tuple(b, index, arity);
    let nil = b.ins().iconst(types::I64, i64::from(NIL_ATOM_ID));
    let atom = b.ins().iconst(types::I64, i64::from(ValueKind::ATOM.tag()));
    b.ins()
        .brif(inside, read, &[], done, &[BlockArg::Value(nil), BlockArg::Value(atom)]);

    b.switch_to_block(read);
    b.seal_block(read);
    let [raw, kind] = load_stored(b, word, KindsAt::After(arity), FieldAt::Run(index));
    b.ins().jump(done, &[BlockArg::Value(raw), BlockArg::Value(kind)]);

    b.switch_to_block(done);
    b.seal_block(done);
    let &[word, kind] = b.block_params(done) else {
        unreachable!("the join takes two parameters")
    };
    Emitted::Stored { word, kind }
}

/// `fz_tuple_put(process, word, index, value_word, value_kind)`: the tuple's
/// copy with the field replaced, placed by `fz_struct_copy`, and the stored
/// value written into it in place. The value is shared as any stored value
/// is, since the copy and its holder now both hold it.
pub(super) fn emit_tuple_put<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    args: &[ir::Value],
) -> ir::Value {
    let &[process, word, index, value_word, value_kind] = args else {
        panic!("`fz_tuple_put` takes 5 arguments, got {}", args.len());
    };
    let copy = body.b.create_block();
    let done = body.b.create_block();
    body.b.append_block_param(done, types::I64);
    let arity = arity_of(body.b, word);
    let inside = in_tuple(body.b, index, arity);
    let nil = body
        .b
        .ins()
        .iconst(types::I64, AnyValueRef::atom(NIL_ATOM_ID).raw_word() as i64);
    body.b.ins().brif(inside, copy, &[], done, &[BlockArg::Value(nil)]);

    body.b.switch_to_block(copy);
    body.b.seal_block(copy);
    let fields = body.b.ins().ireduce(types::I32, arity);
    let counters = body.reuse_site(ReuseKind::Tuple);
    body.count_reuse(counters.misses);
    let copied = runtime_call1!(body, fz_struct_copy, [process, word, fields]);
    body.share(CodegenValue::Stored {
        word: value_word,
        kind: value_kind,
    });
    let flags = MemFlagsData::trusted();
    let address = access_pointer(body.b, copied);
    let slots = body.b.ins().iadd_imm_u(address, SlotLayout::slot_offset(0) as i64);
    let field = word_at(body.b, slots, index);
    body.b.ins().store(flags, value_word, field, 0);
    let kinds = word_at(body.b, slots, arity);
    let kind_at = body.b.ins().iadd(kinds, index);
    let kind_byte = body.b.ins().ireduce(types::I8, value_kind);
    body.b.ins().store(flags, kind_byte, kind_at, 0);
    body.b.ins().jump(done, &[BlockArg::Value(copied)]);

    body.b.switch_to_block(done);
    body.b.seal_block(done);
    body.b.block_params(done)[0]
}

#[cfg(test)]
#[path = "tuple_row_test.rs"]
pub(super) mod tuple_row_test;
