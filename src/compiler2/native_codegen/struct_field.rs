//! A struct or tuple field read where the read stands.
//!
//! A struct of `n` fields keeps field `i`'s word at `SlotLayout::slot_offset(i)`
//! and its kind byte at `SlotLayout::of(n).kind_offset(i)`, so a field is at
//! most two loads once the field count is known. The count is a fact of the
//! schema: a named struct's comes from its declaration, a tuple's from its
//! arity, which the type proves or the header holds (`struct_header_word`).
//!
//! What the read answers is the lane the field's type travels in: a raw word
//! for a type of one scalar kind, the stored word and kind for a type that
//! admits a number beside another kind, and otherwise the ref word. A ref to
//! an integer, float or reference names its slot, as the runtime's
//! `read_struct_field_ref` answers it; every other kind is its word under its
//! kind.

use super::clif::{address_field, payload_field, word_at};
use super::list_cell::{ref_at_slot, stored_parts_of_ref};
use super::runtime_call::runtime_call1;
use super::value::heap_ref_of_stored;
use super::*;
use crate::compiler2::Ty;
use crate::fast_hash::HashMap;
use crate::fz_ir::Var;
use crate::types::{Types, ValueLane};
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::{
    AnyValueRefPacking, STRUCT_HEADER_ASK_SCHEMA, STRUCT_HEADER_FIELD_BITS, STRUCT_HEADER_KEY_COUNT_SHIFT, SlotLayout,
    ValueKind,
};
use fz_runtime::ir_runtime::fz_struct_get_field_ref;

/// How many fields the struct being read has, as far as compiling knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FieldCount {
    /// The schema, or the type, names the count.
    Known(usize),
    /// A tuple whose arity only its header holds.
    TupleHeader,
}

/// Where field `index` is: a number the schema fixes, or a run-time word.
#[derive(Clone, Copy, Debug)]
pub(super) enum FieldAt {
    Const(usize),
    Run(ir::Value),
}

fn needs_kind(lane: ValueLane) -> bool {
    matches!(lane, ValueLane::Stored | ValueLane::Word | ValueLane::Reference)
}

/// The lane of the field a variable of type `dest` is bound to.
pub(super) fn lane_of<T: Types<Ty = Ty>>(t: &mut T, value_types: &HashMap<Var, Ty>, dest: Var) -> ValueLane {
    let any = t.any();
    let ty = value_types.get(&dest).copied().unwrap_or(any);
    t.value_lane(&ty)
}

/// Read field `index` of the struct `object_ref` names, in `lane`.
pub(super) fn read<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    object_ref: ir::Value,
    count: FieldCount,
    index: usize,
    lane: ValueLane,
) -> LowerOut {
    let count = match (count, needs_kind(lane)) {
        (FieldCount::TupleHeader, true) => count,
        (FieldCount::TupleHeader, false) => FieldCount::Known(0),
        (known, _) => known,
    };
    match count {
        FieldCount::Known(fields) => {
            let field = load(body.b, object_ref, KindsAt::Fixed(fields), FieldAt::Const(index), lane);
            answer(body.b, object_ref, index, lane, field)
        }
        FieldCount::TupleHeader => read_by_header(body, object_ref, index, lane),
    }
}

/// Where a struct's kind bytes are.
#[derive(Clone, Copy)]
pub(super) enum KindsAt {
    Fixed(usize),
    After(ir::Value),
}

/// The field's word, and its kind byte when the lane needs it.
struct Loaded {
    word: ir::Value,
    kind: Option<ir::Value>,
}

fn load(b: &mut FunctionBuilder<'_>, object_ref: ir::Value, kinds: KindsAt, at: FieldAt, lane: ValueLane) -> Loaded {
    let flags = MemFlagsData::trusted();
    let object = address_field(b, object_ref);
    let word_ty = if lane == ValueLane::Float {
        types::F64
    } else {
        types::I64
    };
    let (word_base, word_offset) = match at {
        FieldAt::Const(index) => (object, SlotLayout::slot_offset(index)),
        FieldAt::Run(index) => (word_at(b, object, index), SlotLayout::slot_offset(0)),
    };
    let word = b.ins().load(word_ty, flags, word_base, word_offset as i32);
    let kind = needs_kind(lane).then(|| {
        let (base, offset) = match kinds {
            KindsAt::Fixed(fields) => (object, SlotLayout::of(fields).kind_offset(0)),
            KindsAt::After(arity) => (word_at(b, object, arity), SlotLayout::slot_offset(0)),
        };
        let (base, offset) = match at {
            FieldAt::Const(index) => (base, offset + index),
            FieldAt::Run(index) => (b.ins().iadd(base, index), offset),
        };
        b.ins().uload8(types::I64, flags, base, offset as i32)
    });
    Loaded { word, kind }
}

fn answer(
    b: &mut FunctionBuilder<'_>,
    object_ref: ir::Value,
    index: usize,
    lane: ValueLane,
    field: Loaded,
) -> LowerOut {
    let Loaded { word, kind } = field;
    match lane {
        ValueLane::Float => LowerOut::RawF64(word),
        ValueLane::Int => LowerOut::RawI64(word),
        ValueLane::Atom => LowerOut::Strict(CodegenValue::RawAtom(word)),
        ValueLane::List => {
            let list = u64::from(ValueKind::LIST.tag()) << AnyValueRefPacking::current().tag_shift();
            LowerOut::ValueRefWord(b.ins().bor_imm_u(word, list as i64))
        }
        ValueLane::Stored => LowerOut::Strict(CodegenValue::Stored {
            word,
            kind: kind.expect("a stored lane reads the kind"),
        }),
        ValueLane::Word => {
            LowerOut::ValueRefWord(heap_ref_of_stored(b, word, kind.expect("a word lane reads the kind")))
        }
        ValueLane::Reference => {
            let payload = payload_field(b, object_ref);
            let slot = b.ins().iadd_imm_u(payload, SlotLayout::slot_offset(index) as i64);
            LowerOut::ValueRefWord(ref_at_slot(
                b,
                slot,
                word,
                kind.expect("a reference lane reads the kind"),
            ))
        }
        ValueLane::Destination => unreachable!("no struct holds a destination"),
    }
}

/// The count field of a struct header, which is the arity of a tuple: the
/// bits above it shifted out and the bits below it shifted away, which the
/// target does in one bit-field extract.
pub(super) fn header_count(b: &mut FunctionBuilder<'_>, header: ir::Value) -> ir::Value {
    let field_at_top = b.ins().ishl_imm_u(header, i64::from(HEADER_BITS_ABOVE_COUNT));
    b.ins().ushr_imm_u(field_at_top, i64::from(HEADER_COUNT_RIGHT_SHIFT))
}

const HEADER_COUNT_RIGHT_SHIFT: u32 = u64::BITS - STRUCT_HEADER_FIELD_BITS;
const HEADER_BITS_ABOVE_COUNT: u32 = HEADER_COUNT_RIGHT_SHIFT - STRUCT_HEADER_KEY_COUNT_SHIFT;

/// The header count of the struct `object_ref` names, decoded once per block:
/// a second field of the same object in the block reuses the first's.
fn decoded_count<M: cranelift_module::Module>(body: &mut CodegenFn<'_, '_, M>, object_ref: ir::Value) -> ir::Value {
    let block = body.b.current_block().expect("a field read has a current block");
    if let Some(&count) = body.cache.header_counts.get(&(block, object_ref)) {
        return count;
    }
    let object = address_field(body.b, object_ref);
    let header = body.b.ins().load(types::I64, MemFlagsData::trusted(), object, 0);
    let count = header_count(body.b, header);
    body.cache.header_counts.insert((block, object_ref), count);
    count
}

/// A tuple whose arity its type does not name: the header's count field
/// holds it, unless the arity is too large for the field, when the runtime
/// reads the field in a cold block.
fn read_by_header<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    object_ref: ir::Value,
    index: usize,
    lane: ValueLane,
) -> LowerOut {
    let [inline, cold, done] = std::array::from_fn(|_| body.b.create_block());
    let stored = lane == ValueLane::Stored;
    body.b.append_block_param(done, types::I64);
    if stored {
        body.b.append_block_param(done, types::I64);
    }
    let arity = decoded_count(body, object_ref);
    let asks_schema = body
        .b
        .ins()
        .icmp_imm_u(IntCC::Equal, arity, STRUCT_HEADER_ASK_SCHEMA as i64);
    body.b.ins().brif(asks_schema, cold, &[], inline, &[]);

    body.b.switch_to_block(inline);
    body.b.seal_block(inline);
    let field = load(body.b, object_ref, KindsAt::After(arity), FieldAt::Const(index), lane);
    let out = answer(body.b, object_ref, index, lane, field);
    let args = lane_args(out);
    body.b.ins().jump(done, &args);

    body.b.switch_to_block(cold);
    body.b.seal_block(cold);
    body.b.set_cold_block(cold);
    let offset = body.b.ins().iconst(types::I32, (index * 8) as i64);
    let process = body.process_arg();
    let found = runtime_call1!(body, fz_struct_get_field_ref, [process, object_ref, offset]);
    let args: Vec<BlockArg> = if stored {
        let first_decoding_block = body.b.func.dfg.num_blocks();
        let parts = stored_parts_of_ref(body.b, found);
        for block in first_decoding_block..body.b.func.dfg.num_blocks() {
            body.b.set_cold_block(ir::Block::from_u32(block as u32));
        }
        parts.map(BlockArg::Value).to_vec()
    } else {
        vec![BlockArg::Value(found)]
    };
    body.b.ins().jump(done, &args);

    body.b.switch_to_block(done);
    body.b.seal_block(done);
    let block_header_count = (done, object_ref);
    body.cache.header_counts.insert(block_header_count, arity);
    let params = body.b.block_params(done);
    if stored {
        LowerOut::Strict(CodegenValue::Stored {
            word: params[0],
            kind: params[1],
        })
    } else {
        LowerOut::ValueRefWord(params[0])
    }
}

fn lane_args(out: LowerOut) -> Vec<BlockArg> {
    match out {
        LowerOut::Strict(CodegenValue::Stored { word, kind }) => vec![BlockArg::Value(word), BlockArg::Value(kind)],
        LowerOut::ValueRefWord(word) => vec![BlockArg::Value(word)],
        _ => unreachable!("a header read answers a stored value or a ref word"),
    }
}

/// The stored word and kind of a field of a struct whose kind bytes lie at
/// `kinds`, at a fixed or a run-time index.
pub(super) fn load_stored(
    b: &mut FunctionBuilder<'_>,
    object_ref: ir::Value,
    kinds: KindsAt,
    at: FieldAt,
) -> [ir::Value; 2] {
    let Loaded { word, kind } = load(b, object_ref, kinds, at, ValueLane::Stored);
    [word, kind.expect("a stored read loads the kind")]
}

#[cfg(test)]
#[path = "struct_field_test.rs"]
mod struct_field_test;
