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
//!
//! `answer` is the one place a lane decides what a stored word and kind
//! answer: a struct field, a tuple field and a list cell's head
//! (`list_cell::read_head`) load their word and kind and answer through it,
//! each handing the reference lane the address of its own slot. A map read, the
//! tail a list ends in (`list_cell::emit_tail`) and a declared extern's
//! `stored_value` result answer through it too, with no slot, since the runtime
//! hands back the word and kind a container stores. So does a closure capture
//! (`CodegenFn::closure_capture_in_lane`), which holds a word and a kind byte
//! as a field does and has no slot to name.

use super::clif::{address_field, payload_field, word_at};
use super::list_cell::ref_at_slot;
use super::runtime_call::{RuntimeCaller, runtime_call1};
use super::value::heap_ref_of_stored;
use super::*;
use crate::compiler2::Ty;
use crate::fast_hash::HashMap;
use crate::fz_ir::Var;
use crate::types::{Types, ValueLane};
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::{
    AnyValueRefPacking, STRUCT_HEADER_ASK_SCHEMA, STRUCT_HEADER_FIELD_BITS, STRUCT_HEADER_KEY_COUNT_SHIFT,
    STRUCT_HEADER_NAMED_MASK, STRUCT_HEADER_SCHEMA_SHIFT, SlotLayout, ValueKind,
};
use fz_runtime::ir_runtime::fz_tuple_size;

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

pub(super) fn needs_kind(lane: ValueLane) -> bool {
    matches!(lane, ValueLane::Stored | ValueLane::Word | ValueLane::Reference)
}

/// The lane of the field a variable of type `dest` is bound to.
pub(super) fn lane_of<T: Types<Ty = Ty>>(t: &mut T, value_types: &HashMap<Var, Ty>, dest: Var) -> ValueLane {
    let any = t.any();
    let ty = value_types.get(&dest).copied().unwrap_or(any);
    t.value_lane(&ty)
}

/// What a body must offer to read a struct or tuple field in place: the
/// process the runtime is asked with, and the header counts it has decoded.
pub(super) trait FieldReader: RuntimeCaller {
    fn process(&mut self) -> ir::Value;
    fn header_counts(&mut self) -> &mut HashMap<(ir::Block, ir::Value), ir::Value>;
}

impl<M: cranelift_module::Module> FieldReader for CodegenFn<'_, '_, M> {
    fn process(&mut self) -> ir::Value {
        self.process_arg()
    }

    fn header_counts(&mut self) -> &mut HashMap<(ir::Block, ir::Value), ir::Value> {
        &mut self.cache.header_counts
    }
}

/// Read field `index` of the struct `object_ref` names, in `lane`. When the
/// field count is known the read takes only the address and literal bit of
/// `object_ref`, so the word a container stores for the struct serves as well
/// as its ref.
pub(super) fn read<C: FieldReader>(
    body: &mut C,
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
        FieldCount::Known(fields) => body.with_builder(|b| {
            let field = load(b, object_ref, KindsAt::Fixed(fields), FieldAt::Const(index), lane);
            answer(b, lane, field, |b| Some(slot_in_struct(b, object_ref, index)))
        }),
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
pub(super) struct Loaded {
    pub(super) word: ir::Value,
    pub(super) kind: Option<ir::Value>,
}

fn slot_in_struct(b: &mut FunctionBuilder<'_>, object_ref: ir::Value, index: usize) -> ir::Value {
    let payload = payload_field(b, object_ref);
    b.ins().iadd_imm_u(payload, SlotLayout::slot_offset(index) as i64)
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

/// What a value that arrives as a stored word and kind answers in `lane`: a
/// struct or tuple field, a list cell's head, a map read's result, the tail a
/// list ends in and a declared extern's `stored_value` all answer through here. A value in a
/// container has a slot, and the reference lane names it; a value the runtime
/// returned has none, so `slot` answers `None` and the reference lane, which
/// only the empty type travels in, carries the pair itself. `slot` runs for
/// that lane alone.
///
/// A float field is loaded as an `F64`, while a returned word is an `I64`
/// that the float lane reinterprets.
pub(super) fn answer(
    b: &mut FunctionBuilder<'_>,
    lane: ValueLane,
    field: Loaded,
    slot: impl FnOnce(&mut FunctionBuilder<'_>) -> Option<ir::Value>,
) -> LowerOut {
    let Loaded { word, kind } = field;
    match lane {
        ValueLane::Float => LowerOut::RawF64(as_float(b, word)),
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
            let kind = kind.expect("a reference lane reads the kind");
            match slot(b) {
                Some(slot) => LowerOut::ValueRefWord(ref_at_slot(b, slot, word, kind)),
                None => LowerOut::Strict(CodegenValue::Stored { word, kind }),
            }
        }
        ValueLane::Destination => unreachable!("no struct holds a destination"),
    }
}

fn as_float(b: &mut FunctionBuilder<'_>, word: ir::Value) -> ir::Value {
    if b.func.dfg.value_type(word) == types::F64 {
        word
    } else {
        b.ins().bitcast(types::F64, MemFlagsData::new(), word)
    }
}

/// The schema id in the header of the struct at the address `object` holds:
/// a ref, or the word a container stores for the struct.
pub(super) fn schema_id(b: &mut FunctionBuilder<'_>, object: ir::Value) -> ir::Value {
    let address = address_field(b, object);
    let header = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
    let schema = b.ins().ushr_imm_u(header, STRUCT_HEADER_SCHEMA_SHIFT);
    b.ins().ireduce(types::I32, schema)
}

/// Whether the header of the struct at the address `object` holds says the
/// struct is named.
pub(super) fn is_named(b: &mut FunctionBuilder<'_>, object: ir::Value) -> ir::Value {
    let address = address_field(b, object);
    let header = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
    let named = b.ins().band_imm_u(header, STRUCT_HEADER_NAMED_MASK as i64);
    b.ins().icmp_imm_s(IntCC::NotEqual, named, 0)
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
fn decoded_count<C: FieldReader>(body: &mut C, object_ref: ir::Value) -> ir::Value {
    let block = body.with_builder(|b| b.current_block().expect("a field read has a current block"));
    if let Some(&count) = body.header_counts().get(&(block, object_ref)) {
        return count;
    }
    let count = body.with_builder(|b| {
        let object = address_field(b, object_ref);
        let header = b.ins().load(types::I64, MemFlagsData::trusted(), object, 0);
        header_count(b, header)
    });
    body.header_counts().insert((block, object_ref), count);
    count
}

/// A tuple whose arity its type does not name: the header's count field
/// holds it, unless the arity is too large for the field, when the schema
/// answers it (`fz_tuple_size`) in a cold block. Either way the field is then
/// read in place: its kind byte lies after as many words as the arity counts.
fn read_by_header<C: FieldReader>(body: &mut C, object_ref: ir::Value, index: usize, lane: ValueLane) -> LowerOut {
    let stored = lane == ValueLane::Stored;
    let [inline, cold, done] = body.with_builder(|b| {
        let blocks: [ir::Block; 3] = std::array::from_fn(|_| b.create_block());
        b.append_block_param(blocks[2], types::I64);
        if stored {
            b.append_block_param(blocks[2], types::I64);
        }
        blocks
    });
    let arity = decoded_count(body, object_ref);
    body.with_builder(|b| {
        let asks_schema = b.ins().icmp_imm_u(IntCC::Equal, arity, STRUCT_HEADER_ASK_SCHEMA as i64);
        b.ins().brif(asks_schema, cold, &[], inline, &[]);
        b.switch_to_block(inline);
        b.seal_block(inline);
        let args = read_after(b, object_ref, arity, index, lane);
        b.ins().jump(done, &args);
        b.switch_to_block(cold);
        b.seal_block(cold);
        b.set_cold_block(cold);
    });
    let process = body.process();
    let schema_arity = runtime_call1!(body, fz_tuple_size, [process, object_ref]);
    body.with_builder(|b| {
        let first_answer_block = b.func.dfg.num_blocks();
        let args = read_after(b, object_ref, schema_arity, index, lane);
        for block in first_answer_block..b.func.dfg.num_blocks() {
            b.set_cold_block(ir::Block::from_u32(block as u32));
        }
        b.ins().jump(done, &args);
        b.switch_to_block(done);
        b.seal_block(done);
    });
    let done_block = body.with_builder(|b| b.current_block().expect("the join is current"));
    body.header_counts().insert((done_block, object_ref), arity);
    body.with_builder(|b| {
        let params = b.block_params(done);
        if stored {
            LowerOut::Strict(CodegenValue::Stored {
                word: params[0],
                kind: params[1],
            })
        } else {
            LowerOut::ValueRefWord(params[0])
        }
    })
}

/// The field at `index` of the struct whose kind bytes follow `arity` words,
/// as the block arguments of a join: the stored word and kind, or the ref.
fn read_after(
    b: &mut FunctionBuilder<'_>,
    object_ref: ir::Value,
    arity: ir::Value,
    index: usize,
    lane: ValueLane,
) -> Vec<BlockArg> {
    let field = load(b, object_ref, KindsAt::After(arity), FieldAt::Const(index), lane);
    match answer(b, lane, field, |b| Some(slot_in_struct(b, object_ref, index))) {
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
