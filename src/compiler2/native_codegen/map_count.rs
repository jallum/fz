//! The entry count of a map or struct, read from its header in place.
//!
//! One reader answers `fz_map_count`, which takes a value the caller has proved is
//! a map in either layout or a named struct, and the dispatch test "has a map
//! size", which takes any value: a value off that domain branches to the arm that
//! did not match, and the count rides the match edge, so the count is never made
//! to be tested. A published flat map's count is `MAP_FLAT_COUNT_SHIFT` up, with
//! the bits of `MAP_NOT_FLAT_MASK` clear, and a trie's root carries the total
//! below it at `MAP_TOTAL_SHIFT`, under the trie and collision bits. A struct's
//! first word holds the entry count it answers as a map in a field of
//! `STRUCT_HEADER_FIELD_BITS` bits at `STRUCT_HEADER_KEY_COUNT_SHIFT`, and its
//! named bit says whether it answers as a map at all. An unpublished destination
//! answers its capacity, and a struct whose field says `STRUCT_HEADER_ASK_SCHEMA`
//! has its schema answer; both call the runtime function in a cold block.
//!
//! A value of unknown type is tested for the domain once: the kinds of a map and
//! of a struct are adjacent, so one unsigned range test of the kind, made before
//! anything is dereferenced. The header word is loaded once. The map and the
//! struct differ in exactly the low bit of the kind field, so the struct arm is
//! one bit test of the kind. Both layouts keep their count in the first word, so
//! it is loaded before that bit is tested.

use super::clif::{access_pointer, kind_field, payload_field, ref_under_kind};
use super::*;
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::{
    AnyValueRefPacking, MAP_COLLISION_FLAG, MAP_DESTINATION_FLAG, MAP_FLAT_COUNT_SHIFT, MAP_NOT_FLAT_MASK,
    MAP_TOTAL_SHIFT, MAP_TRIE_FLAG, STRUCT_HEADER_ASK_SCHEMA, STRUCT_HEADER_FIELD_BITS, STRUCT_HEADER_KEY_COUNT_SHIFT,
    STRUCT_HEADER_NAMED_MASK, TAG_MAP, TAG_STRUCT,
};
use fz_runtime::ir_runtime::fz_map_count;

const _: () = assert!((TAG_MAP ^ TAG_STRUCT).is_power_of_two());
const _: () = assert!(TAG_STRUCT == TAG_MAP + 1);

/// The bit of a reference word that is set for a struct and clear for a map.
fn struct_kind_bit() -> u64 {
    (TAG_MAP ^ TAG_STRUCT) << AnyValueRefPacking::current().tag_shift()
}

/// What the reader does with a value that is neither a map nor a named struct.
#[derive(Clone, Copy)]
pub(crate) enum OffDomain {
    /// The caller has proved there is none.
    Proved,
    /// Control goes to this block, with nothing read.
    Branch(ir::Block),
}

/// The value whose entries are counted, in the form the caller holds it.
#[derive(Clone, Copy)]
enum Held {
    /// A reference word: its kind is in its tag bits.
    Ref(ir::Value),
    /// A stored pair: the kind is a lane of its own.
    Stored { word: ir::Value, kind: ir::Value },
}

impl Held {
    fn kind(self, b: &mut FunctionBuilder<'_>) -> ir::Value {
        match self {
            Self::Ref(word) => kind_field(b, word),
            Self::Stored { kind, .. } => kind,
        }
    }

    fn address(self, b: &mut FunctionBuilder<'_>) -> ir::Value {
        match self {
            Self::Ref(word) | Self::Stored { word, .. } => access_pointer(b, word),
        }
    }

    /// Nonzero for a struct and zero for a map, of a value known to be one of them.
    fn struct_bit(self, b: &mut FunctionBuilder<'_>) -> ir::Value {
        match self {
            Self::Ref(word) => b.ins().band_imm_u(word, struct_kind_bit() as i64),
            Self::Stored { kind, .. } => b.ins().band_imm_u(kind, (TAG_MAP ^ TAG_STRUCT) as i64),
        }
    }

    /// The reference word, of a value known to be a map or a struct.
    fn reference(self, b: &mut FunctionBuilder<'_>) -> ir::Value {
        match self {
            Self::Ref(word) => word,
            Self::Stored { word, kind } => {
                let payload = payload_field(b, word);
                ref_under_kind(b, payload, kind)
            }
        }
    }
}

/// The entry count of the map or struct whose reference word is the second of
/// `args` (the process comes first), as `fz_map_count` answers it.
pub(crate) fn emit_map_count<B: RuntimeCaller>(body: &mut B, args: &[ir::Value]) -> ir::Value {
    let &[_process, map] = args else {
        panic!("the map count row takes 2 arguments, got {}", args.len());
    };
    let done = body.with_builder(|b| {
        let done = b.create_block();
        b.append_block_param(done, types::I64);
        done
    });
    emit_entry_count(body, Held::Ref(map), OffDomain::Proved, done);
    body.with_builder(|b| {
        b.switch_to_block(done);
        b.seal_block(done);
        b.block_params(done)[0]
    })
}

/// The entry count of the value `value` holds, handed to `matched` as its one
/// parameter; a value that is neither a map nor a named struct goes to
/// `unmatched`. Both blocks belong to the caller, and the count is never made a
/// value of its own on the way.
pub(crate) fn emit_entry_count_branch<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    value: CodegenValue,
    matched: ir::Block,
    unmatched: ir::Block,
) {
    let held = match value {
        CodegenValue::AnyRef(word) => Held::Ref(word),
        CodegenValue::Stored { word, kind } => Held::Stored { word, kind },
        other => {
            let [word, kind] = stored_parts(body, other);
            Held::Stored { word, kind }
        }
    };
    emit_entry_count(body, held, OffDomain::Branch(unmatched), matched);
}

/// Emits the reader and leaves every path ending in a jump to `done` with the
/// count, or, off the domain, in the branch `off_domain` names.
fn emit_entry_count<B: RuntimeCaller>(body: &mut B, held: Held, off_domain: OffDomain, done: ir::Block) {
    body.with_builder(|b| {
        let [flat_block, struct_block, published, trie, cold] = std::array::from_fn(|_| b.create_block());
        let flags = MemFlagsData::trusted();
        let leave = match off_domain {
            OffDomain::Proved => None,
            OffDomain::Branch(block) => Some(block),
        };

        if let Some(leave) = leave {
            // A map's kind and a struct's are adjacent: one unsigned range test, made before
            // anything is dereferenced, since another kind's address field is not an address.
            let read = b.create_block();
            let kind = held.kind(b);
            let from_map = b.ins().iadd_imm_s(kind, -(TAG_MAP as i64));
            let in_domain = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, from_map, 1);
            b.ins().brif(in_domain, read, &[], leave, &[]);
            b.switch_to_block(read);
            b.seal_block(read);
        }

        let address = held.address(b);
        let header = b.ins().load(types::I64, flags, address, 0);
        let is_struct = held.struct_bit(b);
        b.ins().brif(is_struct, struct_block, &[], flat_block, &[]);

        b.switch_to_block(struct_block);
        b.seal_block(struct_block);
        // Laid out after the join, the struct arm still ends in its one conditional branch, and
        // the trie arm falls through to the join with no jump over it.
        b.set_cold_block(struct_block);
        if let Some(leave) = leave {
            // A struct that is not named is not a map: a tuple.
            let struct_count = b.create_block();
            let named = b.ins().band_imm_u(header, STRUCT_HEADER_NAMED_MASK as i64);
            b.ins().brif(named, struct_count, &[], leave, &[]);
            b.switch_to_block(struct_count);
            b.seal_block(struct_count);
        }
        let shifted = b.ins().ushr_imm_u(header, i64::from(STRUCT_HEADER_KEY_COUNT_SHIFT));
        let keys = b.ins().band_imm_u(shifted, STRUCT_HEADER_ASK_SCHEMA as i64);
        // The sentinel is all ones, so one more than it is the first value to set the bit above the field.
        let next = b.ins().iadd_imm_u(keys, 1);
        let asks_schema = b.ins().band_imm_u(next, 1 << STRUCT_HEADER_FIELD_BITS);
        b.ins().brif(asks_schema, cold, &[], done, &[BlockArg::Value(keys)]);

        b.switch_to_block(flat_block);
        b.seal_block(flat_block);
        let not_flat = b.ins().band_imm_u(header, MAP_NOT_FLAT_MASK as i64);
        let flat_count = b.ins().ushr_imm_u(header, MAP_FLAT_COUNT_SHIFT);
        b.ins()
            .brif(not_flat, published, &[], done, &[BlockArg::Value(flat_count)]);

        b.switch_to_block(published);
        b.seal_block(published);
        let is_destination = b.ins().band_imm_u(header, MAP_DESTINATION_FLAG as i64);
        b.ins().brif(is_destination, cold, &[], trie, &[]);

        b.switch_to_block(trie);
        b.seal_block(trie);
        let total_bits = b.ins().band_imm_u(header, !(MAP_TRIE_FLAG | MAP_COLLISION_FLAG) as i64);
        let entries = b.ins().ushr_imm_u(total_bits, i64::from(MAP_TOTAL_SHIFT));
        b.ins().jump(done, &[BlockArg::Value(entries)]);

        b.switch_to_block(cold);
        b.seal_block(cold);
        b.set_cold_block(cold);
    });
    // The cold call is the one place a count is not read in place, and it is only
    // reached by a map or struct, whatever was asked of the value before. It reads
    // the pinned register itself: the process the caller holds would be a copy kept
    // live across the hot path for this call alone.
    let process = body.with_builder(|b| b.ins().get_pinned_reg(types::I64));
    let reference = body.with_builder(|b| held.reference(b));
    let call = runtime_call!(body, fz_map_count, [process, reference]);
    let counted = body.sole_result(call);
    body.with_builder(|b| b.ins().jump(done, &[BlockArg::Value(counted)]));
}
