//! `map_size` of a map or struct, read from the header in place.
//!
//! `fz_map_count` takes the process and the reference word of a value that is a
//! map in either layout or a struct. A published map's first word holds its
//! count: a flat map's is `MAP_FLAT_COUNT_SHIFT` up, with the bits of
//! `MAP_NOT_FLAT_MASK` clear, and a trie's root carries the total below it at
//! `MAP_TOTAL_SHIFT`, under the trie and collision bits. The instructions test
//! the kind, load that word and take the count it holds. A struct's first word
//! holds the entry count it answers as a map in a field of
//! `STRUCT_HEADER_FIELD_BITS` bits at `STRUCT_HEADER_KEY_COUNT_SHIFT`. An
//! unpublished destination answers its capacity, and a struct whose field says
//! `STRUCT_HEADER_ASK_SCHEMA` has its schema answer; both call the runtime
//! function in a cold block.
//!
//! The test of the kind is one bit: the kinds of a map and of a struct differ
//! in exactly the low bit of the kind field, and nothing else reaches a row
//! that the caller has proved holds a map or a struct. Both layouts keep their
//! count in the first word, so it is loaded before the kind is tested.

use super::clif::address_field;
use super::*;
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, types};
use fz_runtime::any_value::{
    AnyValueRefPacking, MAP_COLLISION_FLAG, MAP_DESTINATION_FLAG, MAP_FLAT_COUNT_SHIFT, MAP_NOT_FLAT_MASK,
    MAP_TOTAL_SHIFT, MAP_TRIE_FLAG, STRUCT_HEADER_ASK_SCHEMA, STRUCT_HEADER_FIELD_BITS, STRUCT_HEADER_KEY_COUNT_SHIFT,
    TAG_MAP, TAG_STRUCT,
};
use fz_runtime::ir_runtime::fz_map_count;

const _: () = assert!((TAG_MAP ^ TAG_STRUCT).is_power_of_two());

/// The bit of a reference word that is set for a struct and clear for a map.
fn struct_kind_bit() -> u64 {
    (TAG_MAP ^ TAG_STRUCT) << AnyValueRefPacking::current().tag_shift()
}

/// The entry count of the map or struct whose reference word is the second of
/// `args` (the process comes first), as `fz_map_count` answers it.
pub(crate) fn emit_map_count<B: RuntimeCaller>(body: &mut B, args: &[ir::Value]) -> ir::Value {
    let &[_process, map] = args else {
        panic!("the map count row takes 2 arguments, got {}", args.len());
    };
    let done = body.with_builder(|b| {
        let [flat_block, struct_block, published, trie, cold, done] = std::array::from_fn(|_| b.create_block());
        b.append_block_param(done, types::I64);
        let flags = MemFlagsData::trusted();

        let address = address_field(b, map);
        let header = b.ins().load(types::I64, flags, address, 0);
        let is_struct = b.ins().band_imm_u(map, struct_kind_bit() as i64);
        b.ins().brif(is_struct, struct_block, &[], flat_block, &[]);

        b.switch_to_block(struct_block);
        b.seal_block(struct_block);
        // Laid out after the join, the struct arm still ends in its one conditional branch, and
        // the trie arm falls through to the join with no jump over it.
        b.set_cold_block(struct_block);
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
        let total = b.ins().ushr_imm_u(total_bits, i64::from(MAP_TOTAL_SHIFT));
        b.ins().jump(done, &[BlockArg::Value(total)]);

        b.switch_to_block(cold);
        b.seal_block(cold);
        b.set_cold_block(cold);
        done
    });
    // The cold call reads the pinned register itself: the process the caller
    // holds would be a copy kept live across the hot path for this call alone.
    let process = body.with_builder(|b| b.ins().get_pinned_reg(types::I64));
    let call = runtime_call!(body, fz_map_count, [process, map]);
    let counted = body.sole_result(call);
    body.with_builder(|b| {
        b.ins().jump(done, &[BlockArg::Value(counted)]);
        b.switch_to_block(done);
        b.seal_block(done);
        b.block_params(done)[0]
    })
}
