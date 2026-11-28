//! The field emitters of a bitstring match.
//!
//! A match carries the reader as a bit position, an integer, so "does the next
//! field fit" and "where does it end" are arithmetic on it. The native lowering
//! of a clause's bitstring region (the `BitField*` prims) and the receive
//! matcher both ask these emitters, so a field is bounds-checked and read by one
//! set of instructions wherever it is matched. The interpreter answers the same
//! questions with the runtime's `bs_field_end`; `bit_match_test.rs` proves the
//! emitters equal it.
//!
//! A `utf8` field is the one whose width the binary's bytes decide, so the
//! runtime answers where it ends (`field_end`). An integer that is not a whole
//! number of bytes, or does not start where the text says, is read by the
//! runtime too (`read_int`).

use super::runtime_call::{RuntimeCaller, runtime_call, runtime_call1};
use crate::ast::{BitType, Endian};
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::ir_runtime::{fz_bs_field_end, fz_bs_field_spec, fz_bs_read_int_ref};

/// What a field's size is where the code runs.
#[derive(Clone, Copy, Debug)]
pub(crate) enum SizeOperand {
    /// Known when the code is emitted.
    Literal(u32),
    /// The low 32 bits of an integer the program holds, widened to 64 bits.
    Runtime(ir::Value),
}

impl SizeOperand {
    fn widened(self, b: &mut FunctionBuilder<'_>) -> ir::Value {
        match self {
            Self::Literal(n) => b.ins().iconst(types::I64, i64::from(n)),
            Self::Runtime(size) => size,
        }
    }
}

/// One field of a bitstring pattern, with its size as an operand.
#[derive(Clone, Copy, Debug)]
pub(crate) struct OperandField {
    pub ty: BitType,
    pub size: Option<SizeOperand>,
    pub endian: Endian,
    pub signed: bool,
    pub unit: Option<u32>,
    /// The last field of the pattern: an unsized `binary` or `bits` reads to the
    /// end of the binary.
    pub is_last: bool,
}

impl OperandField {
    fn unit(&self) -> u32 {
        self.unit.unwrap_or(self.ty.default_unit())
    }

    /// The packed spec the runtime's field functions take, and the field's size
    /// as they take it: 0 when the field names none.
    fn runtime_operands(&self, b: &mut FunctionBuilder<'_>) -> (ir::Value, ir::Value) {
        let size_value = match self.size {
            Some(size) => {
                let wide = size.widened(b);
                b.ins().ireduce(types::I32, wide)
            }
            None => b.ins().iconst(types::I32, 0),
        };
        let spec = fz_bs_field_spec(
            self.ty.tag(),
            self.size.is_some() as u32,
            self.unit(),
            self.endian.tag(),
            self.signed as u32,
            self.is_last as u32,
        );
        (b.ins().iconst(types::I64, spec as i64), size_value)
    }
}

/// How far a match field reaches from where it starts.
pub(crate) enum MatchExtent {
    /// A fixed number of bits: `size * unit`.
    Bits(ir::Value),
    /// To the end of the binary: the last, unsized `binary` or `bits` field.
    Rest,
    /// No extent: an unsized `binary` or `bits` field that is not the last.
    Never,
    /// A `utf8` field: its bytes say how wide it is, so only the runtime that
    /// reads them can say where it ends (`field_end`).
    Bytes,
    /// A `utf16` or `utf32` field, which the runtime refuses when it reads.
    Unsupported,
}

pub(crate) fn match_field_extent(b: &mut FunctionBuilder<'_>, field: &OperandField) -> MatchExtent {
    let unit = i64::from(field.unit());
    let sized = |b: &mut FunctionBuilder<'_>, default_size: i64| {
        MatchExtent::Bits(match field.size {
            None => b.ins().iconst(types::I64, default_size * unit),
            Some(SizeOperand::Literal(n)) => b.ins().iconst(types::I64, i64::from(n) * unit),
            Some(SizeOperand::Runtime(size)) => b.ins().imul_imm_s(size, unit),
        })
    };
    match field.ty {
        BitType::Integer => sized(b, 8),
        BitType::Float => sized(b, 64),
        BitType::Binary | BitType::Bits => match (field.size, field.is_last) {
            (Some(_), _) => sized(b, 0),
            (None, true) => MatchExtent::Rest,
            (None, false) => MatchExtent::Never,
        },
        BitType::Utf8 => MatchExtent::Bytes,
        BitType::Utf16 | BitType::Utf32 => MatchExtent::Unsupported,
    }
}

/// Whether `field` fits where it starts at bit `pos` of a binary `bit_len` bits
/// long, as an `I8` condition. A `bit_len` of -1, which a value that is not a
/// binary has, fits no sized field. `field` is not a `utf8` field: its fit is
/// where `field_end` says it ends.
pub(crate) fn field_fits(
    b: &mut FunctionBuilder<'_>,
    pos: ir::Value,
    bit_len: ir::Value,
    field: &OperandField,
) -> ir::Value {
    match match_field_extent(b, field) {
        MatchExtent::Never => b.ins().iconst(types::I8, 0),
        MatchExtent::Rest if field.ty == BitType::Binary => {
            let rest = b.ins().isub(bit_len, pos);
            let negative_or_partial = b.ins().band_imm_u(rest, i64::MIN | 7);
            b.ins().icmp_imm_s(IntCC::Equal, negative_or_partial, 0)
        }
        MatchExtent::Rest | MatchExtent::Unsupported => b.ins().iconst(types::I8, 1),
        MatchExtent::Bytes => panic!("a utf8 field's fit is `field_end`'s answer"),
        MatchExtent::Bits(total) => {
            let end = b.ins().iadd(pos, total);
            let within = b.ins().icmp(IntCC::SignedLessThanOrEqual, end, bit_len);
            let width_ok = match field.ty {
                BitType::Integer => Some(b.ins().icmp_imm_s(IntCC::UnsignedLessThanOrEqual, total, 64)),
                BitType::Float => {
                    let is_32 = b.ins().icmp_imm_s(IntCC::Equal, total, 32);
                    let is_64 = b.ins().icmp_imm_s(IntCC::Equal, total, 64);
                    Some(b.ins().bor(is_32, is_64))
                }
                _ => None,
            };
            match width_ok {
                Some(width_ok) => b.ins().band(width_ok, within),
                None => within,
            }
        }
    }
}

/// The position after the sized `field` that starts at `pos`.
pub(crate) fn field_next(b: &mut FunctionBuilder<'_>, pos: ir::Value, field: &OperandField) -> ir::Value {
    let MatchExtent::Bits(total) = match_field_extent(b, field) else {
        panic!("the end of a field with no size is the end of the binary, or the runtime's to say");
    };
    b.ins().iadd(pos, total)
}

/// Where `field` ends when it starts at bit `pos` of `source_ref`, or -1 when
/// the binary does not hold it: the runtime's `bs_field_end`.
pub(crate) fn field_end(
    body: &mut impl RuntimeCaller,
    source_ref: ir::Value,
    pos: ir::Value,
    field: &OperandField,
) -> ir::Value {
    let (spec, size) = body.with_builder(|b| field.runtime_operands(b));
    runtime_call1!(body, fz_bs_field_end, [spec, size, pos, source_ref])
}

/// The integer `field` holds at bit `pos` of `source_ref`, which the caller has
/// seen fit: the runtime's reader.
pub(crate) fn read_int(
    body: &mut impl RuntimeCaller,
    source_ref: ir::Value,
    pos: ir::Value,
    field: &OperandField,
) -> ir::Value {
    let (spec, size) = body.with_builder(|b| field.runtime_operands(b));
    runtime_call1!(body, fz_bs_read_int_ref, [source_ref, pos, spec, size])
}

/// How many bits the `binary` or `bits` `field` that fits at `pos` spans, of a
/// binary `source_bits` long.
pub(crate) fn window_bits(
    b: &mut FunctionBuilder<'_>,
    source_bits: ir::Value,
    pos: ir::Value,
    field: &OperandField,
) -> ir::Value {
    match match_field_extent(b, field) {
        MatchExtent::Bits(bits) => bits,
        MatchExtent::Rest => b.ins().isub(source_bits, pos),
        MatchExtent::Never | MatchExtent::Bytes | MatchExtent::Unsupported => {
            panic!("a binary field with no extent is never read")
        }
    }
}

/// A whole-byte integer field at a runtime bit position, loaded from the
/// binary's bytes at `base`. On a byte boundary the field is the `bytes` bytes
/// there; off it, the field sits inside the `bytes + 1` bytes that cover it,
/// shifted down past the bits before it. The field is known to fit, so both
/// loads stay inside the binary.
pub(crate) fn int_read_at_bit(b: &mut FunctionBuilder<'_>, base: ir::Value, pos: ir::Value, bytes: u8) -> ir::Value {
    let byte_pos = b.ins().ushr_imm_u(pos, 3);
    let address = b.ins().iadd(base, byte_pos);
    let bit_in_byte = b.ins().band_imm_u(pos, 7);
    let on_boundary = b.ins().icmp_imm_s(IntCC::Equal, bit_in_byte, 0);
    let aligned_b = b.create_block();
    let straddling_b = b.create_block();
    let join_b = b.create_block();
    b.append_block_param(join_b, types::I64);
    b.ins().brif(on_boundary, aligned_b, &[], straddling_b, &[]);

    b.switch_to_block(aligned_b);
    b.seal_block(aligned_b);
    let aligned = big_endian_load(b, address, 0, bytes);
    b.ins().jump(join_b, &[BlockArg::Value(aligned)]);

    b.switch_to_block(straddling_b);
    b.seal_block(straddling_b);
    let covering = big_endian_load(b, address, 0, bytes + 1);
    let eight = b.ins().iconst(types::I64, 8);
    let drop_bits = b.ins().isub(eight, bit_in_byte);
    let shifted = b.ins().ushr(covering, drop_bits);
    let mask = (1_u64 << (u32::from(bytes) * 8)) - 1;
    let straddling = b.ins().band_imm_u(shifted, mask as i64);
    b.ins().jump(join_b, &[BlockArg::Value(straddling)]);

    b.switch_to_block(join_b);
    b.seal_block(join_b);
    b.block_params(join_b)[0]
}

/// The big-endian integer of `bytes` bytes at `base + offset`, read in loads of
/// four, two and one bytes, most significant first.
pub(crate) fn big_endian_load(b: &mut FunctionBuilder<'_>, base: ir::Value, byte_offset: u32, bytes: u8) -> ir::Value {
    let mut value = b.ins().iconst(types::I64, 0);
    let mut at = byte_offset as i32;
    let mut remaining = bytes;
    while remaining > 0 {
        let chunk: u8 = match remaining {
            4.. => 4,
            2..=3 => 2,
            _ => 1,
        };
        let ty = match chunk {
            4 => types::I32,
            2 => types::I16,
            _ => types::I8,
        };
        let loaded = b.ins().load(ty, MemFlagsData::new(), base, at);
        let ordered = if chunk > 1 { b.ins().bswap(loaded) } else { loaded };
        let widened = b.ins().uextend(types::I64, ordered);
        let shifted = b.ins().ishl_imm_u(value, i64::from(chunk) * 8);
        value = b.ins().bor(shifted, widened);
        at += i32::from(chunk);
        remaining -= chunk;
    }
    value
}

#[cfg(test)]
#[path = "bit_match_test.rs"]
mod bit_match_test;
