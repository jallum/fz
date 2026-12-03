//! The 64-bit x86 target.
//!
//! The hardware faults on a non-canonical address, so the kind bits are
//! cleared from an address before it is tagged and the literal bit, above the
//! kind, is dropped before the kind is read.

use super::{CodeTarget, Target, X86_64, mask_to_address};
use crate::compiler2::native_codegen::ExternLane;
use crate::fz_ir::ExternTy;
use crate::ir_codegen::CodegenError;
use cranelift_codegen::ir::{self, InstBuilder, types};
use cranelift_frontend::FunctionBuilder;
use target_lexicon::{OperatingSystem, Triple};

impl CodeTarget for X86_64 {
    /// The same budget as aarch64. System V's C convention has six integer
    /// argument registers; the Tail convention's count is not asserted here.
    const TUPLE_LANE_BUDGET: usize = 8;

    /// Cranelift's x86-64 tail call is written against a saved frame pointer
    /// and asserts the setting, and that backend saves one in every function
    /// either way.
    const FRAME_RECORD_IN_EVERY_FUNCTION: bool = true;

    fn kind_field(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        let without_literal = b.ins().band_imm_u(ref_word, !(1u64 << Self::LITERAL_SHIFT) as i64);
        b.ins().ushr_imm_u(without_literal, i64::from(Self::TAG_SHIFT))
    }

    fn access_pointer(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        mask_to_address::<Self>(b, ref_word)
    }

    fn address_value(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        mask_to_address::<Self>(b, ref_word)
    }

    fn tag_fresh_address(b: &mut FunctionBuilder<'_>, address: ir::Value, tag_word: i64) -> ir::Value {
        let clear_shift = i64::from(64 - Self::TAG_SHIFT);
        let shifted = b.ins().ishl_imm_u(address, clear_shift);
        let cleared = b.ins().ushr_imm_u(shifted, clear_shift);
        b.ins().bor_imm_u(cleared, tag_word)
    }

    /// System V returns each field in its own natural bank.
    fn c_pair_return_types(triple: &Triple, fields: [ExternTy; 2]) -> Result<[ir::Type; 2], CodegenError> {
        match triple.operating_system {
            OperatingSystem::Linux | OperatingSystem::Darwin(_) => {
                Ok(fields.map(|field| field.lane().unwrap_or(types::I64)))
            }
            _ => Err(CodegenError::new(format!(
                "C scalar-pair returns are unsupported on target {triple}; only Linux and Darwin x86_64 SysV or AArch64 are verified"
            ))),
        }
    }

    /// A variadic argument is passed like an ordinary one.
    fn variadic_integer_padding(_triple: &Triple, _fixed: &[(ir::Value, ir::Type)]) -> usize {
        0
    }
}
