//! The 64-bit Arm target.
//!
//! The hardware ignores the top byte of an address (Top Byte Ignore), which
//! holds the kind and the literal bit, so a ref word is dereferenced as it is
//! and a fresh object's address is tagged as it is. The literal bit sits above
//! the kind, so the kind is the four bits at the kind's shift.

use super::{Aarch64, CodeTarget, Target, mask_to_address};
use crate::fz_ir::ExternTy;
use crate::ir_codegen::CodegenError;
use cranelift_codegen::ir::{self, InstBuilder, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::TAG_BITS;
use target_lexicon::{OperatingSystem, Triple};

/// The integer registers AArch64 passes arguments in: x0 through x7.
const INTEGER_ARGUMENT_REGISTERS: usize = 8;

impl CodeTarget for Aarch64 {
    const TUPLE_LANE_BUDGET: usize = INTEGER_ARGUMENT_REGISTERS;

    /// Elsewhere a function that only computes, or that ends in a tail call, is
    /// its own instructions.
    const FRAME_RECORD_IN_EVERY_FUNCTION: bool = false;

    /// A shift up that clears the bits above the kind, the literal bit
    /// among them, and a shift down: one bit-field extract.
    fn kind_field(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        let above = b
            .ins()
            .ishl_imm_u(ref_word, i64::from(64 - Self::TAG_SHIFT - TAG_BITS as u8));
        b.ins().ushr_imm_u(above, i64::from(64 - TAG_BITS as u8))
    }

    fn access_pointer(_b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        ref_word
    }

    fn address_value(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        mask_to_address::<Self>(b, ref_word)
    }

    fn tag_fresh_address(b: &mut FunctionBuilder<'_>, address: ir::Value, tag_word: i64) -> ir::Value {
        b.ins().bor_imm_u(address, tag_word)
    }

    /// A pair of two floats comes back in the float bank, any other pair in
    /// the integer bank.
    fn c_pair_return_types(triple: &Triple, fields: [ExternTy; 2]) -> Result<[ir::Type; 2], CodegenError> {
        match triple.operating_system {
            OperatingSystem::Linux | OperatingSystem::Darwin(_) if fields == [ExternTy::F64, ExternTy::F64] => {
                Ok([types::F64, types::F64])
            }
            OperatingSystem::Linux | OperatingSystem::Darwin(_) => Ok([types::I64, types::I64]),
            _ => Err(CodegenError::new(format!(
                "C scalar-pair returns are unsupported on target {triple}; only Linux and Darwin x86_64 SysV or AArch64 are verified"
            ))),
        }
    }

    /// Apple's platforms pass every variadic argument on the stack: the
    /// integer registers are filled so every parameter that follows is
    /// assigned to the stack. Elsewhere a variadic argument is passed like an
    /// ordinary one. A fixed float rides the float bank and fills no integer
    /// register.
    fn variadic_integer_padding(triple: &Triple, fixed: &[(ir::Value, ir::Type)]) -> usize {
        if !matches!(
            triple.operating_system,
            OperatingSystem::Darwin(_) | OperatingSystem::MacOSX(_)
        ) {
            return 0;
        }
        let integer_params = fixed.iter().filter(|(_, lane)| *lane != types::F64).count();
        INTEGER_ARGUMENT_REGISTERS.saturating_sub(integer_params)
    }
}
