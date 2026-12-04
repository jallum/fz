//! The 64-bit Arm target.
//!
//! The hardware ignores the top byte of an address (Top Byte Ignore), bits
//! 63..56. A ref word's literal bit (57) and kind (58..61) both lie inside it,
//! so a ref word is dereferenced as it is.

use super::{Aarch64, CodeTarget};
use crate::fz_ir::ExternTy;
use crate::ir_codegen::CodegenError;
use cranelift_codegen::ir::{self, types};
use cranelift_frontend::FunctionBuilder;
use target_lexicon::{OperatingSystem, Triple};

/// The integer registers AArch64 passes arguments in: x0 through x7.
const INTEGER_ARGUMENT_REGISTERS: usize = 8;

impl CodeTarget for Aarch64 {
    const TUPLE_LANE_BUDGET: usize = INTEGER_ARGUMENT_REGISTERS;

    /// Elsewhere a function that only computes, or that ends in a tail call, is
    /// its own instructions.
    const FRAME_RECORD_IN_EVERY_FUNCTION: bool = false;

    fn access_pointer(_b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        ref_word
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
