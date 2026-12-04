//! The 64-bit x86 target.
//!
//! The hardware faults on a non-canonical address, so a ref word is reduced to
//! its address before it is dereferenced.

use super::{CodeTarget, X86_64};
use crate::compiler2::native_codegen::{ExternLane, address_value};
use crate::fz_ir::ExternTy;
use crate::ir_codegen::CodegenError;
use cranelift_codegen::ir::{self, types};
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

    fn access_pointer(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value {
        address_value(b, ref_word)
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
