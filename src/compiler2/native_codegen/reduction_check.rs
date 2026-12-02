//! The reduction a loop back edge spends, and the test that ends the quantum.

use super::*;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use fz_runtime::process_abi::PROCESS_REDUCTIONS_REMAINING_OFFSET;

/// The sign bit of the 32-bit count: set once the quantum's last reduction is
/// spent, because a quantum starts one below its grant.
const SIGN_BIT: i64 = 1 << 31;

/// What a back edge leaves behind: the count it wrote, and a value that is
/// non-zero when that count says the quantum is spent.
pub(super) struct SpentReduction {
    pub(super) count: ir::Value,
    pub(super) quantum_is_spent: ir::Value,
}

/// Take one from the process's reduction count and write it back.
pub(super) fn spend_one_reduction<M: cranelift_module::Module>(body: &mut CodegenFn<'_, '_, M>) -> SpentReduction {
    let process = body.process_arg();
    let flags = MemFlagsData::trusted();
    let before = body
        .b
        .ins()
        .load(types::I32, flags, process, PROCESS_REDUCTIONS_REMAINING_OFFSET);
    let one = body.b.ins().iconst(types::I32, 1);
    let count = body.b.ins().isub(before, one);
    body.b
        .ins()
        .store(flags, count, process, PROCESS_REDUCTIONS_REMAINING_OFFSET);
    let quantum_is_spent = body.b.ins().band_imm_u(count, SIGN_BIT);
    SpentReduction {
        count,
        quantum_is_spent,
    }
}

#[cfg(test)]
#[path = "reduction_check_test.rs"]
mod reduction_check_test;
