//! Runtime-owned `Process` layout constants for generated code.
//!
//! Keep this module narrow: compiled code may only import offsets that are
//! intentionally part of the runtime/codegen ABI.

use crate::handler_stack::{HANDLER_STACK_END_OFFSET, HANDLER_STACK_TOP_OFFSET};
use crate::process::Process;
use std::mem::offset_of;

pub const PROCESS_REDUCTIONS_REMAINING_OFFSET: i32 = offset_of!(Process, reductions_remaining) as i32;
/// `Process::unwinding`: nonzero when the process failed or a raise delivered a
/// handler, so code that called something that may raise must return.
pub const PROCESS_UNWINDING_OFFSET: i32 = offset_of!(Process, unwinding) as i32;
/// `Process::cold_answer`: where a cold entry leaves its function's answer.
pub const PROCESS_COLD_ANSWER_OFFSET: i32 = offset_of!(Process, cold_answer) as i32;

/// `Process::heap`; add a `heap::INLINE_ALLOC_LAYOUT` field offset to reach a
/// heap field that inline allocation updates.
pub const PROCESS_HEAP_OFFSET: i32 = offset_of!(Process, heap) as i32;

/// A compiled allocation loads the heap's tip, its top and its end, as one
/// pair of words, and on aarch64 a pair of words reaches multiples of 8 up to
/// 504 from the process.
const _: () = {
    let tip = offset_of!(Process, heap) + crate::heap::INLINE_ALLOC_LAYOUT.bump_top;
    assert!(
        tip.is_multiple_of(8) && tip <= 504,
        "the heap's tip is out of one pair load's reach of the process"
    );
};

/// `Heap::binaries_shared`, which compiled code adds to when it marks a binary
/// shared without a runtime call.
pub const PROCESS_BINARIES_SHARED_OFFSET: i32 =
    (offset_of!(Process, heap) + offset_of!(crate::heap::Heap, binaries_shared)) as i32;

/// `Heap::old_targets_copied`, which compiled code adds to when a write in place
/// finds its target old and goes to a copy.
pub const PROCESS_OLD_TARGETS_COPIED_OFFSET: i32 =
    (offset_of!(Process, heap) + offset_of!(crate::heap::Heap, old_targets_copied)) as i32;

/// `Region::top`: the end of the newest live frame, which compiled code reads
/// to push a frame and writes to push it or to release it.
pub const PROCESS_REGION_TOP_OFFSET: i32 =
    (offset_of!(Process, region) + offset_of!(crate::region::Region, top)) as i32;

/// The handler stack's `top` and `end`, which a compiled `try` reads and
/// writes to push and pop its handler record without a runtime call.
pub const PROCESS_HANDLER_TOP_OFFSET: i32 = (offset_of!(Process, handlers) + HANDLER_STACK_TOP_OFFSET) as i32;
pub const PROCESS_HANDLER_END_OFFSET: i32 = (offset_of!(Process, handlers) + HANDLER_STACK_END_OFFSET) as i32;

/// `Process::atom_key_hashes`: the address of the word that holds where the
/// atom key hashes begin, one word per atom id.
pub const PROCESS_ATOM_KEY_HASHES_OFFSET: i32 = offset_of!(Process, atom_key_hashes) as i32;

/// `Process::atom_name_prefixes`: the address of the word that holds where the
/// atom name prefixes begin, one word per atom id. A prefix is the first eight
/// bytes of the name, big-endian and zero-padded, so two prefixes that differ
/// order as an unsigned integer exactly as their names order.
pub const PROCESS_ATOM_NAME_PREFIXES_OFFSET: i32 = offset_of!(Process, atom_name_prefixes) as i32;
#[cfg(test)]
#[path = "process_abi_test.rs"]
mod process_abi_test;
