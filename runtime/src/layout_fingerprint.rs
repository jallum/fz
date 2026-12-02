//! The fingerprint of the runtime layout compiled code bakes in.
//!
//! Compiled code reaches runtime structs by byte offsets fixed when the
//! program is compiled. The compiler reads those offsets from the runtime it
//! was built with, and an AOT program links whichever runtime archive it is
//! given. The fingerprint names the layout, so a program can refuse an archive
//! whose layout is not the one it was compiled for.

use crate::any_value::{
    CLOSURE_CAPTURES_OFFSET, CONTINUATION_COUNT_BITS, LIST_CONS_HEAD_OFFSET, LIST_CONS_LINK_OFFSET, ListCons,
    STRUCT_HEADER_COUNT_BITS, STRUCT_HEADER_COUNT_SHIFT, STRUCT_HEADER_NAMED_MASK, STRUCT_HEADER_SCHEMA_SHIFT,
    STRUCT_HEADER_SHARED_MASK, Stored,
};
use crate::construction::FzBsField;
use crate::heap::{AGE_GRANULE_SHIFT, Heap, INLINE_ALLOC_LAYOUT};
use crate::park::{ReceiveClause, ReceiveSite};
use crate::process::Process;
use crate::process_abi::*;
use crate::region::REGION_CHUNK_SHIFT;
use std::mem::{offset_of, size_of};

/// Every size and offset of the runtime that compiled code depends on.
const BAKED_LAYOUT: &[usize] = &[
    size_of::<Process>(),
    size_of::<Heap>(),
    PROCESS_REDUCTIONS_REMAINING_OFFSET as usize,
    PROCESS_UNWINDING_OFFSET as usize,
    PROCESS_HEAP_OFFSET as usize,
    PROCESS_BINARIES_SHARED_OFFSET as usize,
    PROCESS_OLD_TARGETS_COPIED_OFFSET as usize,
    PROCESS_REGION_TOP_OFFSET as usize,
    REGION_CHUNK_SHIFT as usize,
    PROCESS_HANDLER_TOP_OFFSET as usize,
    PROCESS_HANDLER_END_OFFSET as usize,
    PROCESS_ATOM_KEY_HASHES_OFFSET as usize,
    PROCESS_ATOM_NAME_PREFIXES_OFFSET as usize,
    INLINE_ALLOC_LAYOUT.block_start,
    INLINE_ALLOC_LAYOUT.bump_top,
    INLINE_ALLOC_LAYOUT.block_end,
    INLINE_ALLOC_LAYOUT.age_bias,
    AGE_GRANULE_SHIFT as usize,
    CLOSURE_CAPTURES_OFFSET as usize,
    CONTINUATION_COUNT_BITS as usize,
    size_of::<ListCons>(),
    LIST_CONS_HEAD_OFFSET,
    LIST_CONS_LINK_OFFSET,
    size_of::<Stored>(),
    offset_of!(Stored, word),
    offset_of!(Stored, kind),
    size_of::<FzBsField>(),
    offset_of!(FzBsField, spec),
    offset_of!(FzBsField, size),
    offset_of!(FzBsField, value),
    size_of::<ReceiveSite>(),
    offset_of!(ReceiveSite, matcher),
    offset_of!(ReceiveSite, after_code),
    offset_of!(ReceiveSite, clause_count),
    offset_of!(ReceiveSite, pinned_count),
    offset_of!(ReceiveSite, pinned_offset),
    offset_of!(ReceiveSite, root_arity),
    size_of::<ReceiveClause>(),
    offset_of!(ReceiveClause, code),
    offset_of!(ReceiveClause, projector),
    offset_of!(ReceiveClause, root_count),
    offset_of!(ReceiveClause, argument_count),
];

/// The bit layout of a struct's header word, which compiled code reads in
/// place: where the schema id and the field count sit, and the shared and
/// named bits.
const STRUCT_HEADER_LAYOUT: &[usize] = &[
    STRUCT_HEADER_SCHEMA_SHIFT as usize,
    STRUCT_HEADER_COUNT_SHIFT as usize,
    STRUCT_HEADER_COUNT_BITS as usize,
    STRUCT_HEADER_SHARED_MASK as usize,
    STRUCT_HEADER_NAMED_MASK as usize,
];

/// The fingerprint of this runtime's layout. The compiler bakes it into every
/// AOT program, and the program's first act is to compare it with the
/// fingerprint of the runtime it is linked with.
pub const RUNTIME_LAYOUT_FINGERPRINT: u64 = fingerprint(&[BAKED_LAYOUT, STRUCT_HEADER_LAYOUT]);

/// FNV-1a over each value's eight little-endian bytes, part by part, in order.
const fn fingerprint(parts: &[&[usize]]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut part = 0;
    while part < parts.len() {
        let layout = parts[part];
        let mut index = 0;
        while index < layout.len() {
            let bytes = (layout[index] as u64).to_le_bytes();
            let mut byte = 0;
            while byte < bytes.len() {
                hash ^= bytes[byte] as u64;
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
                byte += 1;
            }
            index += 1;
        }
        part += 1;
    }
    hash
}

/// What to say when a program compiled for `compiled` is linked with this
/// runtime, or `None` when the layouts are the same.
pub fn layout_mismatch(compiled: u64) -> Option<String> {
    (compiled != RUNTIME_LAYOUT_FINGERPRINT).then(|| {
        format!(
            "fz: this program was compiled for runtime layout {compiled:016x},\n    \
             but it is linked with a runtime of layout {RUNTIME_LAYOUT_FINGERPRINT:016x},\n    \
             built from {}.\n    \
             Build the program with an fz2 from the same tree as its runtime archive.",
            env!("CARGO_MANIFEST_DIR")
        )
    })
}

#[cfg(test)]
#[path = "layout_fingerprint_test.rs"]
mod layout_fingerprint_test;
