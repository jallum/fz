//! The 64-bit Arm target.
//!
//! A ref word is `address | kind << 56 | literal bit`. The hardware's Top Byte
//! Ignore hides bits 63..56, which hold the kind, so a word that still carries
//! its kind loads through. The literal bit sits at bit 61, above the kind and
//! the list link's alias bit, so the hardware ignores it too: a word naming
//! read-only program data loads through as it is, and reading the kind drops
//! the bit.
//!
//! The process pointer lives in `x21`, the register Cranelift pins.

use super::Target;
use crate::any_value::KIND_FIELD_MASK;

pub struct Aarch64;

impl Target for Aarch64 {
    const TAG_SHIFT: u8 = 56;
    const LITERAL_SHIFT: u8 = 61;
    const PINNED_REGISTER: &'static str = "x21";

    /// The four kind bits: one bit-field extract.
    fn kind_field(word: u64) -> u64 {
        (word >> Self::TAG_SHIFT) & KIND_FIELD_MASK
    }
}

/// The wrappers that enter generated code with the process in the pinned
/// register.
#[cfg(target_arch = "aarch64")]
pub(super) mod calls {
    use crate::process::Process;
    use std::arch::asm;

    /// # Safety
    /// `func` must point to a finalized generated function with the matching
    /// Tail-CC entry signature, and `process` must be a valid pointer to a live
    /// `Process` that outlives the call — it is installed in the pinned register
    /// for the call's duration while the host's register value is saved/restored.
    pub unsafe fn call1(func: *const u8, process: *mut Process, a0: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "str x21, [sp, #-16]!",
                "mov x21, {process}",
                "blr {func}",
                "ldr x21, [sp], #16",
                func = in(reg) func,
                process = in(reg) process,
                inout("x0") a0 => ret,
                // x21 is hardcoded scratch inside the template (it carries the
                // pinned-register value across the `blr`); it must be reserved
                // here so the allocator can't also hand it to `func`/`process`.
                // Left unreserved, `func` can land in x21 and the `mov x21,
                // {process}` clobbers it before `blr {func}` substitutes to
                // `blr x21` — jumping through the process pointer instead of
                // the callee, a release-only miscompile (register choice is
                // optimization-level-dependent).
                out("x21") _,
                clobber_abi("C"),
            );
        }
        ret
    }

    /// # Safety
    /// `func` must point to a finalized generated function with the matching
    /// Tail-CC entry signature, and `process` must be a valid pointer to a live
    /// `Process` that outlives the call — it is installed in the pinned register
    /// for the call's duration while the host's register value is saved/restored.
    pub unsafe fn call2(func: *const u8, process: *mut Process, a0: u64, a1: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "str x21, [sp, #-16]!",
                "mov x21, {process}",
                "blr {func}",
                "ldr x21, [sp], #16",
                func = in(reg) func,
                process = in(reg) process,
                inout("x0") a0 => ret,
                in("x1") a1,
                // See call1: x21 is hardcoded scratch in the template and must
                // be reserved so `func`/`process` can't be allocated there and
                // get clobbered by `mov x21, {process}` before the `blr`.
                out("x21") _,
                clobber_abi("C"),
            );
        }
        ret
    }

    /// # Safety
    /// `func` must point to a finalized generated function with the matching
    /// Tail-CC entry signature, and `process` must be a valid pointer to a live
    /// `Process` that outlives the call — it is installed in the pinned register
    /// for the call's duration while the host's register value is saved/restored.
    pub unsafe fn call3(func: *const u8, process: *mut Process, a0: u64, a1: u64, a2: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "str x21, [sp, #-16]!",
                "mov x21, {process}",
                "blr {func}",
                "ldr x21, [sp], #16",
                func = in(reg) func,
                process = in(reg) process,
                inout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                // See call1: x21 is hardcoded scratch and must be reserved.
                out("x21") _,
                clobber_abi("C"),
            );
        }
        ret
    }

    /// # Safety
    /// `func` must point to a finalized generated function that takes four words
    /// in the convention the target names for C and reads its `Process*` from the
    /// pinned register, and `process` must be what that function may read there
    /// for the call's duration. The host's register value is saved and restored.
    pub unsafe fn call4(func: *const u8, process: *mut Process, a0: u64, a1: u64, a2: u64, a3: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "str x21, [sp, #-16]!",
                "mov x21, {process}",
                "blr {func}",
                "ldr x21, [sp], #16",
                func = in(reg) func,
                process = in(reg) process,
                inout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                in("x3") a3,
                // See call1: x21 is hardcoded scratch and must be reserved.
                out("x21") _,
                clobber_abi("C"),
            );
        }
        ret
    }
}

/// `cold_entry!` on aarch64: a naked function that saves every register the C
/// convention may overwrite around the call to its inner function.
#[macro_export]
#[doc(hidden)]
macro_rules! aarch64_cold_entry {
    ($(#[$attribute:meta])* $visibility:vis fn $entry:ident($($parameter:ident: $lane:ty),*) -> $answer:ty => $inner:path) => {
        $(#[$attribute])*
        ///
        /// # Safety
        ///
        /// The arguments are what the function behind the entry requires.
        #[unsafe(naked)]
        #[unsafe(no_mangle)]
        $visibility unsafe extern "C" fn $entry($($parameter: $lane),*) {
            core::arch::naked_asm!(
                "stp x29, x30, [sp, #-16]!",
                "mov x29, sp",
                "sub sp, sp, #656",
                "stp x0, x1, [sp, #0]",
                "stp x2, x3, [sp, #16]",
                "stp x4, x5, [sp, #32]",
                "stp x6, x7, [sp, #48]",
                "stp x8, x9, [sp, #64]",
                "stp x10, x11, [sp, #80]",
                "stp x12, x13, [sp, #96]",
                "stp x14, x15, [sp, #112]",
                "stp x16, x17, [sp, #128]",
                "stp q0, q1, [sp, #144]",
                "stp q2, q3, [sp, #176]",
                "stp q4, q5, [sp, #208]",
                "stp q6, q7, [sp, #240]",
                "stp q8, q9, [sp, #272]",
                "stp q10, q11, [sp, #304]",
                "stp q12, q13, [sp, #336]",
                "stp q14, q15, [sp, #368]",
                "stp q16, q17, [sp, #400]",
                "stp q18, q19, [sp, #432]",
                "stp q20, q21, [sp, #464]",
                "stp q22, q23, [sp, #496]",
                "stp q24, q25, [sp, #528]",
                "stp q26, q27, [sp, #560]",
                "stp q28, q29, [sp, #592]",
                "stp q30, q31, [sp, #624]",
                "bl {inner}",
                "ldr x16, [sp, #0]",
                "str x0, [x16, #{answer}]",
                "ldp x0, x1, [sp, #0]",
                "ldp x2, x3, [sp, #16]",
                "ldp x4, x5, [sp, #32]",
                "ldp x6, x7, [sp, #48]",
                "ldp x8, x9, [sp, #64]",
                "ldp x10, x11, [sp, #80]",
                "ldp x12, x13, [sp, #96]",
                "ldp x14, x15, [sp, #112]",
                "ldp x16, x17, [sp, #128]",
                "ldp q0, q1, [sp, #144]",
                "ldp q2, q3, [sp, #176]",
                "ldp q4, q5, [sp, #208]",
                "ldp q6, q7, [sp, #240]",
                "ldp q8, q9, [sp, #272]",
                "ldp q10, q11, [sp, #304]",
                "ldp q12, q13, [sp, #336]",
                "ldp q14, q15, [sp, #368]",
                "ldp q16, q17, [sp, #400]",
                "ldp q18, q19, [sp, #432]",
                "ldp q20, q21, [sp, #464]",
                "ldp q22, q23, [sp, #496]",
                "ldp q24, q25, [sp, #528]",
                "ldp q26, q27, [sp, #560]",
                "ldp q28, q29, [sp, #592]",
                "ldp q30, q31, [sp, #624]",
                "add sp, sp, #656",
                "ldp x29, x30, [sp], #16",
                "ret",
                inner = sym $inner,
                answer = const $crate::process_abi::PROCESS_COLD_ANSWER_OFFSET,
            )
        }
    };
}
