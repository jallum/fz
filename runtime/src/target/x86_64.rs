//! The 64-bit x86 target.
//!
//! A ref word is `address | kind << 57 | literal bit`. The hardware faults on a
//! non-canonical address, so the kind bits must be cleared before a word is
//! dereferenced; the literal bit sits above the kind, at bit 62, and reading
//! the kind must drop it.
//!
//! The process pointer lives in `r15`, the register Cranelift pins.

use super::Target;

pub struct X86_64;

impl Target for X86_64 {
    const TAG_SHIFT: u8 = 57;
    const LITERAL_SHIFT: u8 = 62;
    const PINNED_REGISTER: &'static str = "r15";

    /// Everything above the kind but the literal bit, so the literal bit is
    /// cleared before the shift.
    fn kind_field(word: u64) -> u64 {
        (word & !(1 << Self::LITERAL_SHIFT)) >> Self::TAG_SHIFT
    }
}

/// The wrappers that enter generated code with the process in the pinned
/// register.
#[cfg(target_arch = "x86_64")]
pub(super) mod calls {
    use crate::process::Process;
    use std::arch::asm;

    /// # Safety
    /// `func` must point to a finalized generated function with the matching
    /// Tail-CC entry signature, and `process` must be a valid pointer to a live
    /// `Process` that outlives the call — it is installed in the pinned register
    /// for the call's duration while the host's register value is saved/restored.
    pub unsafe fn call3(func: *const u8, process: *mut Process, a0: u64, a1: u64, a2: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "sub rsp, 16",
                "mov [rsp], r15",
                "mov r15, {process}",
                "call {func}",
                "mov r15, [rsp]",
                "add rsp, 16",
                func = in(reg) func,
                process = in(reg) process,
                inout("rdi") a0 => _,
                inout("rsi") a1 => _,
                inout("rdx") a2 => _,
                lateout("rax") ret,
                // See call1: r15 is hardcoded scratch and must be reserved.
                out("r15") _,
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
                "sub rsp, 16",
                "mov [rsp], r15",
                "mov r15, {process}",
                "call {func}",
                "mov r15, [rsp]",
                "add rsp, 16",
                func = in(reg) func,
                process = in(reg) process,
                inout("rdi") a0 => _,
                inout("rsi") a1 => _,
                inout("rdx") a2 => _,
                inout("rcx") a3 => _,
                lateout("rax") ret,
                // See call1: r15 is hardcoded scratch and must be reserved.
                out("r15") _,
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
    pub unsafe fn call1(func: *const u8, process: *mut Process, a0: u64) -> i64 {
        let ret: i64;
        unsafe {
            asm!(
                "sub rsp, 16",
                "mov [rsp], r15",
                "mov r15, {process}",
                "call {func}",
                "mov r15, [rsp]",
                "add rsp, 16",
                func = in(reg) func,
                process = in(reg) process,
                inout("rdi") a0 => _,
                lateout("rax") ret,
                // r15 is hardcoded scratch in the template; reserve it so the
                // allocator can't hand it to `func`/`process` too (see call1's
                // aarch64 twin for the collision this prevents).
                out("r15") _,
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
                "sub rsp, 16",
                "mov [rsp], r15",
                "mov r15, {process}",
                "call {func}",
                "mov r15, [rsp]",
                "add rsp, 16",
                func = in(reg) func,
                process = in(reg) process,
                inout("rdi") a0 => _,
                inout("rsi") a1 => _,
                lateout("rax") ret,
                // See call1: r15 is hardcoded scratch and must be reserved.
                out("r15") _,
                clobber_abi("C"),
            );
        }
        ret
    }
}

/// `cold_entry!` on x86-64: a naked function that saves every register the C
/// convention may overwrite around the call to its inner function.
#[macro_export]
#[doc(hidden)]
macro_rules! x86_64_cold_entry {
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
                "push rbp",
                "mov rbp, rsp",
                "sub rsp, 336",
                "mov [rsp + 0], rax",
                "mov [rsp + 8], rcx",
                "mov [rsp + 16], rdx",
                "mov [rsp + 24], rsi",
                "mov [rsp + 32], rdi",
                "mov [rsp + 40], r8",
                "mov [rsp + 48], r9",
                "mov [rsp + 56], r10",
                "mov [rsp + 64], r11",
                "movups [rsp + 80], xmm0",
                "movups [rsp + 96], xmm1",
                "movups [rsp + 112], xmm2",
                "movups [rsp + 128], xmm3",
                "movups [rsp + 144], xmm4",
                "movups [rsp + 160], xmm5",
                "movups [rsp + 176], xmm6",
                "movups [rsp + 192], xmm7",
                "movups [rsp + 208], xmm8",
                "movups [rsp + 224], xmm9",
                "movups [rsp + 240], xmm10",
                "movups [rsp + 256], xmm11",
                "movups [rsp + 272], xmm12",
                "movups [rsp + 288], xmm13",
                "movups [rsp + 304], xmm14",
                "movups [rsp + 320], xmm15",
                "call {inner}",
                "mov rcx, [rsp + 32]",
                "mov [rcx + {answer}], rax",
                "mov rax, [rsp + 0]",
                "mov rcx, [rsp + 8]",
                "mov rdx, [rsp + 16]",
                "mov rsi, [rsp + 24]",
                "mov rdi, [rsp + 32]",
                "mov r8, [rsp + 40]",
                "mov r9, [rsp + 48]",
                "mov r10, [rsp + 56]",
                "mov r11, [rsp + 64]",
                "movups xmm0, [rsp + 80]",
                "movups xmm1, [rsp + 96]",
                "movups xmm2, [rsp + 112]",
                "movups xmm3, [rsp + 128]",
                "movups xmm4, [rsp + 144]",
                "movups xmm5, [rsp + 160]",
                "movups xmm6, [rsp + 176]",
                "movups xmm7, [rsp + 192]",
                "movups xmm8, [rsp + 208]",
                "movups xmm9, [rsp + 224]",
                "movups xmm10, [rsp + 240]",
                "movups xmm11, [rsp + 256]",
                "movups xmm12, [rsp + 272]",
                "movups xmm13, [rsp + 288]",
                "movups xmm14, [rsp + 304]",
                "movups xmm15, [rsp + 320]",
                "mov rsp, rbp",
                "pop rbp",
                "ret",
                inner = sym $inner,
                answer = const $crate::process_abi::PROCESS_COLD_ANSWER_OFFSET,
            )
        }
    };
}
