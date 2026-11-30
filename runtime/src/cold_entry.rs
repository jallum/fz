//! Entry to a runtime function for a call compiled code makes only on a cold
//! path.
//!
//! Compiled code keeps a value that lives across an ordinary call in a
//! callee-saved register, and saves that register on entry on every path. A
//! call that is taken rarely would make the common path pay for it. So such
//! a call is declared to the code generator as clobbering no register, and
//! reaches its Rust function through an entry written here: it saves every
//! register the C convention lets the function overwrite, calls it, and
//! restores them. The cost moves to the cold path, where it is paid only when
//! the call is made.
//!
//! The convention has no return value, so the entry writes its function's
//! one-word answer to the process's `cold_answer`, which the caller reads
//! straight after the call. The function behind an entry is therefore an
//! ordinary one: it takes the process first and returns its answer.
//!
//! The saved set is what the code generator may hold a value in and the C
//! convention does not preserve. On aarch64 that is `x0` to `x17` and all of
//! `v0` to `v31` (the C convention keeps only the low half of `v8` to `v15`);
//! `x18` belongs to the platform and holds no compiled value. On x86-64 it is
//! the nine caller-saved general registers and `xmm0` to `xmm15`.

/// Define `$entry`, an exported function that calls `$inner`, writes its
/// answer to the process's `cold_answer`, and returns with every register as
/// it found it. `$inner` is an `extern "C"` function of the same parameters,
/// the process first, that answers one word.
#[macro_export]
macro_rules! cold_entry {
    ($(#[$attribute:meta])* $visibility:vis fn $entry:ident($($parameter:ident: $lane:ty),*) -> $answer:ty => $inner:path) => {
        const _: extern "C" fn($($lane),*) -> $answer = $inner;
        const _: () = assert!(size_of::<$answer>() == 8, "a cold entry's answer is one word");

        $(#[$attribute])*
        ///
        /// # Safety
        ///
        /// The arguments are what the function behind the entry requires.
        #[cfg(target_arch = "aarch64")]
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

        $(#[$attribute])*
        ///
        /// # Safety
        ///
        /// The arguments are what the function behind the entry requires.
        #[cfg(all(target_arch = "x86_64", not(windows)))]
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

#[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", not(windows)))))]
compile_error!("a cold entry is written per target: add this target's register save to `cold_entry!`");

#[cfg(test)]
#[path = "cold_entry_test.rs"]
mod cold_entry_test;
