//! A cold entry returns with every register the code generator may hold a
//! value in exactly as it was, whatever the function behind it does to them,
//! and leaves that function's answer in the process word the caller reads.

use crate::process_abi::PROCESS_COLD_ANSWER_OFFSET;
use std::arch::asm;
use std::sync::atomic::{AtomicUsize, Ordering};

static CALLS: AtomicUsize = AtomicUsize::new(0);

const ANSWER: u64 = 0x0123_4567_89ab_cdef;

/// A function that overwrites every register the C convention lets it, and
/// then answers.
extern "C" fn overwrite_every_register(_process: *mut u64) -> u64 {
    CALLS.fetch_add(1, Ordering::Relaxed);
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!(
            "mov x0, #0xbad",
            "mov x1, #0xbad",
            "mov x2, #0xbad",
            "mov x3, #0xbad",
            "mov x4, #0xbad",
            "mov x5, #0xbad",
            "mov x6, #0xbad",
            "mov x7, #0xbad",
            "mov x8, #0xbad",
            "mov x9, #0xbad",
            "mov x10, #0xbad",
            "mov x11, #0xbad",
            "mov x12, #0xbad",
            "mov x13, #0xbad",
            "mov x14, #0xbad",
            "mov x15, #0xbad",
            "mov x16, #0xbad",
            "mov x17, #0xbad",
            "movi v0.16b, #0xff",
            "movi v1.16b, #0xff",
            "movi v2.16b, #0xff",
            "movi v3.16b, #0xff",
            "movi v4.16b, #0xff",
            "movi v5.16b, #0xff",
            "movi v6.16b, #0xff",
            "movi v7.16b, #0xff",
            "movi v8.16b, #0xff",
            "movi v9.16b, #0xff",
            "movi v10.16b, #0xff",
            "movi v11.16b, #0xff",
            "movi v12.16b, #0xff",
            "movi v13.16b, #0xff",
            "movi v14.16b, #0xff",
            "movi v15.16b, #0xff",
            "movi v16.16b, #0xff",
            "movi v17.16b, #0xff",
            "movi v18.16b, #0xff",
            "movi v19.16b, #0xff",
            "movi v20.16b, #0xff",
            "movi v21.16b, #0xff",
            "movi v22.16b, #0xff",
            "movi v23.16b, #0xff",
            "movi v24.16b, #0xff",
            "movi v25.16b, #0xff",
            "movi v26.16b, #0xff",
            "movi v27.16b, #0xff",
            "movi v28.16b, #0xff",
            "movi v29.16b, #0xff",
            "movi v30.16b, #0xff",
            "movi v31.16b, #0xff",
            clobber_abi("C"),
        )
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "mov rax, 0xbad",
            "mov rcx, 0xbad",
            "mov rdx, 0xbad",
            "mov rsi, 0xbad",
            "mov rdi, 0xbad",
            "mov r8, 0xbad",
            "mov r9, 0xbad",
            "mov r10, 0xbad",
            "mov r11, 0xbad",
            "pcmpeqd xmm0, xmm0",
            "pcmpeqd xmm1, xmm1",
            "pcmpeqd xmm2, xmm2",
            "pcmpeqd xmm3, xmm3",
            "pcmpeqd xmm4, xmm4",
            "pcmpeqd xmm5, xmm5",
            "pcmpeqd xmm6, xmm6",
            "pcmpeqd xmm7, xmm7",
            "pcmpeqd xmm8, xmm8",
            "pcmpeqd xmm9, xmm9",
            "pcmpeqd xmm10, xmm10",
            "pcmpeqd xmm11, xmm11",
            "pcmpeqd xmm12, xmm12",
            "pcmpeqd xmm13, xmm13",
            "pcmpeqd xmm14, xmm14",
            "pcmpeqd xmm15, xmm15",
            clobber_abi("C"),
        )
    }
    ANSWER
}

crate::cold_entry! {
    fn entry_to_overwrite_every_register(process: *mut u64) -> u64 => overwrite_every_register
}

/// The registers of the saved set as one block of bytes: the general
/// registers a word each, then the vector registers sixteen bytes each.
#[cfg(target_arch = "aarch64")]
const REGISTER_BYTES: usize = 18 * 8 + 32 * 16;
#[cfg(target_arch = "x86_64")]
const REGISTER_BYTES: usize = 9 * 8 + 16 * 16;

/// Fill the saved set from `before`, call the entry, and answer what the
/// registers hold when it returns. The two buffers are reached through
/// registers the C convention preserves, so the entry's inner function leaves
/// them alone.
#[cfg(target_arch = "aarch64")]
fn registers_after_the_entry(before: &[u8; REGISTER_BYTES]) -> [u8; REGISTER_BYTES] {
    let mut after = [0u8; REGISTER_BYTES];
    unsafe {
        asm!(
            "ldp x0, x1, [x23, #0]",
            "ldp x2, x3, [x23, #16]",
            "ldp x4, x5, [x23, #32]",
            "ldp x6, x7, [x23, #48]",
            "ldp x8, x9, [x23, #64]",
            "ldp x10, x11, [x23, #80]",
            "ldp x12, x13, [x23, #96]",
            "ldp x14, x15, [x23, #112]",
            "ldp x16, x17, [x23, #128]",
            "ldp q0, q1, [x23, #144]",
            "ldp q2, q3, [x23, #176]",
            "ldp q4, q5, [x23, #208]",
            "ldp q6, q7, [x23, #240]",
            "ldp q8, q9, [x23, #272]",
            "ldp q10, q11, [x23, #304]",
            "ldp q12, q13, [x23, #336]",
            "ldp q14, q15, [x23, #368]",
            "ldp q16, q17, [x23, #400]",
            "ldp q18, q19, [x23, #432]",
            "ldp q20, q21, [x23, #464]",
            "ldp q22, q23, [x23, #496]",
            "ldp q24, q25, [x23, #528]",
            "ldp q26, q27, [x23, #560]",
            "ldp q28, q29, [x23, #592]",
            "ldp q30, q31, [x23, #624]",
            "bl {entry}",
            "stp x0, x1, [x24, #0]",
            "stp x2, x3, [x24, #16]",
            "stp x4, x5, [x24, #32]",
            "stp x6, x7, [x24, #48]",
            "stp x8, x9, [x24, #64]",
            "stp x10, x11, [x24, #80]",
            "stp x12, x13, [x24, #96]",
            "stp x14, x15, [x24, #112]",
            "stp x16, x17, [x24, #128]",
            "stp q0, q1, [x24, #144]",
            "stp q2, q3, [x24, #176]",
            "stp q4, q5, [x24, #208]",
            "stp q6, q7, [x24, #240]",
            "stp q8, q9, [x24, #272]",
            "stp q10, q11, [x24, #304]",
            "stp q12, q13, [x24, #336]",
            "stp q14, q15, [x24, #368]",
            "stp q16, q17, [x24, #400]",
            "stp q18, q19, [x24, #432]",
            "stp q20, q21, [x24, #464]",
            "stp q22, q23, [x24, #496]",
            "stp q24, q25, [x24, #528]",
            "stp q26, q27, [x24, #560]",
            "stp q28, q29, [x24, #592]",
            "stp q30, q31, [x24, #624]",
            in("x23") before.as_ptr(),
            in("x24") after.as_mut_ptr(),
            entry = sym entry_to_overwrite_every_register,
            clobber_abi("C"),
        )
    }
    after
}

#[cfg(target_arch = "x86_64")]
fn registers_after_the_entry(before: &[u8; REGISTER_BYTES]) -> [u8; REGISTER_BYTES] {
    let mut after = [0u8; REGISTER_BYTES];
    unsafe {
        asm!(
            "mov rax, [r13 + 0]",
            "mov rcx, [r13 + 8]",
            "mov rdx, [r13 + 16]",
            "mov rsi, [r13 + 24]",
            "mov rdi, [r13 + 32]",
            "mov r8, [r13 + 40]",
            "mov r9, [r13 + 48]",
            "mov r10, [r13 + 56]",
            "mov r11, [r13 + 64]",
            "movups xmm0, [r13 + 72]",
            "movups xmm1, [r13 + 88]",
            "movups xmm2, [r13 + 104]",
            "movups xmm3, [r13 + 120]",
            "movups xmm4, [r13 + 136]",
            "movups xmm5, [r13 + 152]",
            "movups xmm6, [r13 + 168]",
            "movups xmm7, [r13 + 184]",
            "movups xmm8, [r13 + 200]",
            "movups xmm9, [r13 + 216]",
            "movups xmm10, [r13 + 232]",
            "movups xmm11, [r13 + 248]",
            "movups xmm12, [r13 + 264]",
            "movups xmm13, [r13 + 280]",
            "movups xmm14, [r13 + 296]",
            "movups xmm15, [r13 + 312]",
            "call {entry}",
            "mov [r12 + 0], rax",
            "mov [r12 + 8], rcx",
            "mov [r12 + 16], rdx",
            "mov [r12 + 24], rsi",
            "mov [r12 + 32], rdi",
            "mov [r12 + 40], r8",
            "mov [r12 + 48], r9",
            "mov [r12 + 56], r10",
            "mov [r12 + 64], r11",
            "movups [r12 + 72], xmm0",
            "movups [r12 + 88], xmm1",
            "movups [r12 + 104], xmm2",
            "movups [r12 + 120], xmm3",
            "movups [r12 + 136], xmm4",
            "movups [r12 + 152], xmm5",
            "movups [r12 + 168], xmm6",
            "movups [r12 + 184], xmm7",
            "movups [r12 + 200], xmm8",
            "movups [r12 + 216], xmm9",
            "movups [r12 + 232], xmm10",
            "movups [r12 + 248], xmm11",
            "movups [r12 + 264], xmm12",
            "movups [r12 + 280], xmm13",
            "movups [r12 + 296], xmm14",
            "movups [r12 + 312], xmm15",
            in("r13") before.as_ptr(),
            in("r12") after.as_mut_ptr(),
            entry = sym entry_to_overwrite_every_register,
            clobber_abi("C"),
        )
    }
    after
}

/// The register the C convention passes the first argument in, as an offset
/// into the block of register bytes.
#[cfg(target_arch = "aarch64")]
const FIRST_ARGUMENT: usize = 0;
#[cfg(target_arch = "x86_64")]
const FIRST_ARGUMENT: usize = 32;

/// Every byte of every register differs from its neighbours, so a register
/// restored from another's slot, or only in part, shows. The first argument
/// is the one exception: it points at the words standing for a process.
#[test]
fn a_cold_entry_returns_every_register_as_it_found_it_and_leaves_the_answer() {
    let answer_word = PROCESS_COLD_ANSWER_OFFSET as usize / 8;
    let mut process = vec![0u64; answer_word + 1];
    let mut before = [0u8; REGISTER_BYTES];
    for (index, byte) in before.iter_mut().enumerate() {
        *byte = (index % 251) as u8 + 1;
    }
    before[FIRST_ARGUMENT..FIRST_ARGUMENT + 8].copy_from_slice(&(process.as_mut_ptr() as u64).to_ne_bytes());
    let calls = CALLS.load(Ordering::Relaxed);

    let after = registers_after_the_entry(&before);

    assert_eq!(
        CALLS.load(Ordering::Relaxed),
        calls + 1,
        "the function behind the entry ran"
    );
    assert_eq!(after[..], before[..], "a register came back changed");
    assert_eq!(process[answer_word], ANSWER, "the answer is in the process word");
    assert!(
        process[..answer_word].iter().all(|word| *word == 0),
        "no other word of the process is written"
    );
}
