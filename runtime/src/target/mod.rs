//! Everything in the runtime that depends on the processor.
//!
//! One interface, [`Target`], answers how a term word is laid out and which
//! register carries the process pointer; each processor has an implementation
//! in its own file, together with the hand-written assembly that enters
//! generated code and the naked entries compiled code calls on cold paths.
//! The host's implementation is chosen once, here, by `cfg(target_arch)`.
//! Nothing outside this tree asks which processor it runs on.
//!
//! Both layouts compile on every host so a test can compare them; only the
//! host's assembly is built.

pub mod aarch64;
pub mod x86_64;

pub use aarch64::Aarch64;
pub use x86_64::X86_64;

/// What differs between processors in the term word and the process register.
pub trait Target {
    /// The bit where a ref word's kind field starts.
    const TAG_SHIFT: u8;
    /// The bit that says a ref word's address names read-only program data.
    const LITERAL_SHIFT: u8;
    /// The kind field of a ref word, in the low bits, with the literal bit
    /// dropped.
    fn kind_field(word: u64) -> u64;
    /// The register Cranelift pins to the current `Process*`, which the
    /// assembly that enters generated code installs the process in.
    const PINNED_REGISTER: &'static str;
}

/// The processor this build runs on.
#[cfg(target_arch = "aarch64")]
pub type Host = Aarch64;

/// The processor this build runs on.
#[cfg(target_arch = "x86_64")]
pub type Host = X86_64;

// Rust-to-generated-code call wrappers for Cranelift's pinned register.
//
// Cranelift removes the pinned register from generated functions'
// callee-saved set. These wrappers preserve Rust's caller state while a
// scheduler dispatch runs with the current `Process*` installed in that
// register.
#[cfg(target_arch = "aarch64")]
pub use aarch64::calls::{call1, call2, call3, call4};
#[cfg(target_arch = "x86_64")]
pub use x86_64::calls::{call1, call2, call3, call4};

#[cfg(target_arch = "aarch64")]
pub use crate::aarch64_cold_entry as host_cold_entry;
#[cfg(target_arch = "x86_64")]
pub use crate::x86_64_cold_entry as host_cold_entry;

#[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", not(windows)))))]
compile_error!("the runtime is written per target: add this target's `Target` and assembly under `target`");
