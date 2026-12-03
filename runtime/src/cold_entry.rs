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

        $crate::target::host_cold_entry! {
            $(#[$attribute])* $visibility fn $entry($($parameter: $lane),*) -> $answer => $inner
        }
    };
}

#[cfg(test)]
#[path = "cold_entry_test.rs"]
mod cold_entry_test;
