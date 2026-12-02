//! A struct whose members sit where its declaration puts them.
//!
//! `stated_layout!` wraps a struct declaration. The struct is laid out in
//! declaration order (`repr(C)`), so the order written is the order in memory,
//! and the build fails when a member of 16 bytes or more starts off a multiple
//! of 16. Such a member is moved two words at a time, and on aarch64 a
//! two-word move reaches only an offset its own size divides: a 16-byte
//! register pair covers multiples of 16 up to 1,008, where a pair of words
//! covers multiples of 8 only up to 504.
//!
//! | aarch64 access   | Offsets it encodes            |
//! |------------------|-------------------------------|
//! | one word         | multiples of 8 up to 32,760   |
//! | a pair of words  | multiples of 8 up to 504      |
//! | a 16-byte pair   | multiples of 16 up to 1,008   |
//! | one 16-byte load | multiples of 16 up to 65,520  |
//!
//! Every member must be unconditional: the check names each one.

macro_rules! stated_layout {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $($(#[$field_meta:meta])* $field_vis:vis $field:ident: $ty:ty,)*
        }
    ) => {
        $(#[$meta])*
        #[repr(C)]
        $vis struct $name {
            $($(#[$field_meta])* $field_vis $field: $ty,)*
        }
        $(const _: () = assert!(
            std::mem::size_of::<$ty>() < 16 || std::mem::offset_of!($name, $field).is_multiple_of(16),
            concat!(
                stringify!($name), "::", stringify!($field),
                " is moved two words at a time and must start on a multiple of 16",
            ),
        );)*
    };
}
pub(crate) use stated_layout;

#[cfg(test)]
#[path = "stated_layout_test.rs"]
mod stated_layout_test;
