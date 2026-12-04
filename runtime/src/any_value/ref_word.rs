//! The layout of a ref word and the doors that read it.
//!
//! A ref word is `address | literal bit | kind << 58`: the address in bits
//! 0..56, the literal bit at 57, the kind field of `TAG_BITS` bits at 58..61,
//! and nothing above the kind. Every processor uses this one layout.
//!
//! Nothing sits above the kind, so compiled code reads it with one shift. The address and the
//! address with the literal bit (the payload) are each one run of ones. A
//! processor that faults on a non-canonical address (x86-64) masks a word
//! before it is dereferenced; one that ignores the top byte (aarch64) loads
//! through a word that still carries its kind and literal bit, and only a
//! number made of one is masked.
//!
//! The literal bit lives in the ADDRESS: a payload word that stores an object's
//! address (a struct field, closure capture, map key or value, list head) has
//! the same bit at the same position, so moving an address between a ref word
//! and a payload keeps it. An object a program ships as read-only data (a
//! struct, tuple, map or bitstring literal, a static closure, a halt
//! continuation) is referenced only through addresses that carry the bit, and
//! so is the payload of a literal struct's integer, float or reference field.
//! Nothing else sets it: `[]` is the list kind with a null address and never
//! carries the bit.
//!
//! The functions here are the doors: every step that turns a ref word into an
//! address, a payload, a kind or a renamed word goes through one of them, and
//! `tests/target_scan_test.rs` polices the masks.

use super::{AnyValueRef, AnyValueRefError, KIND_FIELD_MASK, TAG_BITS, ValueKind};

/// Where a ref word's kind field starts.
pub const TAG_SHIFT: u8 = 58;
/// The bit position of the flag that says an address names read-only program data.
pub const LITERAL_SHIFT: u8 = 57;
/// The one bit that says the address names read-only program data.
pub const LITERAL_BIT: u64 = 1 << LITERAL_SHIFT;
/// The bits of a ref word that name an object: everything below the literal bit.
pub const ADDRESS_MASK: u64 = LITERAL_BIT - 1;
/// The bits an address word keeps: the raw address and the literal bit.
pub const PAYLOAD_MASK: u64 = ADDRESS_MASK | LITERAL_BIT;

const _: () = assert!(
    LITERAL_SHIFT + 1 == TAG_SHIFT && TAG_SHIFT as u64 + TAG_BITS < 64,
    "the literal bit sits just below the kind field, and the kind field leaves the top bits clear"
);

/// `word` as the raw address it names, with the literal bit and kind dropped.
/// Dereferencing and identity comparison use this.
pub const fn raw_address(word: u64) -> usize {
    (word & ADDRESS_MASK) as usize
}

/// `word`'s payload: the address bits and the literal bit, with the kind
/// dropped. The form a container stores for an object.
pub const fn payload(word: u64) -> u64 {
    word & PAYLOAD_MASK
}

/// `word` naming the object at `address` instead, with its kind and literal
/// bit kept as they are.
pub const fn renamed(word: u64, address: usize) -> u64 {
    (word & !ADDRESS_MASK) | address as u64
}

/// Whether `word` names read-only program data.
pub const fn is_literal(word: u64) -> bool {
    word & LITERAL_BIT != 0
}

/// The kind field of a ref word, in the low bits. Nothing sits above the
/// kind in a ref word, so the mask only states the field's width: it tells
/// the compiler the value is below `1 << TAG_BITS` and costs no instruction
/// on aarch64, where shift and mask are one bit-field extract.
pub const fn kind_field(word: u64) -> u64 {
    (word >> TAG_SHIFT) & KIND_FIELD_MASK
}

/// The ref naming `address` as an object of kind `tag`.
pub(super) fn pack(tag: ValueKind, address: usize) -> AnyValueRef {
    AnyValueRef {
        word: ((tag.tag() as u64) << TAG_SHIFT) | ((address as u64) & PAYLOAD_MASK),
    }
}

/// The kind a ref word names, refused when the field is no kind or the kind
/// has no ref.
pub(super) fn tag(value: AnyValueRef) -> Result<ValueKind, AnyValueRefError> {
    let field = kind_field(value.word) as u8;
    let kind = ValueKind::new(field).ok_or(AnyValueRefError::UnknownTag(field))?;
    if kind.has_no_ref() {
        return Err(AnyValueRefError::KindHasNoRef(kind));
    }
    Ok(kind)
}
