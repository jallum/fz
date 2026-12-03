//! The term-order and term-hash steps kept inline.
//!
//! The functions here are the small steps that map find, map put position,
//! sort and the compare externs run for every key: the scalar order and
//! equality of stored words, the stored-key order, the same-kind order, and
//! the hash finalizer and combiner. Each is `#[inline(always)]`, so it
//! compiles into the caller that uses it.
//!
//! This is the boundary of the term order and hash. `heap/map_boundary.rs` is
//! a different layer: it holds how a map is written, this holds how terms are
//! ordered and hashed.
//!
//! What each machine function holds is read from a release build's
//! disassembly.

use super::*;
use crate::term_hash::{FINALIZE_MULTIPLIERS, FINALIZE_SHIFT};

const SALT_WORD: u64 = 0x2545_f491_4f6c_dd1d;

/// The order of two scalars of one kind from their stored words alone:
/// integers as integers, atoms by name. Any other pair is `None`: a float,
/// whose order the numeric mode decides, a heap value, or two kinds. The mode
/// never matters for the pairs this answers, so no decode, registry or mode is
/// needed to ask.
#[inline(always)]
pub(crate) fn stored_scalar_order(node: &Node, a: Stored, b: Stored) -> Option<Ordering> {
    if a.kind != b.kind {
        return None;
    }
    if a.kind == u64::from(ValueKind::INT.tag()) {
        return Some((a.word as i64).cmp(&(b.word as i64)));
    }
    if a.kind == u64::from(ValueKind::ATOM.tag()) {
        return Some(node.cmp_atom_ids(a.word as u32, b.word as u32));
    }
    None
}

/// Whether two scalars of one kind are equal, from their stored words alone:
/// integers and atoms by word. `None` for any other pair, as
/// [`stored_scalar_order`].
#[inline(always)]
pub(crate) fn stored_scalar_equal(a: Stored, b: Stored) -> Option<bool> {
    let scalar = |kind: ValueKind| a.kind == u64::from(kind.tag()) && b.kind == a.kind;
    (scalar(ValueKind::INT) || scalar(ValueKind::ATOM)).then_some(a.word == b.word)
}

/// The order of two values of one simple kind, which needs neither the
/// category lookup nor the mode: two scalars by their words, two bitstrings by
/// their bits. A float is excluded because the mode decides how it orders.
#[inline(always)]
pub(super) fn same_simple_kind_cmp(node: &Node, a: AnyValue, b: AnyValue) -> Option<Ordering> {
    stored_scalar_order(node, Stored::of(a), Stored::of(b)).or_else(|| match (a, b) {
        (AnyValue::HeapRef(_), AnyValue::HeapRef(_)) if is_bitstring(a) && is_bitstring(b) => {
            Some(bin_of(a).cmp(&bin_of(b)))
        }
        _ => None,
    })
}

impl TermComparator<'_> {
    /// The strict term order of two map keys, each given as the word and
    /// kind a map stores. An identical word is the same key, integers order
    /// as integers, atoms by name and binaries by their bits, all without a
    /// value being rebuilt; any other pair is ordered as the terms they are.
    #[inline(always)]
    pub fn key_order(&self, a: u64, a_kind: ValueKind, b: u64, b_kind: ValueKind) -> Ordering {
        #[cfg(test)]
        tests::COMPARISON_CALLS.with(|count| count.set(count.get() + 1));
        self.stored_key_order(a, a_kind, b, b_kind)
    }

    #[inline(always)]
    pub(super) fn stored_key_order(&self, a: u64, a_kind: ValueKind, b: u64, b_kind: ValueKind) -> Ordering {
        // A float and a map are told apart from what is not a language
        // value before they are called equal.
        if a_kind == b_kind && a == b && !matches!(a_kind, ValueKind::FLOAT | ValueKind::MAP | ValueKind::NULL) {
            return Ordering::Equal;
        }
        if let Some(order) = stored_scalar_order(self.node, Stored::of_parts(a, a_kind), Stored::of_parts(b, b_kind)) {
            return order;
        }
        if a_kind.is_binary_repr() && b_kind.is_binary_repr() {
            return unsafe { Bin::of_stored(a, a_kind).cmp(&Bin::of_stored(b, b_kind)) };
        }
        self.decoded_key_order(a, a_kind, b, b_kind)
    }
}

/// MurmurHash3's 64-bit finalizer: a bijection with full avalanche.
#[inline(always)]
pub(crate) fn finalize(mut x: u64) -> u64 {
    for multiplier in FINALIZE_MULTIPLIERS {
        x ^= x >> FINALIZE_SHIFT;
        x = x.wrapping_mul(multiplier);
    }
    x ^ (x >> FINALIZE_SHIFT)
}

/// Fold `next` into the running hash, so the order of the parts matters.
#[inline(always)]
pub(crate) fn combine(hash: u64, next: u64) -> u64 {
    finalize(hash.rotate_left(27).wrapping_mul(5).wrapping_add(next ^ SALT_WORD))
}
