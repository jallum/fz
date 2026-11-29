//! A map built from entries in any order, a key possibly repeated, the last
//! value of a repeated key winning. Every way of making a map from entries
//! that are not already ordered ends here.
//!
//! - At most `MAP_FLAT_MAX` entries are read into a stack array of the words
//!   and kinds they hold, ordered there by the cheapest comparison their keys
//!   allow (a run already in order is recognised, not sorted), their repeated
//!   keys merged, and written into one flat map allocated at exactly its final
//!   size.
//! - More entries are placed by key hash, as a trie is: they are sorted by
//!   hash, a key repeated is a run of equal hashes, and the trie is built from
//!   the sorted entries. No key is ever compared with a key of another hash.
//!   Should the repeats leave no more than `MAP_FLAT_MAX` entries, those go the
//!   way of the first kind.

use super::Heap;
use super::map_trie::{Entry, sorted_by_hash};
use crate::any_value::{
    AnyValue, MAP_FLAT_MAX, Stored, ValueKind, heap_object_word, map_header_word, map_keys_ptr, map_pack_tag,
    map_size_for_count, map_tag_bytes_len, map_tag_ptr, map_values_ptr,
};
use crate::term::TermComparator;
use std::cmp::Ordering;
use std::mem::MaybeUninit;
use std::ptr::{write, write_bytes};

/// One entry as a map stores it: the words and kinds of its key and value.
#[derive(Clone, Copy)]
pub(super) struct Slot {
    /// What the key's order is read from where it is a word: an integer's
    /// value biased to sort as unsigned, an atom's name prefix.
    rank: u64,
    pub(super) key: u64,
    pub(super) value: u64,
    pub(super) key_kind: ValueKind,
    pub(super) value_kind: ValueKind,
}

impl Slot {
    pub(super) fn new(key: u64, key_kind: ValueKind, value: u64, value_kind: ValueKind) -> Self {
        Self {
            rank: 0,
            key,
            value,
            key_kind,
            value_kind,
        }
    }

    fn of_entry((key, value): Entry) -> Self {
        let (key_word, value_word) = (Stored::of(key), Stored::of(value));
        Self::new(key_word.word, key.kind(), value_word.word, value.kind())
    }

    pub(super) fn entry(&self) -> Entry {
        let decode = |word, kind: ValueKind| AnyValue::decode_parts(word, kind.tag()).expect("a slot's kind");
        (decode(self.key, self.key_kind), decode(self.value, self.value_kind))
    }

    fn holds_heap(&self) -> bool {
        self.key_kind.is_heap() | self.value_kind.is_heap()
    }
}

/// What the keys of some slots have in common, which picks their comparison.
#[derive(Clone, Copy, PartialEq, Eq)]
enum KeyClass {
    Ints,
    Atoms,
    Mixed,
}

/// What some slots have in common, read in one pass over them.
struct Summary {
    keys: KeyClass,
    /// Whether any key or value is a heap object, which the map then shares.
    holds_heap: bool,
}

impl Summary {
    fn of(slots: &[Slot]) -> Self {
        let first = slots.first().map_or(ValueKind::NULL, |slot| slot.key_kind);
        let (mut uniform, mut holds_heap) = (true, false);
        for slot in slots {
            uniform &= slot.key_kind == first;
            holds_heap |= slot.holds_heap();
        }
        let keys = match first {
            ValueKind::INT if uniform => KeyClass::Ints,
            ValueKind::ATOM if uniform => KeyClass::Atoms,
            _ => KeyClass::Mixed,
        };
        Self { keys, holds_heap }
    }
}

/// The slots `scratch` holds, all of which are written.
#[inline(always)]
pub(super) unsafe fn written(scratch: &mut [MaybeUninit<Slot>]) -> &mut [Slot] {
    unsafe { &mut *(scratch as *mut [MaybeUninit<Slot>] as *mut [Slot]) }
}

impl Heap {
    /// The map of `entries`, in any order.
    pub(super) fn alloc_map_unordered(&mut self, entries: impl ExactSizeIterator<Item = Entry>) -> u64 {
        if entries.len() > MAP_FLAT_MAX {
            let hashed: Vec<_> = entries.map(|entry| (self.key_hash(entry.0), entry)).collect();
            return self.alloc_map_hashed(&hashed);
        }
        self.alloc_flat_map_from_entries(entries)
    }

    /// The map of `hashed` entries, each with the hash that places its key, in
    /// any order.
    pub(super) fn alloc_map_hashed(&mut self, hashed: &[(u64, Entry)]) -> u64 {
        let mut sorted = sorted_by_hash(hashed);
        self.merge_repeated_keys(&mut sorted);
        if sorted.len() > MAP_FLAT_MAX {
            return self.alloc_trie_sorted(&sorted);
        }
        self.alloc_flat_map_from_entries(sorted.into_iter().map(|(_, entry)| entry))
    }

    /// The flat map of at most `MAP_FLAT_MAX` entries, in any order.
    fn alloc_flat_map_from_entries(&mut self, entries: impl Iterator<Item = Entry>) -> u64 {
        let mut scratch = [MaybeUninit::<Slot>::uninit(); MAP_FLAT_MAX];
        let mut count = 0;
        for (cell, entry) in scratch.iter_mut().zip(entries) {
            cell.write(Slot::of_entry(entry));
            count += 1;
        }
        let slots = unsafe { written(&mut scratch[..count]) };
        self.alloc_flat_map_from_slots(slots)
    }

    /// A flat map of `slots`, in any order.
    pub(super) fn alloc_flat_map_from_slots(&mut self, slots: &mut [Slot]) -> u64 {
        let Summary { keys, holds_heap } = Summary::of(slots);
        let kept = match keys {
            _ if slots.len() < 2 => slots.len(),
            KeyClass::Ints => {
                slots.iter_mut().for_each(|slot| slot.rank = slot.key ^ (1 << 63));
                order_slots(slots, |a, b| a.rank.cmp(&b.rank))
            }
            KeyClass::Atoms => {
                slots
                    .iter_mut()
                    .for_each(|slot| slot.rank = self.node.atom_name_prefix(slot.key as u32));
                order_slots(slots, |a, b| {
                    a.rank
                        .cmp(&b.rank)
                        .then_with(|| self.node.cmp_atom_ids(a.key as u32, b.key as u32))
                })
            }
            KeyClass::Mixed => {
                let schemas = self.schemas.borrow();
                let comparator = TermComparator::new(&self.node, &schemas);
                order_slots(slots, |a, b| comparator.key_order(a.key, a.key_kind, b.key, b.key_kind))
            }
        };
        self.alloc_flat_map_of_slots(&slots[..kept], holds_heap)
    }

    /// A flat map holding `slots`, which are in key order with no key repeated.
    fn alloc_flat_map_of_slots(&mut self, slots: &[Slot], holds_heap: bool) -> u64 {
        let count = slots.len();
        let map = self.alloc_flat_map_unwritten(map_header_word(count), map_size_for_count(count));
        unsafe {
            let tags = map_tag_ptr(map);
            let (keys, values) = (map_keys_ptr(map, count), map_values_ptr(map, count));
            write_bytes(tags, 0, map_tag_bytes_len(count));
            for (index, slot) in slots.iter().enumerate() {
                debug_assert_ne!(slot.key_kind, ValueKind::NULL, "unpublished map key");
                if holds_heap {
                    self.publish_contained_parts(slot.key, slot.key_kind);
                    self.publish_contained_parts(slot.value, slot.value_kind);
                }
                write(tags.add(index), map_pack_tag(slot.key_kind, slot.value_kind));
                write(keys.add(index), slot.key);
                write(values.add(index), slot.value);
            }
        }
        heap_object_word(map, ValueKind::MAP)
    }
}

/// Puts `slots` in key order under `order` and merges the keys it calls equal,
/// the last of them giving the value. Answers how many slots remain, at the
/// front. A run that is already in order, or exactly reversed, is not sorted.
fn order_slots(slots: &mut [Slot], order: impl Fn(&Slot, &Slot) -> Ordering) -> usize {
    let (mut ascending, mut descending) = (true, true);
    for pair in slots.windows(2) {
        match order(&pair[0], &pair[1]) {
            Ordering::Less => descending = false,
            Ordering::Greater => ascending = false,
            Ordering::Equal => (ascending, descending) = (false, false),
        }
        if !ascending && !descending {
            break;
        }
    }
    if ascending {
        return slots.len();
    }
    if descending {
        slots.reverse();
        return slots.len();
    }
    slots.sort_by(&order);
    merge_equal_neighbours(slots, order)
}

fn merge_equal_neighbours(slots: &mut [Slot], order: impl Fn(&Slot, &Slot) -> Ordering) -> usize {
    let Some(first_repeat) = slots.windows(2).position(|pair| order(&pair[1], &pair[0]).is_eq()) else {
        return slots.len();
    };
    let mut kept = first_repeat;
    for index in first_repeat + 1..slots.len() {
        if order(&slots[index], &slots[kept]).is_eq() {
            slots[kept].value = slots[index].value;
            slots[kept].value_kind = slots[index].value_kind;
        } else {
            kept += 1;
            slots[kept] = slots[index];
        }
    }
    kept + 1
}

#[cfg(test)]
#[path = "map_entries_test.rs"]
pub(super) mod map_entries_test;
