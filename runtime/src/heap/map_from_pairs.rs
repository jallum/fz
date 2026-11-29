//! A map built from a list of `{key, value}` pairs, in the way `:maps.from_list/1`
//! asks for one.
//!
//! The list is walked once to tell a list of pairs from anything else and to
//! count it, and once more to take the entries from it:
//!
//! - A list of at most `MAP_FLAT_MAX` pairs is read into a stack array of the
//!   words and kinds the pairs hold, ordered there by the cheapest comparison
//!   its keys allow (a run already in order is recognised, not sorted), its
//!   repeated keys merged with the last value winning, and written into one
//!   flat map allocated at exactly its final size.
//! - A longer list is placed by key hash, as a trie is: its entries are sorted
//!   by hash, a key repeated is a run of equal hashes, and the trie is built
//!   from the sorted entries. No key is ever compared with a key of another hash.

use super::Heap;
use super::map_trie::sorted_by_hash;
use crate::any_value::{
    AnyValue, ListCons, ListTail, MAP_FLAT_MAX, SlotLayout, Stored, ValueKind, heap_object_word, heap_word_addr,
    map_header_word, map_keys_ptr, map_pack_tag, map_size_for_count, map_tag_bytes_len, map_tag_ptr, map_values_ptr,
    struct_field_raw_slot, struct_schema_id,
};
use crate::term::TermComparator;
use std::cmp::Ordering;
use std::mem::MaybeUninit;
use std::ptr::{read, write, write_bytes};

/// Why a value is not a list of pairs, named in the order OTP words them:
/// a value that is no list at all, then a list that does not end in `[]`
/// (whatever its elements are), then a proper list holding a non-pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairListFault {
    NotAList,
    NotAProperList,
    NotAPair,
}

/// One entry as a map stores it: the words and kinds of its key and value.
#[derive(Clone, Copy)]
struct Slot {
    /// What the key's order is read from where it is a word: an integer's
    /// value biased to sort as unsigned, an atom's name prefix.
    rank: u64,
    key: u64,
    value: u64,
    key_kind: ValueKind,
    value_kind: ValueKind,
}

/// What the keys of a list have in common, which picks their comparison.
#[derive(Clone, Copy, PartialEq, Eq)]
enum KeyClass {
    Ints,
    Atoms,
    Mixed,
}

impl KeyClass {
    fn of(first_key_kind: ValueKind, uniform: bool) -> Self {
        match (uniform, first_key_kind) {
            (true, ValueKind::INT) => Self::Ints,
            (true, ValueKind::ATOM) => Self::Atoms,
            _ => Self::Mixed,
        }
    }
}

/// How many pairs a list holds and what its keys have in common.
struct Counted {
    count: usize,
    keys: KeyClass,
    /// Whether any key or value of the pairs the flat path read is a heap
    /// object, which the map then shares with the list.
    holds_heap: bool,
}

/// Where a `{key, value}` tuple keeps its fields and what marks it as one.
#[derive(Clone, Copy)]
struct PairShape {
    schema_id: u32,
}

/// Where a pair's two kind bytes sit, from the start of its object.
const PAIR_KINDS_OFFSET: usize = SlotLayout::of(2).kind_offset(0);

impl PairShape {
    /// The key and value of `pair`, a tuple object known to be a pair.
    #[inline(always)]
    unsafe fn slot(self, pair: *const u8) -> Slot {
        unsafe {
            let kinds = read(pair.add(PAIR_KINDS_OFFSET) as *const u64);
            Slot {
                rank: 0,
                key: read(struct_field_raw_slot(pair, 0)),
                value: read(struct_field_raw_slot(pair, 8)),
                key_kind: kind_of(kinds as u8),
                value_kind: kind_of((kinds >> 8) as u8),
            }
        }
    }

    /// The pair the list head `(word, kind)` names, if it is one.
    #[inline(always)]
    unsafe fn pair_at(self, word: u64, kind: ValueKind) -> Option<*const u8> {
        let pair = object_at(word);
        (kind == ValueKind::STRUCT && !pair.is_null() && unsafe { struct_schema_id(pair) } == self.schema_id)
            .then_some(pair)
    }
}

/// The object a payload word names. A word that names read-only program data
/// carries the literal bit above the address, which only some hosts ignore
/// when the word is dereferenced, so the address is taken out first.
#[inline(always)]
fn object_at(word: u64) -> *const u8 {
    heap_word_addr(word)
}

#[inline(always)]
fn kind_of(tag: u8) -> ValueKind {
    ValueKind::new(tag).expect("a tuple field's kind")
}

impl Heap {
    /// The map of the `{key, value}` pairs of the list `list`, a stored word
    /// and kind, as `:maps.from_list/1` builds it: a key repeated takes the
    /// value of its last pair.
    pub fn alloc_map_from_pairs(&mut self, list: Stored) -> Result<u64, PairListFault> {
        if list.kind != u64::from(ValueKind::LIST.tag()) {
            return Err(PairListFault::NotAList);
        }
        let shape = self.pair_shape();
        let mut scratch = [MaybeUninit::<Slot>::uninit(); MAP_FLAT_MAX];
        let first = object_at(list.word);
        let counted = unsafe { Self::count_pairs(shape, first, &mut scratch)? };
        Ok(match counted.count {
            0 => self.alloc_bulk_map_entries(&[]),
            count if count <= MAP_FLAT_MAX => {
                let slots = unsafe { &mut *(&mut scratch[..count] as *mut [MaybeUninit<Slot>] as *mut [Slot]) };
                self.alloc_flat_map_from_slots(slots, counted.keys, counted.holds_heap)
            }
            count => self.alloc_trie_from_pairs(shape, first, count),
        })
    }

    fn pair_shape(&mut self) -> PairShape {
        PairShape {
            schema_id: self.schemas.borrow_mut().pair(),
        }
    }

    /// The pairs of the list that starts at the cell `first` (null for `[]`),
    /// counted, or the fault of the list. A list is judged whole: a bad
    /// element is reported only when the list ends in `[]`. The first
    /// `MAP_FLAT_MAX` pairs are read into `scratch` as they are counted.
    unsafe fn count_pairs(
        shape: PairShape,
        first: *const u8,
        scratch: &mut [MaybeUninit<Slot>; MAP_FLAT_MAX],
    ) -> Result<Counted, PairListFault> {
        let (mut cell, mut count, mut all_pairs) = (first as u64, 0usize, true);
        let (mut first_key_kind, mut uniform, mut holds_heap) = (ValueKind::NULL, true, false);
        while cell != 0 {
            let cons = unsafe { &*(cell as *const ListCons) };
            let (head, kind) = cons.head_raw_kind();
            if let Some(pair) = unsafe { shape.pair_at(head, kind) } {
                let slot = unsafe { shape.slot(pair) };
                let key_kind = slot.key_kind;
                if count < MAP_FLAT_MAX {
                    scratch[count].write(slot);
                }
                if count == 0 {
                    first_key_kind = key_kind;
                }
                uniform &= key_kind == first_key_kind;
                holds_heap |= key_kind.is_heap() | slot.value_kind.is_heap();
            } else {
                all_pairs = false;
            }
            count += 1;
            cell = match cons.tail() {
                ListTail::Proper(next) => next,
                ListTail::Terminator(_) => return Err(PairListFault::NotAProperList),
                ListTail::Hole => panic!("a list whose tail is a hole is not read"),
            };
        }
        if !all_pairs {
            return Err(PairListFault::NotAPair);
        }
        Ok(Counted {
            count,
            keys: KeyClass::of(first_key_kind, uniform),
            holds_heap,
        })
    }

    /// A flat map of `slots`, in the order the list gave them.
    fn alloc_flat_map_from_slots(&mut self, slots: &mut [Slot], keys: KeyClass, holds_heap: bool) -> u64 {
        let kept = match keys {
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

    /// A trie of the `count` pairs of the list at `first`, which hold more
    /// distinct keys than a flat map does unless the list repeats them.
    fn alloc_trie_from_pairs(&mut self, shape: PairShape, first: *const u8, count: usize) -> u64 {
        let mut hashed = Vec::with_capacity(count);
        let mut cell = first as u64;
        while cell != 0 {
            let cons = unsafe { &*(cell as *const ListCons) };
            let slot = unsafe { shape.slot(object_at(cons.head)) };
            let key = AnyValue::decode_parts(slot.key, slot.key_kind.tag()).expect("a pair's key");
            let value = AnyValue::decode_parts(slot.value, slot.value_kind.tag()).expect("a pair's value");
            hashed.push((self.key_hash(key), (key, value)));
            cell = cons.tail_cell_addr();
        }
        let mut hashed = sorted_by_hash(&hashed);
        self.merge_repeated_keys(&mut hashed);
        self.alloc_hashed_entries(&mut hashed)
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
#[path = "map_from_pairs_test.rs"]
mod map_from_pairs_test;
