//! A map built from a list of `{key, value}` pairs, in the way `:maps.from_list/1`
//! asks for one.
//!
//! The list is walked once to tell a list of pairs from anything else and to
//! count it, and once more to take the entries from it when there are more
//! than a flat map holds. The entries then go the way every unordered entry
//! list goes, as `map_entries` has it.

use super::Heap;
use super::map_entries::{Slot, written};
use crate::any_value::{
    ListCons, ListTail, MAP_FLAT_MAX, SlotLayout, Stored, ValueKind, heap_word_addr, struct_field_raw_slot,
    struct_schema_id,
};
use std::mem::MaybeUninit;
use std::ptr::read;

/// Why a value is not a list of pairs, named in the order OTP words them:
/// a value that is no list at all, then a list that does not end in `[]`
/// (whatever its elements are), then a proper list holding a non-pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairListFault {
    NotAList,
    NotAProperList,
    NotAPair,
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
            Slot::new(
                read(struct_field_raw_slot(pair, 0)),
                kind_of(kinds as u8),
                read(struct_field_raw_slot(pair, 8)),
                kind_of((kinds >> 8) as u8),
            )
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
        let count = unsafe { Self::count_pairs(shape, first, &mut scratch)? };
        Ok(if count <= MAP_FLAT_MAX {
            let slots = unsafe { written(&mut scratch[..count]) };
            self.alloc_flat_map_from_slots(slots)
        } else {
            self.alloc_map_of_list_pairs(shape, first, count)
        })
    }

    fn pair_shape(&mut self) -> PairShape {
        PairShape {
            schema_id: self.schemas.borrow_mut().pair(),
        }
    }

    /// How many pairs the list that starts at the cell `first` (null for `[]`)
    /// holds, or the fault of the list. A list is judged whole: a bad element
    /// is reported only when the list ends in `[]`. The first `MAP_FLAT_MAX`
    /// pairs are read into `scratch` as they are counted.
    unsafe fn count_pairs(
        shape: PairShape,
        first: *const u8,
        scratch: &mut [MaybeUninit<Slot>; MAP_FLAT_MAX],
    ) -> Result<usize, PairListFault> {
        let (mut cell, mut count, mut all_pairs) = (first as u64, 0usize, true);
        while cell != 0 {
            let cons = unsafe { &*(cell as *const ListCons) };
            let (head, kind) = cons.head_raw_kind();
            if let Some(pair) = unsafe { shape.pair_at(head, kind) } {
                if count < MAP_FLAT_MAX {
                    scratch[count].write(unsafe { shape.slot(pair) });
                }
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
        if all_pairs {
            Ok(count)
        } else {
            Err(PairListFault::NotAPair)
        }
    }

    /// The map of the `count` pairs of the list at `first`, which hold more
    /// distinct keys than a flat map does unless the list repeats them.
    fn alloc_map_of_list_pairs(&mut self, shape: PairShape, first: *const u8, count: usize) -> u64 {
        let mut hashed = Vec::with_capacity(count);
        let mut cell = first as u64;
        while cell != 0 {
            let cons = unsafe { &*(cell as *const ListCons) };
            let entry = unsafe { shape.slot(object_at(cons.head)) }.entry();
            hashed.push((self.key_hash(entry.0), entry));
            cell = cons.tail_cell_addr();
        }
        self.alloc_map_hashed(&hashed)
    }
}

#[cfg(test)]
#[path = "map_from_pairs_test.rs"]
mod map_from_pairs_test;
