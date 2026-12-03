//! Where a flat map's put and its copy end in machine code.
//!
//! A flat map is put, replaced, deleted from and updated by one writer,
//! `Heap::write_flat_map`, which copies the source map around an `Edit`, and
//! a put finds its slot with one search, `Heap::flat_slot`. The release build
//! flattens both into each of their callers (`fz_map_put` through
//! `Heap::flat_put_stored`, `map_put_slot` and the other map operations), so
//! each caller's machine function holds the search, the copy and nothing else
//! of them.
//!
//! `Heap::flat_put_stored` is a put given the key and the value as the words
//! and kinds a caller holds them in: one search, one allocation, one copy.
//! Neither is decoded into a value on the way; the map stores a word and a
//! kind, and that is what arrives.
//!
//! The writer is kept inline because, as a function of its own, its caller
//! must hand it the 48-byte `Edit` through the stack. That costs a second
//! frame and register traffic around `share`, on every put. Inlined, the edit
//! stays in registers and the entry is published where it is made.
//!
//! This is the one machine-code boundary of the map heap, and nothing outside
//! this module marks one. What each machine function holds is read from a
//! release build's disassembly: `write_flat_map` has no symbol of its own.

use super::Heap;
use super::imp::{StoredEntries, StoredEntry};
use crate::alloc_site::RuntimeAllocSite;
use crate::any_value::{
    AnyValueRefPacking, BINARY_SHARED_MASK, BITSTRING_BIT_LEN_SHIFT, BITSTRING_HEADER_LEN_MASK, MAP_FLAT_MAX,
    MAP_HEADER_FIELD_SHIFT, MAP_NOT_FLAT_MASK, Stored, ValueKind, heap_kind_from_tagged, heap_object_word,
    heap_word_addr, map_count, map_header_word, map_size_for_count,
};
use std::cmp::Ordering;
use std::ptr::{copy_nonoverlapping, read, read_volatile, write};

impl Heap {
    /// A flat map of the entries of the flat map at `source`, changed by
    /// `edit`. An edit that keeps the count copies the map whole; one that
    /// changes it copies each array around the slot. The entries kept were
    /// shared when they were first stored, so only a new entry is published.
    #[inline(always)]
    pub(super) fn write_flat_map(&mut self, source: *const u8, edit: Edit) -> *mut u8 {
        match (edit.drops, edit.puts) {
            (1, Some(entry)) => self.copy_with_value(source as *const u64, edit.at, entry),
            (_, Some(entry)) => self.copy_with_entry(source as *const u64, edit.at, entry),
            (drops, None) => self.copy_without(source, edit.at, drops),
        }
    }

    /// The map at `map` with the value of the entry at `slot` replaced by
    /// `entry`'s: the whole map copied, then one kind nibble and one word
    /// stored. The key stays the one the map holds.
    #[inline(always)]
    fn copy_with_value(&mut self, map: *const u64, slot: usize, entry: StoredEntry) -> *mut u8 {
        let count = unsafe { map_count(map as *const u8) };
        self.publish_stored(entry.value, u64::from(entry.tag & VALUE_KIND_BITS));
        let size = map_size_for_count(count);
        let to = self.alloc_at(RuntimeAllocSite::FlatMap, size) as *mut u64;
        unsafe {
            copy_words(map, to, size / 8);
            write(to, map_header_word(count));
            store_value(to, count, slot, entry.value, entry.tag);
        }
        to as *mut u8
    }

    /// The map at `map` with `entry` ahead of the entry at `slot`: the kind
    /// bytes shifted by one from the slot on, then the keys and the values
    /// copied in three runs around the new key and the new value.
    #[inline(always)]
    fn copy_with_entry(&mut self, map: *const u64, slot: usize, entry: StoredEntry) -> *mut u8 {
        let count = unsafe { map_count(map as *const u8) };
        debug_assert!(count < MAP_FLAT_MAX, "a flat map holds at most {MAP_FLAT_MAX} entries");
        self.publish_stored(entry.key, u64::from(entry.tag >> 4));
        self.publish_stored(entry.value, u64::from(entry.tag & VALUE_KIND_BITS));
        let (kind_words, new_kind_words) = (count.div_ceil(8), (count + 1).div_ceil(8));
        let to = self.alloc_at(RuntimeAllocSite::FlatMap, map_size_for_count(count + 1)) as *mut u64;
        unsafe {
            write(to, map_header_word(count + 1));
            insert_kind_byte(map.add(1), kind_words, to.add(1), new_kind_words, slot, entry.tag);
            let keys = map.add(1 + kind_words);
            let (from, at) = copy_words(keys, to.add(1 + new_kind_words), slot);
            write(at, entry.key);
            let (from, at) = copy_words(from, at.add(1), count);
            write(at, entry.value);
            let (_, end) = copy_words(from, at.add(1), count - slot);
            // An even number of kind words leaves the map one word short of
            // its 16-byte size, and that word is padding.
            if new_kind_words.is_multiple_of(2) {
                write(end, 0);
            }
        }
        to as *mut u8
    }

    /// The map at `source` without the `drops` entries at `slot`.
    #[inline(always)]
    fn copy_without(&mut self, source: *const u8, slot: usize, drops: usize) -> *mut u8 {
        let count = unsafe { map_count(source) };
        let new_count = count - drops;
        let size = map_size_for_count(new_count);
        let p = self.alloc_at(RuntimeAllocSite::FlatMap, size);
        unsafe {
            if new_count == count {
                copy_nonoverlapping(source, p, size);
                return p;
            }
            let to = StoredEntries::of(p, new_count);
            let from = StoredEntries::of(source as *mut u8, count);
            let kept = Kept {
                before: slot,
                from: slot + drops,
                to: slot,
                after: count - slot - drops,
            };
            write(p as *mut u64, map_header_word(new_count));
            to.clear_kind_padding(new_count);
            kept.copy(from.tags, to.tags);
            kept.copy(from.keys, to.keys);
            kept.copy(from.values, to.values);
        }
        p
    }

    /// Mark what `word` of `kind` names shared, as a container that takes it
    /// must. An unmarked inline binary is marked here; a marked one, which a
    /// read-only literal always is, is not written.
    #[inline(always)]
    pub(super) fn publish_stored(&mut self, word: u64, kind: u64) {
        if kind == u64::from(ValueKind::BITSTRING.tag()) {
            let addr = heap_word_addr(word) as *mut u64;
            let header = unsafe { read(addr) };
            if header & BINARY_SHARED_MASK == 0 {
                unsafe { write(addr, header | BINARY_SHARED_MASK) };
                self.count_binary_shared(true);
            }
        } else if let Some(kind) = ValueKind::new(kind as u8)
            && matches!(kind, ValueKind::LIST | ValueKind::STRUCT | ValueKind::BINVIEW)
        {
            self.publish_contained_parts(word, kind);
        }
    }
}

/// The bits of an entry's kind byte that hold its value's kind; the key's kind
/// is above them.
const VALUE_KIND_BITS: u8 = 0xf;

/// Stores the value `word`, whose kind is the low bits of `tag`, in slot
/// `slot` of the flat map of `count` entries at `map`. The key and its kind
/// stay.
///
/// # Safety
///
/// `map` must be a flat map of `count` entries that nothing else reads while
/// this writes, and `slot` one of its slots.
#[inline(always)]
pub(super) unsafe fn store_value(map: *mut u64, count: usize, slot: usize, word: u64, tag: u8) {
    unsafe {
        let kinds = (map.add(1) as *mut u8).add(slot);
        write(kinds, (read(kinds) & !VALUE_KIND_BITS) | (tag & VALUE_KIND_BITS));
        write(map.add(1 + count.div_ceil(8) + count + slot), word);
    }
}

/// Writes the kind bytes at `from`, `kind_words` words of them, to `to` with
/// `tag` put in at byte `slot` and every later byte moved up by one. The
/// bytes are handled a word at a time: a byte that leaves the top of one word
/// is carried into the bottom of the next.
///
/// # Safety
///
/// `from` must hold `kind_words` words and `to` have room for
/// `new_kind_words`, which is `kind_words` or one more.
#[inline(always)]
unsafe fn insert_kind_byte(
    from: *const u64,
    kind_words: usize,
    to: *mut u64,
    new_kind_words: usize,
    slot: usize,
    tag: u8,
) {
    let (slot_word, shift) = (slot / 8, 8 * (slot % 8) as u32);
    let mut carry = 0;
    let mut i = 0;
    while i < new_kind_words {
        let old = if i < kind_words {
            unsafe { read(from.add(i)) }
        } else {
            0
        };
        let new = if i < slot_word {
            old
        } else if i == slot_word {
            let from_slot = u64::MAX << shift;
            (old & !from_slot) | (u64::from(tag) << shift) | ((old & from_slot) << 8)
        } else {
            (old << 8) | carry
        };
        if i >= slot_word {
            carry = old >> 56;
        }
        unsafe { write(to.add(i), new) };
        i += 1;
    }
}

/// Copies `count` words and answers where each run ended. The read is volatile
/// so the loop stays a loop over words: read plainly, it is compiled to a call
/// that copies bytes, and an insert makes three such runs of a few words each.
///
/// # Safety
///
/// `from` must be readable and `to` writable for `count` words.
#[inline(always)]
unsafe fn copy_words(mut from: *const u64, mut to: *mut u64, count: usize) -> (*const u64, *mut u64) {
    let mut left = count;
    while left != 0 {
        unsafe {
            write(to, std::ptr::read_volatile(from));
            from = from.add(1);
            to = to.add(1);
        }
        left -= 1;
    }
    (from, to)
}

/// The entries an edit keeps: `before` of them from the front of the source,
/// and `after` of them from slot `from` of the source to slot `to`.
struct Kept {
    before: usize,
    from: usize,
    to: usize,
    after: usize,
}

impl Kept {
    /// Copy the kept items of one of a flat map's arrays.
    ///
    /// # Safety
    ///
    /// `source` must hold `from + after` items and `dest` have room for
    /// `to + after`, and the two must not overlap.
    unsafe fn copy<T: Copy>(&self, source: *const T, dest: *mut T) {
        unsafe {
            copy_nonoverlapping(source, dest, self.before);
            copy_nonoverlapping(source.add(self.from), dest.add(self.to), self.after);
        }
    }
}

/// What a flat map's writer changes as it copies: at slot `at` of the
/// source it leaves out `drops` entries (none or one) and writes `puts`.
pub(super) struct Edit {
    at: usize,
    drops: usize,
    puts: Option<StoredEntry>,
}

impl Edit {
    /// Every entry is copied.
    pub(super) const NONE: Self = Self {
        at: 0,
        drops: 0,
        puts: None,
    };

    /// A new entry goes in ahead of the entry at `at`.
    pub(super) fn insert(at: usize, entry: StoredEntry) -> Self {
        Self {
            at,
            drops: 0,
            puts: Some(entry),
        }
    }

    /// The entry at `at` gives way to a new one.
    pub(super) fn replace(at: usize, entry: StoredEntry) -> Self {
        Self {
            at,
            drops: 1,
            puts: Some(entry),
        }
    }

    /// The entry at `at` is left out.
    pub(super) fn skip(at: usize) -> Self {
        Self {
            at,
            drops: 1,
            puts: None,
        }
    }
}

const BITSTRING: u64 = ValueKind::BITSTRING.tag() as u64;
const BINVIEW: u64 = ValueKind::BINVIEW.tag() as u64;
const INT: u64 = ValueKind::INT.tag() as u64;
const ATOM: u64 = ValueKind::ATOM.tag() as u64;
const NULL: u64 = ValueKind::NULL.tag() as u64;
const FLOAT: u64 = ValueKind::FLOAT.tag() as u64;

/// The bits of a binary's length field that count bits past its last whole
/// byte. A binary of whole bytes has none set.
const PARTIAL_BYTE_BITS: u64 = 0x7 << BITSTRING_BIT_LEN_SHIFT;

/// The bits of an atom's word that name it.
const ATOM_WORD_MASK: u64 = 0xffff_ffff;

/// How many 64-bit words hold the bits a binary's length field counts.
#[inline(always)]
fn data_words(len_field: u64) -> usize {
    ((len_field + (63 << BITSTRING_BIT_LEN_SHIFT)) >> (BITSTRING_BIT_LEN_SHIFT + 6)) as usize
}

/// The order of two inline binaries of whole bytes, the first at `entry`,
/// the second at `key` with length field `key_len`: their bytes as big-endian
/// words, a binary's zero padding standing in past its end, then the length.
/// The reads are volatile so the loop stays a loop over words: read plainly,
/// it is compiled to a call that compares bytes, which costs more than these
/// one or two words do.
#[inline(always)]
unsafe fn inline_binary_order(entry: *const u64, key: *const u64, key_len: u64) -> Ordering {
    let entry_len = unsafe { read(entry) } & BITSTRING_HEADER_LEN_MASK;
    let words = data_words(entry_len.min(key_len));
    let mut at = 1;
    while at <= words {
        let (a, b) = unsafe { (read_volatile(entry.add(at)), read_volatile(key.add(at))) };
        if a != b {
            return a.swap_bytes().cmp(&b.swap_bytes());
        }
        at += 1;
    }
    entry_len.cmp(&key_len)
}

/// The word a container stores for `stored`: a heap value's address, an
/// atom's id, and for every other kind the word as it stands.
#[inline(always)]
pub(super) fn stored_word(stored: Stored) -> u64 {
    match stored.kind {
        INT | FLOAT => stored.word,
        ATOM => stored.word & ATOM_WORD_MASK,
        NULL => 0,
        _ if stored.value_kind().is_heap() => stored.word & AnyValueRefPacking::current().payload_mask(),
        _ => stored.word,
    }
}

impl Heap {
    /// Where `key` is among the `count` entries at `map`, or where it goes.
    /// A one-word key is first looked for by its word; an inline binary of
    /// whole bytes is ordered here; every other key is ordered by the one
    /// term comparator.
    #[inline(always)]
    pub(super) unsafe fn flat_slot(&self, map: *const u64, count: usize, word: u64, kind: u64) -> Result<usize, usize> {
        let tags = unsafe { map.add(1) } as *const u8;
        let keys = unsafe { map.add(1 + count.div_ceil(8)) };
        if kind == INT || kind == ATOM {
            let mut slot = 0;
            while slot < count {
                if unsafe { read(keys.add(slot)) } == word && u64::from(unsafe { read(tags.add(slot)) } >> 4) == kind {
                    return Ok(slot);
                }
                slot += 1;
            }
        } else if kind == BITSTRING {
            let key_addr = heap_word_addr(word) as *const u64;
            let key_header = unsafe { read(key_addr) };
            if key_header & PARTIAL_BYTE_BITS == 0 {
                let key_len = key_header & BITSTRING_HEADER_LEN_MASK;
                let mut slot = 0;
                while slot < count {
                    let entry_kind = u64::from(unsafe { read(tags.add(slot)) } >> 4);
                    if entry_kind == BITSTRING {
                        let entry = heap_word_addr(unsafe { read(keys.add(slot)) }) as *const u64;
                        if entry == key_addr {
                            return Ok(slot);
                        }
                        if unsafe { read(entry) } & PARTIAL_BYTE_BITS != 0 {
                            return self.find_or_place_stored(map as *const u8, word, ValueKind::BITSTRING);
                        }
                        match unsafe { inline_binary_order(entry, key_addr, key_len) } {
                            Ordering::Less => {}
                            Ordering::Equal => return Ok(slot),
                            Ordering::Greater => return Err(slot),
                        }
                    } else if entry_kind == BINVIEW {
                        return self.find_or_place_stored(map as *const u8, word, ValueKind::BITSTRING);
                    }
                    slot += 1;
                }
                return Err(count);
            }
        }
        self.find_or_place_stored(map as *const u8, word, ValueKind::new(kind as u8).expect("stored kind"))
    }

    /// The flat map `map_word` names with `key` bound to `value`: a new map,
    /// so a read-only literal is copied and never written. `None` leaves the
    /// put to [`Heap::map_put_slot`]: a trie, a struct, a map that would
    /// outgrow the flat layout.
    #[inline(always)]
    pub(crate) fn flat_put_stored(&mut self, map_word: u64, key: Stored, value: Stored) -> Option<u64> {
        if key.kind == NULL || heap_kind_from_tagged(map_word) != Some(ValueKind::MAP) {
            return None;
        }
        let key_word = stored_word(key);
        let value_word = stored_word(value);
        debug_assert_eq!(key_word, key.value("flat put key").raw());
        debug_assert_eq!(value_word, value.value("flat put value").raw());
        let map = heap_word_addr(map_word) as *const u64;
        let header = unsafe { read(map) };
        if header & MAP_NOT_FLAT_MASK != 0 {
            return None;
        }
        let count = (header >> MAP_HEADER_FIELD_SHIFT) as usize;
        let entry = StoredEntry {
            tag: ((key.kind << 4) | value.kind) as u8,
            key: key_word,
            value: value_word,
        };
        match unsafe { self.flat_slot(map, count, key_word, key.kind) } {
            Ok(slot) => Some(heap_object_word(
                self.write_flat_map(map as *const u8, Edit::replace(slot, entry)),
                ValueKind::MAP,
            )),
            Err(_) if count == MAP_FLAT_MAX => None,
            Err(slot) => Some(heap_object_word(
                self.write_flat_map(map as *const u8, Edit::insert(slot, entry)),
                ValueKind::MAP,
            )),
        }
    }
}
