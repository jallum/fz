//! `%{base | key => value, ...}`: one copy of the base, then one store per
//! entry.
//!
//! The copy is a published map from its first word, and until the last store
//! has answered nothing but the update names it, so a store writes it where
//! it stands. Compiled code makes every value before it asks for the copy and
//! asks for nothing else until the last store, so no collection runs in
//! between. A collection promotes the young objects it keeps, and a store
//! into a promoted object is refused in a debug build
//! (`Heap::assert_written_object_is_young`).
//!
//! An update only replaces. A key the base lacks is the miss: the store
//! answers `0`, every later store passes it on, and the caller raises
//! `KeyError`.

use super::Heap;
use super::map_boundary::stored_word;
use super::map_boundary::{Edit, store_value};
use super::map_view::{MapLayout, update_layout};
use crate::any_value::{AnyValueRef, Stored, ValueKind, heap_object_word, map_count};

impl Heap {
    /// The map an update of `base` stores into. A flat map and a struct are
    /// copied, so replacing a struct's fields keeps it that struct. A trie is
    /// answered as it is: each store copies one path of it.
    pub fn map_update_copy(&mut self, base: AnyValueRef) -> u64 {
        match self.expect_map_layout(base, "map update base") {
            MapLayout::Struct { object, schema_id } => self.alloc_struct_update(object, schema_id),
            MapLayout::Trie(root) => heap_object_word(root, ValueKind::MAP),
            MapLayout::Entries(base) => heap_object_word(self.write_flat_map(base, Edit::NONE), ValueKind::MAP),
        }
    }

    /// Replace the value under `key` in the update's map `map`, and answer
    /// the map the next store takes: the finished map after the last. `0`
    /// when `map` has no such key, and for `0`.
    ///
    /// # Safety
    /// `map` must be what `map_update_copy` or the store before this one
    /// answered, with no collection since the copy. `key` and `value` must be
    /// finite immutable terms.
    pub unsafe fn map_update_store(&mut self, map: u64, key: Stored, value: Stored) -> u64 {
        match update_layout(map) {
            None => 0,
            Some(MapLayout::Entries(flat)) if self.flat_update_store(flat, key, value) => map,
            Some(MapLayout::Entries(_)) => 0,
            Some(MapLayout::Struct { object, schema_id }) => self.struct_update_store(
                object,
                schema_id,
                key.value("map update key"),
                value.value("map update value"),
            ),
            Some(MapLayout::Trie(root)) => {
                let key = key.value("map update key");
                match self.find(root, key) {
                    Some(_) => self.trie_put(root, key, value.value("map update value")),
                    None => 0,
                }
            }
        }
    }

    /// Store `value` in the slot of the flat map at `map` that holds `key`.
    /// False when it holds no such key, and nothing is stored.
    fn flat_update_store(&mut self, map: *mut u8, key: Stored, value: Stored) -> bool {
        self.assert_written_object_is_young(map);
        let count = unsafe { map_count(map) };
        let Ok(slot) = (unsafe { self.flat_slot(map as *const u64, count, stored_word(key), key.kind) }) else {
            return false;
        };
        let word = stored_word(value);
        self.publish_stored(word, value.kind);
        unsafe { store_value(map as *mut u64, count, slot, word, value.kind as u8) };
        true
    }
}
