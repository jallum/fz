//! Where a flat map's copy ends in machine code.
//!
//! A flat map is put, replaced, deleted from and updated by one writer,
//! `Heap::write_flat_map`, which copies the source map around an `Edit`. The
//! release build flattens it into each of its callers (`map_put_slot` and the
//! other map operations), so each caller's machine function holds the copy
//! and nothing else of it.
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
    AnyValue, MAP_FLAT_MAX, ValueKind, map_count, map_header_word, map_pack_tag, map_size_for_count,
};
use std::ptr::{copy_nonoverlapping, write};

impl Heap {
    /// A flat map of the entries of the flat map at `source`, changed by
    /// `edit`. An edit that keeps the count copies the map whole; one that
    /// changes it copies each array around the slot. The entries kept were
    /// shared when they were first stored, so only a new entry is published.
    #[inline(always)]
    pub(super) fn write_flat_map(&mut self, source: *const u8, edit: Edit) -> *mut u8 {
        let count = unsafe { map_count(source) };
        let puts = usize::from(edit.puts.is_some());
        let new_count = count - edit.drops + puts;
        debug_assert!(
            new_count <= MAP_FLAT_MAX,
            "a flat map holds at most {MAP_FLAT_MAX} entries"
        );
        let put = if let Some((key, value)) = edit.puts {
            assert_ne!(key.kind(), ValueKind::NULL, "unpublished map key");
            self.publish_contained_parts(key.raw(), key.kind());
            self.publish_contained_parts(value.raw(), value.kind());
            Some(StoredEntry {
                tag: map_pack_tag(key.kind(), value.kind()),
                key: key.raw(),
                value: value.raw(),
            })
        } else {
            None
        };
        let size = map_size_for_count(new_count);
        let p = self.alloc_at(RuntimeAllocSite::FlatMap, size);
        unsafe {
            let to = StoredEntries::of(p, new_count);
            if new_count == count {
                copy_nonoverlapping(source, p, size);
            } else {
                let from = StoredEntries::of(source as *mut u8, count);
                let kept = Kept {
                    before: edit.at,
                    from: edit.at + edit.drops,
                    to: edit.at + puts,
                    after: count - edit.at - edit.drops,
                };
                write(p as *mut u64, map_header_word(new_count));
                to.clear_kind_padding(new_count);
                kept.copy(from.tags, to.tags);
                kept.copy(from.keys, to.keys);
                kept.copy(from.values, to.values);
            }
            if let Some(entry) = put {
                to.write(edit.at, entry);
            }
        }
        p
    }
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
    puts: Option<(AnyValue, AnyValue)>,
}

impl Edit {
    /// Every entry is copied.
    pub(super) const NONE: Self = Self {
        at: 0,
        drops: 0,
        puts: None,
    };

    /// A new entry goes in ahead of the entry at `at`.
    pub(super) fn insert(at: usize, key: AnyValue, value: AnyValue) -> Self {
        Self {
            at,
            drops: 0,
            puts: Some((key, value)),
        }
    }

    /// The entry at `at` gives way to a new one.
    pub(super) fn replace(at: usize, key: AnyValue, value: AnyValue) -> Self {
        Self {
            at,
            drops: 1,
            puts: Some((key, value)),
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
