//! A map read the same way whichever layout holds it.
//!
//! A map has three physical layouts. The entries layout is a sorted array of
//! key/value pairs. The trie layout is a hash array mapped trie, for a map of
//! more than `MAP_FLAT_MAX` entries (see `map_trie`). The
//! struct layout is a schema-backed object: a named
//! struct's keys are its schema's fields plus `__struct__`, which answers the
//! module. Which layout a value has is invisible to the language, so every map
//! operation reads through `MapLayout` and never asks for one layout by name.
//!
//! Writes keep the struct layout while the struct stays the struct it is:
//! replacing a field copies the object. Adding a key, removing one, or naming
//! another module under `__struct__` leaves the schema, so the result is
//! published in the entries layout with `__struct__` a real key.

use std::rc::Rc;

use super::Heap;
use super::schema::NamedSchema;
use super::schema::SchemaIdentity;
use super::struct_reading::{KeyHit, KeySlot, StructReading};
use crate::alloc_site::RuntimeAllocSite;
use crate::any_value::{
    AnyValue, AnyValueRef, ListCons, MAP_HEADER_FIELD_SHIFT, STRUCT_PAYLOAD_OFFSET, SlotLayout, Stored, ValueKind,
    heap_object_word, map_addr_from_tagged, map_count, map_entries, map_entry, map_for_each_entry_from,
    map_header_is_trie, map_key_kind, map_key_tag, map_keys_ptr, map_node_child, map_node_child_count,
    map_node_entry_count, map_slot, map_tag_ptr, map_value_kind, map_value_tag, map_values_ptr,
    struct_addr_from_tagged, struct_field_kind_slot, struct_field_raw_slot, struct_map_keys_of_header,
    struct_schema_id, struct_size_for_payload,
};
use crate::heap::map_slot_refs;
use crate::module_name::{ModuleName, STRUCT_MODULE_FIELD};
use std::ptr::{read, write};

/// Which part of each entry a map's list holds: `Map.keys`, `Map.values` or
/// `Map.to_list`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapPart {
    Keys,
    Values,
    Pairs,
}

const LIST_CELL_SIZE: usize = size_of::<ListCons>();

/// Where a tuple's parts go: its header word, its size in bytes, and the
/// payload offset of its kind bytes.
#[derive(Clone, Copy)]
struct TupleShape {
    header: u64,
    size: usize,
    kinds: u32,
}

impl TupleShape {
    /// Zeroes the bytes after the word of kind bytes, which an odd number of
    /// fields leaves to round the tuple up to whole 16-byte slots.
    ///
    /// # Safety
    ///
    /// `object` is a tuple of this shape, under construction.
    unsafe fn clear_slack(&self, object: *mut u8) {
        let used = STRUCT_PAYLOAD_OFFSET + self.kinds as usize + 8;
        unsafe { std::ptr::write_bytes(object.add(used), 0, self.size - used) };
    }
}

/// A map's list as it is built, last entry first: the address of its first
/// cell so far (0 while it is empty), the entries still to list, and the
/// records the heap has placed for them and not yet filled. A record is one
/// list cell, or a pair followed by its cell.
struct Listing {
    part: MapPart,
    pair: Option<TupleShape>,
    first: u64,
    unlisted: usize,
    next: *mut u8,
    room: usize,
}

impl Listing {
    fn new(part: MapPart, pair: Option<TupleShape>, entries: usize) -> Self {
        Listing {
            part,
            pair,
            first: 0,
            unlisted: entries,
            next: std::ptr::null_mut(),
            room: 0,
        }
    }

    fn record_size(&self) -> usize {
        self.pair.map_or(0, |pair| pair.size) + LIST_CELL_SIZE
    }
}

/// The entries one batch of `Heap::map_batch` holds, at most.
pub const MAP_BATCH_LEN: usize = 32;

/// One batch of `{key, value, next}` tuples as it is written, front to back,
/// in runs of tuples side by side. A tuple's `next` is the tuple placed after
/// it, written when that tuple is placed; the last tuple's is written when the
/// batch ends.
struct Batch {
    shape: TupleShape,
    first: u64,
    last: *mut u8,
    next: *mut u8,
    room: usize,
    unwritten: usize,
}

impl Batch {
    fn new(shape: TupleShape, entries: usize) -> Self {
        Batch {
            shape,
            first: 0,
            last: std::ptr::null_mut(),
            next: std::ptr::null_mut(),
            room: 0,
            unwritten: entries,
        }
    }

    /// Makes the last tuple written lead to `next`, a word and its kind.
    fn link_last(&self, next: (u64, ValueKind)) {
        if self.last.is_null() {
            return;
        }
        unsafe {
            write(struct_field_raw_slot(self.last, 16), next.0);
            write(struct_field_kind_slot(self.last, self.shape.kinds).add(2), next.1.tag());
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapLayout {
    /// A flat array of entries in key order.
    Entries(*mut u8),
    /// The root of a trie, whose entries are in trie order.
    Trie(*mut u8),
    Struct {
        object: AnyValueRef,
        schema_id: u32,
    },
}

impl Heap {
    /// The layout of `value` when it is a map, in either layout; `None` for
    /// every other value, a tuple included.
    pub fn map_layout(&self, value: AnyValueRef) -> Option<MapLayout> {
        match value.tag() {
            ValueKind::MAP => value.map_addr().ok().map(|addr| {
                if unsafe { map_header_is_trie(addr as *const u8) } {
                    MapLayout::Trie(addr)
                } else {
                    MapLayout::Entries(addr)
                }
            }),
            ValueKind::STRUCT => {
                let addr = value.struct_addr().ok()?;
                let schema_id = unsafe { struct_schema_id(addr as *const u8) };
                self.schemas.borrow().map_keys(schema_id).map(|_| MapLayout::Struct {
                    object: value,
                    schema_id,
                })
            }
            _ => None,
        }
    }

    /// Whether `value` is in the struct layout of the struct named `module`.
    pub fn has_struct_layout_of(&self, value: AnyValueRef, module: &ModuleName) -> bool {
        let Ok(addr) = value.struct_addr() else {
            return false;
        };
        let schema_id = unsafe { struct_schema_id(addr as *const u8) };
        matches!(&self.schemas.borrow().get(schema_id).identity, SchemaIdentity::Named(name) if name == module)
    }

    /// The struct schema of the module `value` names. A struct names its
    /// own; a map in the entries layout names the atom under `__struct__`.
    pub fn named_schema(&self, value: AnyValueRef) -> NamedSchema {
        match self.map_layout(value) {
            Some(MapLayout::Struct { schema_id, .. }) => NamedSchema::Schema(schema_id),
            Some(MapLayout::Entries(addr) | MapLayout::Trie(addr)) => self.entries_named_schema(addr),
            None => NamedSchema::None,
        }
    }

    fn entries_named_schema(&self, addr: *mut u8) -> NamedSchema {
        let key = AnyValue::atom(self.node.intern_atom(STRUCT_MODULE_FIELD));
        let Some((node, slot)) = self.find(addr, key) else {
            return NamedSchema::None;
        };
        let (_, module) = unsafe { map_slot(node, slot) };
        if module.kind() != ValueKind::ATOM {
            return NamedSchema::None;
        }
        let atom = module.raw() as u32;
        if let Some(schema_id) = self.module_schemas.borrow().get(&atom) {
            return NamedSchema::Schema(*schema_id);
        }
        let declared = self
            .node
            .atom_name(atom)
            .and_then(|name| ModuleName::from_atom_name(name.as_str()))
            .and_then(|module| self.schemas.borrow().named(&module));
        match declared {
            Some(schema_id) => {
                self.module_schemas.borrow_mut().insert(atom, schema_id);
                NamedSchema::Schema(schema_id)
            }
            None => NamedSchema::Undeclared,
        }
    }

    /// The struct a map in the entries layout spells: the module it names
    /// and that struct's fields in declaration order, when its keys are
    /// exactly the struct's.
    pub fn entries_spelling_a_struct(&self, map: AnyValueRef) -> Option<(ModuleName, Vec<(String, AnyValue)>)> {
        let addr = map.map_addr().ok()?;
        let NamedSchema::Schema(schema_id) = self.entries_named_schema(addr) else {
            return None;
        };
        let reading = self.struct_reading(schema_id);
        if unsafe { map_count(addr) } != reading.len() {
            return None;
        }
        let schemas = self.schemas.borrow();
        let schema = schemas.get(schema_id);
        let SchemaIdentity::Named(module) = &schema.identity else {
            return None;
        };
        let mut fields = vec![None; schema.fields.len()];
        for (atom, key) in reading.keys() {
            let (node, slot) = self.find(addr, AnyValue::atom(atom))?;
            if let KeySlot::Field(field) = key {
                let name = schema.fields[field.field].name.clone()?;
                fields[field.field] = Some((name, unsafe { map_slot(node, slot) }.1));
            }
        }
        Some((module.clone(), fields.into_iter().collect::<Option<_>>()?))
    }

    /// The layout of a value the compiled program has proven is a map: a map
    /// extern declares `map` for it, so the runtime reads the layout and does
    /// not ask again. A debug build checks the promise.
    pub fn expect_map_layout(&self, value: AnyValueRef, context: &str) -> MapLayout {
        debug_assert!(
            self.map_layout(value).is_some(),
            "{context}: expected a map, found {:?}",
            value.tag()
        );
        let addr = value.cleared_addr();
        match value.tag() {
            ValueKind::MAP if unsafe { map_header_is_trie(addr as *const u8) } => MapLayout::Trie(addr),
            ValueKind::MAP => MapLayout::Entries(addr),
            _ => MapLayout::Struct {
                object: value,
                schema_id: unsafe { struct_schema_id(addr as *const u8) },
            },
        }
    }

    /// The entries of `layout`. Constant time in every layout: a trie keeps its
    /// total in its root.
    #[inline]
    pub fn map_view_count(&self, layout: MapLayout) -> usize {
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => unsafe { map_count(addr) },
            MapLayout::Struct { object, schema_id } => {
                let header = unsafe { read(struct_addr(object) as *const u64) };
                struct_map_keys_of_header(header).unwrap_or_else(|| self.struct_map_keys_from_schema(schema_id))
            }
        }
    }

    /// A struct too wide for its header's count field asks its schema. Kept out of line so
    /// that a flat map's count stays inlined where it is asked.
    #[cold]
    #[inline(never)]
    fn struct_map_keys_from_schema(&self, schema_id: u32) -> usize {
        self.schemas
            .borrow()
            .map_keys(schema_id)
            .expect("a map-layout struct has map keys")
            .len()
    }

    /// The entry at `index` in the map's own order: key order for an entries
    /// layout and a struct, trie order for a trie. A trie finds it by skipping
    /// whole children by their totals, so reading every entry by index costs
    /// more than `map_view_entries`.
    pub fn map_view_entry(&self, layout: MapLayout, index: usize) -> (AnyValue, AnyValue) {
        assert!(index < self.map_view_count(layout), "map entry index out of bounds");
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => unsafe { map_entry(addr, index) },
            MapLayout::Struct { object, schema_id } => {
                self.struct_entry(struct_addr(object), self.struct_reading(schema_id), index)
            }
        }
    }

    /// Every entry, in the map's own order, in one pass.
    pub fn map_view_entries(&self, layout: MapLayout) -> Vec<(AnyValue, AnyValue)> {
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => unsafe { map_entries(addr) },
            MapLayout::Struct { object, schema_id } => {
                let reading = self.struct_reading(schema_id);
                let addr = struct_addr(object);
                (0..reading.len())
                    .map(|index| self.struct_entry(addr, reading, index))
                    .collect()
            }
        }
    }

    /// The map as a list of `part` of each entry, in the map's own order, in
    /// one pass. Each element is the word and kind the map stores, placed in
    /// its cell or tuple field as it is; nothing is decoded or boxed. The list
    /// is built from its end, so a node's children are listed last to first
    /// before its own entries, last to first.
    pub fn map_list(&mut self, map: AnyValueRef, part: MapPart) -> AnyValueRef {
        let layout = self.expect_map_layout(map, "map list");
        let pair = (part == MapPart::Pairs).then(|| self.tuple_shape(2));
        let mut listing = Listing::new(part, pair, self.map_view_count(layout));
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => unsafe { self.list_node(addr, &mut listing) },
            MapLayout::Struct { object, schema_id } => {
                // The walk writes through `self`, so the reading is held through the node's own handle.
                let node = Rc::clone(&self.node);
                let reading = node.struct_readings().of(schema_id);
                let addr = struct_addr(object);
                for index in (0..reading.len()).rev() {
                    let (key, value) = self.struct_entry(addr, reading, index);
                    let entry = ((key.raw(), key.kind()), (value.raw(), value.kind()));
                    self.list_part(&mut listing, part, entry);
                }
            }
        }
        debug_assert_eq!(listing.unlisted, 0, "every entry is listed");
        if listing.first == 0 {
            return AnyValueRef::empty_list();
        }
        AnyValueRef::from_heap_object(ValueKind::LIST, listing.first as *const u8).expect("a listed map is a list")
    }

    /// Lists the entries of the node at `addr` and of its children, last
    /// entry first, so the list reads them in node order.
    ///
    /// # Safety
    ///
    /// `addr` is a node of a published map.
    unsafe fn list_node(&mut self, addr: *const u8, listing: &mut Listing) {
        for child in (0..unsafe { map_node_child_count(addr) }).rev() {
            unsafe { self.list_node(map_node_child(addr, child), listing) };
        }
        let count = unsafe { map_node_entry_count(addr) };
        let (tags, keys, values) = unsafe {
            (
                map_tag_ptr(addr),
                map_keys_ptr(addr, count),
                map_values_ptr(addr, count),
            )
        };
        let entry = |slot: usize| unsafe {
            let tag = read(tags.add(slot));
            (
                (read(keys.add(slot)), map_key_kind(tag)),
                (read(values.add(slot)), map_value_kind(tag)),
            )
        };
        match listing.part {
            MapPart::Keys => (0..count)
                .rev()
                .for_each(|slot| self.list_part(listing, MapPart::Keys, entry(slot))),
            MapPart::Values => (0..count)
                .rev()
                .for_each(|slot| self.list_part(listing, MapPart::Values, entry(slot))),
            MapPart::Pairs => (0..count)
                .rev()
                .for_each(|slot| self.list_part(listing, MapPart::Pairs, entry(slot))),
        }
    }

    /// Puts `part` of one entry, given as its key's and its value's words and
    /// kinds, in front of the list. Inlined where `part` is a constant, so each
    /// part's loop carries only its own work.
    #[inline(always)]
    fn list_part(&mut self, listing: &mut Listing, part: MapPart, (key, value): ((u64, ValueKind), (u64, ValueKind))) {
        if listing.room == 0 {
            let cell = (RuntimeAllocSite::ListConsStorage, LIST_CELL_SIZE);
            (listing.next, listing.room) = match listing.pair {
                None => self.alloc_run_at(&[cell], listing.unlisted),
                Some(pair) => self.alloc_run_at(&[(RuntimeAllocSite::Struct, pair.size), cell], listing.unlisted),
            };
        }
        let record = listing.next;
        listing.next = unsafe { record.add(listing.record_size()) };
        listing.room -= 1;
        listing.unlisted -= 1;
        // A key or a value the map holds is now held by the list too, so it is
        // published; a new pair is held by its cell alone.
        let (head, cell) = match part {
            MapPart::Keys | MapPart::Values => {
                let head = if part == MapPart::Keys { key } else { value };
                self.publish_contained_parts(head.0, head.1);
                (head, record)
            }
            MapPart::Pairs => {
                let pair = listing.pair.expect("a pair's shape");
                (self.write_pair(record, pair, key, value), unsafe {
                    record.add(pair.size)
                })
            }
        };
        unsafe { write(cell as *mut ListCons, ListCons::to_addr(head.0, head.1, listing.first)) };
        listing.first = cell as u64;
    }

    /// The next batch of the map from entry `index` on, as a `{key, value, next}`
    /// tuple holding the first of at most `MAP_BATCH_LEN` entries, in the map's
    /// own order. A `next` is the following tuple of the batch; the last one's
    /// is the continuation `[end | map]`, a list whose head is the index of the
    /// first entry the batch leaves and whose tail is the map, when entries
    /// remain, and the atom `none` when none do. Each key and value is the word
    /// and kind the map stores.
    pub fn map_batch(&mut self, map: AnyValueRef, index: usize) -> AnyValueRef {
        let layout = self.expect_map_layout(map, "map batch");
        let count = self.map_view_count(layout);
        assert!(index < count, "a batch starts at an entry of the map");
        let end = count.min(index + MAP_BATCH_LEN);
        let mut batch = Batch::new(self.tuple_shape(3), end - index);
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => unsafe {
                map_for_each_entry_from(addr, index, end - index, &mut |key, key_kind, value, value_kind| {
                    self.write_triple(&mut batch, (key, key_kind), (value, value_kind))
                })
            },
            MapLayout::Struct { object, schema_id } => {
                // The walk writes through `self`, so the reading is held through the node's own handle.
                let node = Rc::clone(&self.node);
                let reading = node.struct_readings().of(schema_id);
                let addr = struct_addr(object);
                for slot in index..end {
                    let (key, value) = self.struct_entry(addr, reading, slot);
                    self.write_triple(&mut batch, (key.raw(), key.kind()), (value.raw(), value.kind()));
                }
            }
        }
        debug_assert_eq!(batch.unwritten, 0, "every entry of the batch is written");
        let rest = self.batch_rest(map, end, count);
        batch.link_last(rest);
        AnyValueRef::from_heap_object(ValueKind::STRUCT, batch.first as *const u8).expect("a batch is a tuple")
    }

    /// What follows a batch that ends before entry `end` of `count`.
    fn batch_rest(&mut self, map: AnyValueRef, end: usize, count: usize) -> (u64, ValueKind) {
        if end == count {
            let none = self.node.intern_atom("none");
            return (u64::from(none), ValueKind::ATOM);
        }
        let map = AnyValue::from_ref(map).expect("a map is a value");
        let rest = self.alloc_list_cons_any(AnyValue::int(end as i64), map);
        (rest.storage_raw().expect("list word"), ValueKind::LIST)
    }

    /// Places the next tuple of `batch`: `key` and `value` are held by it as
    /// well as by the map, so each is published.
    fn write_triple(&mut self, batch: &mut Batch, key: (u64, ValueKind), value: (u64, ValueKind)) {
        if batch.room == 0 {
            let tuple = (RuntimeAllocSite::Struct, batch.shape.size);
            (batch.next, batch.room) = self.alloc_run_at(&[tuple], batch.unwritten);
        }
        let tuple = batch.next;
        batch.next = unsafe { tuple.add(batch.shape.size) };
        batch.room -= 1;
        batch.unwritten -= 1;
        self.publish_contained_parts(key.0, key.1);
        self.publish_contained_parts(value.0, value.1);
        let kinds = u64::from(key.1.tag()) | u64::from(value.1.tag()) << 8 | u64::from(ValueKind::STRUCT.tag()) << 16;
        unsafe {
            batch.shape.clear_slack(tuple);
            write(tuple as *mut u64, batch.shape.header);
            write(struct_field_raw_slot(tuple, 0), key.0);
            write(struct_field_raw_slot(tuple, 8), value.0);
            write(struct_field_kind_slot(tuple, batch.shape.kinds) as *mut u64, kinds);
        }
        batch.link_last((tuple as u64, ValueKind::STRUCT));
        if batch.first == 0 {
            batch.first = tuple as u64;
        }
        batch.last = tuple;
    }

    /// The `arity`-tuple's schema and the bytes one takes.
    fn tuple_shape(&mut self, arity: usize) -> TupleShape {
        let schema = self.schemas.borrow_mut().tuple(arity);
        let schemas = self.schemas.borrow();
        let tuple = schemas.get(schema);
        let size = struct_size_for_payload(tuple.allocation_payload_size());
        assert!(
            tuple.size.is_multiple_of(8) && size >= STRUCT_PAYLOAD_OFFSET + tuple.size as usize + 8,
            "a tuple's kind bytes fill one word, right after its fields"
        );
        TupleShape {
            header: schemas.struct_header(schema),
            size,
            kinds: tuple.size,
        }
    }

    /// Writes the `{key, value}` tuple of `pair`'s shape at `object`: its
    /// header, its two fields, and the word that holds their kind bytes.
    #[inline(always)]
    fn write_pair(
        &mut self,
        object: *mut u8,
        pair: TupleShape,
        key: (u64, ValueKind),
        value: (u64, ValueKind),
    ) -> (u64, ValueKind) {
        self.publish_contained_parts(key.0, key.1);
        self.publish_contained_parts(value.0, value.1);
        let kinds = u64::from(key.1.tag()) | u64::from(value.1.tag()) << 8;
        unsafe {
            write(object as *mut u64, pair.header);
            write(struct_field_raw_slot(object, 0), key.0);
            write(struct_field_raw_slot(object, 8), value.0);
            write(struct_field_kind_slot(object, pair.kinds) as *mut u64, kinds);
        }
        (object as u64, ValueKind::STRUCT)
    }

    /// The node and entry slot that hold `key` in the map at `addr`, a flat
    /// map or a trie.
    #[inline]
    pub(super) fn find(&self, addr: *const u8, key: AnyValue) -> Option<(*const u8, usize)> {
        if unsafe { map_header_is_trie(addr) } {
            return self.trie_find(addr, key);
        }
        self.flat_find(addr, key).map(|slot| (addr, slot))
    }

    /// The value under `key`, or `None` when the map lacks it.
    pub fn map_view_get(&mut self, layout: MapLayout, key: AnyValue) -> Option<AnyValueRef> {
        match layout {
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => self
                .find(addr, key)
                .map(|(node, slot)| unsafe { map_slot_refs(node, slot).1 }),
            MapLayout::Struct { object, schema_id } => {
                let hit = self.locate_struct_key(schema_id, key)?;
                Some(self.struct_key_value_ref(object, hit.slot))
            }
        }
    }

    /// The value `map`, a map, binds to `key`, as a ref.
    #[cfg(test)]
    pub fn read_map_value(&mut self, map: AnyValueRef, key: AnyValue) -> Option<AnyValueRef> {
        let layout = self.expect_map_layout(map, "map read");
        self.map_view_get(layout, key)
    }

    /// The value under `key`, as the word and kind its container stores, or
    /// `None` when the map lacks the key. No ref is built: a flat map, a trie
    /// node and a struct each keep the value's word and kind where they are
    /// read.
    pub fn map_view_read(&self, layout: MapLayout, key: Stored) -> Option<Stored> {
        match layout {
            MapLayout::Entries(addr) if key.is_word_key() => unsafe { flat_read_word(addr, key) },
            MapLayout::Entries(addr) | MapLayout::Trie(addr) => {
                let (node, slot) = match key.kind {
                    kind if kind == u64::from(ValueKind::ATOM.tag()) => {
                        self.find_word_key(addr, key.word, ValueKind::ATOM)
                    }
                    kind if kind == u64::from(ValueKind::INT.tag()) => {
                        self.find_word_key(addr, key.word, ValueKind::INT)
                    }
                    _ => self.find(addr, key.value("map read key")),
                }?;
                Some(unsafe { map_slot_stored(node, slot) })
            }
            MapLayout::Struct { object, schema_id } => unsafe {
                self.node
                    .struct_readings()
                    .of(schema_id)
                    .read_key(struct_addr(object), key.word, key.kind)
            },
        }
    }

    /// The map with `key` bound to `value`. A struct keeps its layout when
    /// `key` is one of its fields; any other key leaves the schema. A trie
    /// copies the path to the key's slot.
    pub fn map_view_put(&mut self, layout: MapLayout, key: AnyValue, value: AnyValue) -> AnyValueRef {
        match layout {
            MapLayout::Entries(addr) => entries_ref(self.map_put_entry(addr, key, value)),
            MapLayout::Trie(addr) => entries_ref(self.trie_put(addr, key, value)),
            MapLayout::Struct { object, schema_id } => match self.locate_struct_key(schema_id, key) {
                Some(KeyHit {
                    slot: KeySlot::Field(field),
                    layout,
                    ..
                }) => self.struct_with_field(struct_addr(object), layout, field.offset, value),
                _ => {
                    let entries = self.struct_as_entries(layout);
                    self.map_put_slot(entries, key, value)
                }
            },
        }
    }

    /// The map without `key`; the same map when it lacks `key`.
    pub fn map_view_delete(&mut self, map: AnyValueRef, key: AnyValue) -> AnyValueRef {
        match self.expect_map_layout(map, "map delete") {
            MapLayout::Trie(root) => self.trie_delete(root, key).map_or(map, entries_ref),
            MapLayout::Entries(addr) => match self.flat_find(addr, key) {
                Some(slot) => entries_ref(self.flat_map_without_slot(addr, slot)),
                None => map,
            },
            layout @ MapLayout::Struct { schema_id, .. } => {
                if self.locate_struct_key(schema_id, key).is_none() {
                    return map;
                }
                let entries = self.struct_as_entries(layout);
                self.map_view_delete(entries, key)
            }
        }
    }

    /// The entries of a struct that is leaving its schema, as the map of
    /// them that is not a struct: `__struct__` is a key like the rest.
    #[inline(never)]
    fn struct_as_entries(&mut self, layout: MapLayout) -> AnyValueRef {
        let entries = self.map_view_entries(layout);
        entries_ref(self.alloc_bulk_map_entries(&entries))
    }

    /// The struct `object` copied into an unpublished destination of its own
    /// layout.
    pub(super) fn alloc_struct_update(&mut self, object: AnyValueRef, schema_id: u32) -> u64 {
        let layout = self.node.struct_readings().layout(schema_id);
        heap_object_word(
            unsafe { self.copy_struct(struct_addr(object), layout) },
            ValueKind::STRUCT,
        )
    }

    /// Replace the value under `key` in the unpublished struct `object`, and
    /// answer the destination to continue with. A field is stored in its
    /// slot. The module is not stored anywhere: naming the struct's own keeps
    /// the struct, and naming another moves the entries to an entries
    /// destination that holds it. A key the struct lacks is the miss, `0`.
    pub(super) fn struct_update_put(
        &mut self,
        object: AnyValueRef,
        schema_id: u32,
        key: AnyValue,
        value: AnyValue,
    ) -> u64 {
        let Some(hit) = self.locate_struct_key(schema_id, key) else {
            return 0;
        };
        let addr = struct_addr(object);
        match hit.slot {
            KeySlot::Field(field) => {
                self.store_field(addr, field.offset, value);
                heap_object_word(addr, ValueKind::STRUCT)
            }
            KeySlot::Module(module) if value == module => heap_object_word(addr, ValueKind::STRUCT),
            KeySlot::Module(_) => {
                let entries = self.alloc_entries_update(MapLayout::Struct { object, schema_id });
                unsafe { self.map_destination_put(entries, key, value) }
            }
        }
    }

    /// Store `value` in a field of the unpublished struct at `addr`. A list
    /// becomes shared, since the struct now holds it too.
    fn store_field(&mut self, addr: *mut u8, offset: u32, value: AnyValue) {
        self.assert_written_object_is_young(addr);
        self.publish_contained_parts(value.raw(), value.kind());
        unsafe { self.write_field_slot(addr, offset, value) };
    }

    /// The reading of schema `schema_id`, for a walk over its keys.
    fn struct_reading(&self, schema_id: u32) -> &StructReading {
        self.node.struct_readings().of(schema_id)
    }

    fn locate_struct_key(&self, schema_id: u32, key: AnyValue) -> Option<KeyHit> {
        self.node.struct_readings().locate(schema_id, key)
    }

    fn struct_entry(&self, addr: *mut u8, reading: &StructReading, index: usize) -> (AnyValue, AnyValue) {
        assert!(index < reading.len(), "map entry index out of bounds");
        let value = match reading.slot(index) {
            KeySlot::Module(module) => module,
            KeySlot::Field(field) => self.read_field_slot_at(addr, field.offset, field.kind_offset),
        };
        (reading.key_atom(index), value)
    }

    fn struct_key_value_ref(&mut self, object: AnyValueRef, slot: KeySlot) -> AnyValueRef {
        match slot {
            KeySlot::Module(module) => self.box_any_value_ref(module),
            KeySlot::Field(field) => self
                .read_struct_field_ref_at(object, field.offset, field.kind_offset)
                .expect("struct field ref"),
        }
    }

    /// A copy of the struct at `addr`, whose slots `layout` places, with the field at `offset` replaced by `value`.
    fn struct_with_field(&mut self, addr: *mut u8, layout: SlotLayout, offset: u32, value: AnyValue) -> AnyValueRef {
        let copy = unsafe { self.copy_struct(addr, layout) };
        self.store_field(copy, offset, value);
        AnyValueRef::from_heap_object(ValueKind::STRUCT, copy).expect("struct copy ref")
    }
}

/// The value of entry `slot` of the map node at `node`, as it is stored.
///
/// # Safety
/// `node` must be an initialized map node and `slot` one of its entries.
unsafe fn map_slot_stored(node: *const u8, slot: usize) -> Stored {
    let count = unsafe { map_node_entry_count(node) };
    debug_assert!(slot < count, "map entry index out of bounds");
    unsafe { value_at(node, count, slot) }
}

/// The value of entry `slot` of the map node at `node`, which holds `count`
/// entries, as the word and kind it is stored with.
///
/// # Safety
/// `node` must be an initialized map node of `count` entries and `slot` one of them.
#[inline(always)]
unsafe fn value_at(node: *const u8, count: usize, slot: usize) -> Stored {
    unsafe {
        Stored {
            word: read(map_values_ptr(node, count).add(slot)),
            kind: u64::from(map_value_tag(read(map_tag_ptr(node).add(slot)))),
        }
    }
}

/// The value under the one-word key `key` in the published flat map at
/// `addr`: a scan of its keys for the word, then its kind.
///
/// # Safety
/// `addr` must be a published flat map.
#[inline]
unsafe fn flat_read_word(addr: *const u8, key: Stored) -> Option<Stored> {
    let count = (unsafe { read(addr as *const u64) } >> MAP_HEADER_FIELD_SHIFT) as usize;
    let (keys, kinds) = unsafe { (map_keys_ptr(addr, count), map_tag_ptr(addr)) };
    let slot = (0..count).find(|&slot| unsafe {
        read(keys.add(slot)) == key.word && u64::from(map_key_tag(read(kinds.add(slot)))) == key.kind
    })?;
    Some(unsafe { value_at(addr, count, slot) })
}

fn struct_addr(object: AnyValueRef) -> *mut u8 {
    object.struct_addr().expect("a struct layout holds a struct")
}

/// The layout of the destination `bits` names: an unpublished entries
/// destination, a struct's copy, or the trie an update of a trie continues
/// with. `None` for `0`, which is what an update that missed a key is left
/// with.
pub(super) fn destination_layout(bits: u64) -> Option<MapLayout> {
    if bits == 0 {
        return None;
    }
    if let Some(addr) = map_addr_from_tagged(bits) {
        return Some(if unsafe { map_header_is_trie(addr) } {
            MapLayout::Trie(addr)
        } else {
            MapLayout::Entries(addr)
        });
    }
    let addr = struct_addr_from_tagged(bits).expect("a map destination is a map or a struct");
    Some(MapLayout::Struct {
        object: AnyValueRef::from_heap_object(ValueKind::STRUCT, addr).expect("struct destination"),
        schema_id: unsafe { struct_schema_id(addr as *const u8) },
    })
}

fn entries_ref(bits: u64) -> AnyValueRef {
    let addr = map_addr_from_tagged(bits).expect("published map");
    AnyValueRef::from_heap_object(ValueKind::MAP, addr).expect("map ref")
}

#[cfg(test)]
#[path = "map_view_test.rs"]
mod map_view_test;
