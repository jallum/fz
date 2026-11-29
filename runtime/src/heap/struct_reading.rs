//! A named struct read as a map, worked out once per schema.
//!
//! A struct answers map questions through its keys in map order, each key's
//! atom, and where its value sits. All three are fixed by the schema and the
//! node's atom table, so a node holds one `StructReading` per struct schema,
//! built when the schema is registered and indexed by schema id.
//!
//! A reading is never changed or freed once built. A lookup answers values (a
//! key's position and its two offsets), so no borrow of the table is alive
//! while the caller writes the heap; a walk over every key takes one
//! reference to the reading and reads entries through it.

use super::grow_only::GrowOnly;
use super::schema::{Schema, SchemaIdentity, SchemaRegistry, StructKey};
use crate::any_value::{AnyValue, SlotLayout, Stored, ValueKind, struct_field_kind_slot, struct_field_raw_slot};
use crate::module_name::STRUCT_MODULE_FIELD;
use crate::process::Node;
use std::ptr::read;

/// Where a field keeps its raw word and its kind byte, in payload bytes after
/// the header, and which of the schema's fields it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FieldSlot {
    pub(crate) field: usize,
    pub(crate) offset: u32,
    pub(crate) kind_offset: u32,
}

/// What answers a struct's map key: the module under `__struct__`, or a
/// field's slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum KeySlot {
    Module(AnyValue),
    Field(FieldSlot),
}

/// A key the struct has: its position in map order, what answers it, and the
/// layout of the struct that holds it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct KeyHit {
    pub(crate) index: usize,
    pub(crate) slot: KeySlot,
    pub(crate) layout: SlotLayout,
}

/// One key of a struct read as a map: its atom and what answers it.
#[derive(Debug, Clone, Copy)]
struct Entry {
    atom: u64,
    slot: Slot,
}

/// What answers a key, without the module's value, which is the reading's.
#[derive(Debug, Clone, Copy)]
enum Slot {
    Module,
    Field(FieldSlot),
}

/// One struct schema's keys in map order.
#[derive(Debug)]
pub(crate) struct StructReading {
    /// Each key's atom beside what answers it, so a key is found by scanning
    /// and its answer is the entry that matched.
    entries: Box<[Entry]>,
    module: AnyValue,
    layout: SlotLayout,
}

impl StructReading {
    fn build(node: &Node, schema: &Schema, keys: &[StructKey]) -> Self {
        let SchemaIdentity::Named(module) = &schema.identity else {
            panic!("schema {} has no module", schema.identity.display_name());
        };
        let field_slots: Vec<_> = schema
            .any_value_fields_with_kind_offsets()
            .map(|(field, kind_offset)| (field.offset, kind_offset))
            .collect();
        assert_eq!(
            field_slots.len(),
            schema.fields.len(),
            "a named struct holds only value fields"
        );
        let module = AnyValue::atom(node.intern_atom(&module.atom_name()));
        let atom_of = |name: &str| u64::from(node.intern_atom(name));
        let entries = keys
            .iter()
            .map(|key| match *key {
                StructKey::Module => Entry {
                    atom: atom_of(STRUCT_MODULE_FIELD),
                    slot: Slot::Module,
                },
                StructKey::Field(field) => {
                    let (offset, kind_offset) = field_slots[field];
                    let name = schema.fields[field]
                        .name
                        .as_deref()
                        .expect("a named struct's field has a name");
                    Entry {
                        atom: atom_of(name),
                        slot: Slot::Field(FieldSlot {
                            field,
                            offset,
                            kind_offset,
                        }),
                    }
                }
            })
            .collect();
        Self {
            entries,
            module,
            layout: SlotLayout::of(schema.fields.len()),
        }
    }

    /// The number of keys: the fields and `__struct__`.
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The atom of the key at `index`.
    pub(crate) fn key_atom(&self, index: usize) -> AnyValue {
        AnyValue::atom(self.entries[index].atom as u32)
    }

    pub(crate) fn slot(&self, index: usize) -> KeySlot {
        self.key_slot(self.entries[index].slot)
    }

    fn key_slot(&self, slot: Slot) -> KeySlot {
        match slot {
            Slot::Module => KeySlot::Module(self.module),
            Slot::Field(field) => KeySlot::Field(field),
        }
    }

    /// Every key's atom id and slot, in map order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = (u32, KeySlot)> + '_ {
        self.entries
            .iter()
            .map(|entry| (entry.atom as u32, self.key_slot(entry.slot)))
    }

    /// Where `key` sits among the struct's keys; only an atom names one, and
    /// it is found by its word, as a map finds it.
    fn find(&self, key: AnyValue) -> Option<usize> {
        if key.kind() != ValueKind::ATOM {
            return None;
        }
        self.entries.iter().position(|entry| entry.atom == key.raw())
    }

    fn hit(&self, key: AnyValue) -> Option<KeyHit> {
        let index = self.find(key)?;
        Some(KeyHit {
            index,
            slot: self.slot(index),
            layout: self.layout,
        })
    }

    /// The value the struct at `object` holds under the key whose word is
    /// `key_word` and whose kind is `key_kind`, as a word and its kind, or
    /// `None` when the struct has no such key. Only an atom names a key.
    ///
    /// # Safety
    /// `object` must be a published struct of this reading's schema.
    #[inline]
    pub(crate) unsafe fn read_key(&self, object: *const u8, key_word: u64, key_kind: u64) -> Option<Stored> {
        if key_kind != u64::from(ValueKind::ATOM.tag()) {
            return None;
        }
        let entry = self.entries.iter().find(|entry| entry.atom == key_word)?;
        Some(match entry.slot {
            Slot::Module => Stored::of(self.module),
            Slot::Field(field) => unsafe {
                Stored {
                    word: read(struct_field_raw_slot(object, field.offset)),
                    kind: u64::from(read(struct_field_kind_slot(object, field.kind_offset))),
                }
            },
        })
    }
}

/// A node's struct readings, indexed by schema id. The table only grows, and
/// a reading never moves once built, so a reading is read through `&` with
/// nothing to borrow-check.
#[derive(Debug, Default)]
pub(crate) struct StructReadings {
    by_schema: GrowOnly<StructReading>,
}

impl StructReadings {
    /// Reads every named schema `schemas` registered since the last call. A
    /// schema that is not a struct, a tuple, has no reading.
    pub(crate) fn read_registered(&self, node: &Node, schemas: &SchemaRegistry) {
        for id in self.by_schema.len() as u32..schemas.len() as u32 {
            let reading = schemas
                .map_keys(id)
                .map(|keys| StructReading::build(node, schemas.get(id), keys));
            self.by_schema.push(reading);
        }
    }

    /// The reading of schema `id`.
    pub(crate) fn of(&self, id: u32) -> &StructReading {
        self.by_schema.get(id as usize).unwrap_or_else(|| missing(id))
    }

    /// The key `key` of a struct of schema `id`, when it has one.
    pub(crate) fn locate(&self, id: u32, key: AnyValue) -> Option<KeyHit> {
        self.of(id).hit(key)
    }

    /// The layout of a struct of schema `id`.
    pub(crate) fn layout(&self, id: u32) -> SlotLayout {
        self.of(id).layout
    }
}

#[cold]
#[inline(never)]
fn missing(id: u32) -> ! {
    panic!(
        "struct schema {id} has no reading: register it with `Heap::register_schema`, or read it with `Node::read_struct_schemas`"
    )
}

#[cfg(test)]
#[path = "struct_reading_test.rs"]
mod struct_reading_test;
