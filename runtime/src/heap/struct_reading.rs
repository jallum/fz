//! A named struct read as a map, worked out once per schema.
//!
//! A struct answers map questions through its keys in map order, each key's
//! atom, and where its value sits. All three are fixed by the schema and the
//! node's atom table, so a node holds one `StructReading` per struct schema,
//! built when the schema is registered and indexed by schema id.
//!
//! A reading is never changed or freed once built. A lookup answers values (a
//! key's position and its two offsets), so no borrow of the table is alive
//! while the caller writes the heap; a walk over every key takes one counted
//! handle on the reading and reads entries through it.

use std::cell::RefCell;
use std::rc::Rc;

use super::schema::{Schema, SchemaIdentity, SchemaRegistry, StructKey};
use crate::any_value::{AnyValue, SlotLayout, ValueKind};
use crate::module_name::STRUCT_MODULE_FIELD;
use crate::process::Node;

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

/// One struct schema's keys in map order.
#[derive(Debug)]
pub(crate) struct StructReading {
    /// Each key's atom id, in map order, kept apart from the slots so a key
    /// is found by scanning words alone.
    atoms: Vec<u64>,
    slots: Vec<KeySlot>,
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
        let (atoms, slots) = keys
            .iter()
            .map(|key| match *key {
                StructKey::Module => (atom_of(STRUCT_MODULE_FIELD), KeySlot::Module(module)),
                StructKey::Field(field) => {
                    let (offset, kind_offset) = field_slots[field];
                    let name = schema.fields[field]
                        .name
                        .as_deref()
                        .expect("a named struct's field has a name");
                    (
                        atom_of(name),
                        KeySlot::Field(FieldSlot {
                            field,
                            offset,
                            kind_offset,
                        }),
                    )
                }
            })
            .unzip();
        Self {
            atoms,
            slots,
            layout: SlotLayout::of(schema.fields.len()),
        }
    }

    /// The number of keys: the fields and `__struct__`.
    pub(crate) fn len(&self) -> usize {
        self.atoms.len()
    }

    /// The atom of the key at `index`.
    pub(crate) fn key_atom(&self, index: usize) -> AnyValue {
        AnyValue::atom(self.atoms[index] as u32)
    }

    pub(crate) fn slot(&self, index: usize) -> KeySlot {
        self.slots[index]
    }

    /// Every key's atom id and slot, in map order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = (u32, KeySlot)> + '_ {
        self.atoms
            .iter()
            .map(|&atom| atom as u32)
            .zip(self.slots.iter().copied())
    }

    /// Where `key` sits among the struct's keys; only an atom names one, and
    /// it is found by its word, as a map finds it.
    fn find(&self, key: AnyValue) -> Option<usize> {
        if key.kind() != ValueKind::ATOM {
            return None;
        }
        self.atoms.iter().position(|&atom| atom == key.raw())
    }

    fn hit(&self, key: AnyValue) -> Option<KeyHit> {
        let index = self.find(key)?;
        Some(KeyHit {
            index,
            slot: self.slots[index],
            layout: self.layout,
        })
    }
}

/// A node's struct readings, indexed by schema id. The table only grows, and
/// a reading never moves once built.
#[derive(Debug, Default)]
pub(crate) struct StructReadings {
    by_schema: RefCell<Vec<Option<Rc<StructReading>>>>,
}

impl StructReadings {
    /// Reads every named schema `schemas` registered since the last call. A
    /// schema that is not a struct, a tuple, has no reading.
    pub(crate) fn read_registered(&self, node: &Node, schemas: &SchemaRegistry) {
        let mut readings = self.by_schema.borrow_mut();
        for id in readings.len() as u32..schemas.len() as u32 {
            let reading = schemas
                .map_keys(id)
                .map(|keys| Rc::new(StructReading::build(node, schemas.get(id), keys)));
            readings.push(reading);
        }
    }

    /// The reading of schema `id` for a walk over its keys.
    pub(crate) fn of(&self, id: u32) -> Rc<StructReading> {
        self.by_schema
            .borrow()
            .get(id as usize)
            .and_then(Option::as_ref)
            .map(Rc::clone)
            .unwrap_or_else(|| missing(id))
    }

    /// The key `key` of a struct of schema `id`, when it has one.
    pub(crate) fn locate(&self, id: u32, key: AnyValue) -> Option<KeyHit> {
        match self.by_schema.borrow().get(id as usize) {
            Some(Some(reading)) => reading.hit(key),
            _ => missing(id),
        }
    }

    /// The layout of a struct of schema `id`.
    pub(crate) fn layout(&self, id: u32) -> SlotLayout {
        match self.by_schema.borrow().get(id as usize) {
            Some(Some(reading)) => reading.layout,
            _ => missing(id),
        }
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
