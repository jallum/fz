//! What each named struct schema names (a module and its field names) and the
//! per-process registry of them. A tuple has no schema: its first word holds
//! its arity (`StructShape::Tuple`).

use crate::any_value::{FIRST_NAMED_SCHEMA_ID, SlotLayout, StructShape, named_struct_key_count};
use crate::module_name::{ModuleName, STRUCT_MODULE_FIELD};
use std::collections::HashMap;

/// What a named struct's schema knows that its layout does not: its module and
/// its field names. Where each field lies follows from the field count alone
/// (`SlotLayout`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Schema {
    module: ModuleName,
    /// The field names in declaration order.
    field_names: Vec<String>,
}

impl Schema {
    pub const RANGE_NAME: &str = "Range";

    pub fn is_range_module(module: &ModuleName) -> bool {
        module.segments().len() == 1 && module.last_segment() == Self::RANGE_NAME
    }

    pub fn named_struct(module: ModuleName, fields: impl IntoIterator<Item = String>) -> Self {
        Self {
            module,
            field_names: fields.into_iter().collect(),
        }
    }

    /// Elixir-parity Range struct. It is a normal schema-backed Struct, not
    /// a distinct heap tag. Its field layout comes from the source-level
    /// `defstruct [:first, :last, :step]` declaration.
    pub fn range() -> Self {
        Self::named_struct(
            ModuleName::from_segments(vec![Self::RANGE_NAME.into()]),
            ["first".to_string(), "last".to_string(), "step".to_string()],
        )
    }

    /// The module that declares this struct.
    pub fn module(&self) -> &ModuleName {
        &self.module
    }

    /// How many fields a struct of this schema holds.
    pub fn field_count(&self) -> usize {
        self.field_names.len()
    }

    /// Where a struct of this schema keeps its fields.
    pub fn layout(&self) -> SlotLayout {
        SlotLayout::of(self.field_count())
    }

    /// The field names in declaration order.
    pub fn field_names(&self) -> &[String] {
        &self.field_names
    }

    /// The name of the field at `index`.
    pub fn field_name(&self, index: usize) -> &str {
        &self.field_names[index]
    }

    /// The shape of a struct of this schema, registered as `id`.
    pub fn shape(&self, id: u32) -> StructShape {
        StructShape::Named {
            schema: id,
            fields: self.field_count(),
        }
    }
}

/// The struct schema of the module a map names under `__struct__`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NamedSchema {
    /// No atom is under `__struct__`, so the map names no module.
    None,
    Schema(u32),
    /// The module declares no struct this program registered.
    Undeclared,
}

impl NamedSchema {
    /// The words generated code compares a schema id against.
    pub const NONE_WORD: u32 = u32::MAX;
    pub const UNDECLARED_WORD: u32 = u32::MAX - 1;

    pub fn word(self) -> u32 {
        match self {
            Self::None => Self::NONE_WORD,
            Self::Schema(id) => id,
            Self::Undeclared => Self::UNDECLARED_WORD,
        }
    }
}

/// One key of a named struct read as a map: the module under `__struct__`,
/// or the field at an index of the schema's fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructKey {
    Module,
    Field(usize),
}

impl Schema {
    /// The keys of this schema read as a map, in map key order (atom names
    /// compare by their text).
    fn map_keys(&self) -> Vec<StructKey> {
        let name = |key: &StructKey| match key {
            StructKey::Module => STRUCT_MODULE_FIELD,
            StructKey::Field(index) => self.field_name(*index),
        };
        let mut keys: Vec<StructKey> = std::iter::once(StructKey::Module)
            .chain((0..self.field_count()).map(StructKey::Field))
            .collect();
        keys.sort_by(|a, b| name(a).cmp(name(b)));
        debug_assert_eq!(keys.len(), named_struct_key_count(self.field_count()));
        keys
    }
}

pub struct SchemaRegistry {
    schemas: Vec<Schema>,
    map_keys: Vec<Vec<StructKey>>,
    headers: Vec<u64>,
    ids: HashMap<ModuleName, u32>,
}

impl SchemaRegistry {
    pub fn new() -> Self {
        Self {
            schemas: Vec::new(),
            map_keys: Vec::new(),
            headers: Vec::new(),
            ids: HashMap::new(),
        }
    }

    pub fn register(&mut self, schema: Schema) -> u32 {
        if let Some(&id) = self.ids.get(&schema.module) {
            assert_eq!(self.get(id), &schema, "one struct module must have one layout");
            return id;
        }
        let id = FIRST_NAMED_SCHEMA_ID + self.schemas.len() as u32;
        self.ids.insert(schema.module.clone(), id);
        self.map_keys.push(schema.map_keys());
        self.headers.push(schema.shape(id).header_word());
        self.schemas.push(schema);
        id
    }

    /// The schema of the struct `module` declares.
    pub fn named(&self, module: &ModuleName) -> Option<u32> {
        self.ids.get(module).copied()
    }

    pub fn range(&mut self) -> u32 {
        self.register(Schema::range())
    }

    /// The first word of a struct of schema `id`, worked out once when the schema was
    /// registered: every struct copy and allocation writes it.
    pub fn struct_header(&self, id: u32) -> u64 {
        self.headers[slot(id)]
    }

    pub fn get(&self, id: u32) -> &Schema {
        &self.schemas[slot(id)]
    }

    /// The keys of schema `id`'s values read as maps, in map key order.
    pub fn map_keys(&self, id: u32) -> &[StructKey] {
        &self.map_keys[slot(id)]
    }

    /// Every registered schema's id, in registration order.
    pub fn ids(&self) -> std::ops::Range<u32> {
        FIRST_NAMED_SCHEMA_ID..FIRST_NAMED_SCHEMA_ID + self.schemas.len() as u32
    }

    pub fn len(&self) -> usize {
        self.schemas.len()
    }

    pub fn is_empty(&self) -> bool {
        self.schemas.is_empty()
    }
}

/// Where a table in schema id order keeps schema `id`'s entry; `None` for the
/// tuple's schema field 0, which names no schema.
pub(crate) fn slot_of(id: u32) -> Option<usize> {
    id.checked_sub(FIRST_NAMED_SCHEMA_ID).map(|slot| slot as usize)
}

fn slot(id: u32) -> usize {
    slot_of(id).expect("schema id 0 is a tuple's and names no schema")
}

impl Default for SchemaRegistry {
    fn default() -> Self {
        Self::new()
    }
}
