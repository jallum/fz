//! What each struct schema names (a tuple arity, or a module and its field
//! names) and the per-process registry of them.

use crate::any_value::{SlotLayout, StructName, struct_header_word, struct_map_key_count};
use crate::module_name::{ModuleName, STRUCT_MODULE_FIELD};
use std::borrow::Cow;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SchemaIdentity {
    Tuple(usize),
    Named(ModuleName),
}

impl SchemaIdentity {
    pub fn display_name(&self) -> Cow<'_, str> {
        match self {
            Self::Tuple(arity) => Cow::Owned(format!("Tuple{arity}")),
            Self::Named(name) => Cow::Owned(name.to_string()),
        }
    }
}

/// What a struct's schema knows that its layout does not: whether it is a
/// tuple or a named struct, and a named struct's module and field names. Where
/// each field lies follows from the field count alone (`SlotLayout`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Schema {
    pub identity: SchemaIdentity,
    /// A named struct's field names in declaration order; empty for a tuple.
    field_names: Vec<String>,
}

impl Schema {
    /// The first word of a struct of this schema, registered as `id`.
    fn struct_header(&self, id: u32) -> u64 {
        struct_header_word(id, self.struct_name(), self.field_count(), self.layout().size())
    }

    pub const RANGE_NAME: &str = "Range";

    pub fn is_range_module(module: &ModuleName) -> bool {
        module.segments().len() == 1 && module.last_segment() == Self::RANGE_NAME
    }

    /// One typed arity and layout shared by interpreter, JIT, and AOT tuples.
    pub fn tuple_of_arity(arity: usize) -> Self {
        Self {
            identity: SchemaIdentity::Tuple(arity),
            field_names: Vec::new(),
        }
    }

    pub fn named_struct(name: ModuleName, fields: impl IntoIterator<Item = String>) -> Self {
        Self {
            identity: SchemaIdentity::Named(name),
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

    /// Whether values of this schema are named structs, and so maps.
    pub fn struct_name(&self) -> StructName {
        match self.identity {
            SchemaIdentity::Named(_) => StructName::Named,
            SchemaIdentity::Tuple(_) => StructName::Anonymous,
        }
    }

    /// How many fields a struct of this schema holds.
    pub fn field_count(&self) -> usize {
        match self.identity {
            SchemaIdentity::Tuple(arity) => arity,
            SchemaIdentity::Named(_) => self.field_names.len(),
        }
    }

    /// Where a struct of this schema keeps its fields.
    pub fn layout(&self) -> SlotLayout {
        SlotLayout::of(self.field_count())
    }

    /// A named struct's field names in declaration order; none for a tuple.
    pub fn field_names(&self) -> &[String] {
        &self.field_names
    }

    /// The name of a named struct's field at `index`.
    pub fn field_name(&self, index: usize) -> &str {
        assert!(
            matches!(self.identity, SchemaIdentity::Named(_)),
            "schema {} has no field names",
            self.identity.display_name()
        );
        &self.field_names[index]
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
    /// compare by their text), or `None` when its values are not maps: a tuple
    /// or an internal layout.
    fn map_keys(&self) -> Option<Vec<StructKey>> {
        let SchemaIdentity::Named(_) = self.identity else {
            return None;
        };
        let name = |key: &StructKey| match key {
            StructKey::Module => STRUCT_MODULE_FIELD,
            StructKey::Field(index) => self.field_name(*index),
        };
        let mut keys: Vec<StructKey> = std::iter::once(StructKey::Module)
            .chain((0..self.field_count()).map(StructKey::Field))
            .collect();
        keys.sort_by(|a, b| name(a).cmp(name(b)));
        debug_assert_eq!(keys.len(), struct_map_key_count(self.field_count()));
        Some(keys)
    }
}

pub struct SchemaRegistry {
    schemas: Vec<Schema>,
    map_keys: Vec<Option<Vec<StructKey>>>,
    headers: Vec<u64>,
    ids: HashMap<SchemaIdentity, u32>,
    pair: Option<u32>,
}

impl SchemaRegistry {
    pub fn new() -> Self {
        Self {
            schemas: Vec::new(),
            map_keys: Vec::new(),
            headers: Vec::new(),
            ids: HashMap::new(),
            pair: None,
        }
    }

    pub fn register(&mut self, schema: Schema) -> u32 {
        if let Some(&id) = self.ids.get(&schema.identity) {
            assert_eq!(self.get(id), &schema, "one schema identity must have one layout");
            return id;
        }
        let id = self.schemas.len() as u32;
        if schema.identity == SchemaIdentity::Tuple(2) {
            self.pair = Some(id);
        }
        self.ids.insert(schema.identity.clone(), id);
        self.map_keys.push(schema.map_keys());
        self.headers.push(schema.struct_header(id));
        self.schemas.push(schema);
        id
    }

    /// The schema of tuples of `arity` elements.
    pub fn tuple(&mut self, arity: usize) -> u32 {
        match self.ids.get(&SchemaIdentity::Tuple(arity)) {
            Some(&id) => id,
            None => self.register(Schema::tuple_of_arity(arity)),
        }
    }

    /// The schema of 2-tuples, which `{key, value}` pair lists ask for on every
    /// call: answered without a lookup once registered.
    pub fn pair(&mut self) -> u32 {
        match self.pair {
            Some(id) => id,
            None => self.tuple(2),
        }
    }

    /// The schema of the struct `module` declares.
    pub fn named(&self, module: &ModuleName) -> Option<u32> {
        self.ids.get(&SchemaIdentity::Named(module.clone())).copied()
    }

    pub fn range(&mut self) -> u32 {
        self.register(Schema::range())
    }

    /// The first word of a struct of schema `id`, worked out once when the schema was
    /// registered: every struct copy and allocation writes it.
    pub fn struct_header(&self, id: u32) -> u64 {
        self.headers[id as usize]
    }

    pub fn get(&self, id: u32) -> &Schema {
        &self.schemas[id as usize]
    }

    /// The keys of schema `id`'s values read as maps, in map key order; `None`
    /// when they are not maps.
    pub fn map_keys(&self, id: u32) -> Option<&[StructKey]> {
        self.map_keys[id as usize].as_deref()
    }

    pub fn len(&self) -> usize {
        self.schemas.len()
    }

    pub fn is_empty(&self) -> bool {
        self.schemas.is_empty()
    }
}

impl Default for SchemaRegistry {
    fn default() -> Self {
        Self::new()
    }
}
