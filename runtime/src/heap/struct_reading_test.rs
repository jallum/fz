use super::*;
use crate::any_value::STRUCT_PAYLOAD_OFFSET;
use crate::heap::{Heap, SIZE_TABLE};
use crate::module_name::ModuleName;
use std::cell::RefCell;
use std::rc::Rc;

fn module(name: &str) -> ModuleName {
    ModuleName::from_segments(vec![name.to_string()])
}

fn fields(count: usize) -> Vec<String> {
    (0..count).map(|index| format!("f{index}")).collect()
}

fn heap_with_node(node: &Rc<Node>) -> Heap {
    Heap::with_node(
        SIZE_TABLE[0],
        Rc::new(RefCell::new(SchemaRegistry::new())),
        Rc::clone(node),
    )
}

/// The reading of every schema a heap has registered says what the schema says
/// and what `SlotLayout` says, so a change to either derivation of a field's
/// place fails here rather than in a struct read as a map.
#[test]
fn every_registered_schema_reads_as_its_schema_and_its_slot_layout() {
    let node = Rc::new(Node::empty());
    let heap = heap_with_node(&node);
    for count in 0..20 {
        heap.register_schema(Schema::tuple_of_arity(count));
        heap.register_schema(Schema::named_struct(module(&format!("Rec{count}")), fields(count)));
    }

    let schemas = heap.schemas_registry();
    let schemas = schemas.borrow();
    for id in 0..schemas.len() as u32 {
        let schema = schemas.get(id);
        let Some(keys) = schemas.map_keys(id) else {
            assert!(
                matches!(schema.identity, SchemaIdentity::Tuple(_)),
                "only a tuple is not read as a map"
            );
            continue;
        };
        let reading = node.struct_readings().of(id);
        let layout = SlotLayout::of(schema.fields.len());
        assert_eq!(reading.len(), keys.len(), "one record per key");
        for (index, key) in keys.iter().enumerate() {
            match (key, reading.slot(index)) {
                (StructKey::Module, KeySlot::Module(module)) => {
                    assert_eq!(
                        reading.key_atom(index),
                        AnyValue::atom(node.intern_atom(STRUCT_MODULE_FIELD))
                    );
                    let SchemaIdentity::Named(name) = &schema.identity else {
                        unreachable!("a struct has a module")
                    };
                    assert_eq!(module, AnyValue::atom(node.intern_atom(&name.atom_name())));
                }
                (StructKey::Field(field), KeySlot::Field(slot)) => {
                    assert_eq!(slot.field, *field);
                    let name = schema.fields[*field].name.as_deref().expect("a field name");
                    assert_eq!(reading.key_atom(index), AnyValue::atom(node.intern_atom(name)));
                    assert_eq!(
                        slot.offset as usize,
                        SlotLayout::slot_offset(*field) - STRUCT_PAYLOAD_OFFSET,
                        "the slot is where the layout puts it"
                    );
                    assert_eq!(
                        slot.kind_offset as usize,
                        layout.kind_offset(*field) - STRUCT_PAYLOAD_OFFSET,
                        "the kind byte is where the layout puts it"
                    );
                    assert_eq!(
                        slot.kind_offset,
                        schema.value_field_kind_offset(slot.offset),
                        "the kind byte is where the schema walk finds it"
                    );
                }
                (key, slot) => panic!("key {key:?} answered by {slot:?}"),
            }
        }
        assert_eq!(node.struct_readings().layout(id), layout);
    }
}

/// A lookup answers a key's position, what answers it and the struct's layout
/// as values, and answers nothing for a key the struct lacks or for a key that
/// is not an atom.
#[test]
fn a_lookup_answers_values_for_a_key_the_struct_has() {
    let node = Rc::new(Node::empty());
    let heap = heap_with_node(&node);
    let id = heap.register_schema(Schema::named_struct(module("Pt"), fields(3)));
    let readings = node.struct_readings();

    let key = AnyValue::atom(node.intern_atom("f1"));
    let hit = readings.locate(id, key).expect("f1 is a field of Pt");
    let reading = readings.of(id);
    assert_eq!(reading.key_atom(hit.index), key);
    assert_eq!(hit.layout, SlotLayout::of(3));
    let KeySlot::Field(slot) = hit.slot else {
        panic!("f1 is a field")
    };
    assert_eq!((slot.field, slot.offset), (1, 8));

    let module_hit = readings
        .locate(id, AnyValue::atom(node.intern_atom("__struct__")))
        .expect("every struct has __struct__");
    assert_eq!(
        module_hit.slot,
        KeySlot::Module(AnyValue::atom(node.intern_atom("Elixir.Pt")))
    );
    assert_eq!(readings.locate(id, AnyValue::atom(node.intern_atom("absent"))), None);
    assert_eq!(readings.locate(id, AnyValue::int(1)), None, "only an atom names a key");
}

/// Schemas registered after a reading exists, tuples among them, add readings
/// without moving or rebuilding the ones before.
#[test]
fn a_reading_stays_where_it_was_built_while_later_schemas_register() {
    let node = Rc::new(Node::empty());
    let heap = heap_with_node(&node);
    let early = heap.register_schema(Schema::named_struct(module("Early"), fields(2)));
    let before = node.struct_readings().of(early);

    heap.register_schema(Schema::tuple_of_arity(7));
    let late = heap.register_schema(Schema::named_struct(module("Late"), fields(4)));

    assert!(std::ptr::eq(before, node.struct_readings().of(early)));
    assert_eq!(node.struct_readings().of(late).len(), 5);
}

/// A schema registered straight on the registry is read when its node is
/// asked to read the registry, the way a program's schemas are read once all
/// are registered.
#[test]
fn a_node_reads_the_schemas_a_registry_gained_since_it_last_read() {
    let node = Node::empty();
    let mut registry = SchemaRegistry::new();
    let first = registry.register(Schema::named_struct(module("One"), fields(1)));
    node.read_struct_schemas(&registry);
    let second = registry.register(Schema::named_struct(module("Two"), fields(2)));
    node.read_struct_schemas(&registry);
    assert_eq!(node.struct_readings().of(first).len(), 2);
    assert_eq!(node.struct_readings().of(second).len(), 3);
}

/// When the node's atom table already holds a struct's module, `__struct__`
/// and field names, as a program's build-time table does, reading the struct
/// appends no atom.
#[test]
fn reading_a_schema_whose_atoms_are_in_the_table_appends_none() {
    let names = ["Elixir.Pt", "__struct__", "a", "b", "c"].map(crate::process::AtomName::from);
    let node = Rc::new(Node::new(names.to_vec()));
    let heap = heap_with_node(&node);
    let before = node.atom_names();
    assert!(names.iter().all(|name| before.contains(name)));
    heap.register_schema(Schema::named_struct(module("Pt"), ["a", "b", "c"].map(str::to_string)));
    assert_eq!(node.atom_names(), before, "no atom was appended");
}

/// A struct schema nobody read is loud: a lookup panics rather than answering
/// from nothing.
#[test]
#[should_panic(expected = "has no reading")]
fn a_schema_nobody_read_has_no_reading() {
    let node = Node::empty();
    let mut registry = SchemaRegistry::new();
    let id = registry.register(Schema::named_struct(module("Unread"), fields(1)));
    node.struct_readings().locate(id, AnyValue::int(0));
}
