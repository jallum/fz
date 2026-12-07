use super::schema::{Schema, SchemaRegistry};
use crate::any_value::{
    FIRST_NAMED_SCHEMA_ID, STRUCT_HEADER_SCHEMA_SHIFT, StructShape, struct_layout_of_header, struct_map_key_count,
};
use crate::module_name::ModuleName;

#[test]
fn a_new_registry_holds_no_schema() {
    let registry = SchemaRegistry::new();

    assert_eq!(registry.len(), 0);
}

/// The first named schema takes id 1, not 0: 0 is a tuple's schema field, so
/// a test of a header's schema field alone never mistakes a tuple for a named
/// struct.
#[test]
fn schemas_take_ids_in_registration_order_from_one() {
    let mut registry = SchemaRegistry::new();

    assert_eq!(registry.register(named("A", 3)), FIRST_NAMED_SCHEMA_ID);
    assert_eq!(registry.register(named("B", 1)), FIRST_NAMED_SCHEMA_ID + 1);
    assert_eq!(FIRST_NAMED_SCHEMA_ID, 1);
    assert_eq!(registry.get(1).field_count(), 3);
    assert_eq!(registry.get(2).field_count(), 1);
    assert_eq!(registry.ids(), 1..3);
}

/// A tuple's header's schema field is 0, which is no named schema's id.
#[test]
fn a_tuple_header_schema_field_is_no_registered_id() {
    let mut registry = SchemaRegistry::new();
    registry.register(named("A", 2));

    let tuple_schema_field = (StructShape::Tuple(2).header_word() >> STRUCT_HEADER_SCHEMA_SHIFT) as u32;
    assert_eq!(tuple_schema_field, 0);
    assert!(!registry.ids().contains(&tuple_schema_field));
}

#[test]
#[should_panic(expected = "schema id 0 is a tuple's and names no schema")]
fn schema_id_zero_names_no_schema() {
    let mut registry = SchemaRegistry::new();
    registry.register(named("A", 2));

    registry.get(0);
}

#[test]
fn registering_one_identity_twice_answers_the_same_id() {
    let mut registry = SchemaRegistry::new();

    let first = registry.register(named("A", 2));

    assert_eq!(registry.register(named("A", 2)), first);
    assert_eq!(registry.len(), 1);
}

fn named(name: &str, fields: usize) -> Schema {
    Schema::named_struct(
        ModuleName::from_segments(vec![name.into()]),
        (0..fields).map(|field| format!("f{field}")),
    )
}

/// A registry's header for each schema says what the schema says, at every
/// width: where its fields lie, the entries a map read of it answers, its
/// schema id, and that it names a struct.
#[test]
fn every_registered_schemas_header_answers_what_the_schema_answers() {
    let mut registry = SchemaRegistry::new();
    registry.range();
    for fields in [0, 1, 2, 5, 9, 100, 4100, 7000, 7300, 8189, 8190, 8191, 10000] {
        registry.register(named(&format!("S{fields}"), fields));
    }
    for id in registry.ids() {
        let schema = registry.get(id);
        let header = registry.struct_header(id);
        let name = schema.module();
        assert_eq!(struct_layout_of_header(header), schema.layout(), "{name}: layout");
        assert_eq!(
            struct_map_key_count(header),
            registry.map_keys(id).len(),
            "{name}: map keys of a struct"
        );
        assert_eq!(header >> STRUCT_HEADER_SCHEMA_SHIFT, u64::from(id), "{name}: schema id");
        assert_eq!(header & 0xF, 0, "{name}: the forwarding nibble is clear");
        assert_eq!(schema.shape(id), StructShape::of_header(header), "{name}: shape");
    }
}

/// A tuple's first word holds its arity and no schema; a named struct's holds
/// its schema id.
#[test]
fn a_tuple_header_names_no_schema_and_a_named_structs_header_names_its_own() {
    let mut registry = SchemaRegistry::new();
    registry.register(named("A", 2));
    let id = registry.register(named("B", 2));

    let tuple = StructShape::Tuple(2).header_word();
    assert_eq!(StructShape::of_header(tuple), StructShape::Tuple(2));
    assert_eq!(tuple >> STRUCT_HEADER_SCHEMA_SHIFT, 0);
    assert_eq!(
        StructShape::of_header(registry.struct_header(id)),
        StructShape::Named { schema: id, fields: 2 }
    );
}
