use super::schema::{Schema, SchemaIdentity, SchemaRegistry};
use crate::any_value::{struct_map_keys_of_header, struct_words_of_header};
use crate::module_name::ModuleName;

#[test]
fn a_new_registry_holds_no_schema() {
    let registry = SchemaRegistry::new();

    assert_eq!(registry.len(), 0);
}

#[test]
fn schemas_take_ids_in_registration_order() {
    let mut registry = SchemaRegistry::new();

    assert_eq!(registry.register(Schema::tuple_of_arity(3)), 0);
    assert_eq!(registry.register(Schema::tuple_of_arity(1)), 1);
    assert_eq!(registry.get(0).identity, SchemaIdentity::Tuple(3));
    assert_eq!(registry.get(1).identity, SchemaIdentity::Tuple(1));
}

#[test]
fn registering_one_identity_twice_answers_the_same_id() {
    let mut registry = SchemaRegistry::new();

    let first = registry.register(Schema::tuple_of_arity(2));

    assert_eq!(registry.register(Schema::tuple_of_arity(2)), first);
    assert_eq!(registry.len(), 1);
}

fn named(name: &str, fields: usize) -> Schema {
    Schema::named_struct(
        ModuleName::from_segments(vec![name.into()]),
        (0..fields).map(|field| format!("f{field}")),
    )
}

/// A registry's header for each schema says what the schema says: the key count
/// a map read of a struct answers (a tuple's arity in the same field) and the words it is allocated, or "ask the schema"
/// where the value does not fit its field or the struct is not a map.
#[test]
fn every_registered_schemas_header_fields_equal_the_schemas_answers_or_ask_it() {
    let mut registry = SchemaRegistry::new();
    for arity in [0, 1, 2, 3, 7, 8, 9, 200, 4000, 8190, 8191, 8192, 9000] {
        registry.tuple(arity);
    }
    registry.range();
    for fields in [0, 1, 2, 5, 9, 100, 4100, 7000, 7300, 8189, 8190, 8191, 10000] {
        registry.register(named(&format!("S{fields}"), fields));
    }
    for id in 0..registry.len() as u32 {
        let schema = registry.get(id);
        let header = registry.struct_header(id);
        let name = schema.identity.display_name();
        let words = schema.layout().size() / 8;
        assert_eq!(
            struct_words_of_header(header),
            (words < 8191).then_some(words),
            "{name}: words"
        );
        let entries = match schema.identity {
            SchemaIdentity::Named(_) => registry.map_keys(id).map(<[_]>::len),
            SchemaIdentity::Tuple(arity) => Some(arity),
        };
        assert_eq!(
            struct_map_keys_of_header(header),
            entries.filter(|entries| *entries < 8191),
            "{name}: map keys of a struct, arity of a tuple"
        );
        assert_eq!(header >> 32, u64::from(id), "{name}: schema id");
        assert_eq!(header & 0xF, 0, "{name}: the forwarding nibble is clear");
    }
}
