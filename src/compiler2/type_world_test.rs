use super::drive_harness::module_name;
use super::types::MapKey;
use crate::finite_set::FiniteSet;
#[test]
fn runtime_type_predicate_preserves_plain_maps_in_real_struct_complements_and_unions() {
    let mut world = crate::compiler2::World::new();
    let foo = world.reference_module(module_name("Pkg.Foo"));
    let int = world.types_mut().int();
    let foo_value = world.struct_value_ty(foo, &["value".to_string()], &[int]);
    let foo_envelope = world.types_mut().runtime_type_test_envelope(foo_value);
    let any = world.types_mut().any();
    let not_foo = world.types_mut().difference(any, foo_envelope);
    let not_foo_predicate = world.types().runtime_type_predicate(&not_foo);
    assert!(
        not_foo_predicate.maps,
        "the complement of a struct still admits every plain map"
    );
    assert_eq!(
        not_foo_predicate.named_structs,
        FiniteSet::cofinite([module_name("Pkg.Foo")]),
        "subtracting the observable struct envelope rejects Foo and admits every other struct"
    );

    let raw_not_foo = world.types_mut().difference(any, foo_value);
    assert_eq!(
        world.types().runtime_type_predicate(&raw_not_foo).named_structs,
        FiniteSet::any(),
        "a shaped subtraction cannot reject the whole Foo family before runtime enveloping"
    );

    let shaped_map = world.types_mut().map(&[(MapKey::Atom("value".to_string()), int)]);
    let not_shaped_map = world.types_mut().difference(any, shaped_map);
    assert!(
        world.types().runtime_type_predicate(&not_shaped_map).maps,
        "subtracting one shaped plain-map region still admits other plain maps"
    );

    let plain_map = world.types_mut().plain_map();
    let foo_or_plain = world.types_mut().union(foo_value, plain_map);
    let foo_or_plain_predicate = world.types().runtime_type_predicate(&foo_or_plain);
    assert!(
        foo_or_plain_predicate.maps,
        "a struct-or-plain-map union admits maps naming no module"
    );
    assert_eq!(
        foo_or_plain_predicate.named_structs,
        FiniteSet::lit(module_name("Pkg.Foo"))
    );
    assert!(
        !world.types().runtime_type_predicate(&foo_value).maps,
        "a struct is not a map naming no module"
    );
}
