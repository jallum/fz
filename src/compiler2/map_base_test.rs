use super::*;
use crate::compiler2::World;

/// What a type admits is three facts and no more: a map in it, a non-map in
/// it, and whether it is `any`. The verdict reads those.
#[test]
fn a_type_admits_maps_others_or_everything() {
    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let map = types.map_top();
    let either = types.union(map, int);
    let any = types.any();
    let none = types.none();

    assert_eq!(MapReach::of(types, &none), MapReach::NONE);
    let ints = MapReach::of(types, &int);
    let maps = MapReach::of(types, &map);
    let both = MapReach::of(types, &either);
    let dynamic = MapReach::of(types, &any);
    assert_eq!(base_verdict(ints, ints), BaseVerdict::Error);
    assert_eq!(base_verdict(maps, maps), BaseVerdict::Silent);
    assert_eq!(base_verdict(both, both), BaseVerdict::Warn);
    assert_eq!(base_verdict(dynamic, dynamic), BaseVerdict::Silent);
}

/// A clause head or an arm may narrow an unknown value to a non-map, and no
/// caller may have sent one: what the caller passed decides, so a narrowed
/// non-map from an `any` is silent, from a known map-or-integer is a warning,
/// and from a known integer is an error.
#[test]
fn the_verdict_reads_what_the_base_entered_as_not_what_a_head_narrowed_it_to() {
    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let map = types.map_top();
    let either = types.union(map, int);
    let any = types.any();
    let narrowed = MapReach::of(types, &int);

    assert_eq!(base_verdict(narrowed, MapReach::of(types, &any)), BaseVerdict::Silent);
    assert_eq!(base_verdict(narrowed, MapReach::of(types, &either)), BaseVerdict::Warn);
    assert_eq!(base_verdict(narrowed, MapReach::of(types, &int)), BaseVerdict::Error);
}

/// The join is `or`: it only grows, and joining what is already there is not
/// news.
#[test]
fn reach_joins_by_or_and_only_grows() {
    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let map = types.map_top();
    let ints = MapReach::of(types, &int);
    let maps = MapReach::of(types, &map);

    assert!(ints.grows_by(maps));
    assert!(!ints.join(maps).grows_by(maps));
    assert!(!ints.join(maps).grows_by(ints));
}

fn site(access: MapAccess, base: Option<&str>) -> MapBaseSite {
    MapBaseSite {
        span: crate::source::Span::DUMMY,
        base: base.map(str::to_string),
        access,
    }
}

/// An update and a read share the verdict and differ only in what they say
/// they do to the map, so the message names the access as it was written.
#[test]
fn a_site_names_what_it_does_to_its_base() {
    let update = site(MapAccess::Update, Some("m"));
    let read = site(MapAccess::FieldRead { field: "a".into() }, Some("m"));

    assert_eq!(
        maybe_not_a_map_warning(&update).message,
        "`%{m | ...}` updates a map, but `m` may not be one"
    );
    assert_eq!(
        maybe_not_a_map_warning(&read).message,
        "`m.a` reads a field of a map, but `m` may not be one"
    );
}

#[test]
fn a_recursive_map_or_integer_is_classified_with_one_descriptor_read() {
    use crate::compiler2::types::MapKey;

    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let mixed = types.recursive(1, |types, refs| {
        let map = types.map_literal(&[(MapKey::Atom("next".into()), refs[0])]);
        vec![types.union(int, map)]
    })[0];
    let initial_reads = types.descr_reads();
    let reach = MapReach::of(types, &mixed);

    assert_eq!(
        reach,
        MapReach {
            maps: true,
            others: true,
            dynamic: false,
        }
    );
    assert_eq!(base_verdict(reach, reach), BaseVerdict::Warn);
    assert_eq!(types.descr_reads() - initial_reads, 1);
}

#[test]
fn a_map_with_a_variable_and_an_alternate_spelling_of_any_are_dynamic() {
    use crate::compiler2::types::{MapKey, TypeVarId};

    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let any = types.any();
    let arrow = types.arrow(&[int], int);
    let remaining = types.difference(any, arrow);
    let alternate_any = types.union(remaining, arrow);
    assert_ne!(alternate_any, any, "the callable axis must retain both clauses");

    let variable = types.type_var(TypeVarId(42));
    let map = types.map_literal(&[(MapKey::Atom("value".into()), variable)]);
    let narrowed = MapReach::of(types, &int);
    for entered in [alternate_any, map] {
        assert_eq!(
            base_verdict(narrowed, MapReach::of(types, &entered)),
            BaseVerdict::Silent
        );
    }
    assert_eq!(
        base_verdict(narrowed, MapReach::of(types, &remaining)),
        BaseVerdict::Warn
    );
}
