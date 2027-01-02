//! A map type holds named fields and, for every other key, a domain per kind
//! of key. These tests state what the lattice answers across fields and
//! domains: an absent key satisfies a domain, a present one must fit it.

use super::{KeyAt, MapDomain, MapKey, MapReading, MapTypeEntry, MapTypeKey, Ty, Types};
use crate::finite_set::FiniteSet;
use fz_runtime::module_name::ModuleName;

fn domain(t: &mut Types, kind: MapDomain, value: Ty) -> Ty {
    t.map_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(kind),
        optional: true,
        value,
    }])
}

fn field(t: &mut Types, name: &str, value: Ty, optional: bool) -> Ty {
    t.map_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom(name.to_string())),
        optional,
        value,
    }])
}

#[test]
fn an_open_map_is_the_map_whose_every_domain_is_any() {
    let mut t = Types::new();
    let any = t.any();
    let every_domain: Vec<MapTypeEntry> = MapDomain::ALL
        .into_iter()
        .map(|kind| MapTypeEntry {
            key: MapTypeKey::Domain(kind),
            optional: true,
            value: any,
        })
        .collect();
    let spelled_out = t.map_of_entries(&every_domain);
    let open = t.map_top();

    assert!(t.is_equivalent(&spelled_out, &open));
}

#[test]
fn a_domain_map_is_a_subtype_of_the_open_map_and_not_the_reverse() {
    let mut t = Types::new();
    let (binary, int) = (t.str_t(), t.int());
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let open = t.map_top();
    let _ = binary;

    assert!(t.is_subtype(&by_binary, &open));
    assert!(!t.is_subtype(&open, &by_binary));
}

#[test]
fn a_domain_whose_values_fit_a_wider_domain_is_a_subtype() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let number = t.union(int, float);
    let ints = domain(&mut t, MapDomain::Binary, int);
    let numbers = domain(&mut t, MapDomain::Binary, number);

    assert!(t.is_subtype(&ints, &numbers));
    assert!(!t.is_subtype(&numbers, &ints));
}

#[test]
fn a_domain_constrains_only_its_own_kind_of_key() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let by_atom = domain(&mut t, MapDomain::Atom, float);

    assert!(!t.is_subtype(&by_binary, &by_atom));
    assert!(!t.is_subtype(&by_atom, &by_binary));
}

#[test]
fn two_domains_over_one_kind_of_key_still_admit_the_map_with_no_such_key() {
    // A domain is never required, so `%{}` satisfies both and the meet is
    // inhabited even when the value types are disjoint.
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let ints = domain(&mut t, MapDomain::Binary, int);
    let atoms = domain(&mut t, MapDomain::Binary, atom);

    let meet = t.intersect(ints, atoms);
    let none = t.none();
    let only_the_absent_key = domain(&mut t, MapDomain::Binary, none);

    assert!(!t.is_empty(&meet));
    assert!(!t.is_disjoint(&ints, &atoms));
    assert!(t.is_equivalent(&meet, &only_the_absent_key));
}

#[test]
fn a_required_field_is_disjoint_from_a_domain_that_holds_an_incompatible_type() {
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let named_atom = field(&mut t, "a", atom, false);
    let atoms_hold_ints = domain(&mut t, MapDomain::Atom, int);

    assert!(t.is_disjoint(&named_atom, &atoms_hold_ints));
    let meet = t.intersect(named_atom, atoms_hold_ints);
    assert!(t.is_empty(&meet));
}

#[test]
fn an_optional_field_is_not_disjoint_from_a_domain_that_holds_an_incompatible_type() {
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let maybe_atom = field(&mut t, "a", atom, true);
    let atoms_hold_ints = domain(&mut t, MapDomain::Atom, int);

    assert!(!t.is_disjoint(&maybe_atom, &atoms_hold_ints));
}

#[test]
fn a_required_field_is_a_subtype_of_the_same_field_optional_and_not_the_reverse() {
    let mut t = Types::new();
    let int = t.int();
    let required = field(&mut t, "x", int, false);
    let optional = field(&mut t, "x", int, true);

    assert!(t.is_subtype(&required, &optional));
    assert!(!t.is_subtype(&optional, &required));
}

#[test]
fn a_field_agrees_with_a_domain_over_its_kind_of_key_when_its_value_does() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let named_int = field(&mut t, "x", int, false);
    let atoms_hold_ints = domain(&mut t, MapDomain::Atom, int);
    let atoms_hold_floats = domain(&mut t, MapDomain::Atom, float);

    assert!(!t.is_disjoint(&named_int, &atoms_hold_ints));
    assert!(t.is_disjoint(&named_int, &atoms_hold_floats));
}

#[test]
fn the_difference_of_a_domain_map_and_its_supertype_is_empty() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let number = t.union(int, float);
    let ints = domain(&mut t, MapDomain::Binary, int);
    let numbers = domain(&mut t, MapDomain::Binary, number);

    let narrower = t.difference(ints, numbers);
    let wider = t.difference(numbers, ints);

    assert!(t.is_empty(&narrower));
    assert!(!t.is_empty(&wider));
}

#[test]
fn a_map_limiting_another_kind_of_key_leaves_a_remainder_when_removed() {
    // `%{binary => int} \ %{atom => int}`: a map in the first may hold an
    // atom key of any value, which the second does not contain, so the
    // remainder is inhabited and the first is not wholly inside the second.
    let mut t = Types::new();
    let int = t.int();
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let by_atom = domain(&mut t, MapDomain::Atom, int);

    let rest = t.difference(by_binary, by_atom);

    assert!(!t.is_empty(&rest));
    assert!(!t.is_subtype(&by_binary, &by_atom));
}

#[test]
fn a_type_recursive_through_a_map_domain_admits_its_own_nesting() {
    // `decode_value = integer | binary | [decode_value] | %{binary => decode_value}`
    let mut t = Types::new();
    let decode_value = t.recursive(1, |t, me| {
        let (int, binary) = (t.int(), t.str_t());
        let list = t.list(me[0]);
        let map = domain(t, MapDomain::Binary, me[0]);
        let scalars = t.union(int, binary);
        let nested = t.union(list, map);
        vec![t.union(scalars, nested)]
    })[0];
    let int = t.int();
    let ints = domain(&mut t, MapDomain::Binary, int);
    let nested_once = domain(&mut t, MapDomain::Binary, ints);
    let atom = t.atom();
    let atoms = domain(&mut t, MapDomain::Binary, atom);

    assert!(!t.is_empty(&decode_value));
    assert!(t.is_subtype(&ints, &decode_value));
    assert!(t.is_subtype(&nested_once, &decode_value));
    assert!(!t.is_subtype(&atoms, &decode_value));
}

#[test]
fn a_key_kind_is_read_from_a_key_type() {
    let mut t = Types::new();
    let (binary, int, atom) = (t.str_t(), t.int(), t.atom());
    let key = t.union(binary, int);
    let kinds = t.map_key_kinds(&key).expect("a union of scalars is a kind of key");

    assert!(kinds.atoms.is_empty());
    assert_eq!(kinds.domains.len(), 2);
    assert!(kinds.domains.contains(&MapDomain::Binary));
    assert!(kinds.domains.contains(&MapDomain::Integer));
    let atoms = t.map_key_kinds(&atom).expect("atom is a kind of key");
    assert_eq!(atoms.domains, vec![MapDomain::Atom]);
}

fn exact(name: &str) -> KeyAt {
    KeyAt::Exact(MapKey::Atom(name.to_string()))
}

/// `%{required(name) => value}` (or optional): one named atom field, every
/// domain left open.
fn named(t: &mut Types, name: &str, value: Ty) -> Ty {
    field(t, name, value, false)
}

fn assert_value(t: &mut Types, read: Ty, expected: Ty, intent: &str) {
    assert!(
        t.is_equivalent(&read, &expected),
        "{intent}: read `{}`, expected `{}`",
        t.display(&read),
        t.display(&expected),
    );
}

// Census row (a): a literal key the map names.

#[test]
fn a_named_required_field_reads_its_type_and_cannot_miss() {
    let mut t = Types::new();
    let int = t.int();
    let map = named(&mut t, "a", int);

    let read = t.value_at(&map, &exact("a"));

    assert_value(&mut t, read, int, "a named field answers its own type");
    assert!(!t.can_miss(&map, &exact("a")), "a required field is always there");
}

#[test]
fn a_named_optional_field_reads_its_type_without_nil_and_can_miss() {
    let mut t = Types::new();
    let binary = t.str_t();
    let map = field(&mut t, "b", binary, true);

    let read = t.value_at(&map, &exact("b"));

    assert_value(
        &mut t,
        read,
        binary,
        "the value WHEN PRESENT: absence is the caller's `nil`, not the lookup's",
    );
    assert!(t.can_miss(&map, &exact("b")), "an optional field may be absent");
}

// Census row (b): a literal key the map does not name.

#[test]
fn an_atom_the_map_does_not_name_reads_the_atom_domain_and_can_miss() {
    let mut t = Types::new();
    let int = t.int();
    let by_atom = domain(&mut t, MapDomain::Atom, int);

    let read = t.value_at(&by_atom, &exact("zzz"));

    assert_value(&mut t, read, int, "an unnamed atom key is held by the atom domain");
    assert!(t.can_miss(&by_atom, &exact("zzz")), "a domain never requires a key");
}

#[test]
fn an_atom_a_map_leaves_unconstrained_reads_any() {
    let mut t = Types::new();
    let int = t.int();
    let any = t.any();
    let named_atom_only = named(&mut t, "a", int);

    let read = t.value_at(&named_atom_only, &exact("zzz"));

    assert_value(
        &mut t,
        read,
        any,
        "a type that writes no key kind is open: other keys hold anything",
    );
    assert!(t.can_miss(&named_atom_only, &exact("zzz")));
}

// Census row (c): a key known only by its type, a binary.

#[test]
fn a_binary_key_reads_the_binary_domain_without_nil_and_can_miss() {
    let mut t = Types::new();
    let (binary, int) = (t.str_t(), t.int());
    let by_binary = domain(&mut t, MapDomain::Binary, int);

    let read = t.value_at(&by_binary, &KeyAt::OfType(binary));

    assert_value(&mut t, read, int, "a binary key addresses the binary domain");
    assert!(
        t.can_miss(&by_binary, &KeyAt::OfType(binary)),
        "a key known by its type may be absent"
    );
}

// Census row (d): a non-literal key of a known type.

/// A type that writes a key kind holds only keys of the kinds it writes, so a
/// key of any other kind is never present: the value it holds is `none`, and
/// a read of it answers `nil` alone.
#[test]
fn a_key_of_a_kind_the_type_does_not_write_holds_nothing() {
    let mut t = Types::new();
    let (int, atom, none) = (t.int(), t.atom(), t.none());
    let by_binary = domain(&mut t, MapDomain::Binary, int);

    let by_type = t.value_at(&by_binary, &KeyAt::OfType(atom));
    let by_name = t.value_at(&by_binary, &exact("zzz"));

    assert_value(
        &mut t,
        by_type,
        none,
        "an atom-typed key on a map that writes only binary keys",
    );
    assert_value(&mut t, by_name, none, "the atom `:zzz` on that map");
    assert!(t.can_miss(&by_binary, &exact("zzz")), "so the reader answers `nil`");
}

/// A type that writes several key kinds holds each of them and no other.
#[test]
fn a_type_that_writes_two_key_kinds_holds_those_two() {
    let mut t = Types::new();
    let (int, float, none) = (t.int(), t.float(), t.none());
    let binary_or_atom = t.map_of_entries(&[
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Binary),
            optional: true,
            value: int,
        },
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Atom),
            optional: true,
            value: float,
        },
    ]);
    let binary = t.str_t();
    let by_binary = t.value_at(&binary_or_atom, &KeyAt::OfType(binary));
    let by_atom = t.value_at(&binary_or_atom, &exact("zzz"));
    let by_int = t.value_at(&binary_or_atom, &KeyAt::OfType(int));

    assert_value(&mut t, by_binary, int, "a binary key reads the binary domain");
    assert_value(&mut t, by_atom, float, "an atom key reads the atom domain");
    assert_value(
        &mut t,
        by_int,
        none,
        "an integer key is of a kind the type does not write",
    );
}

/// A literal that writes a key kind is a map of that kind alone, as a written
/// type is: it holds no key of another kind.
#[test]
fn a_literal_with_a_key_known_by_type_holds_no_key_of_another_kind() {
    let mut t = Types::new();
    let (int, none) = (t.int(), t.none());
    let literal = t.map_literal_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Binary),
        optional: true,
        value: int,
    }]);

    let read = t.value_at(&literal, &exact("zzz"));

    assert_value(&mut t, read, none, "a literal's unwritten kinds are absent");
}

/// A type that writes a key kind prints the kinds it writes and no others.
#[test]
fn a_type_that_writes_a_key_kind_prints_only_the_kinds_it_writes() {
    let mut t = Types::new();
    let int = t.int();
    let by_binary = domain(&mut t, MapDomain::Binary, int);

    assert_eq!(t.display(&by_binary), "%{binary => int}");
}

/// An open type prints only what it constrains, so the kinds it leaves free are
/// not named.
#[test]
fn a_type_that_writes_no_key_kind_prints_only_its_fields() {
    let mut t = Types::new();
    let int = t.int();
    let named_a = named(&mut t, "a", int);

    assert_eq!(t.display(&named_a), "%{:a: int}");
}

/// A type written with only atom keys writes no key kind, so it stays open: a
/// wider map still belongs to it.
#[test]
fn a_type_that_writes_only_named_atom_keys_stays_open() {
    let mut t = Types::new();
    let int = t.int();
    let named_a = named(&mut t, "a", int);
    let wider = t.map(&[
        (MapKey::Atom("a".to_string()), int),
        (MapKey::Atom("b".to_string()), int),
    ]);
    let by_binary_too = {
        let by_binary = domain(&mut t, MapDomain::Binary, int);
        t.intersect(wider, by_binary)
    };

    assert!(t.is_subtype(&wider, &named_a));
    assert!(t.is_subtype(&by_binary_too, &named_a));
}

#[test]
fn an_atom_key_type_joins_the_named_atom_fields_with_the_atom_domain() {
    let mut t = Types::new();
    let (int, float, atom) = (t.int(), t.float(), t.atom());
    let named_x = MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom("x".to_string())),
        optional: false,
        value: int,
    };
    let by_atom = MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Atom),
        optional: true,
        value: float,
    };
    let map = t.map_of_entries(&[named_x, by_atom]);

    let read = t.value_at(&map, &KeyAt::OfType(atom));

    let number = t.union(int, float);
    assert_value(&mut t, read, number, "any atom may be `:x` or another atom");
}

#[test]
fn a_key_type_naming_one_atom_reads_that_field() {
    let mut t = Types::new();
    let int = t.int();
    let map = named(&mut t, "a", int);
    let only_a = t.atom_lit("a");

    let read = t.value_at(&map, &KeyAt::OfType(only_a));

    assert_value(&mut t, read, int, "a pinned variable known to be `:a` reads field `a`");
}

// Census row (e): a key of no fixed kind.

/// A key whose type names no kind of key (a type variable, or `any`) may be
/// any value, so the read is the union of every slot the map holds. A map
/// that holds only binary keys answers its binary slot's `int`.
#[test]
fn a_key_of_no_fixed_kind_reads_every_slot() {
    let mut t = Types::new();
    let (int, any) = (t.int(), t.any());
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let unsolved = t.param_alpha(0);

    let read = t_value(&mut t, by_binary, unsolved);
    assert_value(&mut t, read, int, "a variable key reads the binary slot");
    let read = t_value(&mut t, by_binary, any);
    assert_value(&mut t, read, int, "an `any` key reads the binary slot");
}

/// A field and a kind are both slots, so a key of no fixed kind reads both:
/// here the field `a` and the binary slot of one closed map.
#[test]
fn a_key_of_no_fixed_kind_reads_fields_and_kinds_together() {
    let mut t = Types::new();
    let (int, float, any) = (t.int(), t.float(), t.any());
    let map = t.map_of_entries(&[
        MapTypeEntry {
            key: MapTypeKey::Literal(MapKey::Atom("a".to_string())),
            optional: false,
            value: float,
        },
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Binary),
            optional: true,
            value: int,
        },
    ]);
    let number = t.union(int, float);

    let read = t_value(&mut t, map, any);
    assert_value(&mut t, read, number, "the field and the kind are both read");
}

fn t_value(t: &mut Types, map: Ty, key: Ty) -> Ty {
    t.value_at(&map, &KeyAt::OfType(key))
}

// Census row (f): a union of maps.

#[test]
fn a_union_of_maps_joins_what_each_member_holds() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let first = named(&mut t, "a", int);
    let second = named(&mut t, "a", binary);
    let either = t.union(first, second);

    let read = t.value_at(&either, &exact("a"));

    let expected = t.union(int, binary);
    assert_value(&mut t, read, expected, "each member holds its own `a`");
    assert!(!t.can_miss(&either, &exact("a")), "every member requires `a`");
}

#[test]
fn a_union_whose_member_does_not_name_the_key_reads_any_and_can_miss() {
    let mut t = Types::new();
    let (int, binary, any) = (t.int(), t.str_t(), t.any());
    let has_a = named(&mut t, "a", int);
    let has_b = named(&mut t, "b", binary);
    let either = t.union(has_a, has_b);

    let read = t.value_at(&either, &exact("a"));

    assert_value(&mut t, read, any, "the second member is open at `a`");
    assert!(t.can_miss(&either, &exact("a")), "one member lacks `a`");
}

// Census row (g): any, and what is no map.

#[test]
fn any_reads_any_and_can_miss() {
    let mut t = Types::new();
    let any = t.any();

    let read = t.value_at(&any, &exact("a"));

    assert_value(&mut t, read, any, "an unknown value may be a map holding anything");
    assert!(t.can_miss(&any, &exact("a")), "an arbitrary map proves nothing");
}

#[test]
fn a_type_with_no_map_in_it_holds_no_key() {
    let mut t = Types::new();
    let int = t.int();

    let none = t.none();
    assert_eq!(t.value_at(&int, &exact("a")), none, "no member can hold the key");
    assert_eq!(t.value_at(&int, &KeyAt::OfType(int)), none);
    assert_eq!(t.value_at(&none, &exact("a")), none, "the empty set holds nothing");
    assert_eq!(t.read_map(&int, MapReading::Values), none, "no member holds a value");
    assert!(
        !t.can_miss(&int, &exact("a")),
        "a non-map answers no read, so it has nothing to miss"
    );
}

#[test]
fn updating_at_a_key_known_by_type_widens_that_kinds_domain() {
    let mut t = Types::new();
    let (binary, int, float) = (t.str_t(), t.int(), t.float());
    let ints = domain(&mut t, MapDomain::Binary, int);

    let updated = t
        .widen_map_at_key_type(&ints, &binary, &float)
        .expect("binary is a kind of key");

    let number = t.union(int, float);
    let numbers = domain(&mut t, MapDomain::Binary, number);
    assert!(t.is_equivalent(&updated, &numbers));
}

/// A map type that names the atom `:x` and writes the binary kind, updated
/// at an atom key: `:x` may now hold the new value too, and the binary kind
/// is untouched.
#[test]
fn updating_at_an_atom_key_known_by_type_widens_the_named_atom_fields_and_the_kinds_the_type_writes() {
    let mut t = Types::new();
    let (atom, int, float) = (t.atom(), t.int(), t.float());
    let map = t.map_of_entries(&[
        MapTypeEntry {
            key: MapTypeKey::Literal(MapKey::Atom("x".to_string())),
            optional: false,
            value: int,
        },
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Binary),
            optional: true,
            value: int,
        },
    ]);

    let updated = t
        .widen_map_at_key_type(&map, &atom, &float)
        .expect("atom is a kind of key");

    let number = t.union(int, float);
    let read = t.value_at(&updated, &exact("x"));
    assert!(t.is_equivalent(&read, &number));
    let binary = t.str_t();
    let binary_values = t.value_at(&updated, &KeyAt::OfType(binary));
    assert_value(&mut t, binary_values, int, "the binary kind is left as it was");
}

#[test]
fn a_literal_with_a_key_known_by_type_builds_a_domain_not_the_open_map() {
    let mut t = Types::new();
    let int = t.int();
    let literal = t.map_literal_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Binary),
        optional: true,
        value: int,
    }]);
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let plain = t.plain_map();

    let open = t.map_top();
    assert!(t.is_subtype(&literal, &by_binary));
    assert!(t.is_subtype(&literal, &plain));
    assert!(!t.is_subtype(&open, &literal));
}

/// What a literal built from `entries` holds under an atom key it does not
/// write, and under a key of a kind it does not write.
fn held_under_unwritten_keys(t: &mut Types, entries: &[MapTypeEntry]) -> (Ty, Ty) {
    let literal = t.map_literal_of_entries(entries);
    let float = t.float();
    (
        t.value_at(&literal, &KeyAt::Exact(MapKey::Atom("unwritten".to_string()))),
        t.value_at(&literal, &KeyAt::OfType(float)),
    )
}

#[test]
fn a_literal_holds_nothing_under_a_key_it_does_not_write() {
    let mut t = Types::new();
    let (int, none) = (t.int(), t.none());
    let by_name = named_entry("a", int);
    let by_one_of_two_names = ["a", "b"].map(|name| MapTypeEntry {
        optional: true,
        ..named_entry(name, int)
    });
    let by_kind = kind_entry(MapDomain::Binary, int);

    assert_eq!(held_under_unwritten_keys(&mut t, &[]), (none, none), "%{{}}");
    assert_eq!(
        held_under_unwritten_keys(&mut t, std::slice::from_ref(&by_name)),
        (none, none),
        "%{{a: 1}}"
    );
    assert_eq!(
        held_under_unwritten_keys(&mut t, &by_one_of_two_names),
        (none, none),
        "%{{k => 1}} where k is :a or :b"
    );
    assert_eq!(
        held_under_unwritten_keys(&mut t, &[by_name, by_kind]),
        (none, none),
        "%{{:a => 1, \"b\" => 2}}"
    );
}

#[test]
fn updating_a_struct_at_atom_keys_that_exclude_its_module_key_keeps_the_struct() {
    // `%{point | k => v}` with `k` one of `:x | :y` cannot change what
    // `__struct__` names; with `k` any atom it can.
    let mut t = Types::new();
    let (int, float, atom) = (t.int(), t.float(), t.atom());
    let point = t.struct_map(
        &ModuleName::from_atom_name("Elixir.Pt").expect("a module name"),
        &[(MapKey::Atom("x".to_string()), int)],
    );
    let (x, y) = (t.atom_lit("x"), t.atom_lit("y"));
    let xy = t.union(x, y);

    let by_name = t.widen_map_at_key_type(&point, &xy, &float).expect("atoms are keys");
    let by_any_atom = t.widen_map_at_key_type(&point, &atom, &float).expect("atoms are keys");

    assert!(t.sole_struct(&by_name).is_some());
    assert!(t.sole_struct(&by_any_atom).is_none());
}

// What a map type can hold, slot by slot, and the three readings of it.

fn named_entry(name: &str, value: Ty) -> MapTypeEntry {
    MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom(name.to_string())),
        optional: false,
        value,
    }
}

fn kind_entry(kind: MapDomain, value: Ty) -> MapTypeEntry {
    MapTypeEntry {
        key: MapTypeKey::Domain(kind),
        optional: true,
        value,
    }
}

fn entry_set(t: &mut Types, entries: Vec<(Ty, Ty)>) -> Ty {
    let pairs: Vec<Ty> = entries.into_iter().map(|(k, v)| t.tuple(&[k, v])).collect();
    pairs.into_iter().fold(t.none(), |all, pair| t.union(all, pair))
}

#[test]
fn a_map_of_one_key_kind_holds_that_kind_paired_with_its_value() {
    let mut t = Types::new();
    let (binary, int) = (t.str_t(), t.int());
    let by_binary = domain(&mut t, MapDomain::Binary, int);

    assert_eq!(t.map_entries(&by_binary), vec![(binary, int)]);
}

#[test]
fn a_named_key_and_a_key_kind_are_two_entries_each_with_its_own_value() {
    let mut t = Types::new();
    let (a, binary, int, float) = (t.atom_lit("a"), t.str_t(), t.int(), t.float());
    let mixed = t.map_of_entries(&[named_entry("a", int), kind_entry(MapDomain::Binary, float)]);

    let entries = t.map_entries(&mixed);

    assert_eq!(entries.len(), 2);
    assert!(entries.contains(&(a, int)), "the named key keeps its own value");
    assert!(entries.contains(&(binary, float)), "the kind keeps its own value");
}

#[test]
fn an_integer_key_is_an_entry_of_the_integer_kind() {
    let mut t = Types::new();
    let (binary, int, atom, float) = (t.str_t(), t.int(), t.atom(), t.float());
    let one = MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Int(1)),
        optional: false,
        value: atom,
    };
    let map = t.map_of_entries(&[one, kind_entry(MapDomain::Binary, float)]);

    assert_eq!(t.map_entries(&map), vec![(int, atom), (binary, float)]);
}

#[test]
fn a_key_that_must_be_absent_is_no_entry() {
    let mut t = Types::new();
    let (binary, int, none) = (t.str_t(), t.int(), t.none());
    let absent = MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom("gone".to_string())),
        optional: true,
        value: none,
    };
    let map = t.map_of_entries(&[absent, kind_entry(MapDomain::Binary, int)]);

    assert_eq!(t.map_entries(&map), vec![(binary, int)]);
}

#[test]
fn a_union_of_maps_holds_the_entries_of_each_map() {
    let mut t = Types::new();
    let (binary, atom, int, float) = (t.str_t(), t.atom(), t.int(), t.float());
    let by_binary = domain(&mut t, MapDomain::Binary, int);
    let by_atom = domain(&mut t, MapDomain::Atom, float);
    let either = t.union(by_binary, by_atom);

    let entries = t.map_entries(&either);

    assert_eq!(entries.len(), 2);
    assert!(entries.contains(&(binary, int)) && entries.contains(&(atom, float)));
}

#[test]
fn an_open_map_holds_anything_under_any_key() {
    let mut t = Types::new();
    let any = t.any();
    let open = t.map_top();

    assert_eq!(t.map_entries(&open), vec![(any, any)]);
}

/// `%{optional(any) => integer}`: every kind of key holds an integer. The kinds
/// are one entry whose key is any key, not a spelled-out union of the kinds.
#[test]
fn a_map_that_writes_every_kind_of_key_holds_one_entry_for_all_of_them() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let every_kind: Vec<MapTypeEntry> = MapDomain::ALL.into_iter().map(|k| kind_entry(k, int)).collect();
    let map = t.map_of_entries(&every_kind);

    assert_eq!(t.map_entries(&map), vec![(any, int)]);
    let (keys, values, pairs) = (
        t.read_map(&map, MapReading::Keys),
        t.read_map(&map, MapReading::Values),
        t.read_map(&map, MapReading::Entries),
    );
    let pair = t.tuple(&[any, int]);
    assert_eq!(keys, t.list(any));
    assert_eq!(values, t.list(int));
    assert_eq!(pairs, t.list(pair));
}

#[test]
fn the_kinds_of_a_map_that_writes_all_of_them_hold_the_union_of_their_values() {
    let mut t = Types::new();
    let (any, int, float) = (t.any(), t.int(), t.float());
    let mut kinds: Vec<MapTypeEntry> = MapDomain::ALL.into_iter().map(|k| kind_entry(k, int)).collect();
    kinds[0] = kind_entry(MapDomain::Atom, float);
    let map = t.map_of_entries(&kinds);

    let both = t.union(int, float);
    assert_eq!(t.map_entries(&map), vec![(any, both)]);
}

#[test]
fn a_named_key_keeps_its_own_entry_beside_the_kinds_of_a_map_that_writes_all_of_them() {
    let mut t = Types::new();
    let (a, any, int, float) = (t.atom_lit("a"), t.any(), t.int(), t.float());
    let mut slots: Vec<MapTypeEntry> = MapDomain::ALL.into_iter().map(|k| kind_entry(k, int)).collect();
    slots.push(named_entry("a", float));
    let map = t.map_of_entries(&slots);

    assert_eq!(t.map_entries(&map), vec![(a, float), (any, int)]);
}

#[test]
fn a_map_with_a_named_key_and_every_kind_open_holds_anything_beside_the_named_key() {
    let mut t = Types::new();
    let (a, any, int) = (t.atom_lit("a"), t.any(), t.int());
    let literal = t.map(&[(MapKey::Atom("a".to_string()), int)]);

    assert_eq!(
        t.map_entries(&literal),
        vec![(a, int), (any, any)],
        "the spelled-out join of every kind is not what an open map answers"
    );
}

/// The two functions cannot drift: the kinds a kind's type reaches are that
/// kind and no other.
#[test]
fn the_type_of_a_kind_of_key_reaches_exactly_that_kind() {
    let mut t = Types::new();
    for domain in MapDomain::ALL {
        let ty = t.domain_ty(domain);
        let kinds = t.map_key_kinds(&ty).expect("a kind's type is a kind of key");

        assert_eq!(kinds.domains, vec![domain], "{}", domain.name());
        assert!(kinds.atoms.is_empty(), "{}", domain.name());
    }
}

#[test]
fn the_empty_map_holds_no_entry() {
    let mut t = Types::new();
    let none = t.none();
    let empty = t.map_of_entries(&[kind_entry(MapDomain::Binary, none)]);

    assert_eq!(t.map_entries(&empty), Vec::new());
    let none_held = t.read_map(&empty, MapReading::Keys);
    let empty_list = t.list(none);
    assert_eq!(none_held, empty_list, "its keys are the empty list");
}

#[test]
fn an_empty_literal_has_no_keys_while_empty_constraints_remain_open() {
    let mut t = Types::new();
    let literal = t.map_literal_of_entries(&[]);
    let unconstrained = t.map_of_entries(&[]);
    let none = t.none();
    let int = t.int();
    let exact_empty = domain(&mut t, MapDomain::Binary, none);
    let binary_int_map = domain(&mut t, MapDomain::Binary, int);
    let with_atom = field(&mut t, "a", int, false);

    assert_eq!(literal, exact_empty, "%{{}} holds exactly the empty map");
    assert!(t.is_subtype(&literal, &binary_int_map));
    assert_eq!(t.intersect(literal, with_atom), none);
    assert!(t.is_subtype(&with_atom, &unconstrained));
}

/// A reading of something that is no map raises, so it produces no list at all:
/// `none`, unlike the empty map, whose keys are the empty list.
#[test]
fn a_type_with_no_map_in_it_holds_no_entries() {
    let mut t = Types::new();
    let int = t.int();
    let none = t.none();

    assert_eq!(t.map_entries(&int), Vec::new());
    assert_eq!(t.read_map(&int, MapReading::Keys), none);
}

#[test]
fn the_keys_are_a_list_of_the_union_of_the_key_types() {
    let mut t = Types::new();
    let (a, binary, int, float) = (t.atom_lit("a"), t.str_t(), t.int(), t.float());
    let mixed = t.map_of_entries(&[named_entry("a", int), kind_entry(MapDomain::Binary, float)]);

    let keys = t.read_map(&mixed, MapReading::Keys);

    let expected = t.union(a, binary);
    assert_eq!(keys, t.list(expected));
}

#[test]
fn the_values_are_a_list_of_the_union_of_the_value_types() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let mixed = t.map_of_entries(&[named_entry("a", int), kind_entry(MapDomain::Binary, float)]);

    let values = t.read_map(&mixed, MapReading::Values);

    let expected = t.union(int, float);
    assert_eq!(values, t.list(expected));
}

/// `[{:a, integer} | {binary, float}]` and not `[{:a | binary, integer |
/// float}]`: the second says a binary key may hold an integer.
#[test]
fn the_entries_keep_each_key_paired_with_its_own_value() {
    let mut t = Types::new();
    let (a, binary, int, float) = (t.atom_lit("a"), t.str_t(), t.int(), t.float());
    let mixed = t.map_of_entries(&[named_entry("a", int), kind_entry(MapDomain::Binary, float)]);

    let pairs = t.read_map(&mixed, MapReading::Entries);

    let paired = entry_set(&mut t, vec![(a, int), (binary, float)]);
    assert_eq!(pairs, t.list(paired));
    let (keys, values) = (t.union(a, binary), t.union(int, float));
    let blurred = t.tuple(&[keys, values]);
    let blurred_list = t.list(blurred);
    assert!(!t.is_equivalent(&pairs, &blurred_list));
}

#[test]
fn an_open_map_reads_as_lists_of_any() {
    let mut t = Types::new();
    let any = t.any();
    let open = t.map_top();
    let pair = t.tuple(&[any, any]);

    assert_eq!(t.read_map(&open, MapReading::Keys), t.list(any));
    assert_eq!(t.read_map(&open, MapReading::Values), t.list(any));
    assert_eq!(t.read_map(&open, MapReading::Entries), t.list(pair));
}

/// Entries for one named key are read in order, as a literal writes them.
/// An optional entry may or may not write the key, so it joins what the key
/// already holds, as several entries for one kind of key do: `:k` once as an
/// int and once as a binary holds `:k` as either. A required entry writes
/// the key, so it replaces what was there.
#[test]
fn an_optional_entry_for_a_named_key_joins_what_the_key_holds() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let entry = |value, optional| MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom("k".to_string())),
        optional,
        value,
    };
    let either = t.union(int, binary);

    let two_optional = t.map_of_entries(&[entry(int, true), entry(binary, true)]);
    let expected = field(&mut t, "k", either, true);
    assert!(
        t.is_equivalent(&two_optional, &expected),
        "{}",
        t.display(&two_optional)
    );

    let optional_after_required = t.map_of_entries(&[entry(int, false), entry(binary, true)]);
    let expected = field(&mut t, "k", either, false);
    assert!(
        t.is_equivalent(&optional_after_required, &expected),
        "{}",
        t.display(&optional_after_required)
    );

    let required_last = t.map_of_entries(&[entry(int, true), entry(binary, false)]);
    let expected = field(&mut t, "k", binary, false);
    assert!(
        t.is_equivalent(&required_last, &expected),
        "{}",
        t.display(&required_last)
    );
}

// Which maps pass a run-time test of a map type. The test reads only the module
// a map names, so it asks what the type says about the `__struct__` key.

/// Whether the test for `ty` lets a map that names no module pass, and which
/// modules a map that passes may name.
fn modules_tested(t: &Types, ty: &Ty) -> (bool, FiniteSet<ModuleName>) {
    let test = t.runtime_type_predicate(ty);
    (test.maps, test.named_structs)
}

#[test]
fn a_run_time_test_of_the_empty_map_admits_no_struct() {
    let mut t = Types::new();
    let empty = t.map_literal(&[]);

    assert_eq!(modules_tested(&t, &empty), (true, FiniteSet::none()));
}

#[test]
fn a_run_time_test_of_a_map_that_holds_no_atom_key_admits_no_struct() {
    let mut t = Types::new();
    let int = t.int();
    let by_binary = domain(&mut t, MapDomain::Binary, int);

    assert_eq!(modules_tested(&t, &by_binary), (true, FiniteSet::none()));
}

#[test]
fn a_run_time_test_of_a_map_whose_atom_keys_hold_no_atom_admits_no_struct() {
    let mut t = Types::new();
    let int = t.int();
    let by_atom = domain(&mut t, MapDomain::Atom, int);

    assert_eq!(modules_tested(&t, &by_atom), (true, FiniteSet::none()));
}

#[test]
fn a_run_time_test_of_a_map_that_may_lack_its_module_admits_a_map_without_one() {
    let mut t = Types::new();
    let range = ModuleName::from_atom_name("Elixir.Range").expect("a module name");
    let module = t.atom_lit(&range.atom_name());
    let maybe_range = field(&mut t, "__struct__", module, true);

    assert_eq!(modules_tested(&t, &maybe_range), (true, FiniteSet::lit(range)));
}

#[test]
fn a_run_time_test_of_an_open_map_admits_every_map() {
    let mut t = Types::new();
    let int = t.int();
    let open = field(&mut t, "a", int, false);

    assert_eq!(modules_tested(&t, &open), (true, FiniteSet::any()));
}

fn point(t: &mut Types) -> Ty {
    let int = t.int();
    t.closed_struct_map(
        &ModuleName::from_segments(vec!["Pt".to_string()]),
        &[
            (MapKey::Atom("x".to_string()), int),
            (MapKey::Atom("y".to_string()), int),
        ],
    )
}

/// `Map.put(%Pt{}, :z, 3)`: writing a key the struct lacks, where the write
/// may add it, keeps the struct and gains the key.
#[test]
fn a_write_that_may_add_its_key_keeps_the_struct_and_gains_the_key() {
    let mut t = Types::new();
    let (pt, int) = (point(&mut t), t.int());

    let written = t.write_map(&pt, &exact("z"), &int, true);

    let read = t.value_at(&written, &exact("z"));
    assert!(t.is_equivalent(&read, &int));
    let module = t.value_at(&written, &exact("__struct__"));
    let pt_name = t.atom_lit("Elixir.Pt");
    assert!(t.is_equivalent(&module, &pt_name), "the struct is kept");
}

/// `Map.replace!(%Pt{}, :x, :a)`: writing a key the struct holds replaces what
/// it held.
#[test]
fn a_write_whose_key_must_exist_replaces_what_the_key_held() {
    let mut t = Types::new();
    let (pt, a) = (point(&mut t), t.atom_lit("a"));

    let written = t.write_map(&pt, &exact("x"), &a, false);

    let read = t.value_at(&written, &exact("x"));
    assert!(t.is_equivalent(&read, &a));
}

/// A write whose key must exist returns no map for a map that cannot hold
/// that key, as `Map.replace!` raises for it.
#[test]
fn a_write_whose_key_must_exist_returns_nothing_for_a_map_that_cannot_hold_it() {
    let mut t = Types::new();
    let (pt, int) = (point(&mut t), t.int());

    let written = t.write_map(&pt, &exact("z"), &int, false);

    assert!(t.is_empty(&written));
}

/// A key known only by its type widens every slot it may be, as the map
/// update does.
#[test]
fn a_write_at_a_key_known_by_type_widens_the_slots_it_may_be() {
    let mut t = Types::new();
    let (int, float, binary) = (t.int(), t.float(), t.str_t());
    let ints = domain(&mut t, MapDomain::Binary, int);

    let written = t.write_map(&ints, &KeyAt::OfType(binary), &float, true);

    let number = t.union(int, float);
    let numbers = domain(&mut t, MapDomain::Binary, number);
    assert!(t.is_equivalent(&written, &numbers));
}
