use std::collections::BTreeSet;

use fz_types::{BuiltinOpaque, MapKey, Part, Ty, TypeVarId, Types};

#[test]
fn operations_on_disjoint_ground_kinds_follow_their_membership_table() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let atoms = t.atom();
    let others = t.difference(atoms, a);
    let b = t.atom_lit("b");
    assert!(t.is_subtype(&b, &others));
    assert!(t.is_disjoint(&a, &others));
    let parts = [a, others, t.int(), t.str_t(), t.bitstring_no_binary()];
    check_set_operations(&mut t, "ground kinds", &parts);
}

#[test]
fn structural_and_nominal_types_follow_their_membership_tables() {
    let mut t = Types::new();
    let atoms = ["a", "b", "c"].map(|name| t.atom_lit(name));
    let any = t.any();
    let key = MapKey::Atom("tag".into());
    let cases = [
        ("tagged tuples", atoms.map(|tag| t.tuple(&[tag, any]))),
        ("improper lists", atoms.map(|end| t.cons(any, end))),
        ("tagged maps", atoms.map(|tag| t.map(&[(key.clone(), tag)]))),
        ("resources", atoms.map(|payload| t.resource(payload))),
        (
            "arrows of distinct arities",
            [t.arrow(&[], any), t.arrow(&[any], any), t.arrow(&[any, any], any)],
        ),
        (
            "opaque leaves",
            [BuiltinOpaque::Pid, BuiltinOpaque::Ref, BuiltinOpaque::CPointer].map(|o| t.builtin_opaque(o)),
        ),
        ("nominal variables", [1, 2, 3].map(|i| t.type_var(TypeVarId(i)))),
    ];
    for (family, parts) in cases {
        check_set_operations(&mut t, family, &parts);
    }
}

fn check_set_operations(t: &mut Types, family: &str, parts: &[Ty]) {
    let sets: Vec<_> = (0..1 << parts.len())
        .map(|mask| {
            parts
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .fold(t.none(), |set, (_, part)| t.union(set, *part))
        })
        .collect();
    let top = t.any();
    for (i, left) in sets.iter().enumerate() {
        let complement = t.difference(top, *left);
        for (bit, part) in parts.iter().enumerate() {
            assert_eq!(
                t.is_subtype(part, &complement),
                i & (1 << bit) == 0,
                "{family}: complement of {i:b}, part {bit}"
            );
        }
        assert_eq!(t.is_empty(left), i == 0);
        for (j, right) in sets.iter().enumerate() {
            assert_eq!(
                t.is_subtype(left, right),
                i & !j == 0,
                "{family}: containment of {i:b} in {j:b}"
            );
            assert_eq!(
                t.is_disjoint(left, right),
                i & j == 0,
                "{family}: overlap of {i:b} and {j:b}"
            );
            let answers = [
                ("union", t.union(*left, *right), i | j),
                ("intersection", t.intersect(*left, *right), i & j),
                ("difference", t.difference(*left, *right), i & !j),
            ];
            for (operation, actual, expected) in answers {
                assert!(
                    t.is_equivalent(&actual, &sets[expected]),
                    "{family}: {operation} of {i:b}, {j:b}: expected {expected:b}, got {}",
                    t.display(&actual)
                );
            }
        }
    }
}

fn check_two_alternatives(t: &mut Types, left: Ty, right: Ty) {
    let input = t.union(left, right);
    let alternatives = t.projection_alternatives(input);
    assert_eq!(alternatives.len(), 2);
    for expected in [left, right] {
        assert!(
            alternatives.iter().any(|alt| t.is_equivalent(alt, &expected)),
            "preserve {}",
            t.display(&expected)
        );
    }
    let restored = t.union(alternatives[0], alternatives[1]);
    assert!(t.is_equivalent(&input, &restored));
}

/// A cut across two parts is two alternatives to a reader of both, which
/// together are the cut value, and one to a reader of either alone.
#[test]
fn a_cut_splits_only_for_a_reader_of_every_part_it_spans() {
    let mut t = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| t.atom_lit(name));
    let [ab, xy] = [(a, b), (x, y)].map(|(left, right)| t.union(left, right));
    let [k, v] = ["k", "v"].map(|name| MapKey::Atom(name.to_string()));
    let map = t.map(&[(k.clone(), ab), (v.clone(), xy)]);
    let map_cut = t.map(&[(k.clone(), a), (v.clone(), x)]);
    let map_parts = [Part::Key(k), Part::Key(v)];
    let tuple = t.tuple(&[ab, xy]);
    let tuple_cut = t.tuple(&[a, x]);
    let tuple_parts = [Part::Place(0), Part::Place(1)];
    for (held, cut, parts) in [(map, map_cut, map_parts), (tuple, tuple_cut, tuple_parts)] {
        let left = t.difference(held, cut);
        let both = BTreeSet::from(parts.clone());
        let split = t.alternatives_read_at(left, &both);
        let together = split.iter().fold(t.none(), |joined, piece| t.union(joined, *piece));
        assert_eq!(
            split.len(),
            2,
            "one alternative for each way to miss {}",
            t.display(&cut)
        );
        assert!(
            t.is_equivalent(&together, &left),
            "the split holds {}",
            t.display(&left)
        );
        for part in parts {
            assert_eq!(t.alternatives_read_at(left, &BTreeSet::from([part])), [left]);
        }
    }
}

#[test]
fn projection_alternatives_keep_correlated_tuple_fields_and_list_endings() {
    let mut t = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| t.atom_lit(name));
    let ax = t.tuple(&[a, x]);
    let by = t.tuple(&[b, y]);
    assert_eq!(t.projection_alternatives(ax), [ax]);
    check_two_alternatives(&mut t, ax, by);
    let ax_list = t.cons(a, x);
    let by_list = t.cons(b, y);
    check_two_alternatives(&mut t, ax_list, by_list);
    let ab = t.union(a, b);
    let xy = t.union(x, y);
    let rectangle = t.tuple(&[ab, xy]);
    let carved = t.difference(rectangle, ax);
    let triple = t.tuple(&[a, x, y]);
    check_two_alternatives(&mut t, carved, triple);
    let mixed = t.union(ax, by_list);
    assert_eq!(t.projection_alternatives(mixed), [mixed]);
    let with_atom = t.union(mixed, a);
    assert_eq!(t.projection_alternatives(with_atom), [with_atom]);
}
