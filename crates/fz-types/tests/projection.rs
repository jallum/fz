use fz_types::{KeyAt, MapKey, Ty, Types};

#[test]
fn tuple_projections_include_fields_from_alternatives_expressed_by_subtraction() {
    let mut types = Types::new();
    let [a, b, c] = ["a", "b", "c"].map(|name| types.atom_lit(name));
    let any = types.any();
    let row = types.tuple(&[a, any]);
    let tuples = types.tuple_top();
    let outside_row = types.difference(tuples, row);
    let restored = types.tuple(&[a, a]);
    let alternatives = types.union(outside_row, restored);
    let witness = types.tuple(&[b, c]);
    assert!(types.is_subtype(&witness, &alternatives));

    let fields = types.tuple_projections(&alternatives, 2);
    assert_contains(&types, fields[0], b);
    assert_contains(&types, fields[1], c);
}

fn assert_contains(types: &Types, projection: Ty, value: Ty) {
    assert!(
        types.is_subtype(&value, &projection),
        "projected {} must contain surviving {}",
        types.display(&projection),
        types.display(&value)
    );
}

// Four concrete rows share two possible values in each coordinate. Derive the
// expected survivors from the removed rows, independently of the type readers.
fn check_survivors(build: impl Fn(&mut Types, Ty, Ty) -> Ty, read: impl Fn(&mut Types, Ty) -> [Ty; 2]) {
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let coordinates = [[a, x], [a, y], [b, x], [b, y]];
    let rows = coordinates.map(|[left, right]| build(&mut types, left, right));
    let left = types.union(a, b);
    let right = types.union(x, y);
    let universe = build(&mut types, left, right);
    for removed in 0..15 {
        let mut residual = universe;
        for (index, row) in rows.iter().enumerate() {
            if removed & (1 << index) != 0 {
                residual = types.difference(residual, *row);
            }
        }
        let projections = read(&mut types, residual);
        for (index, [left, right]) in coordinates.iter().enumerate() {
            let survives = removed & (1 << index) == 0;
            assert_eq!(types.is_subtype(&rows[index], &residual), survives);
            if survives {
                assert_contains(&types, projections[0], *left);
                assert_contains(&types, projections[1], *right);
            }
        }
    }
}

#[test]
fn projecting_a_tuple_contains_each_surviving_pairs_fields() {
    check_survivors(
        |types, left, right| types.tuple(&[left, right]),
        |types, ty| types.tuple_projections(&ty, 2).try_into().unwrap(),
    );
}

#[test]
fn projecting_an_improper_list_contains_each_surviving_cells_element_and_tail() {
    check_survivors(
        |types, head, end| types.cons(head, end),
        |types, ty| [types.list_element_type(&ty), types.list_tail_type(&ty)],
    );
}

#[test]
fn reading_named_map_keys_contains_each_surviving_maps_field_values() {
    let keys = ["left", "right"].map(|name| MapKey::Atom(name.into()));
    check_survivors(
        |types, left, right| types.map(&[(keys[0].clone(), left), (keys[1].clone(), right)]),
        |types, ty| {
            keys.each_ref()
                .map(|key| types.value_at(&ty, &KeyAt::Exact(key.clone())).unwrap())
        },
    );
}
