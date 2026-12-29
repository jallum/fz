use fz_types::{KeyAt, MapDomain, MapKey, MapReading, MapTypeEntry, MapTypeKey, Ty, Types};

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

// Precision: a projection equals the union of the surviving values' coordinates.
//
// Every expectation below is computed from the enumerated concrete points, never
// from a type reader.

const ATOMS: [&str; 3] = ["a", "b", "c"];

fn atom_set(types: &mut Types, members: &[usize]) -> Ty {
    members.iter().fold(types.none(), |set, &m| {
        let atom = types.atom_lit(ATOMS[m]);
        types.union(set, atom)
    })
}

fn product(types: &mut Types, columns: &[Vec<usize>]) -> Ty {
    let fields: Vec<Ty> = columns.iter().map(|column| atom_set(types, column)).collect();
    types.tuple(&fields)
}

fn assert_equals(types: &mut Types, projection: Ty, members: &[usize], what: &str) {
    let expected = atom_set(types, members);
    assert!(
        types.is_equivalent(&projection, &expected),
        "{what}: projected {} but the survivors hold exactly {}",
        types.display(&projection),
        types.display(&expected)
    );
}

fn points(columns: &[Vec<usize>]) -> Vec<Vec<usize>> {
    columns.iter().fold(vec![vec![]], |rows, column| {
        rows.iter()
            .flat_map(|row| {
                column.iter().map(move |&m| {
                    let mut next = row.clone();
                    next.push(m);
                    next
                })
            })
            .collect()
    })
}

fn permutations(items: &[usize]) -> Vec<Vec<usize>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    (0..items.len())
        .flat_map(|i| {
            let mut rest = items.to_vec();
            let head = rest.remove(i);
            permutations(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head);
                tail
            })
        })
        .collect()
}

/// Subtract each cut in `order` from `universe`, then check every projection
/// against the points no cut covers.
fn check_precision(universe: &[Vec<usize>], cuts: &[Vec<Vec<usize>>], order: &[usize], what: &str) {
    let mut types = Types::new();
    let arity = universe.len();
    let mut residual = product(&mut types, universe);
    for &cut in order {
        let rectangle = product(&mut types, &cuts[cut]);
        residual = types.difference(residual, rectangle);
    }
    let survivors: Vec<Vec<usize>> = points(universe)
        .into_iter()
        .filter(|point| {
            !order
                .iter()
                .any(|&cut| point.iter().zip(&cuts[cut]).all(|(m, column)| column.contains(m)))
        })
        .collect();
    let coordinate = |i: usize| -> Vec<usize> {
        let mut members: Vec<usize> = survivors.iter().map(|point| point[i]).collect();
        members.sort();
        members.dedup();
        members
    };
    let context = format!("{what}, cuts {order:?}");
    for i in 0..arity {
        let field = types.tuple_field_type(&residual, i);
        assert_equals(&mut types, field, &coordinate(i), &format!("{context}, field {i}"));
    }
    if survivors.is_empty() {
        return;
    }
    let all = types.tuple_projections(&residual, arity);
    for (i, field) in all.into_iter().enumerate() {
        assert_equals(&mut types, field, &coordinate(i), &format!("{context}, projection {i}"));
    }
    let any_field = types.tuple_any_field_type(&residual);
    let every: Vec<usize> = (0..arity).flat_map(coordinate).collect();
    assert_equals(&mut types, any_field, &every, &format!("{context}, any field"));
}

fn point_cuts(universe: &[Vec<usize>]) -> Vec<Vec<Vec<usize>>> {
    points(universe)
        .into_iter()
        .map(|point| point.into_iter().map(|m| vec![m]).collect())
        .collect()
}

#[test]
fn a_pair_minus_any_of_its_points_in_any_order_projects_exactly_the_survivors() {
    let universe = vec![vec![0, 1], vec![0, 1]];
    let cuts = point_cuts(&universe);
    for mask in 0..16usize {
        let chosen: Vec<usize> = (0..4).filter(|bit| mask & (1 << bit) != 0).collect();
        for order in permutations(&chosen) {
            check_precision(&universe, &cuts, &order, "pair of points");
        }
    }
}

#[test]
fn a_triple_minus_any_of_its_points_projects_exactly_the_survivors() {
    let universe = vec![vec![0, 1]; 3];
    let cuts = point_cuts(&universe);
    for mask in 0..256usize {
        let chosen: Vec<usize> = (0..8).filter(|bit| mask & (1 << bit) != 0).collect();
        check_precision(&universe, &cuts, &chosen, "triple, ascending");
        let reversed: Vec<usize> = chosen.iter().rev().copied().collect();
        check_precision(&universe, &cuts, &reversed, "triple, descending");
    }
}

#[test]
fn a_pair_minus_rectangles_that_are_not_points_projects_exactly_the_survivors() {
    let universe = vec![vec![0, 1], vec![0, 1]];
    let sets: [Vec<usize>; 3] = [vec![0], vec![1], vec![0, 1]];
    let cuts: Vec<Vec<Vec<usize>>> = sets
        .iter()
        .flat_map(|left| sets.iter().map(move |right| vec![left.clone(), right.clone()]))
        .collect();
    for mask in 0..(1usize << cuts.len()) {
        let chosen: Vec<usize> = (0..cuts.len()).filter(|bit| mask & (1 << bit) != 0).collect();
        check_precision(&universe, &cuts, &chosen, "pair of rectangles");
    }
}

#[test]
fn a_pair_over_three_atoms_minus_rows_and_columns_projects_exactly_the_survivors() {
    let universe = vec![vec![0, 1, 2], vec![0, 1, 2]];
    let cuts = vec![
        vec![vec![0], vec![0, 1, 2]],
        vec![vec![0, 1, 2], vec![2]],
        vec![vec![1], vec![0, 1]],
        vec![vec![1, 2], vec![0]],
    ];
    for mask in 0..16usize {
        let chosen: Vec<usize> = (0..4).filter(|bit| mask & (1 << bit) != 0).collect();
        for order in permutations(&chosen) {
            check_precision(&universe, &cuts, &order, "pair over three atoms");
        }
    }
}

#[test]
fn a_clause_with_two_positives_projects_the_survivors_of_their_meet() {
    let mut types = Types::new();
    let wide = product(&mut types, &[vec![0, 1], vec![0, 1, 2]]);
    let other = product(&mut types, &[vec![0, 1, 2], vec![0, 1]]);
    let meet = types.intersect(wide, other);
    let (a_a, b_b) = (
        product(&mut types, &[vec![0], vec![0]]),
        product(&mut types, &[vec![1], vec![1]]),
    );
    let rest = types.difference(meet, a_a);
    let residual = types.difference(rest, b_b);
    // The meet is {a|b, a|b}; removing {a,a} and {b,b} leaves {a,b} and {b,a}.
    let fields = types.tuple_projections(&residual, 2);
    assert_equals(&mut types, fields[0], &[0, 1], "meet minus the diagonal, field 0");
    assert_equals(&mut types, fields[1], &[0, 1], "meet minus the diagonal, field 1");
    let a_b = product(&mut types, &[vec![0], vec![1]]);
    let only_b_a = types.difference(residual, a_b);
    let fields = types.tuple_projections(&only_b_a, 2);
    assert_equals(&mut types, fields[0], &[1], "meet minus three points, field 0");
    assert_equals(&mut types, fields[1], &[0], "meet minus three points, field 1");
}

#[test]
fn what_a_negative_only_clause_leaves_is_read_at_the_requested_arity() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let any = types.any();
    let tuples = types.tuple_top();
    let starts_with_a = types.tuple(&[a, any]);
    let rest = types.difference(tuples, starts_with_a);
    let pairs = types.tuple_projections(&rest, 2);
    let not_a = types.difference(any, a);
    assert!(types.is_equivalent(&pairs[0], &not_a), "pairs not starting with :a");
    assert!(types.is_equivalent(&pairs[1], &any));
    // Tuples of another arity are untouched, so with no arity named the first
    // field can hold anything.
    let first = types.tuple_field_type(&rest, 0);
    assert!(types.is_equivalent(&first, &any));
    let anywhere = types.tuple_any_field_type(&rest);
    assert!(types.is_equivalent(&anywhere, &any));
}

#[test]
fn removing_two_pairs_leaves_the_second_atom_in_the_first_field() {
    let mut types = Types::new();
    let [a, b] = ["a", "b"].map(|name| types.atom_lit(name));
    let either = types.union(a, b);
    let universe = types.tuple(&[either, either]);
    let (a_a, a_b) = (types.tuple(&[a, a]), types.tuple(&[a, b]));
    let rest = types.difference(universe, a_a);
    let rest = types.difference(rest, a_b);
    let field = types.tuple_field_type(&rest, 0);
    assert!(types.is_equivalent(&field, &b), "field 0 is {}", types.display(&field));
}

// A list's head and ending are two coordinates of the same split. The universe
// is every non-empty list whose first cell is `:a | :b`, whose cells lie in a
// chosen set, and that ends in `:x | :y`. Each cut removes the lists with one
// head and one ending, over the same cells, so the four cuts are the four
// (head, ending) combinations and a survivor's coordinates are known without
// reading a type.

const HEADS: [&str; 2] = ["a", "b"];
const ENDINGS: [&str; 2] = ["x", "y"];

fn names(types: &mut Types, names: &[&str]) -> Ty {
    names.iter().fold(types.none(), |set, name| {
        let atom = types.atom_lit(name);
        types.union(set, atom)
    })
}

/// The lists whose first cell lies in `heads`, whose cells lie in `cells` as
/// well, and that end in `ends`.
fn lists(types: &mut Types, heads: &[&str], cells: &[&str], ends: &[&str]) -> Ty {
    let heads = names(types, heads);
    let cells = names(types, cells);
    let ends = names(types, ends);
    let rest = types.cons(cells, ends);
    let tail = types.union(rest, ends);
    types.cons(heads, tail)
}

fn check_list_precision(cells: &[&str], chosen: &[usize], what: &str) {
    let mut types = Types::new();
    let universe = lists(&mut types, &HEADS, cells, &ENDINGS);
    let combos: Vec<(&str, &str)> = HEADS
        .iter()
        .flat_map(|head| ENDINGS.iter().map(move |end| (*head, *end)))
        .collect();
    let mut residual = universe;
    for &cut in chosen {
        let (head, end) = combos[cut];
        let removed = lists(&mut types, &[head], cells, &[end]);
        residual = types.difference(residual, removed);
    }
    let survivors: Vec<(&str, &str)> = (0..combos.len())
        .filter(|combo| !chosen.contains(combo))
        .map(|combo| combos[combo])
        .collect();
    let context = format!("{what}, cuts {chosen:?}");
    if survivors.is_empty() {
        assert!(types.is_empty(&residual), "{context}: every combination was cut");
        return;
    }
    let heads: Vec<&str> = survivors.iter().map(|(head, _)| *head).collect();
    let ends: Vec<&str> = survivors.iter().map(|(_, end)| *end).collect();
    for (reading, projected, expected) in [
        ("head", types.list_head_type(&residual), names(&mut types, &heads)),
        (
            "ending",
            types.list_terminator_type(&residual),
            names(&mut types, &ends),
        ),
    ] {
        assert!(
            types.is_equivalent(&projected, &expected),
            "{context}, {reading}: projected {} but the survivors hold exactly {}",
            types.display(&projected),
            types.display(&expected)
        );
    }
}

fn check_every_subset_in_every_order(cells: &[&str], what: &str) {
    for mask in 0..16usize {
        for order in permutations(&[0, 1, 2, 3]) {
            let chosen: Vec<usize> = order.into_iter().filter(|cut| mask & (1 << cut) != 0).collect();
            check_list_precision(cells, &chosen, what);
        }
    }
}

#[test]
fn a_list_minus_any_of_its_head_and_ending_combinations_in_any_order_projects_exactly_the_survivors() {
    check_every_subset_in_every_order(&["a", "b"], "cells equal the heads");
}

#[test]
fn a_list_whose_cells_reach_beyond_its_heads_projects_exactly_the_survivors_of_any_cuts() {
    check_every_subset_in_every_order(&["a", "b", "c"], "cells wider than the heads");
}

// Map fields read after subtraction. Two keys, `k` and `j`, take the place of a
// tuple's two coordinates. A map type is written as entries: `Held` fields hold a
// type, `Absent` ones are optional with no value type, so the key is not there.
// Every expectation is derived from which rows survive, never from a reader.

#[derive(Clone, Copy)]
enum Shape {
    Open,
    Closed,
}

#[derive(Clone, Copy)]
enum Field {
    Held(Ty),
    MaybeHeld(Ty),
    Absent,
}

fn key(name: &str) -> MapKey {
    MapKey::Atom(name.into())
}

fn map_with(types: &mut Types, shape: Shape, fields: &[(&str, Field)]) -> Ty {
    let none = types.none();
    let mut entries: Vec<MapTypeEntry> = fields
        .iter()
        .map(|(name, field)| {
            let (optional, value) = match *field {
                Field::Held(ty) => (false, ty),
                Field::MaybeHeld(ty) => (true, ty),
                Field::Absent => (true, none),
            };
            MapTypeEntry {
                key: MapTypeKey::Literal(key(name)),
                optional,
                value,
            }
        })
        .collect();
    if matches!(shape, Shape::Closed) {
        // Writing one kind of key with no values closes every kind.
        entries.push(MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Atom),
            optional: true,
            value: none,
        });
    }
    types.map_of_entries(&entries)
}

const SHAPES: [(Shape, &str); 2] = [(Shape::Open, "open"), (Shape::Closed, "closed")];

/// The reads an oracle made, and where they disagreed with the survivors.
#[derive(Default)]
struct Tally {
    reads: usize,
    wider: Vec<String>,
    unsound: Vec<String>,
}

impl Tally {
    fn finish(self, what: &str) {
        if self.wider.is_empty() && self.unsound.is_empty() {
            return;
        }
        panic!(
            "{what}: {} of {} reads wider than the survivors; {} unsound\nwider:\n  {}\nunsound:\n  {}",
            self.wider.len(),
            self.reads,
            self.unsound.len(),
            self.wider.join("\n  "),
            self.unsound.join("\n  "),
        );
    }
}

fn removed_rows(removed: usize, rows: usize) -> Vec<usize> {
    (0..rows).filter(|row| removed & (1 << row) != 0).collect()
}

#[test]
fn reading_a_key_of_an_open_or_closed_map_minus_rows_holds_exactly_the_surviving_rows_values() {
    let mut tally = Tally::default();
    for (shape, label) in SHAPES {
        let mut types = Types::new();
        let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
        let coordinates = [[a, x], [a, y], [b, x], [b, y]];
        let row = |types: &mut Types, [k, j]: [Ty; 2]| {
            map_with(types, shape, &[("k", Field::Held(k)), ("j", Field::Held(j))])
        };
        let rows = coordinates.map(|pair| row(&mut types, pair));
        let (left, right) = (types.union(a, b), types.union(x, y));
        let universe = row(&mut types, [left, right]);
        for removed in 0..15 {
            let mut residual = universe;
            for &index in &removed_rows(removed, 4) {
                residual = types.difference(residual, rows[index]);
            }
            let survivors: Vec<[Ty; 2]> = (0..4)
                .filter(|index| removed & (1 << index) == 0)
                .map(|index| coordinates[index])
                .collect();
            for (slot, name) in ["k", "j"].into_iter().enumerate() {
                let read = types.value_at(&residual, &KeyAt::Exact(key(name))).unwrap();
                let exact = survivors
                    .iter()
                    .fold(types.none(), |held, pair| types.union(held, pair[slot]));
                tally.reads += 1;
                let case = format!(
                    "{label}, rows {:?} removed, key {name}: read {}, survivors hold {}",
                    removed_rows(removed, 4),
                    types.display(&read),
                    types.display(&exact)
                );
                if survivors.iter().any(|pair| !types.is_subtype(&pair[slot], &read)) {
                    tally.unsound.push(case);
                } else if !types.is_equivalent(&read, &exact) {
                    tally.wider.push(case);
                }
            }
        }
    }
    tally.finish("value oracle, open and closed maps");
}

// Each key is `:a` or absent. The four rows are the four combinations of holding
// and lacking the two keys; the universe leaves both keys optional.
#[test]
fn a_key_that_is_held_or_absent_in_an_open_or_closed_map_minus_rows_misses_exactly_when_a_surviving_row_lacks_it() {
    let mut tally = Tally::default();
    for (shape, label) in SHAPES {
        let mut types = Types::new();
        let a = types.atom_lit("a");
        let none = types.none();
        let combos = [[true, true], [true, false], [false, true], [false, false]];
        let field = |held: bool| if held { Field::Held(a) } else { Field::Absent };
        let rows = combos.map(|[k, j]| map_with(&mut types, shape, &[("k", field(k)), ("j", field(j))]));
        let universe = map_with(
            &mut types,
            shape,
            &[("k", Field::MaybeHeld(a)), ("j", Field::MaybeHeld(a))],
        );
        for removed in 0..15 {
            let mut residual = universe;
            for &index in &removed_rows(removed, 4) {
                residual = types.difference(residual, rows[index]);
            }
            let survivors: Vec<[bool; 2]> = (0..4)
                .filter(|index| removed & (1 << index) == 0)
                .map(|index| combos[index])
                .collect();
            for (slot, name) in ["k", "j"].into_iter().enumerate() {
                let key_at = KeyAt::Exact(key(name));
                let holds_somewhere = survivors.iter().any(|combo| combo[slot]);
                let lacks_somewhere = survivors.iter().any(|combo| !combo[slot]);
                let expected_value = if holds_somewhere { a } else { none };
                let read = types.value_at(&residual, &key_at).unwrap_or(none);
                let can_miss = types.can_miss(&residual, &key_at);
                let context = format!("{label}, rows {:?} removed, key {name}", removed_rows(removed, 4));
                tally.reads += 2;
                if can_miss != lacks_somewhere {
                    let case = format!(
                        "{context}: can_miss is {can_miss}, survivors {}",
                        if lacks_somewhere { "can lack it" } else { "all hold it" }
                    );
                    if can_miss {
                        tally.wider.push(case)
                    } else {
                        tally.unsound.push(case)
                    }
                }
                let case = format!(
                    "{context}: value read {}, survivors hold {}",
                    types.display(&read),
                    types.display(&expected_value)
                );
                if !types.is_subtype(&expected_value, &read) {
                    tally.unsound.push(case);
                } else if !types.is_equivalent(&read, &expected_value) {
                    tally.wider.push(case);
                }
            }
        }
    }
    tally.finish("presence oracle, open and closed maps");
}

fn atoms2(types: &mut Types) -> [Ty; 2] {
    ["a", "b"].map(|name| types.atom_lit(name))
}

#[test]
fn an_open_map_minus_a_closed_map_still_holds_the_closed_maps_value_at_the_key() {
    let mut types = Types::new();
    let [a, b] = atoms2(&mut types);
    let either = types.union(a, b);
    let open = map_with(&mut types, Shape::Open, &[("k", Field::Held(either))]);
    let closed = map_with(&mut types, Shape::Closed, &[("k", Field::Held(a))]);
    let residual = types.difference(open, closed);
    // `%{k: :a, extra: 1}` is open-only, so it survives.
    let read = types.value_at(&residual, &KeyAt::Exact(key("k"))).unwrap();
    assert!(types.is_equivalent(&read, &either), "read {}", types.display(&read));
}

#[test]
fn every_map_minus_an_open_map_holds_anything_but_its_value_at_the_key() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let any = types.any();
    let everything = types.map_top();
    let with_a = map_with(&mut types, Shape::Open, &[("k", Field::Held(a))]);
    let residual = types.difference(everything, with_a);
    let read = types.value_at(&residual, &KeyAt::Exact(key("k"))).unwrap();
    let not_a = types.difference(any, a);
    assert!(types.is_equivalent(&read, &not_a), "read {}", types.display(&read));
}

#[test]
fn meeting_two_open_maps_reads_each_key_from_its_own_map_and_any_other_key_as_anything() {
    let mut types = Types::new();
    let [a, b] = atoms2(&mut types);
    let either = types.union(a, b);
    let int = types.int();
    let any = types.any();
    let left = map_with(&mut types, Shape::Open, &[("k", Field::Held(either))]);
    let right = map_with(&mut types, Shape::Open, &[("j", Field::Held(int))]);
    let meet = types.intersect(left, right);
    let held = |types: &mut Types, name: &str| types.value_at(&meet, &KeyAt::Exact(key(name))).unwrap();
    let (k, j) = (held(&mut types, "k"), held(&mut types, "j"));
    assert!(types.is_equivalent(&k, &either), "k reads {}", types.display(&k));
    assert!(types.is_equivalent(&j, &int), "j reads {}", types.display(&j));
    let entries = types.map_entries(&meet).unwrap();
    let shown: Vec<String> = entries
        .iter()
        .map(|(key, value)| format!("{} => {}", types.display(key), types.display(value)))
        .collect();
    let value_of = |types: &Types, wanted: Ty| {
        entries
            .iter()
            .find(|(key, _)| types.is_equivalent(key, &wanted))
            .map(|(_, value)| *value)
    };
    let (k_key, j_key) = (types.atom_lit("k"), types.atom_lit("j"));
    let held_at_k = value_of(&types, k_key).unwrap_or(any);
    let held_at_j = value_of(&types, j_key).unwrap_or(any);
    assert!(
        types.is_equivalent(&held_at_k, &either) && types.is_equivalent(&held_at_j, &int),
        "meet {} lists entries {shown:?}",
        types.display(&meet)
    );
}

// `%{k: :a | :b, j: :x | :y}` minus the two maps that hold `:a` at `k` leaves
// only maps that hold `:b` there, and every `j` the universe allowed.
#[test]
fn listing_what_a_closed_map_minus_rows_holds_names_only_the_surviving_values_of_each_key() {
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let (left, right) = (types.union(a, b), types.union(x, y));
    let universe = map_with(
        &mut types,
        Shape::Closed,
        &[("k", Field::Held(left)), ("j", Field::Held(right))],
    );
    let a_x = map_with(
        &mut types,
        Shape::Closed,
        &[("k", Field::Held(a)), ("j", Field::Held(x))],
    );
    let a_y = map_with(
        &mut types,
        Shape::Closed,
        &[("k", Field::Held(a)), ("j", Field::Held(y))],
    );
    let rest = types.difference(universe, a_x);
    let residual = types.difference(rest, a_y);
    let entries = types.map_entries(&residual).unwrap();
    let shown: Vec<String> = entries
        .iter()
        .map(|(key, value)| format!("{} => {}", types.display(key), types.display(value)))
        .collect();
    let (k_key, j_key) = (types.atom_lit("k"), types.atom_lit("j"));
    let expected = [(k_key, b), (j_key, right)];
    let listed = entries.len() == expected.len()
        && expected.iter().all(|(wanted_key, wanted_value)| {
            entries
                .iter()
                .any(|(key, value)| types.is_equivalent(key, wanted_key) && types.is_equivalent(value, wanted_value))
        });
    assert!(listed, "listed {shown:?}");
    let values = types.read_map(&residual, MapReading::Values).unwrap();
    let survivors = types.union(b, right);
    let expected_values = types.list(survivors);
    assert!(
        types.is_equivalent(&values, &expected_values),
        "values read {}, survivors hold {}",
        types.display(&values),
        types.display(&expected_values)
    );
}

#[test]
fn the_slot_of_a_key_in_an_open_map_minus_rows_holds_only_the_surviving_values() {
    let mut types = Types::new();
    let [a, b] = atoms2(&mut types);
    let either = types.union(a, b);
    let universe = map_with(
        &mut types,
        Shape::Open,
        &[("k", Field::Held(either)), ("j", Field::Held(either))],
    );
    let (a_a, a_b) = (
        map_with(&mut types, Shape::Open, &[("k", Field::Held(a)), ("j", Field::Held(a))]),
        map_with(&mut types, Shape::Open, &[("k", Field::Held(a)), ("j", Field::Held(b))]),
    );
    let rest = types.difference(universe, a_a);
    let residual = types.difference(rest, a_b);
    let read = types.value_at(&residual, &KeyAt::Exact(key("k"))).unwrap();
    let slot = types.map_slot_ty(&residual, &MapTypeKey::Literal(key("k"))).unwrap();
    assert!(
        types.is_equivalent(&read, &b) && types.is_equivalent(&slot, &b),
        "k reads {} and its slot holds {}; only :b survives",
        types.display(&read),
        types.display(&slot)
    );
}

#[test]
fn a_map_that_must_lack_a_key_reads_nothing_and_misses_it_unlike_a_type_with_no_map() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let none = types.none();
    let int = types.int();
    let lacking = map_with(&mut types, Shape::Open, &[("k", Field::Absent)]);
    let holding = map_with(&mut types, Shape::Open, &[("k", Field::Held(a))]);
    let at_k = KeyAt::Exact(key("k"));
    let read = types.value_at(&lacking, &at_k);
    assert!(
        read.is_some_and(|held| types.is_equivalent(&held, &none)),
        "a map that lacks k holds nothing there: {:?}",
        read.map(|held| types.display(&held))
    );
    assert!(
        types.can_miss(&lacking, &at_k),
        "a read of k in a map that lacks it misses"
    );
    assert!(!types.can_miss(&holding, &at_k));
    assert_eq!(
        types.value_at(&int, &at_k),
        None,
        "a type with no map in it holds no key at all"
    );
}

#[test]
fn optional_a_minus_the_maps_that_lack_the_key_cannot_miss_it() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let maybe = map_with(&mut types, Shape::Open, &[("k", Field::MaybeHeld(a))]);
    let lacking = map_with(&mut types, Shape::Open, &[("k", Field::Absent)]);
    let residual = types.difference(maybe, lacking);
    assert!(!types.can_miss(&residual, &KeyAt::Exact(key("k"))));
}

#[test]
fn optional_a_minus_the_maps_that_hold_the_key_holds_nothing_at_it() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let none = types.none();
    let maybe = map_with(&mut types, Shape::Open, &[("k", Field::MaybeHeld(a))]);
    let holding = map_with(&mut types, Shape::Open, &[("k", Field::Held(a))]);
    let residual = types.difference(maybe, holding);
    let read = types.value_at(&residual, &KeyAt::Exact(key("k")));
    assert!(
        read.is_some_and(|held| types.is_equivalent(&held, &none)),
        "read {:?}",
        read.map(|held| types.display(&held))
    );
}
