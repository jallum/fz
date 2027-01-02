use super::{CallArm, joined_arms, separating_order};
use crate::compiler2::types::{ClosureTarget, MapKey, Ty, Types};

/// The rows that share each arm. An arm's body is keyed by the arm's own types,
/// so the arm must hold every row that joined it.
fn arms(types: &mut Types, rows: &[Vec<Ty>]) -> Vec<Vec<usize>> {
    let arms = rows
        .iter()
        .enumerate()
        .map(|(row, inputs)| CallArm {
            rows: vec![row],
            inputs: inputs.clone(),
        })
        .collect();
    let mut joined = Vec::new();
    for arm in joined_arms(types, arms) {
        for (row, slot) in arm
            .rows
            .iter()
            .flat_map(|row| (0..arm.inputs.len()).map(move |slot| (*row, slot)))
        {
            assert!(
                types.is_subtype(&rows[row][slot], &arm.inputs[slot]),
                "row {row} joined an arm that does not hold its input {slot}"
            );
        }
        joined.push(arm.rows);
    }
    joined.sort();
    joined
}

fn map_of(types: &mut Types, value: Ty) -> Ty {
    types.map(&[(MapKey::Atom("a".into()), value)])
}

/// A run-time test sees that a map is a map and not what it holds, so a value
/// of either row would pass the other row's test.
#[test]
fn two_maps_told_apart_only_by_what_they_hold_are_one_arm() {
    let mut types = Types::new();
    let (on, int) = (types.atom_lit("on"), types.int());
    let rows = [vec![map_of(&mut types, on)], vec![map_of(&mut types, int)]];
    assert_eq!(arms(&mut types, &rows), [vec![0, 1]]);
}

/// The second column's test tells the rows apart, so no value of one reaches
/// the other and each keeps its own body.
#[test]
fn a_column_a_test_can_read_keeps_two_maps_apart() {
    let mut types = Types::new();
    let (on, int) = (types.atom_lit("on"), types.int());
    let (left, right) = (types.atom_lit("left"), types.atom_lit("right"));
    let rows = [vec![map_of(&mut types, on), left], vec![map_of(&mut types, int), right]];
    assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
}

/// A test that reads all its type says can go first and take only what it holds.
#[test]
fn a_narrower_arm_whose_test_is_exact_stands_beside_the_wider_arm() {
    let mut types = Types::new();
    let (int, any) = (types.int(), types.any());
    assert_eq!(arms(&mut types, &[vec![int], vec![any]]), [vec![0], vec![1]]);
}

/// The answer is a fact about the rows, not about which was walked first.
#[test]
fn the_arms_do_not_depend_on_the_order_of_the_rows() {
    let mut types = Types::new();
    let (on, int, a, b) = (
        types.atom_lit("on"),
        types.int(),
        types.atom_lit("a"),
        types.atom_lit("b"),
    );
    let (held, counted, either) = (map_of(&mut types, on), map_of(&mut types, int), types.union(a, b));
    assert_eq!(
        arms(&mut types, &[vec![held, a], vec![counted, either], vec![int, a]]),
        [vec![0, 1], vec![2]]
    );
    assert_eq!(
        arms(&mut types, &[vec![int, a], vec![counted, either], vec![held, a]]),
        [vec![0], vec![1, 2]]
    );
}

/// Every order of `items`.
fn permutations<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    (0..items.len())
        .flat_map(|first| {
            let mut rest = items.to_vec();
            let first = rest.remove(first);
            permutations(&rest).into_iter().map(move |mut order| {
                order.insert(0, first.clone());
                order
            })
        })
        .collect()
}

/// The arms in the order they are tested, from every order they can arrive in.
fn tested_orders(types: &mut Types, arms: &[Vec<Ty>]) -> Vec<Vec<Vec<Ty>>> {
    let mut orders = permutations(arms)
        .into_iter()
        .map(|arrived| {
            let slices = arrived.iter().map(Vec::as_slice).collect::<Vec<_>>();
            separating_order(types, &slices)
                .into_iter()
                .map(|index| arrived[index].clone())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    orders.dedup();
    orders
}

/// A test reads a list's first element. Lists whose first elements can be the
/// same value and whose later ones differ pass each other's test, whether or
/// not one list type holds the other, so they share a body.
#[test]
fn lists_a_first_element_cannot_tell_apart_are_one_arm() {
    let mut types = Types::new();
    let (int, ok, tail) = (types.int(), types.atom_lit("ok"), types.atom_lit("tail"));
    let (yes, no) = (types.atom_lit("true"), types.atom_lit("false"));
    let mut list = |elements: &[Ty]| {
        let element = elements.iter().copied().reduce(|a, b| types.union(a, b)).unwrap();
        vec![types.list(element)]
    };
    let inside = [list(&[int]), list(&[int, ok])];
    let three_inside = [list(&[int]), list(&[int, ok]), list(&[int, ok, tail])];
    let overlapping = [list(&[int, ok]), list(&[int, tail])];
    let chained = [list(&[no, yes]), list(&[int, ok, yes]), list(&[int])];
    for rows in [&inside[..], &three_inside, &overlapping, &chained] {
        for arrived in permutations(rows) {
            assert_eq!(arms(&mut types, &arrived), [(0..rows.len()).collect::<Vec<_>>()]);
        }
    }
}

/// Lists whose first elements share no value are told apart by that element,
/// and `[]`, which passes both tests, is held by both.
#[test]
fn lists_with_different_first_elements_keep_their_own_bodies() {
    let mut types = Types::new();
    let (int, ok) = (types.int(), types.atom_lit("ok"));
    let rows = [vec![types.list(int)], vec![types.list(ok)]];
    assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
    assert_eq!(tested_orders(&mut types, &rows).len(), 1);
}

/// A test reads how many cells a list of a stated length has, so the body built
/// for one cell goes first and never receives two.
#[test]
fn a_list_of_one_cell_stands_beside_a_list_of_one_or_two() {
    let mut types = Types::new();
    let (cell, empty) = (types.atom_lit("cell"), types.empty_list());
    let one = types.cons_cell(cell, empty);
    let two = types.cons_cell(cell, one);
    let either = types.union(one, two);
    let rows = [vec![either], vec![one]];
    assert!(
        !types
            .runtime_type_question(one)
            .overlaps(&types.runtime_type_question(two))
    );
    assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
    assert_eq!(tested_orders(&mut types, &rows), [[vec![one], vec![either]]]);
}

/// A map inside a tuple is no easier to read than a map alone: beside one
/// callback, the map that says more about what it holds joins the one that says
/// less.
#[test]
fn two_maps_beside_one_callback_in_a_tuple_are_one_arm() {
    let mut types = Types::new();
    types.define_test_callable(ClosureTarget(1), "callback", 1);
    let (callback, int) = (types.closure_lit(ClosureTarget(1), Vec::new(), 1), types.int());
    let (more, less) = (types.map(&[(MapKey::Atom("more".into()), int)]), types.map(&[]));
    let rows = [
        vec![types.tuple(&[callback, more])],
        vec![types.tuple(&[callback, less])],
    ];
    for arrived in permutations(&rows) {
        assert_eq!(arms(&mut types, &arrived), [vec![0, 1]]);
    }
}

/// One function used at two types is one value at run time, so a body built for
/// `{f at int, f at :ok}` can take every value of `{f at :ok, f at int}`. Neither
/// stands for the other, so neither is thrown away: alone, or where one comes
/// with a list that holds the other's list.
#[test]
fn a_function_used_at_two_types_loses_neither() {
    let mut types = Types::new();
    types.define_test_callable(ClosureTarget(1), "identity", 1);
    let lambda = types.closure_lit(ClosureTarget(1), Vec::new(), 1);
    let (int, ok, empty) = (types.int(), types.atom_lit("ok"), types.empty_list());
    let used_at = |types: &mut Types, argument: Ty| {
        let arrow = types.arrow(&[argument], argument);
        let mut sigma = fz_types::Sigma::default();
        types.collect_instantiation_subst(&lambda, &arrow, &mut sigma);
        types.instantiate(&lambda, &sigma)
    };
    let (at_int, at_ok) = (used_at(&mut types, int), used_at(&mut types, ok));
    let one = types.cons_cell(int, empty);
    let two = types.cons_cell(int, one);
    let either = types.union(one, two);
    let (pair, crossed) = (types.tuple(&[at_int, at_ok]), types.tuple(&[at_ok, at_int]));
    assert_ne!(pair, crossed);
    for rows in [[vec![pair], vec![crossed]], [vec![pair, one], vec![crossed, either]]] {
        for arrived in permutations(&rows) {
            assert_eq!(arms(&mut types, &arrived), [vec![0], vec![1]]);
        }
    }
}

/// The arms agree on the second input, so nothing is asked there and the first
/// decides, however little a test could read of the second.
#[test]
fn an_input_the_arms_agree_on_does_not_part_them() {
    let mut types = Types::new();
    let (any, int) = (types.any(), types.int());
    let (ok, tail) = (types.atom_lit("ok"), types.atom_lit("tail"));
    let either = types.union(ok, tail);
    let (pair, ints) = (types.tuple(&[any, any]), types.tuple(&[int, int]));
    let not_two_ints = types.difference(pair, ints);
    let rows = [vec![either, not_two_ints], vec![ok, not_two_ints]];
    assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
    assert_eq!(
        tested_orders(&mut types, &rows),
        [[vec![ok, not_two_ints], vec![either, not_two_ints]]]
    );
}

/// One function less another is still the first function, so an arm of one
/// closure goes ahead of an arm of either and takes only its own.
#[test]
fn one_closure_stands_beside_either_of_two() {
    let mut types = Types::new();
    types.define_test_callable(ClosureTarget(1), "one", 2);
    types.define_test_callable(ClosureTarget(2), "other", 2);
    let one = types.closure_lit(ClosureTarget(1), Vec::new(), 2);
    let other = types.closure_lit(ClosureTarget(2), Vec::new(), 2);
    let either = types.union(one, other);
    let rows = [vec![either], vec![one]];
    assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
    assert_eq!(tested_orders(&mut types, &rows), [[vec![one], vec![either]]]);
}

/// Each arm here asks "is it a map" among other things, and only one holds
/// every map the other does. That one goes first, whichever else they hold.
#[test]
fn an_arm_goes_after_the_one_whose_values_it_would_take() {
    let mut types = Types::new();
    let (on, int, a) = (types.atom_lit("on"), types.int(), types.atom_lit("a"));
    let on_or_int = types.union(on, int);
    let (more, fewer) = (map_of(&mut types, on_or_int), map_of(&mut types, int));
    for (beside_more, beside_fewer) in [(int, a), (a, int)] {
        let first = vec![types.union(more, beside_more)];
        let second = vec![types.union(fewer, beside_fewer)];
        let rows = [first.clone(), second.clone()];
        assert_eq!(arms(&mut types, &rows), [vec![0], vec![1]]);
        assert_eq!(tested_orders(&mut types, &rows), [[first, second]]);
    }
}

/// The order is a fact about the arms: every arrival gives the same one, and
/// a narrower test goes before the wider tests it lies inside.
#[test]
fn the_order_arms_are_tested_in_is_the_same_from_every_arrival() {
    let mut types = Types::new();
    let (int, float, any) = (types.int(), types.float(), types.any());
    let (a, b) = (types.atom_lit("a"), types.atom_lit("b"));
    let number = types.union(int, float);
    let rows = [vec![any, any], vec![number, any], vec![int, a], vec![int, b]];
    let orders = tested_orders(&mut types, &rows);
    assert_eq!(orders.len(), 1);
    assert_eq!(orders[0][2..], [vec![number, any], vec![any, any]]);
}

/// A lone arm, and an input every arm agrees on, have nothing to be told apart
/// from, and a question about a closure makes no new type of it.
#[test]
fn nothing_is_asked_where_the_arms_agree() {
    let mut types = Types::new();
    types.define_test_callable(ClosureTarget(1), "one", 2);
    let closure = types.closure_lit(ClosureTarget(1), Vec::new(), 2);
    let (int, a) = (types.int(), types.atom_lit("a"));
    let before = types.interned_tys().len();
    arms(&mut types, &[vec![closure]]);
    arms(&mut types, &[vec![closure, int], vec![closure, a]]);
    types.runtime_type_question(closure);
    assert_eq!(types.interned_tys().len(), before);
}
