use super::*;
use crate::kernel::{Ty, Types};

fn count(types: &Types, ty: Ty, cap: usize) -> Option<usize> {
    let cx = types.ctx();
    capacity(cx, cx.descr(&ty), cap)
}

#[test]
fn counts_runtime_kinds_and_nested_products() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let atoms = t.union(a, b);
    let wrap = t.tuple(&[atoms]);
    let product = t.tuple(&[wrap, atoms]);
    let int = t.int();
    let atom = t.atom();
    let atom_except_a = t.difference(atom, a);
    let empty_list = t.empty_list();
    assert_eq!(count(&t, a, 8), Some(1));
    assert_eq!(count(&t, atom_except_a, 8), Some(8));
    assert_eq!(count(&t, empty_list, 8), Some(1));
    assert_eq!(count(&t, product, 8), Some(4));
    assert_eq!(count(&t, product, 3), Some(3));
    assert_eq!(count(&t, int, 8), Some(8));
    let none = t.none();
    assert_eq!(count(&t, none, 8), Some(0));
}

#[test]
fn counts_overlapping_rectangles_once_and_respects_cuts() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let ab = t.union(a, b);
    let left = t.tuple(&[a, ab]);
    let right = t.tuple(&[ab, a]);
    let union = t.union(left, right);
    let cut = t.tuple(&[a, a]);
    let remainder = t.difference(union, cut);
    assert_eq!(count(&t, union, 8), Some(3));
    assert_eq!(count(&t, remainder, 8), Some(2));
}

#[test]
fn productive_cycles_count_only_finite_values_and_saturate() {
    let mut t = Types::new();
    let leaf = t.atom_lit("leaf");
    let tree = t.recursive(1, |t, me| {
        let branch = t.tuple(&[me[0], me[0]]);
        vec![t.union(leaf, branch)]
    })[0];
    let branch = t.tuple(&[tree, tree]);
    let shallow = t.tuple(&[leaf, leaf]);
    let shallow_or_leaf = t.union(shallow, leaf);
    let shallow_only = t.intersect(tree, shallow_or_leaf);
    assert_eq!(count(&t, tree, 16), Some(16));
    assert_eq!(count(&t, branch, 16), Some(16));
    assert_eq!(count(&t, shallow_only, 16), Some(2));

    let cx = t.ctx();
    let without_shallow = cx.descr(&tree).diff(cx.descr(&shallow));
    assert_eq!(capacity(cx, &without_shallow, 16), Some(16));
}

#[test]
fn unproductive_cycle_cannot_invent_a_second_value() {
    let mut t = Types::new();
    let leaf = t.atom_lit("leaf");
    let root = t.recursive(2, |t, me| {
        let dead = t.tuple(&[me[1]]);
        let branch = t.tuple(&[me[0], me[1]]);
        vec![t.union(leaf, branch), dead]
    })[0];
    assert_eq!(count(&t, root, 8), Some(1));
}

#[test]
fn unresolved_axes_never_produce_a_small_exact_count() {
    let mut t = Types::new();
    let int = t.int();
    let arrow = t.arrow(&[int], int);
    let wrapped = t.tuple(&[arrow]);
    let union = t.union(int, wrapped);
    assert_eq!(count(&t, wrapped, 4), None);
    assert_eq!(count(&t, union, 4), Some(4));
}

#[test]
fn brand_labels_do_not_prove_distinct_runtime_inhabitants() {
    let mut t = Types::new();
    let atom = t.atom_lit("a");
    let first = t.mint_brand(atom, "First");
    let second = t.mint_brand(atom, "Second");
    let left = t.tuple(&[first]);
    let right = t.tuple(&[second]);
    let union = t.union(left, right);
    assert_eq!(count(&t, union, 2), None);
}

#[test]
fn a_nested_diagonal_counts_its_shared_value_once() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let both = t.union(a, b);
    let singleton = t.tuple_with_equal_fields(&[a, both], &[(0, 1)]);
    let diagonal = t.tuple_with_equal_fields(&[both, both], &[(0, 1)]);
    let wrap = t.tuple(&[singleton, diagonal, diagonal]);
    assert_eq!(count(&t, singleton, 8), Some(1));
    assert_eq!(count(&t, diagonal, 8), Some(2));
    assert_eq!(count(&t, wrap, 8), Some(4));
}

#[test]
fn a_recursive_diagonal_reuses_only_finite_child_values() {
    let mut t = Types::new();
    let leaf = t.atom_lit("leaf");
    let tree = t.recursive(1, |t, me| {
        let branch = t.tuple_with_equal_fields(&[me[0], me[0]], &[(0, 1)]);
        vec![t.union(leaf, branch)]
    })[0];
    let branch = t.tuple_with_equal_fields(&[tree, tree], &[(0, 1)]);
    assert_eq!(count(&t, tree, 8), Some(8));
    assert_eq!(count(&t, branch, 8), Some(8));
}

#[test]
fn singleton_structural_values_cannot_witness_a_disequality() {
    use crate::kernel::{MapDomain, MapKey, MapTypeEntry, MapTypeKey};

    let mut t = Types::new();
    let a = t.atom_lit("a");
    let empty_list = t.empty_list();
    let cons = t.cons_cell(a, empty_list);
    let none = t.none();
    let no_unnamed_fields = MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Atom),
        optional: true,
        value: none,
    };
    let empty_map = t.map_of_entries(std::slice::from_ref(&no_unnamed_fields));
    let key = MapKey::Atom("k".into());
    let known_field = MapTypeEntry {
        key: MapTypeKey::Literal(key.clone()),
        optional: false,
        value: a,
    };
    let optional_field = MapTypeEntry {
        optional: true,
        ..known_field.clone()
    };
    let singleton_map = t.map_of_entries(&[no_unnamed_fields.clone(), known_field]);
    let optional_map = t.map_of_entries(&[no_unnamed_fields, optional_field]);
    let open_map = t.map_literal(&[(key, a)]);
    assert_eq!(count(&t, optional_map, 3), Some(2));
    assert_eq!(count(&t, open_map, 3), None);
    for value in [cons, empty_map, singleton_map] {
        assert_eq!(count(&t, value, 2), Some(1));
        let pair = t.tuple(&[value, value]);
        let diagonal = t.tuple_with_equal_fields(&[value, value], &[(0, 1)]);
        let unequal = t.difference(pair, diagonal);
        assert!(t.is_empty(&unequal));
    }
}

#[test]
fn abstract_brands_and_arrows_keep_both_equality_outcomes_possible() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let int = t.int();
    let branded = t.mint_brand(int, "Branded");
    let arrow = t.arrow(&[a], a);
    for value in [branded, arrow] {
        let pair = t.tuple(&[value, value]);
        let diagonal = t.tuple_with_equal_fields(&[value, value], &[(0, 1)]);
        assert!(!t.is_empty(&diagonal));
        let unequal = t.difference(pair, diagonal);
        assert!(!t.is_empty(&unequal));
    }
}

#[test]
fn equality_can_link_different_brands_without_losing_field_types() {
    let mut t = Types::new();
    let int = t.int();
    let left = t.mint_brand(int, "Left");
    let right = t.mint_brand(int, "Right");
    let left_nested = t.tuple(&[left]);
    let right_nested = t.tuple(&[right]);
    for (left, right) in [(left, right), (left_nested, right_nested)] {
        let diagonal = t.tuple_with_equal_fields(&[left, right], &[(0, 1)]);
        assert!(!t.is_empty(&diagonal));
        assert_eq!(t.tuple_projections(&diagonal, 2), vec![left, right]);

        let pair = t.tuple(&[left, right]);
        let any = t.any();
        let broad_diagonal = t.tuple_with_equal_fields(&[any, any], &[(0, 1)]);
        let matched = t.intersect(pair, broad_diagonal);
        assert!(!t.is_empty(&matched));
        assert_eq!(t.tuple_projections(&matched, 2), vec![left, right]);
        let unmatched = t.difference(pair, broad_diagonal);
        assert!(
            !t.is_empty(&unmatched),
            "integer domains can also select different values"
        );
    }
}

#[test]
fn branded_singletons_cannot_witness_a_disequality() {
    let mut t = Types::new();
    let atom = t.atom_lit("shared");
    let left = t.mint_brand(atom, "Left");
    let right = t.mint_brand(atom, "Right");
    let pair = t.tuple(&[left, right]);
    let diagonal = t.tuple_with_equal_fields(&[left, right], &[(0, 1)]);
    assert!(!t.is_empty(&diagonal));
    let unmatched = t.difference(pair, diagonal);
    assert!(t.is_empty(&unmatched));

    let int = t.int();
    let nested = t.tuple(&[left]);
    let incompatible = t.tuple_with_equal_fields(&[nested, int], &[(0, 1)]);
    assert!(t.is_empty(&incompatible));
}

#[test]
fn nested_brands_in_a_diagonal_do_not_consume_all_outer_witnesses() {
    let mut t = Types::new();
    let int = t.int();
    let left = t.mint_brand(int, "Left");
    let right = t.mint_brand(int, "Right");
    let nested_left = t.tuple(&[left]);
    let nested_right = t.tuple(&[right]);
    let inner = t.tuple_with_equal_fields(&[nested_left, nested_right], &[(0, 1)]);
    assert!(!t.is_empty(&inner));
    assert!(matches!(count(&t, inner, 2), None | Some(2)));
    let pair = t.tuple(&[inner, inner]);
    let diagonal = t.tuple_with_equal_fields(&[inner, inner], &[(0, 1)]);
    let unmatched = t.difference(pair, diagonal);
    assert!(!t.is_empty(&unmatched));
}
