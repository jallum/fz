use fz_types::{TyCanon, TypeVarId, Types};

#[test]
fn addressing_preserves_alpha_equivalence_in_one_universe() {
    let mut types = Types::new();
    let a = types.type_var(TypeVarId(41));
    let b = types.type_var(TypeVarId(42));
    assert_eq!(types.address_arrow(&[a], a), types.address_arrow(&[b], b));
}

#[test]
fn canonical_rendering_is_independent_of_construction_order() {
    fn canonical(names: [&str; 2]) -> String {
        let mut types = Types::new();
        let left = types.atom_lit(names[0]);
        let right = types.atom_lit(names[1]);
        let union = types.union(left, right);
        TyCanon::new(&|_| unreachable!()).render(&types, union).to_string()
    }

    assert_eq!(canonical(["ok", "error"]), canonical(["error", "ok"]));
}

#[test]
fn joining_a_recursive_type_with_a_member_preserves_its_handle() {
    let mut types = Types::new();
    let leaf = types.atom_lit("leaf");
    let tree = types.recursive(1, |types, roots| {
        let branch = types.tuple(&[roots[0], roots[0]]);
        vec![types.union(leaf, branch)]
    })[0];
    assert_eq!(types.union(tree, leaf), tree);
    assert_eq!(types.union(leaf, tree), tree);
}

#[test]
fn removing_both_uniform_lists_leaves_only_nonempty_tails() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let either = types.union(a, b);
    let all = types.list(either);
    let uniform_a = types.list(a);
    let uniform_b = types.list(b);
    let uniform = types.union(uniform_a, uniform_b);
    let mixed = types.difference(all, uniform);
    assert!(!types.is_empty(&mixed));
    let tail = types.list_tail_type(&mixed);
    let expected = types.non_empty_list(either);
    assert!(
        types.is_equivalent(&tail, &expected),
        "a mixed list needs at least two cells, and every nonempty tail admits a suitable head"
    );
}

#[test]
fn one_head_can_supply_only_one_missing_atom() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let c = types.atom_lit("c");
    let ab = types.union(a, b);
    let abc = types.union(ab, c);
    let all = types.list(abc);
    let mut all_three = all;
    for atom in [a, b, c] {
        let other_two = types.difference(abc, atom);
        let missing_atom = types.list(other_two);
        all_three = types.difference(all_three, missing_atom);
    }
    let mut at_least_two = all;
    for atom in [a, b, c] {
        let uniform = types.list(atom);
        at_least_two = types.difference(at_least_two, uniform);
    }
    let tail = types.list_tail_type(&all_three);
    assert!(types.is_equivalent(&tail, &at_least_two));
}

#[test]
fn alternative_improper_lists_keep_their_own_terminators() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let x = types.atom_lit("x");
    let y = types.atom_lit("y");
    let ax = types.cons(a, x);
    let by = types.cons(b, y);
    let alternatives = types.union(ax, by);
    let tail = types.list_tail_type(&alternatives);
    let ends = types.union(x, y);
    let expected = types.union(alternatives, ends);
    assert!(types.is_equivalent(&tail, &expected));
}
