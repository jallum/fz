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

#[test]
fn joining_dispatch_demands_is_independent_of_arrival_order_and_grouping() {
    use fz_types::DispatchDemand::{self, *};

    fn join(mut left: DispatchDemand, right: &DispatchDemand) -> DispatchDemand {
        left.join_assign(right.clone());
        left
    }

    let demands = [
        Ignore,
        Class,
        Whole,
        ListShape(Box::new(Class)),
        MapValues(Box::new(Class)),
        TupleFields([(0, Class)].into()),
        TupleFields([(0, ListShape(Box::new(Whole))), (1, Class)].into()),
        ListShape(Box::new(TupleFields([(1, Class)].into()))),
    ];
    for a in &demands {
        assert_eq!(join(a.clone(), a), *a);
        for b in &demands {
            assert_eq!(join(a.clone(), b), join(b.clone(), a));
            for c in &demands {
                assert_eq!(join(join(a.clone(), b), c), join(a.clone(), &join(b.clone(), c)));
            }
        }
    }
}

#[test]
fn a_canonical_arrow_preserves_which_map_field_shares_its_result_variable() {
    use fz_types::MapKey;

    fn canonical(id: u32, reverse: bool, result_is_variable: bool) -> String {
        let mut types = Types::new();
        if reverse {
            types.atom_lit("interned before the variable");
        }
        let variable = types.type_var(TypeVarId(id));
        let fixed = types.int();
        let mut fields = [
            (MapKey::Atom("left".into()), variable),
            (MapKey::Atom("right".into()), fixed),
        ];
        if reverse {
            fields.reverse();
        }
        let map = types.map(&fields);
        let arrow = types.address_arrow(&[map], if result_is_variable { variable } else { fixed });
        TyCanon::new(&|_| unreachable!()).render(&types, arrow).to_string()
    }

    let expected = canonical(41, false, true);
    assert_eq!(expected, canonical(99, true, true));
    assert_ne!(expected, canonical(99, true, false));
}

#[test]
fn a_subtracted_first_cell_removes_only_its_own_head_not_the_cells_after_it() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let z = types.atom_lit("z");
    let either = types.union(a, b);
    let proper = types.list(either);
    let ends = types.union(proper, z);
    let any_first = types.cons(either, ends);
    let starts_with_a = types.cons(a, proper);
    let rest = types.difference(any_first, starts_with_a);
    let tail = types.list_tail_type(&rest);
    let expected = types.list_tail_type(&any_first);
    assert!(
        types.is_equivalent(&tail, &expected),
        "`[b]` ends in `[]` and `[b | :z]` ends in `:z`: only the first cell decides membership, so \
         every tail of a list that starts with `:b` survives"
    );
}
