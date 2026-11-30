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
