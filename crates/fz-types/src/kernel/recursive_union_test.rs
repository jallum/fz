use super::*;

fn recursive_int_prefixes(t: &mut Types, int: Ty, ending: Ty) -> Ty {
    t.recursive(1, |t, members| {
        let cell = t.cons_cell(int, members[0]);
        vec![t.union(ending, cell)]
    })[0]
}

#[test]
fn a_recursive_union_keeps_values_excluded_by_a_variable_cut() {
    let mut t = Types::new();
    let (a, b, int) = (t.atom_lit("a"), t.atom_lit("b"), t.int());
    let variable = TypeVarId(7);
    let open_tail = t.type_var(variable);
    let full = recursive_int_prefixes(&mut t, int, a);
    let witness = t.cons_cell(int, a);
    let cut = t.cons_cell(int, open_tail);
    let narrowed = t.difference(full, cut);
    let joined = t.union(full, narrowed);

    for replacement in [a, b] {
        let mut subst = Sigma::default();
        subst.insert(variable, replacement);
        let narrowed = t.instantiate(&narrowed, &subst);
        assert_eq!(t.is_subtype(&witness, &narrowed), replacement == b);
        let actual = t.instantiate(&joined, &subst);
        assert!(
            t.is_subtype(&witness, &actual),
            "the full operand contributes [int | :a]"
        );
        assert!(
            t.is_equivalent(&actual, &full),
            "the union must preserve the full family"
        );
    }
}

#[test]
fn independently_solved_recursive_operands_keep_values_after_substitution() {
    let mut t = Types::new();
    let (a, int) = (t.atom_lit("a"), t.int());
    let variable = TypeVarId(7);
    let v = t.type_var(variable);
    let cut = t.cons_cell(int, v);
    let narrowed = t.recursive(1, |t, members| {
        let cell = t.cons_cell(int, members[0]);
        let rest = t.difference(cell, cut);
        vec![t.union(a, rest)]
    })[0];
    let full = recursive_int_prefixes(&mut t, int, a);
    let witness = t.cons_cell(int, a);
    let joined = t.union(full, narrowed);
    let mut subst = Sigma::default();
    subst.insert(variable, a);
    let actual = t.instantiate(&joined, &subst);
    assert!(
        t.is_subtype(&witness, &actual),
        "the full family contributes [int | :a]"
    );
    assert!(
        t.is_equivalent(&actual, &full),
        "the union must preserve the full family"
    );
}

#[test]
fn a_wider_tuple_axis_cannot_hide_a_variable_cut_in_another_field() {
    let mut t = Types::new();
    let (a, b, int, atom) = (t.atom_lit("a"), t.atom_lit("b"), t.int(), t.atom());
    let variable = TypeVarId(7);
    let v = t.type_var(variable);
    let full = recursive_int_prefixes(&mut t, int, a);
    let cut = t.cons_cell(int, v);
    let narrowed = t.difference(full, cut);
    let unrestricted = t.tuple(&[full, a]);
    let restricted = t.tuple(&[narrowed, atom]);
    let joined = t.union(unrestricted, restricted);
    let cell = t.cons_cell(int, a);
    let left_witness = t.tuple(&[cell, a]);
    let right_witness = t.tuple(&[a, b]);
    let mut subst = Sigma::default();
    subst.insert(variable, a);
    let actual = t.instantiate(&joined, &subst);
    assert!(
        t.is_subtype(&left_witness, &actual),
        "the full first field contributes [int | :a]"
    );
    assert!(
        t.is_subtype(&right_witness, &actual),
        "the wider second field contributes :b"
    );
}
