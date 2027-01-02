use super::*;

fn family(t: &mut Types, excluded_tail: Option<Ty>) -> Ty {
    let (empty, int, tag) = (t.empty_list(), t.int(), t.atom_lit("b"));
    t.recursive(2, |t, members| {
        let [x, y] = [members[0], members[1]];
        let inner = t.cons_cell(y, int);
        let positive = t.cons_cell(x, inner);
        let nonempty = if let Some(excluded_tail) = excluded_tail {
            let excluded = t.cons_cell(x, excluded_tail);
            t.difference(positive, excluded)
        } else {
            positive
        };
        let x_step = t.union(empty, nonempty);
        let cell = t.cons_cell(x, x);
        let y_step = t.union(tag, cell);
        vec![x_step, y_step]
    })[0]
}

fn assert_answer(t: &mut Types, result: Ty, one_int: Ty) {
    // Each nonempty X has an exact tail [Y | int], so removing cells
    // whose tail is [] cannot change X. Build the expected set directly
    // from those equations, without going through the subtracting form.
    let clean = family(t, None);
    let expected = t.union(clean, one_int);
    assert!(t.is_subtype(&result, &expected), "the union must not add other values");
    assert!(t.is_subtype(&expected, &result), "the union must keep both operands");

    let (empty, tag, int) = (t.empty_list(), t.atom_lit("b"), t.int());
    let ends_in_int = t.cons_cell(tag, int);
    let recursive_member = t.cons_cell(empty, ends_in_int);
    let ends_in_nil = t.cons_cell(tag, empty);
    let wrong_ending = t.cons_cell(empty, ends_in_nil);
    let two_ints = t.cons_cell(int, one_int);
    for member in [empty, recursive_member, one_int] {
        assert!(t.is_subtype(&member, &result), "lost {}", t.display(&member));
    }
    for nonmember in [wrong_ending, two_ints] {
        assert!(t.is_disjoint(&nonmember, &result), "gained {}", t.display(&nonmember));
    }
}

#[test]
fn union_over_recursive_cells_keeps_the_exact_ending_after_idle_subtraction() {
    let mut t = Types::new();
    let (int, empty) = (t.int(), t.empty_list());
    let x = family(&mut t, Some(empty));
    let one_int = t.cons_cell(int, empty);
    let result = t.union(x, one_int);
    assert_answer(&mut t, result, one_int);
}

#[test]
fn union_over_recursive_cells_ignores_subtracting_a_proper_tail() {
    let mut t = Types::new();
    let (int, empty, atom) = (t.int(), t.empty_list(), t.atom_lit("a"));
    let proper_tail = t.list(atom);
    let x = family(&mut t, Some(proper_tail));
    let one_int = t.cons_cell(int, empty);
    let result = t.union(x, one_int);
    assert_answer(&mut t, result, one_int);
}

#[test]
fn cut_free_answer_has_the_predicted_members_and_exclusions() {
    let mut t = Types::new();
    let x = family(&mut t, None);
    let (int, empty) = (t.int(), t.empty_list());
    let one_int = t.cons_cell(int, empty);
    let result = t.union(x, one_int);
    assert_answer(&mut t, result, one_int);
}

#[test]
fn cell_subtraction_can_remove_empty_list_even_when_the_nonempty_cell_survives() {
    let mut t = Types::new();
    let (int, empty, keep, drop) = (t.int(), t.empty_list(), t.atom_lit("keep"), t.atom_lit("drop"));
    let retained = t.cons_cell(int, keep);
    let excluded = t.cons_cell(int, drop);
    let positive = t.union(empty, retained);
    let negative = t.union(empty, excluded);
    let result = t.difference(positive, negative);

    assert!(t.is_equivalent(&result, &retained));
    assert!(t.is_disjoint(&result, &empty));
}

#[test]
fn cell_subtraction_recomputes_the_ending_when_the_tail_changes() {
    let mut t = Types::new();
    let (int, keep, drop) = (t.int(), t.atom_lit("keep"), t.atom_lit("drop"));
    let either = t.union(keep, drop);
    let positive = t.cons_cell(int, either);
    let negative = t.cons_cell(int, drop);
    let result = t.difference(positive, negative);
    let expected = t.cons_cell(int, keep);

    assert!(t.is_equivalent(&result, &expected));
    let ending = t.list_terminator_type(&result);
    assert!(t.is_equivalent(&ending, &keep));
}

#[test]
fn disjoint_cut_uses_the_elements_of_the_resolved_tail() {
    let mut t = Types::new();
    let (tag, empty, int, excluded_end) = (t.atom_lit("b"), t.empty_list(), t.int(), t.atom_lit("excluded"));
    // Z = {Z} has no finite member. Y = [] | [int | Z] is therefore [].
    let x = t.recursive(3, |t, members| {
        let x_cell = t.cons_cell(empty, members[1]);
        let y_cell = t.cons_cell(int, members[2]);
        vec![t.union(tag, x_cell), t.union(empty, y_cell), t.tuple(&[members[2]])]
    })[0];
    let cut = t.cons_cell(empty, excluded_end);
    let result = t.difference(x, cut);
    let surviving_cell = t.cons_cell(empty, empty);
    let expected = t.union(tag, surviving_cell);

    assert!(
        t.is_equivalent(&result, &expected),
        "the disjoint cut must preserve every value"
    );
    let elements = t.list_element_type(&result);
    assert!(t.is_equivalent(&elements, &empty), "the only element of [[]] is []");
    let ending = t.list_terminator_type(&result);
    assert!(t.is_equivalent(&ending, &empty), "[[]] ends in []");
}
