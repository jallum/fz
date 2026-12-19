//! The facts settled when a type is interned, read through `TyCtx`.

use super::*;

fn attrs(t: &Types, ty: Ty) -> attrs::TyAttrs {
    t.ctx().attrs(&ty)
}

#[test]
fn a_constructed_prefix_keeps_the_finite_spines_of_its_tail_choice() {
    let mut t = Types::new();
    let empty = t.empty_list();
    let left = t.atom_lit("left");
    let right = t.atom_lit("right");
    let one = t.cons_cell(left, empty);
    let two = t.cons_cell(right, one);
    let choice = t.union(one, two);
    let frame = t.cons_cell(right, choice);
    assert!(t.has_finite_spine(frame));
    assert!(t.has_single_spine(two));
    assert!(!t.has_single_spine(frame));

    let possibly_empty = t.union(empty, two);
    assert!(t.has_finite_spine(possibly_empty));
    assert!(!t.has_single_spine(possibly_empty));

    let unbounded = t.list(left);
    let improper = t.cons_cell(right, left);
    for suffix in [unbounded, improper, t.union(one, improper)] {
        let frame = t.cons_cell(right, suffix);
        assert!(!t.has_finite_spine(frame));
    }
}

#[test]
fn a_signed_nullable_tail_still_has_a_positive_length_bound() {
    let mut t = Types::new();
    let empty = t.empty_list();
    let left = t.atom_lit("left");
    let right = t.atom_lit("right");
    let heads = t.union(left, right);
    let pair = t.cons_cell(heads, empty);
    let any = t.any();
    let remove_left = t.cons(left, any);
    assert!(!t.has_signed_bounded_spine(pair));
    let signed = t.difference(pair, remove_left);
    assert!(t.descr(&signed).lists.iter().any(|clause| !clause.neg.is_empty()));
    let nullable = t.union(empty, signed);
    let prefix = t.cons_cell(left, nullable);
    assert!(t.has_signed_bounded_spine(prefix));
    assert!(!t.has_finite_spine(prefix));

    let repeated = t.recursive(1, |t, vars| {
        let more = t.cons_cell(right, vars[0]);
        vec![t.union(empty, more)]
    })[0];
    let bounded_or_repeated = t.union(prefix, repeated);
    assert!(!t.has_signed_bounded_spine(bounded_or_repeated));
}

#[test]
fn a_recursive_value_in_a_list_cell_cannot_lengthen_its_spine() {
    let mut t = Types::new();
    let empty = t.empty_list();
    let leaf = t.atom_lit("leaf");
    let tree = t.recursive(1, |t, vars| {
        let branch = t.tuple(&[vars[0]]);
        vec![t.union(leaf, branch)]
    })[0];
    let one = t.cons_cell(tree, empty);
    let two = t.cons_cell(tree, one);
    let choice = t.union(one, two);
    assert!(t.has_single_spine(one), "the tail fixes the length at one");
    assert!(t.has_finite_spine(choice), "both lengths are finite");
    assert!(!t.has_single_spine(choice));

    let repeated = t.recursive(1, |t, vars| {
        let more = t.cons_cell(tree, vars[0]);
        vec![t.union(empty, more)]
    })[0];
    assert!(
        !t.has_finite_spine(repeated),
        "following tails can return to the same cell"
    );
    let prefix = t.cons_cell(tree, repeated);
    assert!(!t.has_single_spine(prefix));
    assert!(!t.has_finite_spine(prefix));
}

/// A variable anywhere in a type shows through every enclosing structure.
#[test]
fn a_variable_shows_through_every_structure_that_holds_it() {
    let mut t = Types::new();
    let var = t.type_var(TypeVarId(0));
    let int = t.int();
    let inner = t.tuple(&[int, var]);
    let in_list = t.list(inner);
    let in_resource = t.resource(inner);
    let in_arrow = t.arrow(&[int], inner);

    for ty in [var, inner, in_list, in_resource, in_arrow] {
        assert!(attrs(&t, ty).has_vars());
        assert!(attrs(&t, ty).has_open_vars());
    }
    assert!(!attrs(&t, int).has_vars());
    assert!(!attrs(&t, int).has_open_vars());
}

/// A closure literal's own arrow binds the variables of its arguments and
/// result, so they are not open; the types it captured are values and are.
#[test]
fn a_closure_literals_own_arrow_binds_its_variables_but_its_captures_do_not() {
    let mut t = Types::new();
    let int = t.int();
    let var = t.type_var(TypeVarId(0));
    let bare = t.closure_lit(ClosureTarget(1), vec![int], 2);
    let capturing_var = t.closure_lit(ClosureTarget(2), vec![var], 2);

    assert!(attrs(&t, bare).has_vars());
    assert!(!attrs(&t, bare).has_open_vars());
    assert!(attrs(&t, capturing_var).has_open_vars());
}

/// Whether a closure literal occurs is a fact of the type alone: no literal has
/// been registered with the world here, and the answer does not wait for one.
#[test]
fn a_closure_literal_is_mentioned_wherever_it_sits_registered_or_not() {
    let mut t = Types::new();
    let int = t.int();
    let closure = t.closure_lit(ClosureTarget(3), vec![int], 1);
    let nested = t.tuple(&[int, closure]);
    let plain_arrow = t.arrow(&[int], int);

    assert!(attrs(&t, closure).mentions_closure_literal());
    assert!(attrs(&t, nested).mentions_closure_literal());
    assert!(!attrs(&t, plain_arrow).mentions_closure_literal());
    assert!(!attrs(&t, int).mentions_closure_literal());
}

/// A structural address is minted only at a list, a callable or a variable, so
/// a type with none of them at any depth has no address to mint.
#[test]
fn a_type_is_path_free_exactly_when_no_list_callable_or_variable_sits_below_it() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let list = t.list(int);
    let closure = t.closure_lit(ClosureTarget(4), vec![int], 1);
    let var = t.type_var(TypeVarId(0));
    let plain = t.tuple(&[int, atom]);

    assert!(attrs(&t, plain).path_free());
    for leaf in [list, closure, var] {
        let deep = (0..8).fold(leaf, |inner, _| t.tuple(&[inner, int]));
        assert!(!attrs(&t, deep).path_free());
    }
}

/// A type is literal blind when no specific atom sits where a value can: the
/// arguments and result of an arrow are its surface, so a literal there does
/// not count, while one it captured does.
#[test]
fn a_type_is_literal_blind_unless_a_specific_atom_sits_where_a_value_can() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let ok = t.atom_lit("ok");
    let blind_tuple = t.tuple(&[int, atom]);
    let literal_tuple = t.tuple(&[int, ok]);
    let literal_in_list = t.list(literal_tuple);
    let literal_in_surface = t.arrow(&[ok], ok);
    let literal_captured = t.closure_lit(ClosureTarget(5), vec![ok], 1);

    assert!(attrs(&t, blind_tuple).literal_blind());
    assert!(!attrs(&t, ok).literal_blind());
    assert!(!attrs(&t, literal_tuple).literal_blind());
    assert!(!attrs(&t, literal_in_list).literal_blind());
    assert!(attrs(&t, literal_in_surface).literal_blind());
    assert!(!attrs(&t, literal_captured).literal_blind());
}

/// `is_literal_blind` is `widen_literals(a) == a`, answered without interning.
#[test]
fn literal_blindness_is_the_fixed_point_of_widening() {
    let mut t = Types::new();
    let int = t.int();
    let ok = t.atom_lit("ok");
    let closure = t.closure_lit(ClosureTarget(6), vec![ok], 1);
    let surface = t.arrow(&[ok], int);
    let tuple = t.tuple(&[ok, int]);
    let list = t.list(tuple);

    for ty in [int, ok, closure, surface, tuple, list] {
        let widened = t.widen_literals(&ty);
        assert_eq!(t.is_literal_blind(&ty), widened == ty);
    }
}

#[test]
fn tuple_equality_is_cached_through_negation_and_recursive_members() {
    let mut t = Types::new();
    let any = t.any();
    let diagonal = t.tuple_with_equal_fields(&[any, any], &[(0, 1)]);
    let rectangle = t.tuple(&[any, any]);
    let distinct = t.difference(rectangle, diagonal);
    let members = t.recursive(2, |t, names| {
        let leaf = t.atom_lit("leaf");
        let link = t.tuple(&[names[1]]);
        let same_children = t.tuple_with_equal_fields(&[names[0]; 2], &[(0, 1)]);
        vec![t.union(leaf, link), same_children]
    });

    assert!(!attrs(&t, rectangle).has_tuple_equality());
    for ty in [diagonal, distinct, members[0], members[1]] {
        assert!(attrs(&t, ty).has_tuple_equality());
        assert_eq!(t.runtime_complement(ty), None);
    }
}

#[test]
fn removing_empty_from_a_positional_list_recovers_the_original_cells() {
    let mut t = Types::new();
    let key = t.atom_lit("key");
    let empty = t.empty_list();
    let tail = t.cons_cell(key, empty);
    let head = t.atom_lit("frame");
    let frame = t.cons_cell(head, tail);
    let maybe_frame = t.union(empty, frame);
    let nonempty = t.difference(maybe_frame, empty);
    assert_eq!(
        nonempty, frame,
        "removing [] must recover the original positional cells"
    );
    assert!(t.has_single_spine(nonempty));

    let other = t.cons_cell(key, tail);
    let either = t.union(maybe_frame, other);
    let excluded = t.union(empty, other);
    let remaining = t.difference(either, excluded);
    assert!(t.is_equivalent(&remaining, &frame));
    assert!(t.is_disjoint(&remaining, &other));
}

#[test]
fn a_choice_of_heads_over_the_same_tail_has_one_spine() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let frame = t.atom_lit("frame");
    let nil = t.empty_list();
    let stack = t.cons_cell(frame, nil);
    let heads = t.union(a, b);
    for suffix in [nil, stack] {
        let left = t.cons_cell(a, suffix);
        let right = t.cons_cell(b, suffix);
        let either = t.union(left, right);
        let built = t.cons_cell(heads, suffix);
        assert!(t.is_subtype(&built, &either));
        assert!(t.is_subtype(&either, &built));
        assert!(t.has_single_spine(either));
        assert_eq!(either, built);
    }
}

#[test]
fn only_a_list_with_distinct_head_information_marks_a_value_for_head_erasure() {
    let mut types = Types::new();
    let empty = types.empty_list();
    let at_value_position = types.tuple(&[empty]);
    let head = types.atom_lit("head");
    let int = types.int();
    let tail = types.list(int);
    let summary = types.cons(head, tail);
    let cx = types.ctx();
    assert!(!cx.attrs(&empty).has_forgettable_list_head());
    assert!(!cx.attrs(&at_value_position).has_forgettable_list_head());
    assert!(cx.attrs(&summary).has_forgettable_list_head());
}
