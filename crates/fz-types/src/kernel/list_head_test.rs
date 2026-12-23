//! A proper list keeps its first cell's type apart from the cells after it.

use super::*;

/// `[int, binary...]`: a non-empty list of integers-or-binaries whose first
/// cell is an integer.
fn int_headed(t: &mut Types) -> Ty {
    let int = t.int();
    let binary = t.str_t();
    let cells = t.union(int, binary);
    let rest = t.list(cells);
    t.cons(int, rest)
}

fn int_or_binary(t: &mut Types) -> Ty {
    let int = t.int();
    let binary = t.str_t();
    t.union(int, binary)
}

fn canon_text(t: &Types, ty: Ty) -> String {
    let labels = |_: ClosureTarget| String::new();
    TyCanon::new(&labels).render(t, ty).to_string()
}

#[test]
fn cons_keeps_the_head_apart_from_the_cells_of_its_tail() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let tail = t.list(binary);
    let list = t.cons(int, tail);

    assert_eq!(t.list_head_type(&list), int, "the first cell is the head's type");
    let cells = t.union(int, binary);
    assert_eq!(
        t.list_element_type(&list),
        cells,
        "every cell lies in head or tail cells"
    );
}

#[test]
fn a_cons_whose_tail_adds_no_cells_is_the_homogeneous_list_under_one_id() {
    let mut t = Types::new();
    let int = t.int();
    let nil = t.empty_list();
    let list_of_int = t.list(int);
    let homogeneous = t.non_empty_list(int);

    assert_eq!(t.cons(int, nil), homogeneous);
    assert_eq!(t.cons(int, list_of_int), homogeneous);
    assert_eq!(t.list_head_type(&homogeneous), t.list_element_type(&homogeneous));
}

#[test]
fn a_homogeneous_list_renders_as_it_always_has_and_a_headed_one_says_its_head() {
    let mut t = Types::new();
    let int = t.int();
    let homogeneous = t.list(int);
    let headed = int_headed(&mut t);

    assert!(
        !canon_text(&t, homogeneous).contains("head"),
        "got {}",
        canon_text(&t, homogeneous)
    );
    assert!(
        canon_text(&t, headed).contains("; head "),
        "got {}",
        canon_text(&t, headed)
    );
    assert!(t.display(&headed).contains("head:"), "got {}", t.display(&headed));
    assert!(
        !t.display(&homogeneous).contains("head"),
        "got {}",
        t.display(&homogeneous)
    );
}

#[test]
fn an_improper_list_keeps_its_head_beside_its_terminator() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let list = t.cons(int, binary);

    assert_eq!(t.list_head_type(&list), int);
    assert_eq!(t.list_element_type(&list), int);
    assert_eq!(t.list_terminator_type(&list), binary);
}

#[test]
fn meeting_lists_meets_their_heads() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let cells = int_or_binary(&mut t);
    let headed = int_headed(&mut t);
    let any_cells = t.non_empty_list(cells);
    let binary_list = t.non_empty_list(binary);

    assert_eq!(t.intersect(headed, any_cells), headed, "the wider list adds nothing");
    let tail = t.list(cells);
    let binary_headed = t.cons(binary, tail);
    assert!(t.is_disjoint(&headed, &binary_headed), "no list has two first cells");
    let met = t.intersect(headed, binary_list);
    assert!(t.is_empty(&met), "a list of binaries has no integer first cell");
    assert_eq!(t.list_head_type(&headed), int);
}

#[test]
fn subtracting_the_integer_headed_lists_leaves_the_binary_headed_ones() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let cells = int_or_binary(&mut t);
    let tail = t.list(cells);
    let int_first = t.cons(int, tail);
    let binary_first = t.cons(binary, tail);
    let all = t.non_empty_list(cells);

    let rest = t.difference(all, int_first);
    assert_eq!(
        rest, binary_first,
        "what is left is exactly the lists that start with a binary"
    );
    assert!(!t.is_subtype(&all, &int_first));
    assert!(t.is_subtype(&int_first, &all));
    assert!(t.is_subtype(&rest, &all));
}

#[test]
fn a_list_is_empty_when_its_head_leaves_nothing_after_every_cut() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let cells = int_or_binary(&mut t);
    let tail = t.list(cells);
    let int_first = t.cons(int, tail);
    let binary_first = t.cons(binary, tail);
    let all = t.non_empty_list(cells);

    let one_cut = t.difference(all, int_first);
    assert!(!t.is_empty(&one_cut));
    let both_cuts = t.difference(one_cut, binary_first);
    assert!(
        t.is_empty(&both_cuts),
        "the two first-cell cuts cover every non-empty list"
    );
}

#[test]
fn a_cut_that_covers_every_head_but_not_every_terminator_leaves_the_other_terminators() {
    let mut t = Types::new();
    let int = t.int();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let ends_a = t.cons(int, a);
    let ends_either = {
        let either = t.union(a, b);
        t.cons(int, either)
    };

    let rest = t.difference(ends_either, ends_a);
    assert_eq!(rest, t.cons(int, b));
}

#[test]
fn two_lists_that_differ_only_in_their_first_cell_are_one_list_type() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let cells = int_or_binary(&mut t);
    let tail = t.list(cells);
    let int_first = t.cons(int, tail);
    let binary_first = t.cons(binary, tail);

    let joined = t.union(int_first, binary_first);
    assert_eq!(
        joined,
        t.non_empty_list(cells),
        "the union is the homogeneous list, in its one spelling"
    );

    let atom = t.atom();
    let wider = t.union(cells, atom);
    let wider_tail = t.list(wider);
    let int_then = t.cons(int, wider_tail);
    let atom_then = t.cons(atom, wider_tail);
    let two_heads = t.union(int_then, atom_then);
    assert_eq!(t.descr(&two_heads).lists.len(), 1, "one clause, not one per first cell");
    let head = t.list_head_type(&two_heads);
    assert_eq!(head, t.union(int, atom));
}

#[test]
fn a_list_with_a_narrower_head_is_inside_the_homogeneous_list_and_not_the_reverse() {
    let mut t = Types::new();
    let cells = int_or_binary(&mut t);
    let headed = int_headed(&mut t);
    let homogeneous = t.non_empty_list(cells);

    assert!(t.is_subtype(&headed, &homogeneous));
    assert!(!t.is_subtype(&homogeneous, &headed));
}

/// What a head test builds: every list whose first cell is `head`, whatever
/// its other cells and its terminator.
fn headed_by(t: &mut Types, head: Ty) -> Ty {
    let any_list = t.any_list();
    t.cons(head, any_list)
}

#[test]
fn the_lists_whose_head_is_outside_a_head_test_are_exactly_the_difference() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let cells = int_or_binary(&mut t);
    let tail = t.list(cells);
    let lists = t.cons(cells, tail);
    let int_first = headed_by(&mut t, int);

    let rest = t.difference(lists, int_first);

    assert_eq!(rest, t.cons(binary, tail), "only the binary-headed lists are left");
    assert_eq!(t.list_head_type(&rest), binary);
    assert_eq!(t.list_element_type(&rest), cells, "the cells are untouched");
    let hit = t.intersect(lists, int_first);
    assert_eq!(t.union(rest, hit), lists, "the cut loses nothing");
}

#[test]
fn a_head_test_cuts_the_improper_lists_too_and_keeps_their_terminator() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let end = t.atom_lit("end");
    let cells = int_or_binary(&mut t);
    let ends = t.cons(cells, end);
    let int_first = headed_by(&mut t, int);

    let rest = t.difference(ends, int_first);

    let expected = t.cons(binary, ends);
    assert_eq!(
        rest, expected,
        "binary-headed, every cell as before, still ending in :end"
    );
    assert_eq!(t.list_terminator_type(&rest), end);
}

#[test]
fn popping_a_constructed_frame_recovers_its_saved_cell_and_suffix() {
    let mut types = Types::new();
    let tag = types.atom_lit("frame");
    let saved = types.int();
    let suffix = types.atom_lit("end");
    let payload = types.cons_cell(saved, suffix);
    let frame = types.cons_cell(tag, payload);
    assert_eq!(types.list_tail_type(&frame), payload);
    let tail = types.list_tail_type(&frame);
    assert_eq!(types.list_head_type(&tail), saved);
    assert_eq!(types.list_tail_type(&tail), suffix);
}

#[test]
fn narrowing_a_union_of_constructed_frames_keeps_the_matching_payload() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let int = t.int();
    let nil = t.empty_list();
    let int_tail = t.cons_cell(int, nil);
    let nil_tail = t.cons_cell(nil, nil);
    let first = t.cons_cell(a, int_tail);
    let second = t.cons_cell(b, nil_tail);
    let frames = t.union(first, second);
    let any = t.any();
    let with_a = t.cons(a, any);
    let hit = t.intersect(frames, with_a);
    let miss = t.difference(frames, with_a);
    assert_eq!(t.list_tail_type(&hit), int_tail);
    assert_eq!(t.list_tail_type(&miss), nil_tail);
    let switched = t.cons_cell(a, nil_tail);
    assert!(t.is_disjoint(&frames, &switched));
    assert!(t.is_subtype(&first, &hit));
    assert!(t.is_subtype(&hit, &first));
}

#[test]
fn one_constructed_cell_is_not_an_arbitrary_length_list() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let int = t.int();
    let one = t.cons_cell(int, nil);
    let two = t.cons_cell(int, one);
    let summary = t.non_empty_list(int);
    assert!(t.is_disjoint(&one, &two));
    assert!(t.is_subtype(&two, &summary));
    let other_lengths = t.difference(summary, one);
    assert!(t.is_subtype(&two, &other_lengths));
    assert!(t.is_disjoint(&other_lengths, &one));
    assert_eq!(t.forget_list_heads(&two), summary);
}

#[test]
fn reading_a_long_constructed_spine_reuses_the_interned_suffixes() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let int = t.int();
    let mut previous = Vec::new();
    let mut value = nil;
    for _ in 0..300 {
        previous.push(value);
        value = t.cons_cell(int, value);
    }
    let allocated = t.identity_inventory();
    for expected in previous.into_iter().rev() {
        value = t.list_tail_type(&value);
        assert_eq!(value, expected);
    }
    assert_eq!(t.identity_inventory(), allocated);
}

#[test]
fn removing_the_only_cell_that_can_hold_a_value_removes_it_from_the_elements() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let either = t.union(a, b);
    let nil = t.empty_list();
    let both = t.cons_cell(either, nil);
    let one = t.cons_cell(a, nil);
    let other = t.cons_cell(b, nil);
    let rest = t.difference(both, one);
    assert!(t.is_subtype(&rest, &other));
    assert!(t.is_subtype(&other, &rest));
    assert_eq!(t.list_element_type(&rest), b);
    assert_eq!(rest, other);

    let pair = t.cons_cell(a, rest);
    assert_eq!(t.list_tail_type(&pair), other);
}

#[test]
fn subtracting_an_exact_suffix_retains_the_empty_alternative_and_other_ending() {
    let mut t = Types::new();
    let h = t.atom_lit("h");
    let x = t.atom_lit("x");
    let y = t.atom_lit("y");
    let either = t.union(x, y);
    let nil = t.empty_list();
    let cell = t.cons_cell(h, either);
    let left = t.union(nil, cell);
    let cut = t.cons_cell(h, x);
    let other = t.cons_cell(h, y);
    let residual = t.difference(left, cut);
    assert_eq!(residual, t.union(nil, other));
    assert_eq!(t.list_terminator_type(&residual), y);
    let nullable_cut = t.union(nil, cut);
    assert_eq!(t.difference(left, nullable_cut), other);
}

/// `[int | list(int)]` is every non-empty list of ints, and with `[]` it is
/// `list(int)`: a cell over the list of its own head says nothing the list
/// does not.
#[test]
fn a_cell_over_the_list_of_its_head_is_that_list() {
    let mut t = Types::new();
    let int = t.int();
    let list = t.list(int);
    let cell = t.cons_cell(int, list);
    let non_empty = t.non_empty_list(int);
    assert_eq!(cell, non_empty, "one more cell of the same list");
    let empty = t.empty_list();
    assert_eq!(t.union(empty, cell), list, "and with `[]`, the list itself");
}

/// `[int | list(int | binary)]` has a first cell narrower than the rest: it
/// keeps that head, and its cells are the list's.
#[test]
fn a_cell_over_a_wider_list_keeps_its_narrower_head() {
    let mut t = Types::new();
    let int = t.int();
    let binary = t.str_t();
    let either = t.union(int, binary);
    let list = t.list(either);
    let cell = t.cons_cell(int, list);
    assert_eq!(cell, int_headed(&mut t), "the list with a narrower first cell");
    let tail = t.list_tail_type(&cell);
    assert_eq!(tail, list, "what follows the first cell is the list");
}

/// `[any | any]` is every non-empty list, proper or not: a cell over
/// anything is the list of anything that ends in anything.
#[test]
fn a_cell_of_anything_over_anything_is_every_non_empty_list() {
    let mut t = Types::new();
    let any = t.any();
    let cell = t.cons_cell(any, any);
    let every = t.cons(any, any);
    assert!(t.is_equivalent(&cell, &every));
    assert_eq!(cell, every, "one meaning has one id");
}

/// Cells with one head that differ only in what follows are one cell over
/// either tail: `[int] | [int, int]` is `[int | ([] | [int])]`, and
/// `[int] | [int | non-empty ints]` is every non-empty list of ints.
#[test]
fn cells_with_one_head_merge_their_tails() {
    let mut t = Types::new();
    let int = t.int();
    let empty = t.empty_list();
    let one = t.cons_cell(int, empty);
    let two = t.cons_cell(int, one);
    let one_or_two = t.union(one, two);
    let none_or_one = t.union(empty, one);
    assert_eq!(one_or_two, t.cons_cell(int, none_or_one), "one cell over either tail");
    let several = t.non_empty_list(int);
    let two_or_more = t.cons_cell(int, several);
    assert_eq!(t.union(one, two_or_more), several, "every non-empty list of ints");
}

/// `t = binary | [] | ([int | t] and not a one-element list)`: a cell of
/// integers over the type itself, cut by an exclusion. A walk to the end of
/// such a list passes cells of the same clause for as long as the list goes
/// on, and ends in a binary: the one-element exclusion leaves no cell
/// standing over `[]`.
#[test]
fn the_ending_of_a_cell_over_its_own_type_under_an_exclusion_is_found() {
    let mut t = Types::new();
    let (int, binary, any, empty) = (t.int(), t.str_t(), t.any(), t.empty_list());
    let one_element = t.cons_cell(any, empty);
    let walked = t.recursive(1, |t, own| {
        let cell = t.cons_cell(int, own[0]);
        let longer = t.difference(cell, one_element);
        let ends = t.union(binary, empty);
        vec![t.union(ends, longer)]
    })[0];
    assert_eq!(t.list_terminator_type(&walked), binary);
}

fn sigma_of(var: TypeVarId, ty: Ty) -> Sigma<Ty> {
    let mut sigma = Sigma::default();
    sigma.insert(var, ty);
    sigma
}

/// `[int | a]` with `a` a non-empty list of ints is an int followed by at
/// least one more: `[1]` is not in it, and `[1, 2]` is.
#[test]
fn a_cell_instantiated_with_a_non_empty_tail_excludes_the_one_element_list() {
    let mut t = Types::new();
    let (int, empty) = (t.int(), t.empty_list());
    let a = t.type_var(TypeVarId(0));
    let open = t.cons_cell(int, a);
    let several = t.non_empty_list(int);

    let instantiated = t.instantiate(&open, &sigma_of(TypeVarId(0), several));

    let one_element = t.cons_cell(int, empty);
    let two_elements = t.cons_cell(int, one_element);
    assert!(
        !t.is_subtype(&one_element, &instantiated),
        "a tail that is never empty leaves no one-element list"
    );
    assert!(
        t.is_subtype(&two_elements, &instantiated),
        "two elements are a cell over one"
    );
    assert_eq!(
        instantiated,
        t.cons_cell(int, several),
        "the cell written over the tail directly"
    );
}

/// A cell's cells and ending are read from its head and tail, so writing a
/// tail into a variable gives the cell the constructor builds over that tail.
#[test]
fn instantiating_a_cell_gives_the_id_of_building_it() {
    let mut t = Types::new();
    let (int, empty) = (t.int(), t.empty_list());
    let a = t.type_var(TypeVarId(0));
    let open = t.cons_cell(empty, a);
    let tails = [t.non_empty_list(int), t.list(int), t.cons_cell(int, empty)];

    for tail in tails {
        let instantiated = t.instantiate(&open, &sigma_of(TypeVarId(0), tail));
        let built = t.cons_cell(empty, tail);
        assert!(t.is_equivalent(&instantiated, &built));
        assert_eq!(instantiated, built, "tail {}", t.display(&tail));
    }
}

/// A function of `[int | a]` with `a` a non-empty list of ints takes lists of
/// two or more. Reading its argument as every non-empty list would call it a
/// function that also takes `[1]`, which is a smaller set of functions.
#[test]
fn an_arrow_over_an_instantiated_cell_takes_only_the_lists_the_cell_holds() {
    let mut t = Types::new();
    let int = t.int();
    let a = t.type_var(TypeVarId(0));
    let cell = t.cons_cell(int, a);
    let open = t.arrow(&[cell], int);
    let several = t.non_empty_list(int);

    let instantiated = t.instantiate(&open, &sigma_of(TypeVarId(0), several));

    let two_or_more = t.cons_cell(int, several);
    let built = t.arrow(&[two_or_more], int);
    let over_every_non_empty_list = t.arrow(&[several], int);
    assert!(
        !t.is_subtype(&instantiated, &over_every_non_empty_list),
        "nothing says the function takes a one-element list"
    );
    assert_eq!(instantiated, built, "the arrow written over the cell directly");
}

/// A clause over `[int | a]` whose `a` is bounded by the non-empty lists of
/// ints takes lists of two or more: reading the bound into the tail builds
/// the cell over it.
#[test]
fn a_clause_domain_over_a_cell_with_a_bounded_tail_excludes_the_one_element_list() {
    let mut t = Types::new();
    let (int, empty) = (t.int(), t.empty_list());
    let a = t.type_var(TypeVarId(0));
    let open = t.cons_cell(int, a);
    let several = t.non_empty_list(int);

    let domain = t.clause_domain_envelope(open, &sigma_of(TypeVarId(0), several));

    let one_element = t.cons_cell(int, empty);
    assert!(
        !t.is_subtype(&one_element, &domain),
        "a tail that is never empty leaves no one-element list"
    );
    assert_eq!(
        domain,
        t.cons_cell(int, several),
        "the cell written over the bound directly"
    );
}
