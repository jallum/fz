//! A widening only adds values: whatever a type held, its widening holds.

use super::*;

fn assert_widening_holds_its_input(t: &mut Types, input: Ty, widened: Ty, what: &str) {
    assert!(!t.is_empty(&input), "{what}: the witness holds a value");
    assert!(
        t.is_subtype(&input, &widened),
        "{what}: {} is not inside its widening {}",
        t.display(&input),
        t.display(&widened)
    );
}

/// `{atom, atom}` without `{:a, :a}`: a pair the subtraction leaves, such as
/// `{:b, :b}`, is still there once the literals are widened.
fn pairs_of_atoms_except_one_pair(t: &mut Types) -> Ty {
    let atom = t.atom();
    let a = t.atom_lit("a");
    let every_pair = t.tuple(&[atom, atom]);
    let one_pair = t.tuple(&[a, a]);
    t.difference(every_pair, one_pair)
}

#[test]
fn widening_literals_leaves_what_a_tuple_subtracts_as_it_was() {
    let mut t = Types::new();
    let input = pairs_of_atoms_except_one_pair(&mut t);
    let widened = t.widen_literals(&input);
    assert_widening_holds_its_input(&mut t, input, widened, "a tuple minus a literal tuple");
}

#[test]
fn widening_literals_leaves_what_a_list_subtracts_as_it_was() {
    let mut t = Types::new();
    let atom = t.atom();
    let a = t.atom_lit("a");
    let every_list = t.list(atom);
    let lists_of_a = t.list(a);
    let input = t.difference(every_list, lists_of_a);
    let widened = t.widen_literals(&input);
    assert_widening_holds_its_input(&mut t, input, widened, "a list minus a list of one literal");
}

#[test]
fn widening_literals_leaves_a_nested_subtraction_as_it_was() {
    let mut t = Types::new();
    let int = t.int();
    let inner = pairs_of_atoms_except_one_pair(&mut t);
    let input = t.tuple(&[int, inner]);
    let widened = t.widen_literals(&input);
    assert_widening_holds_its_input(&mut t, input, widened, "a tuple holding a subtraction");
}

/// `[int, binary...]`: a list of integers-or-binaries that starts with an
/// integer.
fn int_headed(t: &mut Types) -> Ty {
    let int = t.int();
    let binary = t.str_t();
    let cells = t.union(int, binary);
    let rest = t.list(cells);
    t.cons(int, rest)
}

/// A function that takes only integer-headed lists does not take every list
/// over the same cells, so its argument keeps its head.
#[test]
fn forgetting_list_heads_leaves_what_a_function_accepts_as_it_was() {
    let mut t = Types::new();
    let int = t.int();
    let accepted = int_headed(&mut t);
    let input = t.arrow(&[accepted], int);
    let widened = t.forget_list_heads(&input);
    assert_widening_holds_its_input(&mut t, input, widened, "a function over integer-headed lists");
}

#[test]
fn forgetting_list_heads_leaves_what_a_function_returns_as_it_was() {
    let mut t = Types::new();
    let int = t.int();
    let returned = int_headed(&mut t);
    let input = t.arrow(&[int], returned);
    assert_eq!(
        t.forget_list_heads(&input),
        input,
        "a callable's surface is what it states, not a value that reached it"
    );
}

/// Widening is for values that differ only in which atoms they name: the
/// result names none, so it is its own widening.
#[test]
fn a_widened_subtraction_names_no_literal() {
    let mut t = Types::new();
    let atom = t.atom();
    let input = pairs_of_atoms_except_one_pair(&mut t);
    let widened = t.widen_literals(&input);
    assert_eq!(widened, t.tuple(&[atom, atom]), "every pair of atoms");
    assert!(t.is_literal_blind(&widened));
}

/// A subtraction that names no literal takes the same values before and
/// after, so it stays.
#[test]
fn widening_literals_keeps_a_subtraction_that_names_no_literal() {
    let mut t = Types::new();
    let (atom, int) = (t.atom(), t.int());
    let either = t.union(atom, int);
    let every_pair = t.tuple(&[either, either]);
    let int_pairs = t.tuple(&[int, int]);
    let input = t.difference(every_pair, int_pairs);
    assert_eq!(t.widen_literals(&input), input);
}

#[test]
fn admitting_an_empty_list_does_not_enlarge_a_tuple_exclusion() {
    let mut t = Types::new();
    let any = t.any();
    let marker = t.atom_lit("marker");
    let empty = t.empty_list();
    let list = t.cons_cell(marker, empty);
    let pair = t.tuple(&[any, any]);
    let excluded = t.tuple(&[list, marker]);
    let allowed = t.difference(pair, excluded);
    let witness = t.tuple(&[empty, marker]);
    assert!(t.is_subtype(&witness, &allowed));

    let widened = t.with_empty_lists(allowed);
    assert!(t.is_subtype(&witness, &widened), "widening removed an admitted pair");
    assert!(t.is_disjoint(&excluded, &widened), "widening removed the exclusion");
}

#[test]
fn admitting_the_empty_list_keeps_the_order_of_a_nonempty_frame() {
    let mut t = Types::new();
    let marker = t.atom_lit("marker");
    let key = t.atom_lit("key");
    let empty = t.empty_list();
    let suffix = t.cons_cell(key, empty);
    let frame = t.cons_cell(marker, suffix);
    let other_suffix = t.cons_cell(marker, empty);
    let crossed = t.cons_cell(key, other_suffix);

    let widened = t.with_empty_lists(frame);
    assert!(t.is_subtype(&frame, &widened));
    assert!(t.is_subtype(&empty, &widened));
    assert!(t.is_disjoint(&crossed, &widened), "admitting [] reordered two cells");
    let surviving = t.difference(widened, empty);
    assert!(t.is_equivalent(&surviving, &frame));

    let nested = t.tuple(&[frame, marker]);
    let nested_widened = t.with_empty_lists(nested);
    let expected = t.tuple(&[widened, marker]);
    assert!(t.is_equivalent(&nested_widened, &expected));
}

#[test]
fn forgetting_list_heads_preserves_a_head_in_a_subtracted_tuple() {
    let mut t = Types::new();
    let (int, binary, atom, tag) = (t.int(), t.str_t(), t.atom(), t.atom_lit("tag"));
    let elem = t.union(int, binary);
    let flexible = t.list(elem);
    let headed = t.cons(int, flexible);
    let positive = t.tuple(&[atom, flexible]);
    let negative = t.tuple(&[tag, headed]);
    let input = t.difference(positive, negative);
    let widened = t.forget_list_heads(&input);
    assert_eq!(widened, input);
    assert!(t.is_disjoint(&widened, &negative));
}
