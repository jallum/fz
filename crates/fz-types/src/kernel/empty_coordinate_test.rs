//! Equations in which some coordinate has no value.
//!
//! What such a coordinate leaves of the clause around it shows only in normal
//! form, and a member that comes out equal to another type is that type.

use super::*;

/// `X` is a cell whose head is a list starting with an `X`: a value would need
/// a smaller value of `X` inside it, so there is none.
#[test]
fn a_cell_headed_by_a_list_of_itself_denotes_nothing() {
    let mut t = Types::new();
    let solved = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let head = t.cons(me[0], me[0]);
        let tail = t.list(empty);
        vec![t.cons_cell(head, tail)]
    })[0];
    assert_eq!(solved, t.none(), "a value is finite");
}

/// `Y = {Y}` has no value, so `X = [] | {list(Y) | X, X}` is
/// `X = [] | {X, X}`: the lists of `Y` are only `[]`, which `X` holds. The
/// solver's node for `list(Y) | X` and its node for `X` are one member.
#[test]
fn a_node_that_adds_only_lists_of_nothing_is_the_member_it_adds_them_to() {
    let mut t = Types::new();
    let solved = t.recursive(2, |t, me| {
        let empty = t.empty_list();
        let lists_of_nothing = t.list(me[1]);
        let left = t.union(lists_of_nothing, me[0]);
        let pair = t.tuple(&[left, me[0]]);
        vec![t.union(empty, pair), t.tuple(&[me[1]])]
    });
    let (int, empty) = (t.int(), t.empty_list());
    let leaves = t.tuple(&[empty, empty]);
    let nested = t.tuple(&[leaves, empty]);
    let one_leaf_list = t.cons_cell(empty, empty);
    let listed = t.tuple(&[one_leaf_list, empty]);
    let of_int = t.tuple(&[int, empty]);
    for (value, held) in [
        (empty, true),
        (leaves, true),
        (nested, true),
        (one_leaf_list, false),
        (listed, false),
        (int, false),
        (of_int, false),
    ] {
        assert_eq!(t.is_subtype(&value, &solved[0]), held, "`{}`", t.display(&value));
    }
    assert_eq!(solved[1], t.none());
    let plain = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let pair = t.tuple(&[me[0], me[0]]);
        vec![t.union(empty, pair)]
    })[0];
    assert_eq!(solved[0], plain, "one meaning has one id");
}

/// The lists of `X` that are `[]`, or `[]`, are `[]`.
#[test]
fn a_list_of_itself_cut_down_to_the_empty_list_is_the_empty_list() {
    let mut t = Types::new();
    let solved = t.recursive(1, |t, me| {
        let (any, empty) = (t.any(), t.empty_list());
        let lists = t.list(me[0]);
        let not_empty = t.difference(any, empty);
        let only_empty = t.difference(lists, not_empty);
        vec![t.union(only_empty, empty)]
    })[0];
    assert_eq!(solved, t.empty_list());
}

/// `Y = {Y}` has no value, so a function from `Y` to `X` is called with
/// nothing and its result says nothing: `X` is every function of one
/// parameter, the type that `(none -> any)` already names.
#[test]
fn a_function_of_nothing_that_returns_itself_is_every_function_of_its_arity() {
    let mut t = Types::new();
    let (none, any) = (t.none(), t.any());
    let every = t.arrow(&[none], any);
    let solved = t.recursive(3, |t, me| {
        let atom = t.atom();
        let returns_itself = t.arrow(&[me[1]], me[0]);
        let returns_atom = t.arrow(&[me[1]], atom);
        vec![returns_itself, t.tuple(&[me[1]]), t.union(returns_itself, returns_atom)]
    });
    assert_eq!(solved[0], every);
    assert_eq!(solved[2], every, "both functions are every function");
}

/// `Y = {Y}` has no value, so `X` and `Z` differ only in how many functions
/// from `Y` they name, and each such function is every function of one
/// parameter: the two are one member.
#[test]
fn members_that_differ_only_in_functions_of_nothing_are_one_member() {
    let mut t = Types::new();
    let solved = t.recursive(3, |t, me| {
        let (empty, atom) = (t.empty_list(), t.atom());
        let pair = t.tuple(&[me[1], me[0]]);
        let returns_itself = t.arrow(&[me[2]], me[0]);
        let returns_atom = t.arrow(&[me[2]], atom);
        let one = t.union(empty, pair);
        let one = t.union(one, returns_itself);
        vec![t.union(one, returns_atom), one, t.tuple(&[me[2]])]
    });
    assert_eq!(solved[0], solved[1]);
    let empty = t.empty_list();
    let leaves = t.tuple(&[empty, empty]);
    assert!(t.is_subtype(&leaves, &solved[0]));
}
