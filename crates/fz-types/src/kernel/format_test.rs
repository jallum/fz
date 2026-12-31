use super::Types;

#[test]
fn a_positional_list_prints_its_empty_alternative() {
    let mut types = Types::new();
    let empty = types.empty_list();
    let marker = types.atom_lit("array");
    let saved = types.cons_cell(empty, empty);
    let frame = types.cons_cell(marker, saved);
    let optional = types.union(frame, empty);

    assert!(types.is_disjoint(&empty, &frame));
    assert!(!types.is_disjoint(&empty, &optional));
    assert_eq!(types.display(&frame), "[:array | [[] | []]]");
    assert_eq!(types.display(&optional), "([] | [:array | [[] | []]])");
}

fn doubling(types: &mut Types, depth: usize) -> super::Ty {
    let int = types.int();
    (0..depth).fold(int, |inner, _| types.tuple(&[inner, inner]))
}

/// A compound type repeated in a type is written once, as a binding, when
/// that is shorter than writing it out where it occurs; a small repeat stays
/// written out, so the common case reads as it always has.
#[test]
fn a_repeated_part_is_bound_only_where_that_is_shorter() {
    let mut types = Types::new();
    let small = doubling(&mut types, 2);
    let large = doubling(&mut types, 4);

    assert_eq!(types.display(&small), "{{int, int}, {int, int}}");
    assert_eq!(
        types.display(&large),
        "let $0 = {{int, int}, {int, int}} in {{$0, $0}, {$0, $0}}"
    );
}

/// A list type says whether it holds `[]`: two types that differ only there
/// never print alike. A form that names only the element reads as Elixir's
/// typespecs do (`[int]` may be empty, `[int, ...]` may not); a form that names
/// the first cell is non-empty by its spelling, and admits `[]` beside it.
#[test]
fn a_list_type_says_whether_it_holds_the_empty_list() {
    let mut types = Types::new();
    let (int, empty, a) = (types.int(), types.empty_list(), types.atom_lit("a"));

    let any_ints = types.list(int);
    let some_ints = types.non_empty_list(int);
    assert_ne!(any_ints, some_ints);
    assert_eq!(types.display(&any_ints), "[int]");
    assert_eq!(types.display(&some_ints), "[int, ...]");

    let ending_in_a = types.cons(int, a);
    let or_empty = types.union(ending_in_a, empty);
    let one_cell = types.cons_cell(int, a);
    assert_eq!(types.display(&ending_in_a), "[int, ... | :a]");
    assert_eq!(types.display(&or_empty), "([] | [int, ... | :a])");
    assert_eq!(
        types.display(&one_cell),
        "[int | :a]",
        "one cell is not a list of any length ending in :a, and does not print as one"
    );

    let headed = types.cons(a, any_ints);
    let headed_or_empty = types.union(headed, empty);
    assert_eq!(types.display(&headed), "[head: :a, cells: int | :a]");
    assert_eq!(types.display(&headed_or_empty), "([] | [head: :a, cells: int | :a])");
}
