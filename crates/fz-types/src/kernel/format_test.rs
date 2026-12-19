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
