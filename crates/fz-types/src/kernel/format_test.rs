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
