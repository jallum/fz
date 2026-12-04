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

