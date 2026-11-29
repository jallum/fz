use super::*;

/// A reference taken before many pushes still reads the same element after
/// them, though the table's own buffer has moved many times.
#[test]
fn an_element_read_before_pushes_is_still_valid_after_many() {
    let table = GrowOnly::new();
    table.push(Some(String::from("first")));
    let first = table.get(0).expect("first");
    let address = first as *const String;

    for index in 1..10_000 {
        table.push(Some(format!("element {index}")));
    }

    assert_eq!(first, "first");
    assert!(std::ptr::eq(first, table.get(0).expect("still there")));
    assert_eq!(address, first as *const String, "the element did not move");
    assert_eq!(table.get(9_999).expect("last"), "element 9999");
    assert_eq!(table.len(), 10_000);
}

/// An index with no element answers nothing, as does an index past the end.
#[test]
fn a_gap_and_an_index_past_the_end_have_no_element() {
    let table = GrowOnly::new();
    table.push(Some(1));
    table.push(None);
    table.push(Some(3));
    assert_eq!((table.get(0), table.get(1), table.get(2)), (Some(&1), None, Some(&3)));
    assert_eq!(table.get(3), None);
    assert_eq!(table.len(), 3);
}

/// Elements are dropped once, with the table.
#[test]
fn elements_drop_with_the_table() {
    use std::rc::Rc;
    let token = Rc::new(());
    let table = GrowOnly::new();
    for _ in 0..5 {
        table.push(Some(Rc::clone(&token)));
    }
    assert_eq!(Rc::strong_count(&token), 6);
    drop(table);
    assert_eq!(Rc::strong_count(&token), 1);
}
