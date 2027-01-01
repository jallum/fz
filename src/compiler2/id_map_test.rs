use super::*;

fn id(n: u32) -> ValueId {
    ValueId::from_u32(n)
}

fn table_of<V>(value_count: usize, entries: impl IntoIterator<Item = (ValueId, V)>) -> ValueMap<V> {
    let mut table = ValueMap::for_values(value_count);
    table.extend(entries);
    table
}

/// A table answers exactly what a hash map keyed by the same ids would: the
/// last insert wins, a missing id is absent, and `len` counts present keys.
#[test]
fn behaves_like_a_map_over_sparse_ids() {
    let mut map = ValueMap::for_values(10);
    assert_eq!(map.insert(id(5), "five"), None);
    assert_eq!(map.insert(id(2), "two"), None);
    assert_eq!(map.insert(id(5), "FIVE"), Some("five"));

    assert_eq!(map.len(), 2);
    assert_eq!(map.get(&id(5)), Some(&"FIVE"));
    assert_eq!(map.get(&id(3)), None);
    assert_eq!(map.get(&id(900)), None);
}

/// A table spans the body it was made for and never grows: an id past the
/// body's count is a value of some other body.
#[test]
#[should_panic(expected = "outside a table over 4 values")]
fn a_value_beyond_the_body_is_refused() {
    ValueMap::for_values(4).insert(id(4), ());
}

/// A value the body mints is held at the next id, and the table spans it.
#[test]
fn a_minted_value_extends_the_span() {
    let mut map = table_of(2, [(id(1), 'a')]);
    assert_eq!(map.push('b'), id(2));
    assert_eq!(map.push('c'), id(3));
    assert_eq!(map.values().copied().collect::<String>(), "abc");
    map.insert(id(3), 'd');
    assert_eq!(map.len(), 3);
}

/// Iteration is by id, not by insertion or hash seed, so two runs over the
/// same facts see the same sequence.
#[test]
fn iterates_in_id_order() {
    let map = table_of(10, [(id(9), 'c'), (id(1), 'a'), (id(4), 'b')]);
    assert_eq!(map.keys().collect::<Vec<_>>(), vec![id(1), id(4), id(9)]);
    assert_eq!(map.values().copied().collect::<String>(), "abc");
    assert_eq!(map.into_iter().map(|(_, v)| v).collect::<String>(), "abc");
}

/// Equality is about the entries, not about the order they were written in.
#[test]
fn equality_is_about_the_entries() {
    let written = table_of(60, [(id(50), 'z'), (id(1), 'a')]);
    assert_eq!(written, table_of(60, [(id(1), 'a'), (id(50), 'z')]));
    assert_ne!(written, table_of(60, [(id(1), 'a'), (id(50), 'y')]));
    assert_ne!(written, table_of(60, [(id(1), 'a')]));
}

/// Clearing empties every slot and the table still spans its body.
#[test]
fn clearing_keeps_the_span() {
    let mut map = table_of(8, [(id(7), 'z')]);
    map.clear();
    assert!(map.is_empty());
    map.insert(id(7), 'y');
    assert_eq!(map.get(&id(7)), Some(&'y'));
}

/// A table made from another spans the same body.
#[test]
fn filter_map_spans_the_same_body() {
    let map = table_of(8, (0..4).map(|n| (id(n), n)));
    let mut odd = map.filter_map(|_, n| (n % 2 == 1).then_some(n * 10));
    assert_eq!(odd.iter().collect::<Vec<_>>(), vec![(id(1), &10), (id(3), &30)]);
    odd.insert(id(7), 70);
    assert_eq!(odd.len(), 3);
}

/// The entry API fills a missing slot once and counts it once.
#[test]
fn entry_fills_only_a_missing_slot() {
    let mut map = ValueMap::for_values(4);
    *map.entry(id(3)).or_insert(10) += 1;
    *map.entry(id(3)).or_insert(10) += 1;
    assert_eq!(map.get(&id(3)), Some(&12));
    assert_eq!(map.len(), 1);
}

/// An id a body dropped must fail where it is used, not stand for another entry.
#[test]
#[should_panic(expected = "ControlEntryId(1) is not in this table")]
fn reading_a_dropped_entry_by_its_id_is_refused() {
    let entry = ControlEntryId::from_u32;
    let kept = EntryMap::from_iter([(entry(0), 'a'), (entry(2), 'c')]);
    assert_eq!(kept[&entry(2)], 'c');
    let _ = kept[&entry(1)];
}

#[test]
#[should_panic(expected = "ControlEntryId(0) names two entries")]
fn two_entries_under_one_id_are_refused() {
    let entry = ControlEntryId::from_u32;
    EntryMap::from_iter([(entry(0), 'a'), (entry(0), 'b')]);
}
