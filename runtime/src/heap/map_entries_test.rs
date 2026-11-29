//! A map built from entries in any order is the map its distinct keys make,
//! each at its last value, whichever way the entries reach the builder.

use super::*;
use crate::any_value::{AnyValueRef, map_addr_from_tagged};
use crate::heap::SchemaRegistry;
use crate::term::{NumericMode, TermComparator};
use std::cell::RefCell;
use std::rc::Rc;

fn heap() -> Heap {
    Heap::new(4096, Rc::new(RefCell::new(SchemaRegistry::new())))
}

fn map_ref(bits: u64) -> AnyValueRef {
    AnyValueRef::from_heap_object(ValueKind::MAP, map_addr_from_tagged(bits).expect("a map")).expect("a map ref")
}

/// The map `entries` make, worked out apart from the builder: sorted by key
/// with the term comparator, a key repeated left once at its last value, and
/// published as entries already in key order.
pub(in crate::heap) fn reference(heap: &mut Heap, entries: &[(AnyValue, AnyValue)]) -> AnyValueRef {
    let kept = {
        let schemas = heap.schemas_registry();
        let schemas = schemas.borrow();
        let comparator = TermComparator::new(&heap.node, &schemas);
        let mut sorted = entries.to_vec();
        sorted.sort_by(|a, b| comparator.key_order_of(a.0, b.0));
        let mut kept: Vec<(AnyValue, AnyValue)> = Vec::new();
        for entry in sorted {
            match kept.last_mut() {
                Some(last) if comparator.key_order_of(last.0, entry.0).is_eq() => last.1 = entry.1,
                _ => kept.push(entry),
            }
        }
        kept
    };
    map_ref(heap.alloc_bulk_map_entries(&kept))
}

pub(in crate::heap) fn assert_same_map(heap: &Heap, left: AnyValueRef, right: AnyValueRef, context: &str) {
    let schemas = heap.schemas_registry();
    let schemas = schemas.borrow();
    let value = |map: AnyValueRef| AnyValue::from_ref(map).expect("a map value");
    let order = TermComparator::new(&heap.node, &schemas).compare(value(left), value(right), NumericMode::Strict);
    assert!(order.is_eq(), "{context}: the maps differ");
    let entries = |map| heap.map_view_entries(heap.expect_map_layout(map, "test"));
    assert_eq!(entries(left), entries(right), "{context}: the entries are in one order");
}

fn int_entries(keys: impl Iterator<Item = i64>) -> Vec<(AnyValue, AnyValue)> {
    keys.enumerate()
        .map(|(index, key)| (AnyValue::int(key), AnyValue::int(index as i64)))
        .collect()
}

/// Intent: entries make the map their distinct keys make, for each size either
/// side of the flat map's limit, for keys in order, in reverse order and
/// scattered, and for lists whose repeated keys leave a flat map's worth of
/// distinct keys, the last value of a repeated key kept.
#[test]
fn entries_make_the_map_their_distinct_keys_make() {
    let flat = MAP_FLAT_MAX as i64;
    let mut cases: Vec<(String, Vec<i64>)> = Vec::new();
    for count in [0, 1, 2, 8, flat - 1, flat, flat + 1, 64, 200, 1000] {
        cases.push((format!("{count} ascending"), (0..count).collect()));
        cases.push((format!("{count} descending"), (0..count).rev().collect()));
        cases.push((
            format!("{count} scattered"),
            (0..count).map(|i| (i * 7919) % count.max(1)).collect(),
        ));
    }
    for (count, distinct) in [(flat + 1, 2), (200, flat), (200, flat + 1), (500, 3)] {
        cases.push((
            format!("{count} entries of {distinct} keys"),
            (0..count).map(|i| i % distinct).collect(),
        ));
    }
    for (name, keys) in cases {
        let entries = int_entries(keys.into_iter());
        let mut heap = heap();
        let built = map_ref(heap.alloc_map_slots(&entries));
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, built, expected, &name);
    }
}

/// Intent: the entries of a map handed in as references make the same map as
/// the same entries handed in as values.
#[test]
fn entries_given_as_references_make_the_map_the_same_values_make() {
    for count in [3, 40] {
        let mut heap = heap();
        let atom = |heap: &Heap, name: String| AnyValue::atom(heap.node.intern_atom(&name));
        let entries: Vec<_> = (0..count)
            .rev()
            .chain(0..2)
            .map(|i| (atom(&heap, format!("key{i}")), atom(&heap, format!("value{i}"))))
            .collect();
        let refs: Vec<_> = entries
            .iter()
            .map(|&(key, value)| (key.ref_word(), value.ref_word()))
            .collect();
        let built = map_ref(heap.alloc_map_refs_bits(&refs));
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, built, expected, &format!("{count} entries as references"));
    }
}

/// Intent: keys of mixed kinds, atoms, and keys that repeat across a flat map
/// and a trie are ordered as a map orders them and merged as one key.
#[test]
fn atom_and_mixed_keys_are_in_term_order() {
    let mut heap = heap();
    let atom = |heap: &Heap, name: &str| AnyValue::atom(heap.node.intern_atom(name));
    let mut mixed = vec![
        (atom(&heap, "b"), AnyValue::int(1)),
        (AnyValue::int(3), AnyValue::int(2)),
        (AnyValue::float(1.5), AnyValue::int(3)),
        (atom(&heap, "a"), AnyValue::int(4)),
        (AnyValue::int(3), AnyValue::int(5)),
    ];
    let atoms: Vec<_> = (0..60)
        .map(|i| (atom(&heap, &format!("key{}", (i * 7) % 45)), AnyValue::int(i)))
        .collect();
    mixed.extend((0..60).map(|i| (AnyValue::int((i * 11) % 50), AnyValue::int(i))));
    for (name, entries) in [("atoms", atoms), ("mixed", mixed)] {
        let built = map_ref(heap.alloc_map_slots(&entries));
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, built, expected, name);
    }
}
