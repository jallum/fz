//! A map built from a list of pairs is the map the entries it holds make,
//! whatever order they come in and however often a key repeats, and a value
//! that is no list of pairs is told apart in the order OTP words it.

use super::*;
use crate::any_value::{AnyValueRef, ListCons, Stored, ValueKind, heap_word_addr, map_addr_from_tagged};
use crate::heap::deep_copy::deep_copy_any_value;
use crate::heap::{Schema, SchemaRegistry};
use crate::term::{NumericMode, TermComparator};
use std::cell::RefCell;
use std::rc::Rc;

fn heap() -> Heap {
    Heap::new(4096, Rc::new(RefCell::new(SchemaRegistry::new())))
}

/// The list of `{key, value}` pairs, in the order given.
fn pair_list(heap: &mut Heap, entries: &[(AnyValue, AnyValue)]) -> AnyValue {
    let mut list = AnyValue::EmptyList;
    for &(key, value) in entries.iter().rev() {
        let pair = heap.alloc_tuple(&[key, value]);
        list = AnyValue::HeapRef(heap.alloc_list_cons_any(pair, list));
    }
    list
}

fn built(heap: &mut Heap, list: AnyValue) -> Result<AnyValueRef, PairListFault> {
    let bits = heap.alloc_map_from_pairs(Stored::of(list))?;
    Ok(AnyValueRef::from_heap_object(ValueKind::MAP, map_addr_from_tagged(bits).expect("a map")).expect("a map ref"))
}

/// What the map-building path every other caller uses makes of the same entries.
fn reference(heap: &mut Heap, entries: &[(AnyValue, AnyValue)]) -> AnyValueRef {
    let bits = heap.alloc_map_slots(entries);
    AnyValueRef::from_heap_object(ValueKind::MAP, map_addr_from_tagged(bits).expect("a map")).expect("a map ref")
}

fn assert_same_map(heap: &Heap, left: AnyValueRef, right: AnyValueRef, context: &str) {
    let schemas = heap.schemas_registry();
    let schemas = schemas.borrow();
    let value = |map: AnyValueRef| AnyValue::from_ref(map).expect("a map value");
    let order = TermComparator::new(&heap.node, &schemas).compare(value(left), value(right), NumericMode::Strict);
    assert!(order.is_eq(), "{context}: the maps differ");
    let entries = |map| heap.map_view_entries(heap.expect_map_layout(map, "test"));
    assert_eq!(entries(left), entries(right), "{context}: the entries are in one order");
}

fn int_pairs(keys: impl Iterator<Item = i64>) -> Vec<(AnyValue, AnyValue)> {
    keys.enumerate()
        .map(|(index, key)| (AnyValue::int(key), AnyValue::int(index as i64)))
        .collect()
}

/// Intent: a list of pairs makes the map the same entries make through the
/// path literals take, for each size either side of the flat map's limit and
/// for keys in order, in reverse order and scattered, so none of the ways the
/// builder tells an ordered run from an unordered one changes the answer.
#[test]
fn a_list_of_pairs_makes_the_map_its_entries_make() {
    for count in [0i64, 1, 2, 8, 31, 32, 33, 64, 200, 1000] {
        let orders: [(&str, Vec<i64>); 3] = [
            ("ascending", (0..count).collect()),
            ("descending", (0..count).rev().collect()),
            ("scattered", (0..count).map(|i| (i * 7919) % count.max(1)).collect()),
        ];
        for (name, keys) in orders {
            let entries = int_pairs(keys.into_iter());
            let mut heap = heap();
            let list = pair_list(&mut heap, &entries);
            let map = built(&mut heap, list).expect("pairs");
            let expected = reference(&mut heap, &entries);
            assert_same_map(&heap, map, expected, &format!("{count} {name} keys"));
        }
    }
}

/// Intent: a key given twice keeps the value of its last pair, whether the
/// repeats are neighbours, far apart, in a list that fits a flat map, or in
/// one so repeated that its distinct keys fit a flat map though the list does not.
#[test]
fn a_repeated_key_keeps_its_last_value() {
    let cases: [Vec<i64>; 5] = [
        vec![1, 1],
        vec![3, 1, 2, 1, 3],
        (0..40).map(|i| i % 7).collect(),
        (0..200).map(|i| i % 90).collect(),
        (0..500).map(|i| i % 3).collect(),
    ];
    for keys in cases {
        let entries = int_pairs(keys.iter().copied());
        let mut heap = heap();
        let list = pair_list(&mut heap, &entries);
        let map = built(&mut heap, list).expect("pairs");
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, map, expected, &format!("{} pairs", keys.len()));
    }
}

/// Intent: atoms are ordered by name, not by when they were made, and a list
/// mixing kinds of key is ordered as a map orders them.
#[test]
fn atom_keys_and_mixed_keys_are_in_term_order() {
    let mut heap = heap();
    let atom = |heap: &Heap, name: &str| AnyValue::atom(heap.node.intern_atom(name));
    let names = ["zebra", "apple", "mango", "kiwi", "banana"];
    let atoms: Vec<_> = names.iter().map(|name| (atom(&heap, name), AnyValue::int(1))).collect();
    let mixed: Vec<_> = vec![
        (atom(&heap, "b"), AnyValue::int(1)),
        (AnyValue::int(3), AnyValue::int(2)),
        (AnyValue::float(1.5), AnyValue::int(3)),
        (atom(&heap, "a"), AnyValue::int(4)),
        (AnyValue::int(3), AnyValue::int(5)),
    ];
    for entries in [atoms, mixed] {
        let list = pair_list(&mut heap, &entries);
        let map = built(&mut heap, list).expect("pairs");
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, map, expected, "atoms and mixed keys");
    }
}

/// Intent: the cheap comparisons the builder picks for keys of one kind order
/// them as term order does at its edges: negative integers before positive
/// ones and the extremes of the range in place, atoms whose names share their
/// first eight bytes, and an integer and a float of the same value, which are
/// two keys, not one.
#[test]
fn keys_of_one_kind_are_ordered_as_term_order_orders_them_at_its_edges() {
    let mut heap = heap();
    let atom = |heap: &Heap, name: &str| AnyValue::atom(heap.node.intern_atom(name));
    let signed = int_pairs([5, -1, i64::MIN, 0, i64::MAX, -300, 7].into_iter());
    let shared_prefix: Vec<_> = ["abcdefghz", "abcdefgh", "abcdefghb", "abcdefga", "abcdefghb"]
        .iter()
        .enumerate()
        .map(|(index, name)| (atom(&heap, name), AnyValue::int(index as i64)))
        .collect();
    let int_and_float = vec![
        (AnyValue::float(1.0), AnyValue::int(1)),
        (AnyValue::int(1), AnyValue::int(2)),
        (AnyValue::int(-2), AnyValue::int(3)),
        (AnyValue::float(-2.0), AnyValue::int(4)),
    ];
    for (name, entries) in [
        ("signed", signed),
        ("shared prefix", shared_prefix),
        ("int and float", int_and_float),
    ] {
        let list = pair_list(&mut heap, &entries);
        let map = built(&mut heap, list).expect("pairs");
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, map, expected, name);
    }
}

/// Intent: what is not a list of pairs is told apart as OTP tells it apart: no
/// list at all, then a list that does not end in `[]` however good its
/// elements are, then a proper list holding a non-pair.
#[test]
fn a_value_that_is_no_list_of_pairs_is_told_apart_as_otp_does() {
    let mut heap = heap();
    let pair = heap.alloc_tuple(&[AnyValue::int(1), AnyValue::int(2)]);
    let triple = heap.alloc_tuple(&[AnyValue::int(1), AnyValue::int(2), AnyValue::int(3)]);
    let cons =
        |heap: &mut Heap, head: AnyValue, tail: AnyValue| AnyValue::HeapRef(heap.alloc_list_cons_any(head, tail));
    let atom = AnyValue::atom(heap.node.intern_atom("tail"));

    let fault = |heap: &mut Heap, value: AnyValue| built(heap, value).err();
    assert_eq!(fault(&mut heap, AnyValue::int(1)), Some(PairListFault::NotAList));
    assert_eq!(fault(&mut heap, atom), Some(PairListFault::NotAList));

    let improper = cons(&mut heap, pair, atom);
    assert_eq!(fault(&mut heap, improper), Some(PairListFault::NotAProperList));
    let bad_then_improper = cons(&mut heap, AnyValue::int(1), atom);
    assert_eq!(
        fault(&mut heap, bad_then_improper),
        Some(PairListFault::NotAProperList),
        "an improper tail is reported before a non-pair"
    );

    let not_a_pair = cons(&mut heap, AnyValue::int(1), AnyValue::EmptyList);
    assert_eq!(fault(&mut heap, not_a_pair), Some(PairListFault::NotAPair));
    let wrong_arity = cons(&mut heap, triple, AnyValue::EmptyList);
    assert_eq!(fault(&mut heap, wrong_arity), Some(PairListFault::NotAPair));
    let late_non_pair = cons(&mut heap, AnyValue::int(2), AnyValue::EmptyList);
    let late_non_pair = cons(&mut heap, pair, late_non_pair);
    assert_eq!(fault(&mut heap, late_non_pair), Some(PairListFault::NotAPair));
}

/// Intent: a 2-tuple is a pair whichever way it came to exist, because every
/// way of making one asks the shared registry for the schema of arity 2 and the
/// registry has one. Other arities registered first, a schema registered by
/// hand, the registry's own lookup, and a copy into another process's heap
/// all give tuples that the pair check accepts.
#[test]
fn every_way_of_making_a_two_tuple_makes_a_pair() {
    let registry = Rc::new(RefCell::new(SchemaRegistry::new()));
    for arity in [3, 1, 0] {
        registry.borrow_mut().tuple(arity);
    }
    let mut sender = Heap::new(4096, Rc::clone(&registry));
    let mut receiver = Heap::new(4096, Rc::clone(&registry));

    let by_hand = sender.register_schema(Schema::tuple_of_arity(2));
    assert_eq!(registry.borrow_mut().pair(), by_hand, "one arity, one schema");
    assert_eq!(registry.borrow_mut().tuple(2), by_hand);

    let literal = sender.alloc_tuple(&[AnyValue::int(1), AnyValue::int(10)]);
    let copied = deep_copy_any_value(literal, &sender.view(), &mut receiver);
    let hand_made = receiver.alloc_tuple(&[AnyValue::int(2), AnyValue::int(20)]);

    for (heap, pairs) in [(&mut sender, [literal, literal]), (&mut receiver, [copied, hand_made])] {
        let tail = pair_list(heap, &[(AnyValue::int(3), AnyValue::int(30))]);
        let list = pairs.iter().rev().fold(tail, |rest, &pair| {
            AnyValue::HeapRef(heap.alloc_list_cons_any(pair, rest))
        });
        let map = built(heap, list).expect("a list of pairs");
        let entries = heap.map_view_entries(heap.expect_map_layout(map, "test"));
        assert_eq!(entries.len(), if pairs[0] == pairs[1] { 2 } else { 3 });
    }
}

/// Intent: a list a program carries as read-only data, whose words and whose
/// pairs' words carry the literal bit, makes the same map as the same list on
/// the heap, for a list that fits a flat map and for one that makes a trie. On
/// a host whose loads do not ignore the bit, reading such a word as an address
/// faults.
#[test]
fn a_list_of_literal_pairs_makes_the_map_its_entries_make() {
    let literal = crate::any_value::AnyValueRefPacking::current().literal_bit();
    for count in [3i64, 40] {
        let entries = int_pairs(0..count);
        let mut heap = heap();
        let list = pair_list(&mut heap, &entries);
        let mut stored = Stored::of(list);
        let mut cell = heap_word_addr(stored.word) as *mut ListCons;
        while !cell.is_null() {
            let cons = unsafe { &mut *cell };
            cons.head |= literal;
            cell = cons.tail_cell_addr() as *mut ListCons;
        }
        stored.word |= literal;
        let bits = heap.alloc_map_from_pairs(stored).expect("pairs");
        let map = AnyValueRef::from_heap_object(ValueKind::MAP, map_addr_from_tagged(bits).expect("a map"))
            .expect("a map ref");
        let expected = reference(&mut heap, &entries);
        assert_same_map(&heap, map, expected, &format!("{count} literal pairs"));
    }
}
