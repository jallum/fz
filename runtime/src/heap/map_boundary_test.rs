use super::Heap;
use crate::any_value::{AnyValue, AnyValueRef, MAP_FLAT_MAX, Stored};
use crate::counting::Counting;
use crate::heap::SchemaRegistry;
use crate::process::Node;
use crate::term::{NumericMode, TermComparator};
use std::cell::RefCell;
use std::rc::Rc;

fn next(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *seed >> 33
}

fn map_ref(word: u64) -> AnyValueRef {
    match AnyValue::decode_tagged_heap_bits(word).expect("a map word") {
        AnyValue::HeapRef(map) => map,
        other => panic!("{other:?} is not a map"),
    }
}

/// A put given stored words and kinds must make the map that building the
/// same entries from scratch makes, whatever the key's kind, wherever its
/// slot falls and whether the key was there. The builder sorts and
/// deduplicates on its own, so it shares neither the put's search nor its
/// copy. The put declines exactly the cases it leaves to the general path.
#[test]
fn a_stored_put_makes_the_map_its_entries_build() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let node = Rc::new(Node::empty().with_counting(Counting::MEMORY));
    let mut heap = Heap::with_node(1 << 16, Rc::clone(&schemas), Rc::clone(&node));
    let atoms: Vec<AnyValue> = ["zeta", "alpha", "mid", "beta", "omega", "kappa"]
        .iter()
        .map(|name| AnyValue::atom(node.intern_atom(name)))
        .collect();
    let mut seed = 42;
    let (mut replaced, mut inserted, mut declined) = (0, 0, 0);
    for round in 0..20_000 {
        let key_of = |heap: &mut Heap, seed: &mut u64| -> AnyValue {
            match next(seed) % 9 {
                0 | 1 => AnyValue::int((next(seed) % 12) as i64 - 4),
                2 | 3 => atoms[(next(seed) % 6) as usize],
                4 | 5 => {
                    let len = (next(seed) % 19) as usize;
                    let bytes: Vec<u8> = (0..len).map(|_| b'a' + (next(seed) % 2) as u8).collect();
                    heap.alloc_bitstring(&bytes, 8 * bytes.len() as u64)
                }
                6 => heap.alloc_bitstring(&[0xa0], 3 + next(seed) % 2),
                7 => AnyValue::HeapRef(
                    heap.alloc_list_cons_any(AnyValue::int((next(seed) % 3) as i64), AnyValue::EmptyList),
                ),
                _ => AnyValue::float((next(seed) % 3) as f64),
            }
        };
        let mut entries = Vec::new();
        for _ in 0..next(&mut seed) % 36 {
            entries.push((key_of(&mut heap, &mut seed), AnyValue::int(round)));
        }
        let base = map_ref(heap.alloc_map_slots(&entries));
        let base_count = heap.map_view_count(heap.expect_map_layout(base, "base"));
        let key = if !entries.is_empty() && next(&mut seed).is_multiple_of(2) {
            entries[(next(&mut seed) % entries.len() as u64) as usize].0
        } else {
            key_of(&mut heap, &mut seed)
        };
        let value = match next(&mut seed) % 4 {
            0 => AnyValue::int(7),
            1 => atoms[0],
            2 => heap.alloc_bitstring(b"value", 40),
            _ => AnyValue::float(1.5),
        };
        entries.push((key, value));
        let built = map_ref(heap.alloc_map_slots(&entries));
        let built_count = heap.map_view_count(heap.expect_map_layout(built, "built"));

        let put = heap.flat_put_stored(base.raw_word(), Stored::of(key), Stored::of(value));

        let float = matches!(key, AnyValue::Float(_)) || matches!(value, AnyValue::Float(_));
        let outgrows = built_count > MAP_FLAT_MAX;
        let Some(word) = put else {
            assert!(
                float || outgrows || base_count > MAP_FLAT_MAX,
                "round {round}: a put of {key:?} => {value:?} into {base_count} entries was declined"
            );
            declined += 1;
            continue;
        };
        assert!(
            !float && !outgrows,
            "round {round}: a put of {key:?} => {value:?} into {base_count} entries was taken"
        );
        if built_count == base_count {
            replaced += 1;
        } else {
            inserted += 1;
        }
        let made = map_ref(word);
        let schemas = schemas.borrow();
        let comparator = TermComparator::new(&node, &schemas);
        assert!(
            comparator.equal(AnyValue::HeapRef(made), AnyValue::HeapRef(built), NumericMode::Strict),
            "round {round}: {key:?} => {value:?} into {base_count} entries"
        );
        let stored = heap.map_view_entries(heap.expect_map_layout(made, "made"));
        assert_eq!(stored.len(), built_count, "round {round}: one entry per key");
        assert!(
            stored
                .windows(2)
                .all(|pair| comparator.key_order_of(pair[0].0, pair[1].0).is_lt()),
            "round {round}: keys stay in order"
        );
    }
    assert!(
        replaced > 3_000 && inserted > 3_000 && declined > 500,
        "every outcome is exercised: {replaced} replaced, {inserted} inserted, {declined} declined"
    );
}

/// A put through a key the map already holds replaces the value and keeps
/// the map's own key: the equal key the caller brought is not stored. Two
/// equal binaries can be different objects, so which one the map names is a
/// decision, and it is the one already there.
#[test]
fn a_put_through_an_equal_key_keeps_the_key_the_map_holds() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let node = Rc::new(Node::empty().with_counting(Counting::MEMORY));
    let mut heap = Heap::with_node(1 << 16, schemas, node);
    let held = heap.alloc_bitstring(b"a key of some length", 160);
    let other = heap.alloc_bitstring(b"zz", 16);
    let base = map_ref(heap.alloc_map_slots(&[(held, AnyValue::int(1)), (other, AnyValue::int(2))]));
    let brought = heap.alloc_bitstring(b"a key of some length", 160);
    assert_ne!(
        Stored::of(brought).word,
        Stored::of(held).word,
        "the two keys are different objects"
    );

    let put = heap
        .flat_put_stored(base.raw_word(), Stored::of(brought), Stored::of(AnyValue::int(9)))
        .expect("a flat map takes the put");

    let entries = heap.map_view_entries(heap.expect_map_layout(map_ref(put), "put"));
    let (key, value) = entries
        .iter()
        .find(|(_, value)| matches!(value, AnyValue::Int(9)))
        .expect("the put's value is stored");
    assert_eq!(Stored::of(*key).word, Stored::of(held).word, "the map's own key stays");
    assert!(matches!(value, AnyValue::Int(9)));
    assert_eq!(entries.len(), 2);
}
