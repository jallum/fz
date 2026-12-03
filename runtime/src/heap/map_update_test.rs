use super::Heap;
use crate::any_value::{AnyValue, AnyValueRef, MAP_FLAT_MAX, Stored, ValueKind};
use crate::counting::Counting;
use crate::heap::{Schema, SchemaRegistry};
use crate::module_name::ModuleName;
use crate::process::Node;
use crate::term::{NumericMode, TermComparator};
use std::cell::RefCell;
use std::rc::Rc;

struct Fixture {
    heap: Heap,
    node: Rc<Node>,
    schemas: Rc<RefCell<SchemaRegistry>>,
    point: u32,
}

/// A heap with `%Pt{x, y}` registered.
fn fixture() -> Fixture {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let node = Rc::new(Node::empty().with_counting(Counting::MEMORY));
    let heap = Heap::with_node(1 << 16, Rc::clone(&schemas), Rc::clone(&node));
    let point = heap.register_schema(Schema::named_struct(
        ModuleName::from_segments(vec!["Pt".to_string()]),
        ["x".to_string(), "y".to_string()],
    ));
    Fixture {
        heap,
        node,
        schemas,
        point,
    }
}

fn map_ref(word: u64) -> AnyValueRef {
    match AnyValue::decode_tagged_heap_bits(word).expect("a map word") {
        AnyValue::HeapRef(map) => map,
        other => panic!("{other:?} is not a map"),
    }
}

impl Fixture {
    fn atom(&self, name: &str) -> AnyValue {
        AnyValue::atom(self.node.intern_atom(name))
    }

    fn map(&mut self, entries: &[(AnyValue, AnyValue)]) -> AnyValueRef {
        map_ref(self.heap.alloc_map_slots(entries))
    }

    fn point(&mut self, x: AnyValue, y: AnyValue) -> AnyValueRef {
        let object = self.heap.alloc_struct(self.point);
        unsafe {
            self.heap.write_field_slot(object, 0, x);
            self.heap.write_field_slot(object, 8, y);
        }
        AnyValueRef::from_heap_object(ValueKind::STRUCT, object).expect("struct ref")
    }

    /// `%{base | key => value, ...}` as compiled code asks for it: one copy,
    /// then one store per entry. `None` when a key is missing.
    fn update(&mut self, base: AnyValueRef, entries: &[(AnyValue, AnyValue)]) -> Option<AnyValueRef> {
        let mut map = self.heap.map_update_copy(base);
        for (key, value) in entries {
            map = unsafe { self.heap.map_update_store(map, Stored::of(*key), Stored::of(*value)) };
        }
        (map != 0).then(|| map_ref(map))
    }

    fn entries(&self, map: AnyValueRef) -> Vec<(AnyValue, AnyValue)> {
        self.heap.map_view_entries(self.heap.expect_map_layout(map, "test"))
    }

    fn same(&self, left: AnyValueRef, right: AnyValueRef) -> bool {
        let schemas = self.schemas.borrow();
        TermComparator::new(&self.node, &schemas).equal(
            AnyValue::HeapRef(left),
            AnyValue::HeapRef(right),
            NumericMode::Strict,
        )
    }

    /// One value of each kind that a map holds by reference, and one of each
    /// that it holds as a word.
    fn values(&mut self) -> Vec<AnyValue> {
        let list = AnyValue::HeapRef(self.heap.alloc_list_cons_any(AnyValue::int(1), AnyValue::EmptyList));
        let binary = self.heap.alloc_bitstring(b"a binary too long to be a view", 240);
        let inner = AnyValue::HeapRef(self.map(&[(AnyValue::int(1), AnyValue::int(2))]));
        let point = AnyValue::HeapRef(self.point(AnyValue::int(3), AnyValue::int(4)));
        vec![
            list,
            binary,
            inner,
            point,
            AnyValue::int(9),
            self.atom("value"),
            AnyValue::float(1.5),
        ]
    }

    /// One key of each kind, in no particular order.
    fn keys(&mut self) -> Vec<AnyValue> {
        vec![
            AnyValue::int(7),
            self.atom("zeta"),
            self.atom("alpha"),
            self.heap.alloc_bitstring(b"key", 24),
            self.heap.alloc_bitstring(b"a key of more than one word", 216),
            AnyValue::float(2.5),
            AnyValue::HeapRef(self.heap.alloc_list_cons_any(AnyValue::int(0), AnyValue::EmptyList)),
            AnyValue::int(-3),
        ]
    }
}

/// An update is the map a put of each entry would make, for a base of every
/// layout a map has, keys of every kind and values of every kind; and it
/// leaves the base as it was. The put shares the search but not the copy.
#[test]
fn an_update_makes_the_map_its_puts_would_and_leaves_the_base() {
    let mut f = fixture();
    let keys = f.keys();
    let values = f.values();
    for size in [1, 3, 8, 9, 17, MAP_FLAT_MAX, MAP_FLAT_MAX + 5] {
        let mut entries: Vec<_> = keys.iter().map(|key| (*key, AnyValue::int(0))).collect();
        entries.extend((entries.len()..size).map(|i| (AnyValue::int(100 + i as i64), AnyValue::int(0))));
        entries.truncate(size);
        let base = f.map(&entries);
        let before = f.entries(base);
        for (i, (key, _)) in entries.iter().enumerate() {
            let puts = [
                (*key, values[i % values.len()]),
                (entries[0].0, values[(i + 1) % values.len()]),
            ];
            let updated = f.update(base, &puts).expect("every key is present");
            let mut expected = entries.clone();
            expected.extend(puts);
            let expected = f.map(&expected);
            assert!(
                f.same(updated, expected),
                "{size} entries, {key:?}: {:?}",
                f.entries(updated)
            );
            assert_ne!(updated.raw_word(), base.raw_word(), "an update is a new map");
        }
        assert_eq!(f.entries(base), before, "{size} entries: the base is untouched");
    }
}

/// `%{map | k: v}` with no `k` in `map` makes no map, wherever in the update
/// the missing key stands and whatever the base's layout.
#[test]
fn an_update_naming_a_missing_key_makes_no_map() {
    let mut f = fixture();
    let (x, z) = (f.atom("x"), f.atom("z"));
    let point = f.point(AnyValue::int(1), AnyValue::int(2));
    let flat = f.map(&[(x, AnyValue::int(1))]);
    let wide: Vec<_> = (0..MAP_FLAT_MAX as i64 + 8)
        .map(|i| (AnyValue::int(i), AnyValue::int(i)))
        .chain([(x, AnyValue::int(1))])
        .collect();
    let trie = f.map(&wide);
    for base in [point, flat, trie] {
        for puts in [
            vec![(z, AnyValue::int(0))],
            vec![(z, AnyValue::int(0)), (x, AnyValue::int(9))],
            vec![(x, AnyValue::int(9)), (z, AnyValue::int(0))],
            vec![(AnyValue::float(1.0), AnyValue::int(0))],
        ] {
            assert!(f.update(base, &puts).is_none(), "a miss anywhere answers no map");
        }
    }
}

/// An update of a struct's fields is that struct with the fields replaced.
/// Naming the module it already has changes nothing; naming another leaves a
/// map that holds the new module as an ordinary key, however many fields
/// were replaced before or after.
#[test]
fn an_update_of_a_struct_keeps_the_struct_unless_it_names_another_module() {
    let mut f = fixture();
    let (module_key, x, y) = (f.atom("__struct__"), f.atom("x"), f.atom("y"));
    let (own, other) = (f.atom("Elixir.Pt"), f.atom("Elixir.Far"));
    let point = f.point(AnyValue::int(1), AnyValue::int(2));

    let same = f
        .update(point, &[(module_key, own), (x, AnyValue::int(3))])
        .expect("every key is present");
    assert_eq!(same.tag(), ValueKind::STRUCT);
    assert_eq!(
        f.entries(same),
        vec![(module_key, own), (x, AnyValue::int(3)), (y, AnyValue::int(2))]
    );

    let moved = f
        .update(
            point,
            &[(x, AnyValue::int(3)), (module_key, other), (y, AnyValue::int(4))],
        )
        .expect("every key is present");
    assert_eq!(moved.tag(), ValueKind::MAP);
    assert_eq!(
        f.entries(moved),
        vec![(module_key, other), (x, AnyValue::int(3)), (y, AnyValue::int(4))]
    );
    assert_eq!(
        f.entries(point),
        vec![(module_key, own), (x, AnyValue::int(1)), (y, AnyValue::int(2))],
        "the original is untouched"
    );
}

/// The copy an update stores into is a published map from its first word, so
/// a collection that runs after the last store traces every value stored. A
/// list, a binary, a map and a struct are each moved by it, and the map and
/// the struct that were updated name them where they now are.
#[test]
fn what_an_update_stores_survives_a_collection() {
    let mut f = fixture();
    let keys: Vec<AnyValue> = (0..4).map(AnyValue::int).collect();
    let entries: Vec<_> = keys.iter().map(|key| (*key, AnyValue::int(0))).collect();
    let base = f.map(&entries);
    let values = f.values();
    let held: Vec<AnyValueRef> = values[..4]
        .iter()
        .map(|value| match value {
            AnyValue::HeapRef(held) => *held,
            other => panic!("{other:?} is held by reference"),
        })
        .collect();
    let puts: Vec<_> = keys.iter().copied().zip(values.iter().copied()).collect();
    let updated = f.update(base, &puts).expect("every key is present");
    let (x, y) = (f.atom("x"), f.atom("y"));
    let point = f.point(AnyValue::int(1), AnyValue::int(2));
    let struct_updated = f
        .update(point, &[(x, values[0]), (y, values[2])])
        .expect("every key is present");

    let mut roots = vec![updated, struct_updated];
    roots.extend(&held);
    drop(f.heap.collect(&mut roots));

    let moved = &roots[2..];
    assert!(
        held.iter()
            .zip(moved)
            .all(|(old, new)| old.raw_word() != new.raw_word()),
        "the collection moved every value"
    );
    let stored: Vec<_> = f.entries(roots[0]).into_iter().map(|(_, value)| value).collect();
    let now: Vec<_> = moved.iter().map(|held| AnyValue::HeapRef(*held)).collect();
    assert_eq!(stored, now, "the map names each value where it now is");
    let fields: Vec<_> = f
        .entries(roots[1])
        .into_iter()
        .skip(1)
        .map(|(_, value)| value)
        .collect();
    assert_eq!(fields, vec![now[0], now[2]], "and so does the struct");
    let fresh = f.values();
    let expected: Vec<_> = keys.iter().copied().zip(fresh).collect();
    let expected = f.map(&expected);
    assert!(f.same(roots[0], expected), "{:?}", f.entries(roots[0]));
}
