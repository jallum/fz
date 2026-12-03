//! `for_each_edge` names exactly the slots that hold an object's values, each
//! with the kind stored beside it: the collector forwards
//! these slots, the send measurement counts what they reach and the deep copy
//! replaces them, so a slot missed here is a value all three miss.

use super::for_each_edge;
use crate::any_value::{
    AnyValue, ClosureDenotationId, EMPTY_LIST, MAP_FLAT_MAX, SlotLayout, ValueKind, closure_addr_from_tagged,
    closure_capture_raw_slot, map_addr_from_tagged, map_keys_ptr, map_node_child_count, map_node_children_ptr,
    map_node_entry_count, map_values_ptr,
};
use crate::heap::schema::SchemaRegistry;
use crate::heap::{Heap, SIZE_TABLE};
use std::cell::RefCell;
use std::ops::ControlFlow;
use std::rc::Rc;

fn heap() -> Heap {
    Heap::new(SIZE_TABLE[0], Rc::new(RefCell::new(SchemaRegistry::new())))
}

/// Every slot `for_each_edge` hands over for the object, with its kind.
fn edges(heap: &Heap, obj: *mut u8, kind: ValueKind) -> Vec<(*mut u64, ValueKind)> {
    let mut seen = Vec::new();
    let flow = unsafe {
        for_each_edge(obj, kind, &heap.schemas.borrow(), |slot, kind| {
            seen.push((slot, kind));
            ControlFlow::Continue(())
        })
    };
    assert!(flow.is_continue(), "a visit that never breaks runs to the end");
    seen
}

fn int_list(heap: &mut Heap) -> AnyValue {
    let bits = heap.alloc_list_cons_slot(AnyValue::int(1), EMPTY_LIST);
    AnyValue::heap_ptr(
        crate::any_value::list_addr_from_tagged(bits).expect("list addr"),
        ValueKind::LIST,
    )
}

/// A tuple names each of its fields, in field order, with the kind stored
/// beside it.
#[test]
fn a_struct_names_each_field_with_its_kind() {
    let mut heap = heap();
    let schema = heap.schemas.borrow_mut().tuple(3);
    let list = int_list(&mut heap);
    let obj = heap.alloc_struct(schema);
    unsafe {
        heap.write_field(obj, 0, AnyValue::int(7));
        heap.write_field(obj, 1, list);
        heap.write_field(obj, 2, AnyValue::atom(0));
    }
    let slot = |index| unsafe { obj.add(SlotLayout::slot_offset(index)) }.cast::<u64>();
    assert_eq!(
        edges(&heap, obj, ValueKind::STRUCT),
        vec![
            (slot(0), ValueKind::INT),
            (slot(1), ValueKind::LIST),
            (slot(2), ValueKind::ATOM),
        ]
    );
}

/// A flat map names each key then its value, entry by entry.
#[test]
fn a_flat_map_names_each_key_and_value_in_entry_order() {
    let mut heap = heap();
    let list = int_list(&mut heap);
    let bits = heap.alloc_map_slots(&[(AnyValue::int(1), AnyValue::int(2)), (AnyValue::int(3), list)]);
    let map = map_addr_from_tagged(bits).expect("map addr");
    let (keys, values) = unsafe { (map_keys_ptr(map, 2), map_values_ptr(map, 2)) };
    assert_eq!(edges(&heap, map, ValueKind::MAP), unsafe {
        vec![
            (keys, ValueKind::INT),
            (values, ValueKind::INT),
            (keys.add(1), ValueKind::INT),
            (values.add(1), ValueKind::LIST),
        ]
    });
}

/// A trie node names each child node as a map, then its own entries: a child
/// may move, so asking whether anything in the node moves stops at the first.
#[test]
fn a_trie_node_names_its_children_then_its_entries() {
    let mut heap = heap();
    let entries: Vec<_> = (0..=MAP_FLAT_MAX as i64 * 4)
        .map(|i| (AnyValue::int(i), AnyValue::int(-i)))
        .collect();
    let root = map_addr_from_tagged(heap.alloc_map_slots(&entries)).expect("map addr");
    let (count, children) = unsafe { (map_node_entry_count(root), map_node_child_count(root)) };
    assert!(children > 0, "a map this large is a trie whose root has children");
    let seen = edges(&heap, root, ValueKind::MAP);
    assert_eq!(seen.len(), 2 * count + children);
    let child_slots = unsafe { map_node_children_ptr(root) };
    let expected_children: Vec<_> = (0..children)
        .map(|i| (unsafe { child_slots.add(i) }, ValueKind::MAP))
        .collect();
    assert_eq!(seen[..children], expected_children[..]);
}

/// A closure names each capture; its header and code pointer hold no value.
#[test]
fn a_closure_names_each_capture() {
    let mut heap = heap();
    let list = int_list(&mut heap);
    let bits = heap.alloc_closure(ClosureDenotationId::user(0), 1, 2, 0, 0x7777, &[AnyValue::int(5), list]);
    let closure = closure_addr_from_tagged(bits).expect("closure addr");
    assert_eq!(edges(&heap, closure, ValueKind::CLOSURE), unsafe {
        vec![
            (closure_capture_raw_slot(closure, 0), ValueKind::INT),
            (closure_capture_raw_slot(closure, 1), ValueKind::LIST),
        ]
    });
}

/// A visit that breaks ends the enumeration there: the collector's "does
/// anything here move" stops at the first slot that may.
#[test]
fn a_break_ends_the_enumeration() {
    let mut heap = heap();
    let list = int_list(&mut heap);
    let bits = heap.alloc_closure(
        ClosureDenotationId::user(0),
        0,
        3,
        0,
        0x7777,
        &[list, AnyValue::int(5), AnyValue::int(6)],
    );
    let closure = closure_addr_from_tagged(bits).expect("closure addr");
    let mut visits = 0;
    let flow = unsafe {
        for_each_edge(closure, ValueKind::CLOSURE, &heap.schemas.borrow(), |_, kind| {
            visits += 1;
            if kind.may_need_forwarding() {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        })
    };
    assert!(flow.is_break());
    assert_eq!(visits, 1);
}
