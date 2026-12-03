//! Where an object keeps its values.
//!
//! A struct keeps a value in each value field (its raw fields hold none), a
//! map node in each key, each value and each child node, and a closure in each
//! capture. The collector, the send measurement and the deep copy all read an
//! object's values through `for_each_edge`, so each layout is spelled once.
//!
//! A continuation frame is not listed here: only the collector meets one, and
//! it reads the frame through `continuation_for_each_edge`. A list cell's one
//! value is its head, which each walker reads along its own spine loop.
//!
//! This is where a walker's per-kind edge loop ends in machine code.

use std::ops::ControlFlow;
use std::ptr::read;

use super::schema::SchemaRegistry;
use crate::any_value::{
    StructName, ValueKind, closure_capture_kind_slot, closure_capture_raw_slot, closure_captured_count,
    closure_is_continuation, map_key_kind, map_keys_ptr, map_node_child_count, map_node_children_ptr,
    map_node_entry_count, map_tag_ptr, map_value_kind, map_values_ptr, struct_field_kind_slot, struct_field_raw_slot,
    struct_is_named, struct_schema_id,
};

/// Hand `visit` every value slot of the object of `kind` at `obj`, with the
/// kind stored beside it, until `visit` breaks. A struct's schema is read from
/// `schemas`. A map node's child nodes come first, since each is a value that
/// may move: asking whether anything in a trie node moves stops at its first
/// child, without reading its entries.
///
/// Inlined into each caller, so each walker's loop compiles around its own
/// `visit`.
///
/// # Safety
/// `obj` is an initialized struct, map node or closure (not a continuation
/// frame) of `kind`, and a struct's schema is in `schemas`.
#[inline(always)]
pub(super) unsafe fn for_each_edge(
    obj: *mut u8,
    kind: ValueKind,
    schemas: &SchemaRegistry,
    mut visit: impl FnMut(*mut u64, ValueKind) -> ControlFlow<()>,
) -> ControlFlow<()> {
    unsafe {
        match kind {
            ValueKind::STRUCT => struct_edges(obj, schemas, &mut visit),
            ValueKind::MAP => map_edges(obj, &mut visit),
            ValueKind::CLOSURE => closure_edges(obj, &mut visit),
            kind => unreachable!("a {kind:?} has no values of its own to enumerate"),
        }
    }
}

/// Whether `kind` is one `for_each_edge` enumerates.
#[inline(always)]
pub(super) fn has_edges(kind: ValueKind) -> bool {
    matches!(kind, ValueKind::STRUCT | ValueKind::MAP | ValueKind::CLOSURE)
}

#[inline(always)]
unsafe fn struct_edges(
    obj: *mut u8,
    schemas: &SchemaRegistry,
    visit: &mut impl FnMut(*mut u64, ValueKind) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let schema = schemas.get(unsafe { struct_schema_id(obj) });
    debug_assert_eq!(
        unsafe { struct_is_named(obj) },
        schema.struct_name() == StructName::Named,
        "a struct's named bit is its schema's"
    );
    for (field, kind_offset) in schema.any_value_fields_with_kind_offsets() {
        let kind =
            ValueKind::new(unsafe { read(struct_field_kind_slot(obj, kind_offset)) }).expect("struct field kind");
        visit(unsafe { struct_field_raw_slot(obj, field.offset) }, kind)?;
    }
    ControlFlow::Continue(())
}

#[inline(always)]
unsafe fn map_edges(obj: *mut u8, visit: &mut impl FnMut(*mut u64, ValueKind) -> ControlFlow<()>) -> ControlFlow<()> {
    let children = unsafe { map_node_children_ptr(obj) };
    for i in 0..unsafe { map_node_child_count(obj) } {
        visit(unsafe { children.add(i) }, ValueKind::MAP)?;
    }
    let count = unsafe { map_node_entry_count(obj) };
    let tags = unsafe { map_tag_ptr(obj) };
    let keys = unsafe { map_keys_ptr(obj, count) };
    let values = unsafe { map_values_ptr(obj, count) };
    for i in 0..count {
        let tag = unsafe { read(tags.add(i)) };
        visit(unsafe { keys.add(i) }, map_key_kind(tag))?;
        visit(unsafe { values.add(i) }, map_value_kind(tag))?;
    }
    ControlFlow::Continue(())
}

#[inline(always)]
unsafe fn closure_edges(
    obj: *mut u8,
    visit: &mut impl FnMut(*mut u64, ValueKind) -> ControlFlow<()>,
) -> ControlFlow<()> {
    debug_assert!(
        !unsafe { closure_is_continuation(obj) },
        "a continuation frame is read through continuation_for_each_edge"
    );
    for i in 0..unsafe { closure_captured_count(obj) } {
        let kind = ValueKind::new(unsafe { read(closure_capture_kind_slot(obj, i)) }).expect("closure capture kind");
        visit(unsafe { closure_capture_raw_slot(obj, i) }, kind)?;
    }
    ControlFlow::Continue(())
}

#[cfg(test)]
#[path = "edges_boundary_test.rs"]
mod edges_boundary_test;
