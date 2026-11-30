//! Cheney tracing: scan each copied object and forward its child edges.

use super::forward::Tracer;
use crate::any_value::{
    ContinuationEdge, ListCons, StructName, ValueKind, closure_capture_raw_kind, closure_capture_raw_slot,
    closure_captured_count, closure_is_continuation, continuation_for_each_edge, map_key_kind, map_keys_ptr,
    map_node_child_count, map_node_children_ptr, map_node_entry_count, map_tag_ptr, map_value_kind, map_values_ptr,
    struct_field_kind_slot, struct_field_raw_slot, struct_is_named, struct_schema_id,
};
use std::ptr::read;

impl Tracer<'_> {
    /// Scan every object the collection has copied, in copy order, forwarding
    /// what each one references, until the scan catches up with the copy
    /// frontier. The roots are forwarded first, so this runs once.
    pub(in super::super) fn scan(&mut self) {
        let mut scanned = 0;
        loop {
            self.scan_cells();
            let Some(&copied) = self.worklist.get(scanned) else {
                break;
            };
            scanned += 1;
            match copied.kind {
                ValueKind::MAP => self.trace_map(copied.ptr),
                ValueKind::CLOSURE => self.trace_closure(copied.ptr),
                ValueKind::STRUCT => self.trace_struct(copied.ptr),
                kind => unreachable!("only an object with edges is listed, not a {kind:?}"),
            }
        }
    }

    /// Scan the cell region by address until the scan catches up with the
    /// copy. A copied cell's tail was made final as its spine was copied, so
    /// only its head is left to forward; a head that may move ends the run,
    /// since forwarding it can copy more cells.
    #[inline(always)]
    fn scan_cells(&mut self) {
        'runs: while let Some((mut scan, limit)) = self.cells.unscanned_run() {
            while scan != limit {
                let cons = unsafe { &mut *(scan as *mut ListCons) };
                scan = unsafe { scan.add(16) };
                let kind = cons.head_kind();
                if kind.may_need_forwarding() {
                    self.cells.set_scan(scan);
                    unsafe { self.forward_slot(&raw mut cons.head, kind) };
                    continue 'runs;
                }
            }
            self.cells.set_scan(scan);
        }
    }

    #[inline]
    fn trace_struct(&mut self, obj: *mut u8) {
        let schema_id = unsafe { struct_schema_id(obj as *const u8) };
        let schemas = self.schemas;
        debug_assert_eq!(
            unsafe { struct_is_named(obj as *const u8) },
            schemas.get(schema_id).struct_name() == StructName::Named,
            "a struct's named bit is its schema's"
        );
        for (field, kind_offset) in schemas.get(schema_id).any_value_fields_with_kind_offsets() {
            let kind_slot = unsafe { struct_field_kind_slot(obj as *const u8, kind_offset) };
            let kind = ValueKind::new(unsafe { read(kind_slot) }).expect("struct field kind");
            unsafe { self.forward_slot(struct_field_raw_slot(obj as *const u8, field.offset), kind) };
        }
    }

    #[inline]
    fn trace_map(&mut self, obj: *mut u8) {
        let count = unsafe { map_node_entry_count(obj as *const u8) };
        let tags = unsafe { map_tag_ptr(obj as *const u8) };
        let keys = unsafe { map_keys_ptr(obj as *const u8, count) };
        let values = unsafe { map_values_ptr(obj as *const u8, count) };
        for i in 0..count {
            let tag = unsafe { read(tags.add(i)) };
            unsafe {
                self.forward_slot(keys.add(i), map_key_kind(tag));
                self.forward_slot(values.add(i), map_value_kind(tag));
            }
        }
        let children = unsafe { map_node_children_ptr(obj as *const u8) };
        for i in 0..unsafe { map_node_child_count(obj as *const u8) } {
            unsafe { self.forward_slot(children.add(i), ValueKind::MAP) };
        }
    }

    /// Whether a copied struct or map holds anything a collection may move.
    /// One that holds only immediates is finished at its copy and never listed.
    #[inline(always)]
    pub(super) fn has_movable_edge(&self, obj: *mut u8, kind: ValueKind) -> bool {
        if kind == ValueKind::MAP {
            map_has_movable_edge(obj)
        } else {
            self.struct_has_movable_edge(obj)
        }
    }

    #[inline(always)]
    fn struct_has_movable_edge(&self, obj: *mut u8) -> bool {
        let schema_id = unsafe { struct_schema_id(obj as *const u8) };
        self.schemas
            .get(schema_id)
            .any_value_fields_with_kind_offsets()
            .any(|(_, kind_offset)| {
                let kind = unsafe { read(struct_field_kind_slot(obj as *const u8, kind_offset)) };
                ValueKind::new(kind).expect("struct field kind").may_need_forwarding()
            })
    }

    #[inline]
    fn trace_closure(&mut self, obj: *mut u8) {
        if unsafe { closure_is_continuation(obj as *const u8) } {
            return self.trace_continuation(obj);
        }
        for idx in 0..unsafe { closure_captured_count(obj as *const u8) } {
            let (_, kind) = unsafe { closure_capture_raw_kind(obj as *const u8, idx) };
            unsafe { self.forward_slot(closure_capture_raw_slot(obj as *const u8, idx), kind) };
        }
    }

    /// A continuation frame holds ref words, which are forwarded as roots
    /// are, and stored pairs, which are forwarded by their kind words. Its raw
    /// words name nothing and are not read.
    #[inline]
    fn trace_continuation(&mut self, obj: *mut u8) {
        unsafe {
            continuation_for_each_edge(obj as *const u8, |edge| match edge {
                ContinuationEdge::Ref(slot) => self.forward_ref_word(slot),
                ContinuationEdge::Pair(slot, kind) => self.forward_slot(slot, kind),
            })
        };
    }
}

#[inline(always)]
fn map_has_movable_edge(obj: *mut u8) -> bool {
    if unsafe { map_node_child_count(obj as *const u8) } != 0 {
        return true;
    }
    let tags = unsafe { map_tag_ptr(obj as *const u8) };
    (0..unsafe { map_node_entry_count(obj as *const u8) }).any(|i| {
        let tag = unsafe { read(tags.add(i)) };
        map_key_kind(tag).may_need_forwarding() || map_value_kind(tag).may_need_forwarding()
    })
}
