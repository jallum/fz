//! Cheney tracing: scan each copied object and forward its child edges.

use super::forward::Tracer;
use crate::any_value::{ContinuationEdge, ValueKind, closure_is_continuation, continuation_for_each_edge};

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
            #[cfg(debug_assertions)]
            {
                self.data_scan = !(copied.kind == ValueKind::CLOSURE && unsafe { closure_is_continuation(copied.ptr) });
            }
            self.trace(copied.ptr, copied.kind);
        }
    }

    /// Forward every value the copied object at `obj` holds.
    #[inline]
    fn trace(&mut self, obj: *mut u8, kind: ValueKind) {
        if kind == ValueKind::CLOSURE && unsafe { closure_is_continuation(obj as *const u8) } {
            return self.trace_continuation(obj);
        }
        self.forward_edges(obj, kind);
    }

    /// A continuation frame holds ref words, which are forwarded as roots
    /// are, and stored pairs, which are forwarded by their kind words. Its raw
    /// words name nothing and are not read.
    #[inline]
    fn trace_continuation(&mut self, obj: *mut u8) {
        unsafe {
            continuation_for_each_edge(obj as *const u8, |edge| match edge {
                ContinuationEdge::Ref(slot) => self.forward_ref_word(slot),
                ContinuationEdge::Pair(slot, kind) => self.forward_frame_slot(slot, kind),
            })
        };
    }
}
