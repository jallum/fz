//! Cheney tracing: scan each copied object and forward its child edges.

use std::ops::ControlFlow;

use super::forward::Tracer;
use crate::any_value::{ContinuationEdge, ListCons, ValueKind, closure_is_continuation, continuation_for_each_edge};
use crate::heap::edges::for_each_edge;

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

    /// Scan the cell region by address until the scan catches up with the
    /// copy. A copied cell's tail was made final as its spine was copied, so
    /// only its head is left to forward; a head that may move ends the run,
    /// since forwarding it can copy more cells.
    #[inline(always)]
    fn scan_cells(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.data_scan = true;
        }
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

    /// Forward every value the copied object at `obj` holds.
    #[inline]
    fn trace(&mut self, obj: *mut u8, kind: ValueKind) {
        if kind == ValueKind::CLOSURE && unsafe { closure_is_continuation(obj as *const u8) } {
            return self.trace_continuation(obj);
        }
        let _ = unsafe {
            // Each slot's forwarding is inlined at its load, as the scan's speed
            // depends on it, rather than left to the optimizer's choice.
            for_each_edge(
                obj,
                kind,
                self.schemas,
                #[inline(always)]
                |slot, kind| {
                    self.forward_slot(slot, kind);
                    ControlFlow::Continue(())
                },
            )
        };
    }

    /// Whether a copied struct or map holds anything a collection may move.
    /// One that holds only immediates is finished at its copy and never listed.
    #[inline(always)]
    pub(super) fn has_movable_edge(&self, obj: *mut u8, kind: ValueKind) -> bool {
        unsafe {
            for_each_edge(obj, kind, self.schemas, |_, kind| {
                if kind.may_need_forwarding() {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            })
        }
        .is_break()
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
