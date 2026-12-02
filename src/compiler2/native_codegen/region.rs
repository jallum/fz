//! Where a pending call's frame lives: the process's continuation region.
//!
//! A frame is pushed at the region's `top` and released with one store of the
//! frame's own address into `top`, which drops it and everything made after
//! it. The push reads `top`, adds the frame's size and compares the two
//! addresses' chunk windows with one exclusive-or and shift: a frame that ends
//! in the window it starts in fits. The room test needs nothing but the
//! pointer, so a region that owns no chunk, whose `top` is
//! [`REGION_EMPTY_TOP`], fails it for every size and the first push takes the
//! cold path. The new top is stored before the test, as the heap's tip is, so
//! the hot path is one straight run; the cold block puts the old top back and
//! calls the runtime's `fz_region_room`, a cold entry that moves `top` to the
//! next chunk and leaves the frame's address in the process's `cold_answer`.
//!
//! A `poison_dead_frames` build releases through the runtime instead, which
//! fills everything it drops with a dead word.

use super::*;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use fz_runtime::alloc_site::AllocSite;
use fz_runtime::heap::HeapAllocKind;
use fz_runtime::process_abi::PROCESS_REGION_TOP_OFFSET;
use fz_runtime::region::{REGION_CHUNK_SHIFT, fz_region_release_poisoning, fz_region_room};

/// Push `size` bytes (a multiple of 16) onto the region and answer the address
/// the frame starts at. The caller writes every word of the frame.
pub(super) fn emit_region_push<M: cranelift_module::Module>(body: &mut CodegenFn<'_, '_, M>, size: usize) -> ir::Value {
    let flags = MemFlagsData::trusted();
    let process = body.process_arg();
    let top = body.b.ins().load(types::I64, flags, process, PROCESS_REGION_TOP_OFFSET);
    let new_top = body.b.ins().iadd_imm_s(top, size as i64);
    let apart = body.b.ins().bxor(top, new_top);
    let crossed = body.b.ins().ushr_imm_u(apart, i64::from(REGION_CHUNK_SHIFT));
    body.b.ins().store(flags, new_top, process, PROCESS_REGION_TOP_OFFSET);
    let room = body.b.create_block();
    let placed = body.b.create_block();
    body.b.append_block_param(placed, types::I64);
    body.b.ins().brif(crossed, room, &[], placed, &[top.into()]);

    body.b.switch_to_block(room);
    body.b.seal_block(room);
    body.b.set_cold_block(room);
    let process = body.process_arg();
    body.b.ins().store(flags, top, process, PROCESS_REGION_TOP_OFFSET);
    let bytes = body.b.ins().iconst(types::I64, size as i64);
    let from_runtime = cold_entry_call!(body, fz_region_room, [process, bytes]);
    body.b.ins().jump(placed, &[from_runtime.into()]);

    body.b.switch_to_block(placed);
    body.b.seal_block(placed);
    let scope = body.scope;
    scope.sites.borrow_mut().count_alloc(
        body,
        AllocSite {
            kind: HeapAllocKind::Continuation,
            bytes: size as u32,
            function: scope.function.to_owned(),
        },
    );
    body.b.block_params(placed)[0]
}

/// Release the frame at `address` and everything pushed after it: one store.
/// A `poison_dead_frames` build asks the runtime, which also fills what is
/// dropped.
pub(super) fn emit_region_release<M: cranelift_module::Module>(body: &mut CodegenFn<'_, '_, M>, address: ir::Value) {
    let process = body.process_arg();
    if POISON_DEAD_FRAMES {
        runtime_call!(body, fz_region_release_poisoning, [process, address]);
        return;
    }
    body.b
        .ins()
        .store(MemFlagsData::trusted(), address, process, PROCESS_REGION_TOP_OFFSET);
}
