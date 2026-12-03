use super::closure_head::write_closure_head;
use super::inline_object::{Placed, emit_closure};
use super::*;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, condcodes::IntCC, types};
use cranelift_module::FuncId;
use fz_runtime::any_value::{CLOSURE_CAPTURES_OFFSET, CLOSURE_CODE_OFFSET};
use fz_runtime::handler_stack::handler_record_bytes;
use fz_runtime::heap::{HeapAllocKind, INLINE_ALLOC_LAYOUT};
use fz_runtime::ir_runtime::fz_handler_reserve;
use fz_runtime::process_abi::{PROCESS_HANDLER_END_OFFSET, PROCESS_HANDLER_TOP_OFFSET, PROCESS_HEAP_OFFSET};

/// Build a cont closure and answer its ref word: placed by `emit_place`, with
/// its header, code address, and every slot stored in place by inline code.
///
/// `shape` is how the continuation's frame holds its slots. Slot 0 is the
/// outer continuation and the user captures follow it; each holds the value as
/// the continuation's code reads it. The slots after the captures are the ones
/// a body frame fills later, and start nil.
pub(crate) fn build_cont_closure<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    outer_cont: ir::Value,
    cont_fid: FuncId,
    shape: &FrameShape,
    cap_bindings: &[ClosureCapture],
) -> ir::Value {
    let placed = place_cont_closure(body, shape, cont_fid);
    fill_cont_slots(body, placed.address, shape, outer_cont, cap_bindings);
    placed.reference
}

/// Push a `try`'s handler record onto the process's handler stack: the image
/// of the continuation `build_cont_closure` would build for the handler, in
/// place on the stack, followed by the trailer naming the record's size. The
/// stack's own room takes it inline; only a full stack calls the runtime, which
/// grows it. Nothing is built on the heap: a raise materializes the handler
/// from the record.
pub(crate) fn push_handler_record<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    outer_cont: ir::Value,
    cont_fid: FuncId,
    shape: &FrameShape,
    cap_bindings: &[ClosureCapture],
) {
    let record_bytes = handler_record_bytes(shape.size()) as i64;
    let address = reserve_handler_record(body, record_bytes);
    let flags = MemFlagsData::trusted();
    write_closure_head(body, address, shape.header_word(), cont_fid);
    fill_cont_slots(body, address, shape, outer_cont, cap_bindings);
    let trailer = body.b.ins().iconst(types::I64, record_bytes);
    body.b.ins().store(flags, trailer, address, (record_bytes - 8) as i32);
}

/// Pop the innermost handler record: the trailer under the stack's top names
/// how far the top falls.
pub(crate) fn pop_handler_record<M: cranelift_module::Module>(body: &mut CodegenFn<'_, '_, M>) {
    let flags = MemFlagsData::trusted();
    let process = body.process_arg();
    let top = body
        .b
        .ins()
        .load(types::I64, flags, process, PROCESS_HANDLER_TOP_OFFSET);
    let record_bytes = body.b.ins().load(types::I64, flags, top, -8);
    let below = body.b.ins().isub(top, record_bytes);
    body.b.ins().store(flags, below, process, PROCESS_HANDLER_TOP_OFFSET);
}

/// Reserve `record_bytes` on top of the handler stack and answer where they
/// start: inline while the stack has room, through `fz_handler_reserve` when
/// it is full.
fn reserve_handler_record<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    record_bytes: i64,
) -> ir::Value {
    let flags = MemFlagsData::trusted();
    let process = body.process_arg();
    let top = body
        .b
        .ins()
        .load(types::I64, flags, process, PROCESS_HANDLER_TOP_OFFSET);
    let end = body
        .b
        .ins()
        .load(types::I64, flags, process, PROCESS_HANDLER_END_OFFSET);
    let new_top = body.b.ins().iadd_imm_u(top, record_bytes);
    let fits = body.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, new_top, end);
    let inline = body.b.create_block();
    let runtime = body.b.create_block();
    let reserved = body.b.create_block();
    body.b.append_block_param(reserved, types::I64);
    body.b.ins().brif(fits, inline, &[], runtime, &[]);

    body.b.switch_to_block(runtime);
    body.b.seal_block(runtime);
    let bytes = body.b.ins().iconst(types::I64, record_bytes);
    let from_runtime = runtime_call1!(body, fz_handler_reserve, [process, bytes]);
    body.b.ins().jump(reserved, &[from_runtime.into()]);

    body.b.switch_to_block(inline);
    body.b.seal_block(inline);
    body.b.ins().store(flags, new_top, process, PROCESS_HANDLER_TOP_OFFSET);
    body.b.ins().jump(reserved, &[top.into()]);

    body.b.switch_to_block(reserved);
    body.b.seal_block(reserved);
    body.b.block_params(reserved)[0]
}

/// Store a continuation's slots at `address`: the outer continuation as slot
/// 0, the user captures after it, and nil in the slots a body frame fills
/// later.
fn fill_cont_slots<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    address: ir::Value,
    shape: &FrameShape,
    outer_cont: ir::Value,
    cap_bindings: &[ClosureCapture],
) {
    body.store_slot(shape, address, 0, ClosureCapture::RefWord(outer_cont));
    for (i, &capture) in cap_bindings.iter().enumerate() {
        body.store_slot(shape, address, i + 1, capture);
    }
    for slot in 1 + cap_bindings.len()..shape.slots() {
        body.store_nil_slot(shape, address, slot);
    }
}

/// Place an unfilled continuation closure of `shape` that resumes in `code`:
/// the header and code address are written, the slots are not.
pub(super) fn place_cont_closure<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    shape: &FrameShape,
    code: FuncId,
) -> Placed {
    emit_closure(
        body,
        HeapAllocKind::Continuation,
        shape.header_word(),
        shape.size(),
        code,
    )
}

/// Gives back the bytes of a frame that has been resumed.
///
/// A continuation is resumed at most once, so a frame that has been read is
/// dead. Collections run only at quantum end, so no collection sees the dead
/// frame between its reads and the release; a runnable process and a park
/// record take their continuation out of their own storage when they resume
/// it; and a try handler captures the outer continuation and is popped before
/// that continuation resumes. No ref names a slot of a frame: a frame holds
/// each ref word whole, and a pair or raw word read as a ref is boxed.
///
/// The dead frame is given back to the heap when it is the newest object. The
/// heap's object count falls with the frame; the allocation statistics count
/// allocations and keep it. Every slot is read into registers before this runs.
pub(crate) fn release_resumed_frame<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    frame: ir::Value,
    shape: &FrameShape,
) {
    let flags = MemFlagsData::trusted();
    let address = address_value(body.b, frame);
    if POISON_DEAD_FRAMES {
        poison_dead_frame(body, address, shape);
        return;
    }
    let end = body.b.ins().iadd_imm_s(address, shape.size() as i64);
    let heap = PROCESS_HEAP_OFFSET + INLINE_ALLOC_LAYOUT.bump_top as i32;
    let process = body.process_arg();
    let top = body.b.ins().load(types::I64, flags, process, heap);
    let at_tip = body.b.ins().icmp(IntCC::Equal, end, top);
    let new_top = body.b.ins().select(at_tip, address, top);
    body.b.ins().store(flags, new_top, process, heap);
}

/// The `poison_dead_frames` test feature builds a compiler whose released
/// frames are poisoned instead of given back; production builds pop.
pub(crate) const POISON_DEAD_FRAMES: bool = cfg!(feature = "poison_dead_frames");

/// The positive control of the poison test: a poisoned build that is asked to
/// read the outer continuation after the release, which must fail.
pub(crate) fn outer_cont_read_after_release() -> bool {
    POISON_DEAD_FRAMES && std::env::var_os("FZ_POISON_LATE_OUTER_READ").is_some()
}

/// Marks a released frame dead instead of giving it back, so that a read after
/// the resume fails loudly: a null code pointer and, in every slot word, a raw
/// word no address can mean.
fn poison_dead_frame<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    address: ir::Value,
    shape: &FrameShape,
) {
    let flags = MemFlagsData::trusted();
    let null = body.b.ins().iconst(types::I64, 0);
    body.b.ins().store(flags, null, address, CLOSURE_CODE_OFFSET);
    let dead_word = body.b.ins().iconst(types::I64, DEAD_FRAME_WORD as i64);
    for word in 0..shape.counts().words {
        body.b
            .ins()
            .store(flags, dead_word, address, CLOSURE_CAPTURES_OFFSET + (word * 8) as i32);
    }
}

const DEAD_FRAME_WORD: u64 = 0xDEAD_0000_0000_0008;
