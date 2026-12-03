//! A body frame's slots, read and written where they are.
//!
//! A body frame is a heap continuation closure that a chain of continuations
//! runs in. Slot 0 is the outer continuation; every slot holds its value as
//! the frame's `FrameShape` says.
//!
//! A frame a collection kept lives in an old block, and a write into it that
//! names a younger object would be invisible to the next minor collection. So
//! every write first asks whether the frame is a heap object in a young block,
//! by the age table; a literal frame is read-only program data and is not asked.
//! A frame that is literal or old is copied by the runtime to the tip, and the
//! write goes to the copy. A write answers the frame to use from then on.

use super::*;
use crate::fz_ir::FrameLane;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_module::Module;
use fz_runtime::any_value::{AnyValueRefPacking, CLOSURE_CODE_OFFSET};
use fz_runtime::ir_runtime::fz_frame_for_write;

impl<M: Module> CodegenFn<'_, '_, M> {
    /// Points the frame at `code`, the continuation that next runs in it. The
    /// code address is no heap reference, so the write is safe in an old frame.
    pub(super) fn frame_resume_at(&mut self, frame: ir::Value, code: ir::Value) {
        let address = access_pointer(self.b, frame);
        self.b
            .ins()
            .store(MemFlagsData::trusted(), code, address, CLOSURE_CODE_OFFSET);
    }

    /// The value in `slot` of the frame, held as `shape` holds it.
    pub(super) fn frame_load(
        &mut self,
        frame: ir::Value,
        shape: &FrameShape,
        slot: u32,
        lane: FrameLane,
    ) -> CodegenValue {
        let address = access_pointer(self.b, frame);
        self.load_slot(shape, address, slot as usize, lane_repr(lane))
    }

    /// Writes `capture` into the empty `slot` of the frame and answers the
    /// frame to use from here on.
    pub(super) fn frame_store(
        &mut self,
        frame: ir::Value,
        shape: &FrameShape,
        slot: u32,
        capture: ClosureCapture,
    ) -> ir::Value {
        let frame = self.frame_young_or_copy(frame);
        let address = access_pointer(self.b, frame);
        self.store_slot(shape, address, slot as usize, capture);
        frame
    }

    /// Overwrites a dead slot with nil, so the object it held is no longer
    /// reachable through the frame, and answers the frame to use from here on.
    pub(super) fn frame_clear(&mut self, frame: ir::Value, shape: &FrameShape, slot: u32) -> ir::Value {
        let frame = self.frame_young_or_copy(frame);
        let address = access_pointer(self.b, frame);
        self.store_nil_slot(shape, address, slot as usize);
        frame
    }

    /// `frame` when it is a heap object a collection has not kept, else the
    /// copy `fz_frame_for_write` answers. A literal frame is read-only program
    /// data, outside the age table, so it is asked about first.
    fn frame_young_or_copy(&mut self, frame: ir::Value) -> ir::Value {
        let process = self.process_arg();
        let age = self.b.create_block();
        let keep = self.b.create_block();
        let copy = self.b.create_block();
        let done = self.b.create_block();
        let result = self.b.append_block_param(done, types::I64);
        let literal = self
            .b
            .ins()
            .band_imm_u(frame, AnyValueRefPacking::current().literal_bit() as i64);
        self.b.ins().brif(literal, copy, &[], age, &[]);

        self.b.switch_to_block(age);
        self.b.seal_block(age);
        let address = address_value(self.b, frame);
        let young = self.emit_is_young(address);
        self.b.ins().brif(young, keep, &[], copy, &[]);

        self.b.switch_to_block(copy);
        self.b.seal_block(copy);
        self.b.set_cold_block(copy);
        let copied = runtime_call1!(self, fz_frame_for_write, [process, frame]);
        self.b.ins().jump(done, &[copied.into()]);

        self.b.switch_to_block(keep);
        self.b.seal_block(keep);
        self.b.ins().jump(done, &[frame.into()]);

        self.b.switch_to_block(done);
        self.b.seal_block(done);
        result
    }
}
