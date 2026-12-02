//! A struct, tuple or closure whose header compiled code writes itself.
//!
//! Compiled code places the object with `emit_place` and stores the words the
//! runtime used to store: a struct's schema id, or a closure's header and
//! code address, copied from the closure's read-only head (`closure_head`).
//! The captures and fields that follow are stored by the code
//! that builds the object, before any other code can read it.
//!
//! The runtime stores nothing into the object. The slots after the header are
//! written in full by the code that knows the values. The bytes after the last
//! slot only pad the object to whole 16-byte slots; nothing reads them, and a
//! struct's were never zeroed.
//!
//! A continuation frame is a closure, so it is placed here too, under its own
//! statistics kind: on the heap when a body frame, else pushed onto the region.

use super::closure_head::write_closure_head;
use super::place::emit_place;
use super::region::emit_region_push;
use super::*;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_module::FuncId;
use fz_runtime::any_value::ValueKind;
use fz_runtime::heap::HeapAllocKind;

/// An object placed on the heap: where it starts, and the ref word that names
/// it.
#[derive(Clone, Copy)]
pub(crate) struct Placed {
    pub(crate) address: ir::Value,
    pub(crate) reference: ir::Value,
}

/// Place a struct of `size` bytes and write its `header` word.
pub(super) fn emit_struct<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    header: u64,
    size: usize,
) -> Placed {
    let address = emit_place(body, HeapAllocKind::Struct, size);
    let header = body.b.ins().iconst(types::I64, header as i64);
    body.b.ins().store(MemFlagsData::trusted(), header, address, 0);
    Placed {
        address,
        reference: body.heap_ref_word_from_addr(address, ValueKind::STRUCT),
    }
}

/// Place a flat map of `size` bytes and write its `header` word. The tag
/// bytes, keys and values are the caller's.
pub(super) fn emit_flat_map<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    header: u64,
    size: usize,
) -> Placed {
    let address = emit_place(body, HeapAllocKind::Map, size);
    let header = body.b.ins().iconst(types::I64, header as i64);
    body.b.ins().store(MemFlagsData::trusted(), header, address, 0);
    Placed {
        address,
        reference: body.heap_ref_word_from_addr(address, ValueKind::MAP),
    }
}

/// Place a closure of `size` bytes, counted under `kind` (`Closure`, or
/// `Continuation` for a frame), and write its `header` word and the address of
/// `code`.
pub(super) fn emit_closure<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    kind: HeapAllocKind,
    header: u64,
    size: usize,
    code: FuncId,
) -> Placed {
    let address = emit_place(body, kind, size);
    write_closure_head(body, address, header, code);
    Placed {
        address,
        reference: body.heap_ref_word_from_addr(address, ValueKind::CLOSURE),
    }
}

/// Push a continuation frame of `size` bytes onto the process's region and
/// write its `header` word and the address of `code`.
pub(super) fn emit_region_closure<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    header: u64,
    size: usize,
    code: FuncId,
) -> Placed {
    let address = emit_region_push(body, size);
    write_closure_head(body, address, header, code);
    Placed {
        address,
        reference: body.heap_ref_word_from_addr(address, ValueKind::CLOSURE),
    }
}
