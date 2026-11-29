//! The two words every closure and continuation frame begins with.
//!
//! A closure starts with its header word and the address of its code, and
//! both are fixed where the closure is built. Each distinct pair is one
//! 16-byte read-only object laid out as those two words, and building a
//! closure copies it with one 16-byte load and one 16-byte store instead of
//! putting each word together in a register.

use super::CodegenError;
use super::fn_ctx::CodegenFn;
use super::static_object::{StaticAddress, data_addr, define_read_only_object};
use crate::fast_hash::HashMap;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_module::{DataId, FuncId, Module};
use fz_runtime::any_value::CLOSURE_CODE_OFFSET;

/// The bytes of a closure's head: its header word, then its code address.
const HEAD_BYTES: usize = 16;
const _: () = assert!(CLOSURE_CODE_OFFSET == 8, "the code address follows the header word");

/// The heads a module's closures have used so far.
#[derive(Default)]
pub(crate) struct ClosureHeads {
    objects: HashMap<(u64, FuncId), DataId>,
}

impl ClosureHeads {
    /// The object holding `header` and the address of `code`, emitted on first use.
    pub(crate) fn object<M: Module>(
        &mut self,
        jmod: &mut M,
        header: u64,
        code: FuncId,
    ) -> Result<DataId, CodegenError> {
        if let Some(object) = self.objects.get(&(header, code)) {
            return Ok(*object);
        }
        let name = format!(".fz_closure_head_{}", self.objects.len());
        let mut bytes = vec![0u8; HEAD_BYTES];
        bytes[..8].copy_from_slice(&header.to_le_bytes());
        let addresses = [(CLOSURE_CODE_OFFSET as usize, StaticAddress::Function(code))];
        let object = define_read_only_object(jmod, &name, bytes, &addresses)?;
        self.objects.insert((header, code), object);
        Ok(object)
    }
}

/// Write the header word and the address of `code` at the start of the
/// closure at `address`. The head object, every heap object and every handler
/// record start on a 16-byte boundary, so the 16-byte store is aligned and
/// never crosses a cache line.
pub(super) fn write_closure_head<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    address: ir::Value,
    header: u64,
    code: FuncId,
) {
    let object = body
        .scope
        .sites
        .borrow_mut()
        .closure_head(body.jmod, header, code)
        .unwrap_or_else(|error| panic!("{error}"));
    let image = data_addr(body.jmod, object, body.b);
    let head = body
        .b
        .ins()
        .load(types::I8X16, MemFlagsData::trusted().with_readonly(), image, 0);
    body.b.ins().store(MemFlagsData::trusted(), head, address, 0);
}

#[cfg(test)]
#[path = "closure_head_test.rs"]
mod closure_head_test;
