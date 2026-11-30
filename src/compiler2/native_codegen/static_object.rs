//! Read-only data objects a program emits once and every process shares: static
//! struct literals, static closures and halt continuations.
//!
//! An object is plain bytes laid out like its heap twin, a header word first,
//! plus the addresses the linker or JIT fills in. It is 16-byte aligned so its
//! low nibble is clear (the forwarding marker owns that nibble), and it sits
//! outside every heap, so the collector and deep copy pass it by pointer.

use super::*;
use cranelift_codegen::ir::{self, InstBuilder, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use fz_runtime::any_value::{
    AnyValueRefPacking, ClosureDenotationId, ContinuationShape, closure_header_word, lambda_size_for_count,
};
use fz_runtime::park::{ReceiveClause, ReceiveSite};
use std::mem::{offset_of, size_of};

/// An address stored into an object's bytes.
#[derive(Clone, Copy)]
pub(crate) enum StaticAddress {
    Data(DataId),
    Function(FuncId),
}

/// Define a local, read-only, 16-byte aligned object of `bytes`, with each
/// `(offset, target)` word replaced by the target's address.
pub(crate) fn define_read_only_object<M: Module>(
    jmod: &mut M,
    name: &str,
    bytes: Vec<u8>,
    addresses: &[(usize, StaticAddress)],
) -> Result<DataId, CodegenError> {
    let data_id = jmod
        .declare_data(name, Linkage::Local, /*writable=*/ false, false)
        .map_err(|e| CodegenError::new(format!("declare {}: {}", name, e)))?;
    let mut desc = DataDescription::new();
    desc.define(bytes.into_boxed_slice());
    desc.set_align(16);
    for (offset, target) in addresses {
        match *target {
            StaticAddress::Data(target) => {
                let gv = jmod.declare_data_in_data(target, &mut desc);
                // A stored address names read-only data, so it carries the literal bit.
                desc.write_data_addr(*offset as u32, gv, AnyValueRefPacking::current().literal_bit() as i64);
            }
            StaticAddress::Function(target) => {
                let fref = jmod.declare_func_in_data(target, &mut desc);
                desc.write_function_addr(*offset as u32, fref);
            }
        }
    }
    jmod.define_data(data_id, &desc)
        .map_err(|e| CodegenError::new(format!("define {}: {}", name, e)))?;
    Ok(data_id)
}

/// Define a zero-capture closure whose code pointer is `code`.
pub(crate) fn define_static_closure<M: Module>(
    jmod: &mut M,
    name: &str,
    denotation: ClosureDenotationId,
    halt_kind: u32,
    arity: u32,
    code: FuncId,
) -> Result<DataId, CodegenError> {
    let header = closure_header_word(denotation, 0, halt_kind as u16, arity as u16);
    define_static_head(jmod, name, header, lambda_size_for_count(0), code)
}

/// Define a halt continuation: a continuation frame of no slots whose code
/// pointer is `code`, and whose header names the `halt_kind` of the value it
/// takes.
pub(crate) fn define_static_halt_continuation<M: Module>(
    jmod: &mut M,
    name: &str,
    halt_kind: u32,
    code: FuncId,
) -> Result<DataId, CodegenError> {
    let empty = ContinuationShape {
        words: 0,
        refs: 0,
        pairs: 0,
    };
    define_static_head(jmod, name, empty.header_word(halt_kind as u16), empty.size(), code)
}

fn define_static_head<M: Module>(
    jmod: &mut M,
    name: &str,
    header: u64,
    size: usize,
    code: FuncId,
) -> Result<DataId, CodegenError> {
    let mut bytes = vec![0u8; size];
    bytes[0..8].copy_from_slice(&header.to_le_bytes());
    define_read_only_object(jmod, name, bytes, &[(8, StaticAddress::Function(code))])
}

/// What a `receive` fixes at compile time, as codegen holds it.
pub(crate) struct ReceiveSiteLayout {
    pub(crate) matcher: FuncId,
    /// The `after` body's code.
    pub(crate) after: Option<FuncId>,
    pub(crate) pinned_count: u32,
    /// Where the frame holds the first pinned value, in bytes from its start.
    pub(crate) pinned_offset: u32,
    /// Each clause, in source order.
    pub(crate) clauses: Vec<ReceiveClauseLayout>,
}

/// What a receive clause fixes at compile time, as codegen holds it.
pub(crate) struct ReceiveClauseLayout {
    pub(crate) code: FuncId,
    /// Reads the clause's arguments out of its roots; absent when they are the roots.
    pub(crate) projector: Option<FuncId>,
    pub(crate) root_count: u32,
    pub(crate) argument_count: u32,
}

/// Define a receive's `ReceiveSite` record with its clauses behind it.
pub(crate) fn define_receive_site<M: Module>(
    jmod: &mut M,
    name: &str,
    site: &ReceiveSiteLayout,
) -> Result<DataId, CodegenError> {
    let header = size_of::<ReceiveSite>();
    let clause = size_of::<ReceiveClause>();
    let mut bytes = vec![0u8; header + clause * site.clauses.len()];
    let mut addresses = vec![(offset_of!(ReceiveSite, matcher), StaticAddress::Function(site.matcher))];
    let mut put = |offset: usize, value: u32| bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    put(offset_of!(ReceiveSite, clause_count), site.clauses.len() as u32);
    put(offset_of!(ReceiveSite, pinned_count), site.pinned_count);
    put(offset_of!(ReceiveSite, pinned_offset), site.pinned_offset);
    let root_arity = site.clauses.iter().map(|clause| clause.root_count).max().unwrap_or(0);
    put(offset_of!(ReceiveSite, root_arity), root_arity);
    if let Some(code) = site.after {
        addresses.push((offset_of!(ReceiveSite, after_code), StaticAddress::Function(code)));
    }
    for (i, layout) in site.clauses.iter().enumerate() {
        let at = header + i * clause;
        addresses.push((
            at + offset_of!(ReceiveClause, code),
            StaticAddress::Function(layout.code),
        ));
        if let Some(projector) = layout.projector {
            addresses.push((
                at + offset_of!(ReceiveClause, projector),
                StaticAddress::Function(projector),
            ));
        }
        put(at + offset_of!(ReceiveClause, root_count), layout.root_count);
        put(at + offset_of!(ReceiveClause, argument_count), layout.argument_count);
    }
    define_read_only_object(jmod, name, bytes, &addresses)
}

/// The address of `data_id` as an i64.
pub(crate) fn data_addr<M: Module>(jmod: &mut M, data_id: DataId, b: &mut FunctionBuilder<'_>) -> ir::Value {
    let gv = jmod.declare_data_in_func(data_id, b.func);
    b.ins().symbol_value(types::I64, gv)
}
