//! CodegenEnv (immutable per-module ctx) and CodegenCache (per-fn caches).

use super::*;
use crate::compiler2::{NativeBody, NativeEntryAbi};
use crate::fast_hash::{HashMap, HashSet, IndexMap};
use crate::fz_ir::{BlockId, ExternId, FnId, Module, Var};
use cranelift_codegen::ir::{self};
use cranelift_module::{DataId, FuncId};
use fz_runtime::any_value::{AnyValue, ValueKind};
use std::cell::RefCell;

/// The two functions one back-edge key owns.
#[derive(Clone, Copy)]
pub(crate) struct MidFlightFns {
    pub(super) resume: FuncId,
    pub(super) yield_stub: FuncId,
}

pub(crate) struct CodegenEnv<'a> {
    pub(super) surface: &'a NativeCodegenSurface<'a>,
    pub(super) module: &'a Module,
    pub(super) active_spec_id: u32,
    pub(super) active_body_fn_id: FnId,
    pub(super) active_body_name: &'a str,
    pub(super) fn_ids: &'a HashMap<u32, FuncId>,
    pub(super) callable_boundary_fn_ids: &'a HashMap<u32, FuncId>,
    /// The static closure object per zero-capture callable boundary.
    pub(super) static_closure_data_ids: &'a HashMap<u32, DataId>,
    /// Per back-edge key: the continuation a yielded loop resumes through and
    /// the stub the back edge tail-calls when its budget is spent.
    pub(super) mid_flight_cont_tail_fn_ids: &'a IndexMap<(u32, Vec<MidFlightArgShape>), MidFlightFns>,
    pub(super) tuple_schema_ids: &'a HashMap<usize, u32>,
    pub(super) named_schema_ids: &'a HashMap<fz_runtime::module_name::ModuleName, u32>,
    /// The bitstring literals this module has emitted.
    pub(super) bitstring_literals: &'a RefCell<BitstringLiterals>,
    /// The allocation sites this module's code has registered.
    pub(super) site_table: &'a RefCell<SiteTable>,
    pub(super) param_reprs: &'a [Vec<ArgRepr>],
    pub(super) return_diverges: &'a [bool],
    pub(super) cont_fns: &'a HashSet<FnId>,
    /// The machine functions that may raise: a call to one is followed by a
    /// check of the process for an unwind.
    pub(super) raising_machines: &'a HashSet<FnId>,
    /// Receive functions per ReceiveMatched site, keyed by `(parent_fn_id.0,
    /// block_id.0)`. Populated by the planned codegen declaration pass
    /// and consumed by the Term::ReceiveMatched arm in
    /// `compile_block_terminator` (`fn_addr` -> call site arg).
    pub(super) receive_dispatch_fn_ids: &'a HashMap<(u32, u32), super::receive::ReceiveFns>,
}

impl CodegenEnv<'_> {
    /// Where the allocation sites of the active body register.
    pub(super) fn site_scope(&self) -> super::site_table::SiteScope<'_> {
        super::site_table::SiteScope {
            sites: self.site_table,
            function: self.active_body_name,
        }
    }

    pub(super) fn body_id_for_fn(&self, fn_id: FnId) -> Option<u32> {
        self.surface.body_id_for_fn(fn_id)
    }

    pub(super) fn body_native(&self, codegen_id: u32) -> &NativeBody {
        self.surface.body(codegen_id).native_body
    }

    /// How the frame body `codegen_id` resumes in holds its slots: slot 0 is
    /// the outer continuation, then the stored pairs the runtime delivers (a
    /// receive's outcome and a handler's raise), then the captures as their
    /// entry params take them. A body frame holds the lanes it was placed with.
    pub(super) fn resume_frame_shape(&self, codegen_id: u32) -> FrameShape {
        let body = self.body_native(codegen_id);
        if let Some(frame) = &body.frame {
            return FrameShape::of_body_frame(frame);
        }
        let reprs = &self.param_reprs[codegen_id as usize];
        let (extras, arguments) = match body.entry_abi {
            NativeEntryAbi::Continuation { extra_params } => (extra_params, 0),
            NativeEntryAbi::RuntimeResume { arguments } => (0, arguments),
            NativeEntryAbi::Direct | NativeEntryAbi::Machine | NativeEntryAbi::Matcher => {
                panic!("body {codegen_id} is not a continuation and has no frame")
            }
        };
        let delivered = std::iter::repeat_n(Held::Pair, arguments);
        let captured = reprs[extras + arguments..].iter().copied().map(Held::of_repr);
        FrameShape::new(std::iter::once(Held::Ref).chain(delivered).chain(captured).collect())
    }

    /// The reprs a continuation's captures take, after the values its entry
    /// receives and the ones the runtime delivers. A body no code resumes (a
    /// handler or outcome that diverges, entered `Direct`) has none: its
    /// captures are held as refs.
    pub(super) fn continuation_capture_reprs(&self, codegen_id: u32) -> &[ArgRepr] {
        let lead = match self.body_native(codegen_id).entry_abi {
            NativeEntryAbi::Continuation { extra_params } => extra_params,
            NativeEntryAbi::RuntimeResume { arguments } => arguments,
            NativeEntryAbi::Direct | NativeEntryAbi::Machine | NativeEntryAbi::Matcher => return &[],
        };
        &self.param_reprs[codegen_id as usize][lead..]
    }

    /// The number of stored values the runtime delivers into the frame of
    /// continuation `codegen_id`.
    pub(super) fn runtime_resume_arguments(&self, codegen_id: u32) -> usize {
        match self.body_native(codegen_id).entry_abi {
            NativeEntryAbi::RuntimeResume { arguments } => arguments,
            _ => 0,
        }
    }

    /// The frame image a `try` pushes for its handler `codegen_id` capturing
    /// `captures` values: the handler's frame before a raise delivers its
    /// stored pairs, so only the outer continuation and the captures.
    pub(super) fn handler_image_shape(&self, codegen_id: u32, captures: usize) -> FrameShape {
        let reprs = self.continuation_capture_reprs(codegen_id);
        FrameShape::resume((0..captures).map(|i| reprs.get(i).copied().unwrap_or(ArgRepr::ValueRef)))
    }

    pub(super) fn active_native_body(&self) -> &NativeBody {
        self.body_native(self.active_spec_id)
    }

    pub(super) fn body_return_reprs(&self, codegen_id: u32) -> Vec<ArgRepr> {
        arg_reprs_from_compiler2(&self.body_native(codegen_id).return_reprs)
    }

    pub(super) fn active_value_types(&self) -> &HashMap<Var, crate::compiler2::Ty> {
        &self.active_native_body().value_types
    }
}

/// A read-only object the program emitted, and the kind of value it is.
#[derive(Clone, Copy)]
pub(crate) struct StaticObject {
    pub(super) data_id: DataId,
    pub(super) kind: ValueKind,
}

/// What a read-only aggregate holds in one slot: an immediate, or the address
/// of another read-only object. A heap reference is neither, so no aggregate
/// can hold one.
#[derive(Clone, Copy)]
pub(crate) enum StaticLiteralField {
    Scalar(AnyValue),
    Object(StaticObject),
}

/// Per-function mutable state threaded through `lower_prim` and
/// `emit_terminator`. Holds orthogonal caches and per-spec delivery plans:
///
/// - `const_cache`: per-block constant deduplication (avoids redundant iconst).
/// - `raw_int_consts`: raw i64 value for RawInt vars (drives box-int const fold).
/// - `static_scalar_consts` / `static_objects`: compile-time literal facts
///   for immutable aggregate literals whose storage may be emitted as static
///   data instead of heap construction.
/// - `extern_calls` / `extern_addrs`: FuncRef per extern per function, one for
///   calling it and one for taking its address.
/// - `runtime_funcs`: FuncRef per runtime helper per function, keyed by linker name.
/// - `uses`: how the function reads each var (`ir_dce::VarUses`). A
///   unit-return extern result nothing uses skips the nil iconst; a map nothing
///   reads is not built; a boolean prim only branches read emits
///   ArgRepr::Condition (raw i8) instead of bool_to_fz, and so does a block
///   parameter only branches read, so brif consumes the i8 directly.
#[derive(Default)]
pub(crate) struct CodegenCache {
    /// A continuation's own descriptor, which is the body frame it runs in
    /// when it runs in one.
    pub(super) own_continuation: Option<ir::Value>,
    /// How that body frame holds its slots.
    pub(super) frame_shape: Option<std::rc::Rc<FrameShape>>,
    /// Where a receive matcher writes the roots of the clause it answers: the
    /// buffer its caller hands it.
    pub(super) receive_roots: Option<ir::Value>,
    /// The block a tail call to the function itself jumps to, when the
    /// function has one.
    pub(super) loop_head: Option<ir::Block>,
    /// Cranelift values for small integer/atom constants, keyed by
    /// (block, value) so entries from sibling blocks are never reused.
    pub(super) const_cache: HashMap<(ir::Block, i64), ir::Value>,
    /// Raw (unboxed) i64 values for integer constants keyed by Var ID.
    pub(super) raw_int_consts: HashMap<u32, i64>,
    /// Canonical scalar values for source constants keyed by Var ID. These
    /// facts are compile-time data only; dynamic `Known` values are excluded.
    pub(super) static_scalar_consts: HashMap<u32, AnyValue>,
    /// The read-only object of each var that is a struct, tuple, map or short
    /// bitstring literal, which a literal aggregate can embed by data
    /// relocation.
    pub(super) static_objects: HashMap<u32, StaticObject>,
    /// Per-function counter for unique static object data symbols.
    pub(super) static_object_count: usize,
    /// FuncRef each extern is called through, deduplicated per function.
    pub(super) extern_calls: HashMap<ExternId, ir::FuncRef>,
    /// FuncRef each extern's address is taken through, deduplicated per
    /// function. It is never near: see `import_call_ref`.
    pub(super) extern_addrs: HashMap<ExternId, ir::FuncRef>,
    /// FuncRef for each runtime helper, keyed by its linker name and
    /// deduplicated per function.
    pub(super) runtime_funcs: HashMap<&'static str, ir::FuncRef>,
    /// How the function reads each var: which are used at all, which are
    /// live, and which only branches read.
    pub(super) uses: crate::ir_dce::VarUses,
    /// Proven list refs already packed in the current block, keyed by fz block
    /// and source Var. CLIF values are only reused inside their defining block.
    pub(super) known_list_refs: HashMap<(BlockId, u32), ir::Value>,
    /// The count field of a struct or tuple header already decoded, keyed by
    /// CLIF block and the object's ref, so a second field of the object read
    /// in the block does not load and decode the header again.
    pub(super) header_counts: HashMap<(ir::Block, ir::Value), ir::Value>,
}
