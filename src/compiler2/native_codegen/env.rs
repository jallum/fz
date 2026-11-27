//! CodegenEnv (immutable per-module ctx) and CodegenCache (per-fn caches).

use super::*;
use crate::compiler2::NativeBody;
use crate::fast_hash::{HashMap, HashSet};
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
    pub(super) mid_flight_cont_tail_fn_ids: &'a HashMap<(u32, Vec<MidFlightArgShape>), MidFlightFns>,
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
/// - `used_vars`: all var IDs that appear as operands anywhere in the function;
///   unit-return extern results whose dest ID is absent skip the nil iconst.
/// - `if_only_conds`: var IDs whose only readers are branches: a Term::If
///   condition, or an argument of a Term::Goto to a single-predecessor block
///   whose parameter is itself such a var. Their boolean prims emit
///   ArgRepr::Condition (raw i8) instead of bool_to_fz, and those block
///   parameters are Conditions, so the tagged form is never materialised and
///   brif consumes the i8 directly.
#[derive(Default)]
pub(crate) struct CodegenCache {
    /// A continuation's own descriptor, which is the body frame it runs in
    /// when it runs in one.
    pub(super) own_continuation: Option<ir::Value>,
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
    /// Var IDs referenced anywhere in the function's IR. Unit-return
    /// extern results whose dest ID is absent here can skip the nil iconst.
    pub(super) used_vars: HashSet<u32>,
    /// The vars something reads (`ir_dce::live_vars`): a value that is only
    /// ever forwarded to block parameters nothing reads is not one.
    pub(super) live_vars: HashSet<u32>,
    /// Var IDs used exclusively as Term::If conditions — eligible for
    /// lazy bool_to_fz (stored as ArgRepr::Condition, materialised only
    /// if tagged_get is called).
    pub(super) if_only_conds: HashSet<u32>,
    /// Proven list refs already packed in the current block, keyed by fz block
    /// and source Var. CLIF values are only reused inside their defining block.
    pub(super) known_list_refs: HashMap<(BlockId, u32), ir::Value>,
}
