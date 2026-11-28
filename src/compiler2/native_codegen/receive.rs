//! Selective-receive dispatch fn codegen.
//!
//! Emits the leaf dispatch fn for a `Term::ReceiveMatched`. The runtime
//! ABI matches `fz_runtime::park::MatcherFn` (see runtime/src/park.rs):
//!
//! ```text
//! extern "C" fn(
//!     process: *mut Process,
//!     msg_word: u64,
//!     msg_kind: u64,
//!     frame: u64,
//!     out: *mut Stored,
//! ) -> u32
//! ```
//!
//! - `process`: the receiving process the dispatch runs under.
//! - `msg_word`, `msg_kind`: the candidate message as the word and kind a
//!   container stores for it (`Stored`), so a number needs no box.
//! - `frame`: the arrival's frame closure. The dispatch reads the values in
//!   `Term::ReceiveMatched::pinned` out of the frame's last captures, in order.
//! - `out`: caller-supplied `[Stored; root_arity]`
//!   scratch buffer; the dispatch writes the winning clause's roots, the
//!   outermost subjects its arguments read (see `OutcomeRoots`).
//! - returns `0` on miss; `k > 0` is the 1-based clause index (caller
//!   indexes the site's `clauses[k-1]`).
//!
//! Each clause whose arguments are not its roots also has a projector, emitted
//! beside the dispatch fn, that the receiver calls with the roots to read the
//! arguments out of them:
//!
//! ```text
//! extern "C" fn(process: *mut Process, roots: *const Stored, out: *mut Stored)
//! ```
//!
//! It writes each argument at the receiving parameter slot in `out`.
//!
//! Production codegen consumes the cached AST-free `PatternDispatchPlan`
//! attached to `Term::ReceiveMatched`; it does not rebuild source clauses.

use super::value::CodegenValue;
use crate::ast::BitType;
use crate::dispatch_matrix::joins::{ArrivalState, DispatchJoins, DispatchLeaf};
use crate::dispatch_matrix::pattern::{
    GuardExtern, OutcomeRoots, PatternDispatchPlan, PatternGuardBinOp, PatternGuardDispatch, PatternGuardExpr,
    PatternGuardUnaryOp, guard_body_subjects,
};
use crate::dispatch_matrix::{
    BitstringFieldSize, BitstringShape, ComparisonValue, DispatchNode, EdgeEvidence, GraphNodeId, GroundValue,
    ListRegion, PinnedValueId, ProjectionKind, Region, SubjectId, SubjectSource,
};
use crate::fz_ir::{
    BitMatchField, ExternReturn, ExternTy, FieldLoad, FieldStart, Module, ModuleAtoms, ReceiveClause, Var,
};

use super::clif::{kind_field, kind_is_one_of};
use super::runtime_test::{
    ConstructionTest, KindEvidence, RuntimeTestEmitter, emit_runtime_type_branch, settled_by_lane,
};
use crate::fast_hash::HashMap;
use crate::runtime_type_predicate::{CallableShapes, RuntimeTypePredicate};
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, Signature,
    condcodes::{FloatCC, IntCC},
    types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage};
use fz_runtime::any_value::{AnyValueRef, FALSE_ATOM_ID, NIL_ATOM_ID, Stored, TRUE_ATOM_ID, ValueKind};
use fz_runtime::ir_runtime::{
    fz_binary_equals_literal, fz_bitstring_byte_size_of, fz_box_float_for_any, fz_box_int_for_any,
    fz_box_opaque_for_any, fz_bs_slice_ref, fz_function_arity, fz_list_is_cons, fz_map_is_map, fz_map_named_schema_ref,
    fz_map_size_of, fz_matcher_map_get_ref, fz_pinned_binary_segment_size, fz_receive_pinned_ref, fz_stored_ref,
    fz_struct_get_field_ref, fz_struct_get_named_field_ref, fz_struct_is_named_ref, fz_struct_schema_id_ref,
    fz_truthy_ref, fz_type_of, fz_unbox_atom, fz_unbox_float, fz_unbox_int, fz_unbox_opaque, fz_value_cmp_ref,
    fz_value_eq_ref, fz_value_eq_widening_ref,
};
use std::cell::RefCell;

use super::BitstringLiterals;
use super::binary_compare::{BinaryCompare, emit_comparison_of_refs};
use super::bit_match::{
    OperandField, SizeOperand, big_endian_load, field_end, field_fits, field_next, float_is_finite, float_read_at_byte,
    int_read_at_bit, read_float, read_int, window_bits,
};
use super::list_cell::{ListShape, emit_head_ref, emit_tail_ref};
use super::prim::{c_pair_return_types, emit_binary_base, emit_proven_binary_bit_len};
use super::repr::ExternLane;
use super::runtime_call::{RuntimeCaller, RuntimeFn, runtime_call, runtime_call_ref, runtime_call1, runtime_condition};
use super::static_object::data_addr;
use super::{
    CodegenError, SLOT_BYTES, WordKeyFind, address_field, emit_fn_body, emit_fn_body_listed, immediate_ref_word,
    import_call_ref,
};

type ReceiveDispatchPlan = PatternDispatchPlan<RuntimeTypePredicate>;
type ReceiveRegion = Region<RuntimeTypePredicate>;
type ReceiveEdgeEvidence = EdgeEvidence<RuntimeTypePredicate>;
type ReceiveGuardExpr = PatternGuardExpr<RuntimeTypePredicate>;
type ReceiveGuardDispatch = PatternGuardDispatch<RuntimeTypePredicate>;

/// Cranelift signature for the receive dispatch fn family. The runtime keeps a
/// dispatch fn's address in a `fz_runtime::park::MatcherFn` pointer and calls
/// it as a C function, so the target names the convention.
pub(crate) fn receive_dispatch_signature<M: cranelift_module::Module>(module: &mut M) -> Signature {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64)); // process (*mut Process)
    sig.params.push(AbiParam::new(types::I64)); // msg_word
    sig.params.push(AbiParam::new(types::I64)); // msg_kind
    sig.params.push(AbiParam::new(types::I64)); // frame (closure ref word)
    sig.params.push(AbiParam::new(types::I64)); // out_ptr
    sig.returns.push(AbiParam::new(types::I32));
    sig
}

/// Cranelift signature for a clause's projector; see `fz_runtime::park::ProjectorFn`.
fn receive_projector_signature<M: cranelift_module::Module>(module: &mut M) -> Signature {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64)); // process (*mut Process)
    sig.params.push(AbiParam::new(types::I64)); // roots_ptr
    sig.params.push(AbiParam::new(types::I64)); // out_ptr
    sig
}

/// The functions a receive site needs: its matcher and, for each clause whose
/// arguments are not its roots, a projector. Declared before the fns that park
/// at the site, so a park site can take the address of a function not yet emitted.
pub(crate) struct ReceiveFns {
    pub(crate) matcher: FuncId,
    /// One per clause, in source order.
    pub(crate) projectors: Vec<Option<FuncId>>,
}

/// The subjects a clause's arguments read, in the order its body takes them as
/// parameters: slot `i` of the argument buffer holds the body's parameter `i`.
pub(crate) fn clause_argument_subjects(fz_module: &Module, clause: &ReceiveClause) -> Vec<SubjectId> {
    let target = fz_module.fn_by_id(clause.body);
    let parameters = &target.blocks[target.entry.0 as usize].params;
    let mut slots: Vec<Option<SubjectId>> = vec![None; clause.arguments.len()];
    for (subject, parameter) in &clause.arguments {
        let slot = parameters
            .iter()
            .position(|candidate| candidate == parameter)
            .expect("receive argument names an actual target parameter");
        assert!(slot < slots.len(), "receive arguments precede captures");
        slots[slot] = Some(*subject);
    }
    slots
        .into_iter()
        .map(|subject| subject.expect("every receive argument slot is filled"))
        .collect()
}

/// The roots of a clause: what its matcher writes and its projector reads.
pub(crate) fn clause_roots(fz_module: &Module, dispatch: &ReceiveDispatchPlan, clause: &ReceiveClause) -> OutcomeRoots {
    dispatch.outcome_roots(clause_argument_subjects(fz_module, clause))
}

/// Declare a clause's projector in `module`.
pub(crate) fn declare_receive_projector<M: cranelift_module::Module>(
    module: &mut M,
    name: &str,
) -> Result<FuncId, CodegenError> {
    let sig = receive_projector_signature(module);
    module
        .declare_function(name, Linkage::Local, &sig)
        .map_err(|e| CodegenError::new(format!("declare {}: {}", name, e)))
}

/// Declare a receive dispatch fn in `module`.
pub(crate) fn declare_receive_dispatch<M: cranelift_module::Module>(
    module: &mut M,
    name: &str,
) -> Result<FuncId, CodegenError> {
    let sig = receive_dispatch_signature(module);
    module
        .declare_function(name, Linkage::Local, &sig)
        .map_err(|e| CodegenError::new(format!("declare {}: {}", name, e)))
}

/// The dispatch body under construction: the module that declares a runtime
/// helper's symbol, the builder that emits the call, and the helpers this
/// body has already declared. A helper is declared on first use and reused
/// afterwards, so a body names each symbol once however often it calls it.
///
/// The dispatch body is not a `CodegenFn`: it is entered from Rust rather
/// than through the pinned-register ABI, so it carries its `Process*` as an
/// ordinary parameter (see [`DispatchCtx::process`]).
struct DispatchBody<'a, 'fb, M: cranelift_module::Module> {
    b: &'a mut FunctionBuilder<'fb>,
    module: &'a mut M,
    runtime_funcs: HashMap<&'static str, ir::FuncRef>,
}

impl<'a, 'fb, M: cranelift_module::Module> DispatchBody<'a, 'fb, M> {
    fn new(b: &'a mut FunctionBuilder<'fb>, module: &'a mut M) -> Self {
        Self {
            b,
            module,
            runtime_funcs: HashMap::default(),
        }
    }
}

impl<M: cranelift_module::Module> RuntimeCaller for DispatchBody<'_, '_, M> {
    fn runtime_func_ref<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F) -> ir::FuncRef {
        runtime_call_ref(self.module, self.b.func, &mut self.runtime_funcs, name, item)
    }

    fn with_builder<R>(&mut self, emit: impl FnOnce(&mut FunctionBuilder<'_>) -> R) -> R {
        emit(self.b)
    }
}

/// Emit the receive ABI dispatch directly from the cached AST-free
/// [`PatternDispatchPlan`]. Each winning edge names exact subjects and the
/// receiving function's actual parameter identities.
pub(crate) fn emit_receive_dispatch_body<M: cranelift_module::Module>(
    module: &mut M,
    fbctx: &mut FunctionBuilderContext,
    dispatch_id: FuncId,
    bitstring_literals: &RefCell<BitstringLiterals>,
    fz_module: &Module,
    tuple_schema_ids: &HashMap<usize, u32>,
    named_schema_ids: &HashMap<fz_runtime::module_name::ModuleName, u32>,
    pinned: &[Var],
    clauses: &[ReceiveClause],
    dispatch: &ReceiveDispatchPlan,
    listing: Option<&mut dyn FnMut(&str)>,
) -> Result<(), CodegenError> {
    let expected = dispatch.pinned.len() + dispatch.prepared_keys.len();
    if pinned.len() != expected {
        return Err(CodegenError::new(format!(
            "receive dispatch expects {expected} plan operands, got {}",
            pinned.len()
        )));
    }
    if clauses.len() != dispatch.outcomes.len() {
        return Err(CodegenError::new(
            "receive dispatch must own one OutcomeId-indexed target slot per plan outcome",
        ));
    }

    let mut compile_err: Option<CodegenError> = None;
    let sig = receive_dispatch_signature(module);
    let defined = emit_fn_body_listed(module, fbctx, sig, dispatch_id, listing, |m, b| {
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let process = b.block_params(entry)[0];
        let msg = CodegenValue::Stored {
            word: b.block_params(entry)[1],
            kind: b.block_params(entry)[2],
        };
        let frame = b.block_params(entry)[3];
        let out_ptr = b.block_params(entry)[4];

        let miss_block = b.create_block();
        let mut body = DispatchBody::new(b, m);

        let ctx = DispatchCtx {
            process,
            fz_module,
            tuple_schema_ids,
            named_schema_ids,
            outcome_reads: clauses
                .iter()
                .flat_map(|clause| clause.arguments.iter().map(|(subject, _)| *subject))
                .collect(),
            bindings: crate::compiler2::DispatchBindings {
                pinned: (0..dispatch.pinned.len())
                    .map(|index| load_pinned_from_frame(&mut body, frame, expected, index))
                    .collect(),
                prepared: (0..dispatch.prepared_keys.len())
                    .map(|index| load_pinned_from_frame(&mut body, frame, expected, dispatch.pinned.len() + index))
                    .collect(),
            },
            out_ptr,
            roots: clauses
                .iter()
                .map(|clause| clause_roots(fz_module, dispatch, clause).roots)
                .collect(),
            dispatch,
            inputs: vec![msg],
            bitstring_literals,
        };

        let mut state = DispatchEmitState::default();
        if let Err(e) = emit_dispatch_graph(&mut body, &ctx, &mut state, &mut |body, leaf, state| {
            emit_dispatch_leaf(body, &ctx, miss_block, leaf, state)
        }) {
            compile_err = Some(e);
            finish_failed_dispatch_body(body.b, miss_block);
            return;
        }

        body.b.switch_to_block(miss_block);
        body.b.seal_block(miss_block);
        let zero = body.b.ins().iconst(types::I32, 0);
        body.b.ins().return_(&[zero]);
    })
    .map_err(|e| CodegenError::new(format!("define receive dispatch fn: {}", e)));

    if let Some(e) = compile_err {
        return Err(e);
    }
    defined
}

/// The `index`th pinned value of `total`, read out of the arrival's frame.
fn load_pinned_from_frame<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    frame: ir::Value,
    total: usize,
    index: usize,
) -> CodegenValue {
    let from_end = body.b.ins().iconst(types::I64, (total - index) as i64);
    let value_ref = runtime_call1!(body, fz_receive_pinned_ref, [frame, from_end]);
    receive_value_from_ref_word(body.b, value_ref)
}

/// Emit a clause's projector: it reads each of the clause's arguments out of
/// the roots the dispatch fn wrote, following the same structural projections
/// the dispatch fn would have.
pub(crate) fn emit_receive_projector_body<M: cranelift_module::Module>(
    module: &mut M,
    fbctx: &mut FunctionBuilderContext,
    projector_id: FuncId,
    bitstring_literals: &RefCell<BitstringLiterals>,
    fz_module: &Module,
    tuple_schema_ids: &HashMap<usize, u32>,
    named_schema_ids: &HashMap<fz_runtime::module_name::ModuleName, u32>,
    clause: &ReceiveClause,
    dispatch: &ReceiveDispatchPlan,
) -> Result<(), CodegenError> {
    let roots = clause_roots(fz_module, dispatch, clause);
    let arguments = clause_argument_subjects(fz_module, clause);
    let mut compile_err: Option<CodegenError> = None;
    let sig = receive_projector_signature(module);
    let defined = emit_fn_body(module, fbctx, sig, projector_id, |m, b| {
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let process = b.block_params(entry)[0];
        let roots_ptr = b.block_params(entry)[1];
        let out_ptr = b.block_params(entry)[2];
        let mut body = DispatchBody::new(b, m);
        let ctx = DispatchCtx {
            process,
            fz_module,
            tuple_schema_ids,
            named_schema_ids,
            outcome_reads: Vec::new(),
            bindings: crate::compiler2::DispatchBindings {
                pinned: Vec::new(),
                prepared: Vec::new(),
            },
            roots: Vec::new(),
            out_ptr,
            dispatch,
            inputs: Vec::new(),
            bitstring_literals,
        };
        let mut state = DispatchEmitState::default();
        for (index, root) in roots.roots.iter().enumerate() {
            let value = load_receive_stored(body.b, roots_ptr, index);
            state.values.insert(*root, value);
        }
        for (slot, subject) in arguments.iter().enumerate() {
            let stored = resolve_dispatch_subject(&mut body, &ctx, *subject, &mut state)
                .map(|value| store_receive_stored(body.b, out_ptr, slot, value));
            if let Err(e) = stored {
                compile_err = Some(e);
                body.b.ins().return_(&[]);
                return;
            }
        }
        body.b.ins().return_(&[]);
    })
    .map_err(|e| CodegenError::new(format!("define receive projector fn: {}", e)));
    if let Some(e) = compile_err {
        return Err(e);
    }
    defined
}

/// A matcher is shown stored, boxed or raw values; a compile-time-known value or
/// a branch condition is never one of its inputs.
const NOT_RECEIVABLE: &str = "a matcher never reads a known or condition value";

struct DispatchCtx<'a> {
    /// The running receiver's `Process*` (dispatch fn's first param). Field
    /// projections that need heap state (struct fields via the schema registry,
    /// map values) pass it to their BIFs. The dispatch fn is invoked from Rust,
    /// not through the pinned-register ABI, so it carries the process explicitly.
    process: ir::Value,
    fz_module: &'a Module,
    tuple_schema_ids: &'a HashMap<usize, u32>,
    named_schema_ids: &'a HashMap<fz_runtime::module_name::ModuleName, u32>,
    /// The subjects the winning outcome reads, beyond what the decision asks.
    /// A bitstring field outside both is checked for fit and never built.
    outcome_reads: Vec<SubjectId>,
    bindings: crate::compiler2::DispatchBindings<CodegenValue>,
    /// What the dispatch writes to `out_ptr` on a win, or the projector reads
    /// from it: each clause's roots, in the order they sit in the buffer.
    roots: Vec<Vec<SubjectId>>,
    out_ptr: ir::Value,
    dispatch: &'a ReceiveDispatchPlan,
    inputs: Vec<CodegenValue>,
    /// The module's literal table, where a binary literal's bytes are read in place.
    bitstring_literals: &'a RefCell<BitstringLiterals>,
}

#[derive(Default, Clone)]
struct DispatchEmitState {
    values: HashMap<SubjectId, CodegenValue>,
    /// Where each bitstring field ended, by field subject: the position the
    /// next question of the same bitstring starts from.
    field_ends: HashMap<SubjectId, (ir::Value, FieldStart)>,
}

/// A join keeps the values and field ends every arrival holds. One held on
/// every arrival was made in a block that dominates each of them, so it
/// dominates the join.
impl ArrivalState for DispatchEmitState {
    fn meet(arrivals: Vec<Self>) -> Self {
        let mut arrivals = arrivals.into_iter();
        let mut met = arrivals.next().expect("a join is reached by an arrival");
        for other in arrivals {
            met.values
                .retain(|subject, value| other.values.get(subject) == Some(value));
            met.field_ends
                .retain(|subject, end| other.field_ends.get(subject) == Some(end));
        }
        met
    }
}

fn emit_receive_value_ref<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::AnyRef(value_ref) => Ok(value_ref),
        CodegenValue::RawInt(raw) => {
            let call = runtime_call!(body, fz_box_int_for_any, [ctx.process, raw]);
            Ok(body.sole_result(call))
        }
        CodegenValue::RawF64(raw) => {
            let call = runtime_call!(body, fz_box_float_for_any, [ctx.process, raw]);
            Ok(body.sole_result(call))
        }
        CodegenValue::RawAtom(raw) => Ok(immediate_ref_word(body.b, raw, ValueKind::ATOM)),
        CodegenValue::Stored { word, kind } => Ok(runtime_call1!(body, fz_stored_ref, [ctx.process, word, kind])),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

/// The word a container stores for `value` and its kind, as two `I64`s.
fn receive_value_stored_parts(b: &mut FunctionBuilder<'_>, value: CodegenValue) -> [ir::Value; 2] {
    let (word, kind) = match value {
        CodegenValue::AnyRef(reference) => return super::list_cell::stored_parts_of_ref(b, reference),
        CodegenValue::Stored { word, kind } => return [word, kind],
        CodegenValue::RawInt(word) => (word, ValueKind::INT),
        CodegenValue::RawAtom(word) => (word, ValueKind::ATOM),
        CodegenValue::RawF64(float) => (
            b.ins().bitcast(types::I64, MemFlagsData::new(), float),
            ValueKind::FLOAT,
        ),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    };
    [word, b.ins().iconst(types::I64, i64::from(kind.tag()))]
}

fn receive_value_from_ref_word(_b: &mut FunctionBuilder<'_>, value_ref: ir::Value) -> CodegenValue {
    CodegenValue::AnyRef(value_ref)
}

fn receive_value_tag<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::AnyRef(value_ref) => Ok(runtime_call1!(body, fz_type_of, [value_ref])),
        CodegenValue::Stored { kind, .. } => Ok(body.b.ins().ireduce(types::I8, kind)),
        CodegenValue::RawInt(_) => Ok(body.b.ins().iconst(types::I8, ValueKind::INT.tag() as i64)),
        CodegenValue::RawF64(_) => Ok(body.b.ins().iconst(types::I8, ValueKind::FLOAT.tag() as i64)),
        CodegenValue::RawAtom(_) => Ok(body.b.ins().iconst(types::I8, ValueKind::ATOM.tag() as i64)),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

fn receive_value_int<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::RawInt(raw) => Ok(raw),
        CodegenValue::AnyRef(value_ref) => Ok(runtime_call1!(body, fz_unbox_int, [value_ref])),
        CodegenValue::Stored { word, .. } => Ok(word),
        CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) => Err(CodegenError::new("expected int receive value")),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

fn receive_value_float<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::RawF64(raw) => Ok(raw),
        CodegenValue::AnyRef(value_ref) => Ok(runtime_call1!(body, fz_unbox_float, [value_ref])),
        CodegenValue::Stored { word, .. } => Ok(body.b.ins().bitcast(types::F64, MemFlagsData::new(), word)),
        CodegenValue::RawInt(_) | CodegenValue::RawAtom(_) => Err(CodegenError::new("expected float receive value")),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

fn receive_value_atom<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::RawAtom(raw) => Ok(raw),
        CodegenValue::AnyRef(value_ref) => Ok(runtime_call1!(body, fz_unbox_atom, [value_ref])),
        CodegenValue::Stored { word, .. } => Ok(word),
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) => Err(CodegenError::new("expected atom receive value")),
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

/// Where slot `idx` of a `[Stored; n]` buffer starts: the word, then the kind.
fn stored_slot_offset(idx: usize) -> i32 {
    (idx * size_of::<Stored>()) as i32
}

fn load_receive_stored(b: &mut FunctionBuilder<'_>, base: ir::Value, idx: usize) -> CodegenValue {
    let offset = stored_slot_offset(idx);
    let word = b.ins().load(types::I64, MemFlagsData::trusted(), base, offset);
    let kind = b.ins().load(types::I64, MemFlagsData::trusted(), base, offset + 8);
    CodegenValue::Stored { word, kind }
}

/// Writes `value` into slot `idx` of a `[Stored; n]` buffer as its word and
/// kind; a number is stored without a box.
fn store_receive_stored(b: &mut FunctionBuilder<'_>, base: ir::Value, idx: usize, value: CodegenValue) {
    let [word, kind] = receive_value_stored_parts(b, value);
    let offset = stored_slot_offset(idx);
    b.ins().store(MemFlagsData::trusted(), word, base, offset);
    b.ins().store(MemFlagsData::trusted(), kind, base, offset + 8);
}

fn finish_failed_dispatch_body(b: &mut FunctionBuilder<'_>, miss_block: ir::Block) {
    let zero = b.ins().iconst(types::I32, 0);
    b.ins().return_(&[zero]);
    let to_miss = b.create_block();
    b.switch_to_block(to_miss);
    b.seal_block(to_miss);
    b.ins().jump(miss_block, &[]);
    b.switch_to_block(miss_block);
    b.seal_block(miss_block);
    let zero2 = b.ins().iconst(types::I32, 0);
    b.ins().return_(&[zero2]);
}

/// How a decision's end is emitted: a fail or the outcome it selected.
trait LeafEmitter<M: cranelift_module::Module>:
    FnMut(&mut DispatchBody<'_, '_, M>, DispatchLeaf, &mut DispatchEmitState) -> Result<(), CodegenError>
{
}

impl<M, F> LeafEmitter<M> for F
where
    M: cranelift_module::Module,
    F: FnMut(&mut DispatchBody<'_, '_, M>, DispatchLeaf, &mut DispatchEmitState) -> Result<(), CodegenError>,
{
}

/// One emission of a dispatch graph: how its leaves are emitted and the joins
/// reached and not yet emitted.
struct EmitWalk<'l, M: cranelift_module::Module> {
    emit_leaf: &'l mut dyn LeafEmitter<M>,
    joins: DispatchJoins<ir::Block, DispatchEmitState>,
}

/// Emits a dispatch graph, each node once: the root first, then each join its
/// arrivals reached, from the largest id down, holding what every arrival
/// holds.
fn emit_dispatch_graph<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    state: &mut DispatchEmitState,
    emit_leaf: &mut dyn LeafEmitter<M>,
) -> Result<(), CodegenError> {
    let mut walk = EmitWalk {
        emit_leaf,
        joins: DispatchJoins::default(),
    };
    emit_dispatch_node(body, ctx, &mut walk, ctx.dispatch.graph.root, state)?;
    while let Some(join) = walk.joins.next() {
        body.b.switch_to_block(join.block);
        body.b.seal_block(join.block);
        let mut state = join.state;
        emit_dispatch_node(body, ctx, &mut walk, join.node, &mut state)?;
    }
    Ok(())
}

fn emit_dispatch_node<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    walk: &mut EmitWalk<'_, M>,
    node_id: GraphNodeId,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    let node = ctx
        .dispatch
        .graph
        .node(node_id)
        .ok_or_else(|| CodegenError::new(format!("dispatch node {:?} out of bounds", node_id)))?;
    match node {
        DispatchNode::Fail => (walk.emit_leaf)(body, DispatchLeaf::Fail, state),
        DispatchNode::Outcome { outcome, .. } => (walk.emit_leaf)(body, DispatchLeaf::Outcome(*outcome), state),
        DispatchNode::Test {
            predicate,
            on_match,
            on_miss,
        } => match emit_test_edges(body, ctx, predicate, on_match, state)? {
            TestEdges::Settled(Successor::Miss) => emit_dispatch_edge(body, ctx, walk, on_miss.target, state),
            TestEdges::Settled(Successor::Match(mut matched)) => {
                emit_dispatch_edge(body, ctx, walk, on_match.target, &mut matched)
            }
            TestEdges::Branched { mut matched, miss_b } => {
                emit_dispatch_edge(body, ctx, walk, on_match.target, &mut matched)?;
                body.b.switch_to_block(miss_b);
                body.b.seal_block(miss_b);
                emit_dispatch_edge(body, ctx, walk, on_miss.target, state)
            }
        },
    }
}

/// Follows an edge: into a join it jumps, otherwise the target is emitted
/// where the edge stands.
fn emit_dispatch_edge<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    walk: &mut EmitWalk<'_, M>,
    target: GraphNodeId,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    let joined = walk
        .joins
        .arrive(&ctx.dispatch.graph, target, state, || body.b.create_block());
    let Some(block) = joined else {
        return emit_dispatch_node(body, ctx, walk, target, state);
    };
    body.b.ins().jump(block, &[]);
    let dead = body.b.create_block();
    body.b.switch_to_block(dead);
    body.b.seal_block(dead);
    Ok(())
}

fn emit_dispatch_leaf<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    miss: ir::Block,
    leaf: DispatchLeaf,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    match leaf {
        DispatchLeaf::Fail => {
            body.b.ins().jump(miss, &[]);
        }
        DispatchLeaf::Outcome(outcome) => {
            let clause_index = outcome.0 as usize;
            let roots = ctx
                .roots
                .get(clause_index)
                .ok_or_else(|| CodegenError::new(format!("dispatch outcome {:?} has no target edge", outcome)))?;
            for (slot, root) in roots.iter().enumerate() {
                let value = resolve_dispatch_subject(body, ctx, *root, state)?;
                store_receive_stored(body.b, ctx.out_ptr, slot, value);
            }
            let k = body.b.ins().iconst(types::I32, (clause_index + 1) as i64);
            body.b.ins().return_(&[k]);
        }
    }
    let dead = body.b.create_block();
    body.b.switch_to_block(dead);
    body.b.seal_block(dead);
    Ok(())
}

fn resolve_dispatch_subject<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    subject: SubjectId,
    state: &mut DispatchEmitState,
) -> Result<CodegenValue, CodegenError> {
    if let Some(v) = state.values.get(&subject).copied() {
        return Ok(v);
    }
    let subject_data = ctx
        .dispatch
        .graph
        .subjects
        .get(subject.0 as usize)
        .ok_or_else(|| CodegenError::new(format!("dispatch subject {:?} out of bounds", subject)))?;
    let v = match &subject_data.source {
        SubjectSource::Input { ordinal } => *ctx
            .inputs
            .get(*ordinal as usize)
            .ok_or_else(|| CodegenError::new(format!("receive dispatch has no input {}", ordinal)))?,
        SubjectSource::Projection(projection) => match &projection.kind {
            ProjectionKind::TupleField(index) => {
                let parent = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                emit_struct_get_field(body, ctx, parent, *index)?
            }
            ProjectionKind::StructField(field) => {
                let parent = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                let atom_id = ctx
                    .fz_module
                    .atoms
                    .id_of(field.as_str())
                    .ok_or_else(|| CodegenError::new(format!("field atom `{field}` not interned")))?;
                let parent = emit_receive_value_ref(body, ctx, parent)?;
                let atom = body.b.ins().iconst(types::I64, atom_id as i64);
                let field_ref = runtime_call1!(body, fz_struct_get_named_field_ref, [ctx.process, parent, atom]);
                receive_value_from_ref_word(body.b, field_ref)
            }
            ProjectionKind::ListHead => {
                let parent = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                let parent_ref = emit_receive_value_ref(body, ctx, parent)?;
                let out_ref = emit_head_ref(body, parent_ref);
                receive_value_from_ref_word(body.b, out_ref)
            }
            ProjectionKind::ListTail => {
                let parent = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                let parent_ref = emit_receive_value_ref(body, ctx, parent)?;
                let out_ref = emit_tail_ref(body, parent_ref, ListShape::MayEndInAValue);
                receive_value_from_ref_word(body.b, out_ref)
            }
            ProjectionKind::MapValue { key } => {
                let map = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                emit_dispatch_map_get_value(body, ctx, map, key)?
            }
            ProjectionKind::BitstringField(_) => {
                return Err(CodegenError::new(
                    "receive bitstring subject lacks successful extraction evidence",
                ));
            }
        },
    };
    state.values.insert(subject, v);
    Ok(v)
}

fn load_pinned_dispatch_value(ctx: &DispatchCtx<'_>, pinned: PinnedValueId) -> Result<CodegenValue, CodegenError> {
    ctx.bindings.pinned.get(pinned.0 as usize).copied().ok_or_else(|| {
        CodegenError::new(format!(
            "dispatch pinned operand {:?} is missing from its owning plan",
            pinned
        ))
    })
}

fn emit_region_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    subject: SubjectId,
    region: &ReceiveRegion,
    evidence: &ReceiveEdgeEvidence,
    true_b: ir::Block,
    false_b: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<RegionTest, CodegenError> {
    let mut true_values = Vec::new();
    let mut settled = None;
    match region {
        Region::Type(predicate) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            settled = emit_runtime_type_predicate_region_test(body, ctx, val, predicate, true_b, false_b)?;
        }
        Region::Equal(ComparisonValue::Const(value)) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            emit_dispatch_const_test(body, ctx, val, value, true_b, false_b)?;
        }
        Region::Equal(ComparisonValue::Pinned(pinned)) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let want = load_pinned_dispatch_value(ctx, *pinned)?;
            emit_typed_eq_branch(body, ctx, val, want, true_b, false_b)?;
        }
        Region::Equal(ComparisonValue::Subject(earlier)) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let want = resolve_dispatch_subject(body, ctx, *earlier, state)?;
            emit_typed_eq_branch(body, ctx, val, want, true_b, false_b)?;
        }
        Region::TupleArity(arity) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let predicate = RuntimeTypePredicate::tuple_arity(*arity as usize);
            settled = emit_runtime_type_predicate_region_test(body, ctx, val, &predicate, true_b, false_b)?;
        }
        Region::Arity(arity) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let predicate = RuntimeTypePredicate::callable_arity(*arity as usize);
            settled = emit_runtime_type_predicate_region_test(body, ctx, val, &predicate, true_b, false_b)?;
        }
        Region::MapSize(size) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let value_ref = emit_receive_value_ref(body, ctx, val)?;
            let entries = runtime_call1!(body, fz_map_size_of, [ctx.process, value_ref]);
            emit_branch_on_size(body, entries, *size, true_b, false_b);
        }
        Region::ByteSize(size) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let value_ref = emit_receive_value_ref(body, ctx, val)?;
            let bytes = runtime_call1!(body, fz_bitstring_byte_size_of, [ctx.process, value_ref]);
            emit_branch_on_size(body, bytes, *size, true_b, false_b);
        }
        Region::List(ListRegion::Empty) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            emit_list_empty_test(body.b, val, true_b, false_b);
        }
        Region::List(ListRegion::Cons) => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            emit_list_cons_test(body, ctx, val, true_b, false_b)?;
        }
        Region::MapKind => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            emit_map_kind_test(body, ctx, val, true_b, false_b)?;
        }
        Region::MapKeyPresent { key } => {
            let val = resolve_dispatch_subject(body, ctx, subject, state)?;
            let got = emit_dispatch_map_get_value(body, ctx, val, key)?;
            for result in &evidence.projections {
                if let SubjectSource::Projection(projection) = ctx.dispatch.subject(*result)
                    && projection.source == subject
                    && matches!(&projection.kind, ProjectionKind::MapValue { key: projection_key } if projection_key == key)
                {
                    true_values.push((*result, got));
                }
            }
            let cmp = emit_not_dispatch_map_miss(body, got)?;
            body.b.ins().brif(cmp, true_b, &[], false_b, &[]);
        }
        Region::Bitstring(shape) => {
            emit_bitstring_test(body, ctx, subject, shape, true_b, false_b, state)?;
        }
        Region::Guard(guard) => {
            let expr = ctx
                .dispatch
                .guards
                .get(guard.0 as usize)
                .ok_or_else(|| CodegenError::new(format!("dispatch guard {:?} out of bounds", guard)))?;
            let value = emit_dispatch_guard_expr(body, ctx, expr, false_b, state)?;
            let truthy = emit_truthy_cmp(body, value)?;
            body.b.ins().brif(truthy, true_b, &[], false_b, &[]);
        }
    }
    Ok(RegionTest { true_values, settled })
}

/// What a region test left to the walker: the subjects it projected on the
/// match edge, and which edge is the only live one when the value's lane
/// decided the question without a branch.
struct RegionTest {
    true_values: Vec<(SubjectId, CodegenValue)>,
    settled: Option<bool>,
}

/// The successors a test node leaves to lower.
enum TestEdges {
    /// The value's lane settled the question: only this successor is
    /// reachable, and it is lowered into the current block.
    Settled(Successor),
    /// The test branched. The match successor is lowered first, in its own
    /// state, then the miss successor into `miss_b`.
    Branched {
        matched: DispatchEmitState,
        miss_b: ir::Block,
    },
}

enum Successor {
    Match(DispatchEmitState),
    Miss,
}

/// Emit one test node's question, leaving its successors to the walker. A
/// test the value's lane settles emits no branch and names the one successor
/// that can be reached.
fn emit_test_edges<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    predicate: &crate::dispatch_matrix::RegionPredicate<RuntimeTypePredicate>,
    on_match: &crate::dispatch_matrix::DispatchEdge<RuntimeTypePredicate>,
    state: &mut DispatchEmitState,
) -> Result<TestEdges, CodegenError> {
    let true_b = body.b.create_block();
    let false_b = body.b.create_block();
    let tested = emit_region_test(
        body,
        ctx,
        predicate.subject,
        &predicate.region,
        &on_match.evidence,
        true_b,
        false_b,
        state,
    )?;
    if tested.settled == Some(false) {
        return Ok(TestEdges::Settled(Successor::Miss));
    }
    if tested.settled.is_none() {
        body.b.switch_to_block(true_b);
        body.b.seal_block(true_b);
    }
    let mut matched = state.clone();
    matched.values.extend(tested.true_values);
    apply_edge_evidence_to_receive_state(body, ctx, &on_match.evidence, &mut matched)?;
    Ok(match tested.settled {
        Some(_) => TestEdges::Settled(Successor::Match(matched)),
        None => TestEdges::Branched {
            matched,
            miss_b: false_b,
        },
    })
}

/// A receive plan's runtime type test, asked through the one shared emitter.
/// A question the value's lane settles emits no branch.
fn emit_runtime_type_predicate_region_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    value: CodegenValue,
    predicate: &RuntimeTypePredicate,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<Option<bool>, CodegenError> {
    let mut emitter = ReceiveTestEmitter { body: &mut *body, ctx };
    if let Some(admitted) = settled_by_lane(&emitter, value, predicate) {
        return Ok(Some(admitted));
    }
    emit_runtime_type_branch(&mut emitter, value, predicate, match_b, next_b)?;
    Ok(None)
}

/// The receive-plan door onto the shared runtime-test emitter.
struct ReceiveTestEmitter<'a, 'b, 'f, 'c, M: cranelift_module::Module> {
    body: &'a mut DispatchBody<'b, 'f, M>,
    ctx: &'a DispatchCtx<'c>,
}

impl<'f, M: cranelift_module::Module> RuntimeTestEmitter<'f> for ReceiveTestEmitter<'_, '_, 'f, '_, M> {
    type Value = CodegenValue;

    fn builder(&mut self) -> &mut FunctionBuilder<'f> {
        self.body.b
    }

    fn atoms(&self) -> &ModuleAtoms {
        &self.ctx.fz_module.atoms
    }

    fn tuple_schema_ids(&self) -> &HashMap<usize, u32> {
        self.ctx.tuple_schema_ids
    }

    fn named_schema_ids(&self) -> &HashMap<fz_runtime::module_name::ModuleName, u32> {
        self.ctx.named_schema_ids
    }

    fn kind_evidence(&self, value: CodegenValue) -> KindEvidence {
        match value {
            CodegenValue::AnyRef(_) | CodegenValue::Stored { .. } => KindEvidence::Tagged,
            CodegenValue::RawInt(_) => KindEvidence::Unboxed(ValueKind::INT),
            CodegenValue::RawF64(_) => KindEvidence::Unboxed(ValueKind::FLOAT),
            CodegenValue::RawAtom(_) => KindEvidence::Unboxed(ValueKind::ATOM),
            CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
        }
    }

    fn kind_flag(&mut self, value: CodegenValue, kind: ValueKind) -> Result<ir::Value, CodegenError> {
        emit_receive_value_kind_flag(self.body, value, kind)
    }

    fn kind_in(&mut self, value: CodegenValue, kinds: &[ValueKind]) -> Result<ir::Value, CodegenError> {
        let tag = receive_value_tag(self.body, value)?;
        let tag = self.body.b.ins().uextend(types::I64, tag);
        let member = kind_is_one_of(self.body.b, tag, |kind| kinds.contains(&kind));
        Ok(self.body.b.ins().ireduce(types::I8, member))
    }

    fn bitstring_bit_len(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let value_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        Ok(emit_proven_binary_bit_len(self.body.b, value_ref))
    }

    fn raw_int(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        receive_value_int(self.body, value)
    }

    fn raw_float_bits(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let raw = receive_value_float(self.body, value)?;
        Ok(self.body.b.ins().bitcast(types::I64, MemFlagsData::new(), raw))
    }

    fn raw_atom(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        receive_value_atom(self.body, value)
    }

    fn empty_list_flag(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        emit_receive_is_empty_list_flag(self.body, value)
    }

    fn cons_flag(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        emit_receive_is_list_cons_flag(self.body, value)
    }

    fn schema_id(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let struct_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        let raw = runtime_call1!(self.body, fz_struct_schema_id_ref, [struct_ref]);
        Ok(self.body.b.ins().uextend(types::I64, raw))
    }

    fn struct_is_named(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let struct_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        Ok(runtime_condition!(self.body, fz_struct_is_named_ref, [struct_ref]))
    }

    fn map_named_schema(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let map_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        let raw = runtime_call1!(self.body, fz_map_named_schema_ref, [self.ctx.process, map_ref]);
        Ok(self.body.b.ins().uextend(types::I64, raw))
    }

    fn tuple_field(&mut self, value: CodegenValue, index: usize) -> Result<CodegenValue, CodegenError> {
        emit_struct_get_field_value(self.body, self.ctx, value, index as u32)
    }

    fn list_head(&mut self, value: CodegenValue) -> Result<CodegenValue, CodegenError> {
        let list_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        let head_ref = emit_head_ref(self.body, list_ref);
        Ok(receive_value_from_ref_word(self.body.b, head_ref))
    }

    fn closure_code(&mut self, _value: CodegenValue) -> Result<ir::Value, CodegenError> {
        Err(CodegenError::new(RECEIVE_NAMES_NO_CALLABLE))
    }

    fn closure_arity(&mut self, value: CodegenValue) -> Result<ir::Value, CodegenError> {
        let closure_ref = emit_receive_value_ref(self.body, self.ctx, value)?;
        Ok(runtime_call1!(
            self.body,
            fz_function_arity,
            [self.ctx.process, closure_ref]
        ))
    }

    fn closure_capture(&mut self, _value: CodegenValue, _index: usize) -> Result<CodegenValue, CodegenError> {
        Err(CodegenError::new(RECEIVE_NAMES_NO_CALLABLE))
    }

    fn callable_constructions(&mut self, _callables: &CallableShapes) -> Result<Vec<ConstructionTest>, CodegenError> {
        // A receive plan's questions come from message PATTERNS and from
        // parameter annotations, and neither language can name one callable:
        // the finest a source can say is "a function of this many arguments".
        // So the callable axis arrives here naming no construction, and a
        // finite set would mean some
        // other producer started routing on callable identity without teaching
        // this door to read one (fz-kdt.125).
        Err(CodegenError::new(RECEIVE_NAMES_NO_CALLABLE))
    }
}

const RECEIVE_NAMES_NO_CALLABLE: &str =
    "receive dispatch cannot test callable identity: no message pattern can name one callable";

fn emit_receive_value_kind_flag<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
    kind: ValueKind,
) -> Result<ir::Value, CodegenError> {
    let kind_word = match value {
        CodegenValue::AnyRef(value_ref) => kind_field(body.b, value_ref),
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) | CodegenValue::Stored { .. } => {
            let tag = receive_value_tag(body, value)?;
            body.b.ins().uextend(types::I64, tag)
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    };
    Ok(body.b.ins().icmp_imm_s(IntCC::Equal, kind_word, kind.tag() as i64))
}

fn emit_receive_is_empty_list_flag<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    Ok(match value {
        CodegenValue::AnyRef(value_ref) => {
            let tag = receive_value_tag(body, value)?;
            let tag64 = body.b.ins().uextend(types::I64, tag);
            let empty = body
                .b
                .ins()
                .iconst(types::I64, AnyValueRef::empty_list().raw_word() as i64);
            let is_list = body
                .b
                .ins()
                .icmp_imm_s(IntCC::Equal, tag64, ValueKind::LIST.tag() as i64);
            let is_empty = body.b.ins().icmp(IntCC::Equal, value_ref, empty);
            body.b.ins().band(is_list, is_empty)
        }
        CodegenValue::Stored { word, kind } => {
            let (is_list, is_empty) = stored_list_flags(body.b, word, kind);
            body.b.ins().band(is_list, is_empty)
        }
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) => {
            body.b.ins().iconst(types::I8, 0)
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    })
}

/// Whether the stored pair is a list, and whether its word is the empty
/// list's. The empty list is the list kind with word zero.
fn stored_list_flags(b: &mut FunctionBuilder<'_>, word: ir::Value, kind: ir::Value) -> (ir::Value, ir::Value) {
    let is_list = b.ins().icmp_imm_s(IntCC::Equal, kind, ValueKind::LIST.tag() as i64);
    let is_empty = b.ins().icmp_imm_s(IntCC::Equal, word, 0);
    (is_list, is_empty)
}

fn emit_receive_is_list_cons_flag<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    Ok(match value {
        CodegenValue::AnyRef(value_ref) => {
            let tag = receive_value_tag(body, value)?;
            let tag64 = body.b.ins().uextend(types::I64, tag);
            let empty = body
                .b
                .ins()
                .iconst(types::I64, AnyValueRef::empty_list().raw_word() as i64);
            let is_list = body
                .b
                .ins()
                .icmp_imm_s(IntCC::Equal, tag64, ValueKind::LIST.tag() as i64);
            let is_empty = body.b.ins().icmp(IntCC::Equal, value_ref, empty);
            let not_empty = body.b.ins().icmp_imm_s(IntCC::Equal, is_empty, 0);
            body.b.ins().band(is_list, not_empty)
        }
        CodegenValue::Stored { word, kind } => {
            let (is_list, is_empty) = stored_list_flags(body.b, word, kind);
            let not_empty = body.b.ins().icmp_imm_s(IntCC::Equal, is_empty, 0);
            body.b.ins().band(is_list, not_empty)
        }
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) => {
            body.b.ins().iconst(types::I8, 0)
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    })
}

fn is_bitstring_field(ctx: &DispatchCtx<'_>, subject: SubjectId) -> bool {
    matches!(
        ctx.dispatch.subject(subject),
        SubjectSource::Projection(projection) if matches!(projection.kind, ProjectionKind::BitstringField(_))
    )
}

fn apply_edge_evidence_to_receive_state<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    evidence: &ReceiveEdgeEvidence,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    for projection in &evidence.projections {
        // A bitstring field is built by the shape test only where something
        // reads it, so one the state lacks was left unbuilt on purpose.
        if state.values.contains_key(projection) || is_bitstring_field(ctx, *projection) {
            continue;
        }

        let value = resolve_dispatch_subject(body, ctx, *projection, state)?;
        state.values.insert(*projection, value);
    }
    Ok(())
}

fn emit_dispatch_side_tag_const_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    val: CodegenValue,
    value: &GroundValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<bool, CodegenError> {
    let Some(want) = dispatch_const_value(ctx.fz_module, value)? else {
        return Ok(false);
    };
    match val {
        CodegenValue::RawInt(raw) => {
            let DispatchConstValue::Int(want) = want else {
                body.b.ins().jump(next_b, &[]);
                return Ok(true);
            };
            let ok = body.b.ins().icmp_imm_s(IntCC::Equal, raw, want);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        CodegenValue::RawF64(raw) => {
            let DispatchConstValue::Float(want) = want else {
                body.b.ins().jump(next_b, &[]);
                return Ok(true);
            };
            let raw_bits = body.b.ins().bitcast(types::I64, MemFlagsData::new(), raw);
            let want_bits = body.b.ins().iconst(types::I64, want as i64);
            let ok = body.b.ins().icmp(IntCC::Equal, raw_bits, want_bits);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        CodegenValue::RawAtom(raw) => {
            let DispatchConstValue::Atom(want) = want else {
                body.b.ins().jump(next_b, &[]);
                return Ok(true);
            };
            let ok = body.b.ins().icmp_imm_s(IntCC::Equal, raw, want as i64);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        CodegenValue::AnyRef(value_ref) => {
            emit_any_ref_const_test(body, CodegenValue::AnyRef(value_ref), want, match_b, next_b)?;
        }
        stored @ CodegenValue::Stored { .. } => emit_any_ref_const_test(body, stored, want, match_b, next_b)?,
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
    Ok(true)
}

fn emit_any_ref_const_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
    want: DispatchConstValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    let want_tag = want.kind();
    let tag = receive_value_tag(body, value)?;
    let tag64 = body.b.ins().uextend(types::I64, tag);
    let type_ok = body.b.ins().icmp_imm_s(IntCC::Equal, tag64, want_tag.tag() as i64);
    let value_block = body.b.create_block();
    body.b.ins().brif(type_ok, value_block, &[], next_b, &[]);
    body.b.switch_to_block(value_block);
    body.b.seal_block(value_block);
    match want {
        DispatchConstValue::Int(want) => {
            let raw = receive_value_int(body, value)?;
            let ok = body.b.ins().icmp_imm_s(IntCC::Equal, raw, want);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        DispatchConstValue::Float(want) => {
            let raw = receive_value_float(body, value)?;
            let raw_bits = body.b.ins().bitcast(types::I64, MemFlagsData::new(), raw);
            let want_bits = body.b.ins().iconst(types::I64, want as i64);
            let ok = body.b.ins().icmp(IntCC::Equal, raw_bits, want_bits);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        DispatchConstValue::Atom(want) => {
            let raw = receive_value_atom(body, value)?;
            let ok = body.b.ins().icmp_imm_s(IntCC::Equal, raw, want as i64);
            body.b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
    }
    Ok(())
}

fn dispatch_const_value(module: &Module, value: &GroundValue) -> Result<Option<DispatchConstValue>, CodegenError> {
    use crate::ground_value::DispatchShape;
    Ok(
        match value
            .as_dispatch_shape()
            .expect("dispatch_const_value only ever sees a dispatch-matrix const")
        {
            DispatchShape::Int(n) => Some(DispatchConstValue::Int(n)),
            DispatchShape::Float(bits) => Some(DispatchConstValue::Float(bits)),
            DispatchShape::Atom(name) => module
                .atoms
                .id_of(name)
                .map(|id| DispatchConstValue::Atom(u64::from(id))),
            DispatchShape::Bool(v) => Some(DispatchConstValue::Atom(if v {
                TRUE_ATOM_ID as u64
            } else {
                FALSE_ATOM_ID as u64
            })),
            DispatchShape::Nil => Some(DispatchConstValue::Atom(NIL_ATOM_ID as u64)),
            DispatchShape::Utf8Binary(_) => None,
        },
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DispatchConstValue {
    Int(i64),
    Float(u64),
    Atom(u64),
}

impl DispatchConstValue {
    fn kind(self) -> ValueKind {
        match self {
            DispatchConstValue::Int(_) => ValueKind::INT,
            DispatchConstValue::Float(_) => ValueKind::FLOAT,
            DispatchConstValue::Atom(_) => ValueKind::ATOM,
        }
    }
}

fn dispatch_const_receive_value(b: &mut FunctionBuilder<'_>, value: DispatchConstValue) -> CodegenValue {
    match value {
        DispatchConstValue::Int(raw) => CodegenValue::RawInt(b.ins().iconst(types::I64, raw)),
        DispatchConstValue::Float(raw) => {
            let bits = b.ins().iconst(types::I64, raw as i64);
            CodegenValue::RawF64(b.ins().bitcast(types::F64, MemFlagsData::new(), bits))
        }
        DispatchConstValue::Atom(raw) => CodegenValue::RawAtom(b.ins().iconst(types::I64, raw as i64)),
    }
}

fn emit_dispatch_const_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    val: CodegenValue,
    value: &GroundValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    use crate::ground_value::DispatchShape;
    match value
        .as_dispatch_shape()
        .expect("emit_dispatch_const_test only ever sees a dispatch-matrix const")
    {
        DispatchShape::Float(_)
        | DispatchShape::Int(_)
        | DispatchShape::Atom(_)
        | DispatchShape::Bool(_)
        | DispatchShape::Nil => {
            let emitted = emit_dispatch_side_tag_const_test(body, ctx, val, value, match_b, next_b)?;
            if !emitted {
                body.b.ins().jump(next_b, &[]);
            }
            Ok(())
        }
        DispatchShape::Utf8Binary(bytes) => {
            let bits = emit_receive_value_ref(body, ctx, val)?;
            emit_binary_literal_test(body, ctx, bits, bytes, match_b, next_b)
        }
    }
}

fn emit_dispatch_map_get_value<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    map: CodegenValue,
    key: &ComparisonValue,
) -> Result<CodegenValue, CodegenError> {
    let key = match key {
        ComparisonValue::Pinned(pinned) => load_pinned_dispatch_value(ctx, *pinned)?,
        ComparisonValue::Const(key) => emit_dispatch_const_key(body, ctx, key)?,
        ComparisonValue::Subject(_) => {
            return Err(CodegenError::new(
                "a map key question compares against an earlier subject".to_string(),
            ));
        }
    };
    let map_ref = emit_receive_value_ref(body, ctx, map)?;
    let scan = match key {
        CodegenValue::RawInt(word) => Some((word, ValueKind::INT)),
        CodegenValue::RawAtom(word) => Some((word, ValueKind::ATOM)),
        CodegenValue::AnyRef(_) | CodegenValue::RawF64(_) | CodegenValue::Stored { .. } => None,
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
    .map(|(word, kind)| WordKeyFind::emit(body.b, ctx.process, map_ref, word, kind));
    let [key_word, key_kind] = receive_value_stored_parts(body.b, key);
    let answer = runtime_call1!(body, fz_matcher_map_get_ref, [ctx.process, map_ref, key_word, key_kind]);
    let out_ref = match scan {
        Some(scan) => scan.finish(body.b, answer),
        None => answer,
    };
    Ok(receive_value_from_ref_word(body.b, out_ref))
}

/// A literal map key as a value the matcher can look up: the plan's prepared
/// operand when the key lives on the heap, and the constant word otherwise.
fn emit_dispatch_const_key<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    key: &GroundValue,
) -> Result<CodegenValue, CodegenError> {
    if let Some(id) = ctx.dispatch.prepared_key_id(key) {
        return ctx.bindings.prepared.get(id.0 as usize).copied().ok_or_else(|| {
            CodegenError::new(format!(
                "dispatch prepared operand {:?} is missing from its owning plan",
                id
            ))
        });
    }
    let Some(key_value) = dispatch_const_value(ctx.fz_module, key)? else {
        return Err(CodegenError::new(format!(
            "map-pattern key {:?} cannot be materialized in receive dispatch",
            key
        )));
    };
    Ok(dispatch_const_receive_value(body.b, key_value))
}

fn emit_bitstring_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    subject: SubjectId,
    shape: &BitstringShape,
    true_b: ir::Block,
    false_b: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    let value = resolve_dispatch_subject(body, ctx, subject, state)?;
    // A question that follows another of the same bitstring knows it is one.
    if shape.start.is_none() {
        emit_bitstring_like_guard(body, value, false_b)?;
    }
    let value_ref = emit_receive_value_ref(body, ctx, value)?;
    let bit_len = emit_proven_binary_bit_len(body.b, value_ref);
    let (mut pos, mut start) = match shape.start {
        Some(previous) => *state.field_ends.get(&previous).expect(
            "a field question is reached only through its predecessor's match, which records the predecessor's end",
        ),
        None => (body.b.ins().iconst(types::I64, 0), FieldStart::Fixed(0)),
    };
    let mut base = None;

    for field_subject in &shape.fields {
        let extraction = ctx.dispatch.bitstring_extraction(*field_subject);
        let spec = &extraction.spec;
        let literal = spec.literal_field();
        let field = emit_operand_field(body, ctx, spec, extraction.is_last, false_b, state)?;
        let inline_float = literal.as_ref().and_then(|literal| literal.inline_float(start));
        let asks_runtime = field.ty.is_decoded() && inline_float.is_none();
        let runtime_end = emit_field_fit(body, value_ref, bit_len, pos, &field, asks_runtime, false_b)?;
        let float_read = match inline_float {
            Some((byte_offset, bits)) => {
                let base = *base.get_or_insert_with(|| emit_binary_base(body.b, value_ref));
                let float = float_read_at_byte(body.b, base, byte_offset, bits, field.endian);
                let finite = float_is_finite(body.b, float);
                let next_b = body.b.create_block();
                body.b.ins().brif(finite, next_b, &[], false_b, &[]);
                body.b.switch_to_block(next_b);
                body.b.seal_block(next_b);
                Some(float)
            }
            None => None,
        };
        if ctx.dispatch.graph.asks(*field_subject) || ctx.outcome_reads.contains(field_subject) {
            let extracted = if let Some(float) = float_read {
                CodegenValue::RawF64(float)
            } else if field.ty == BitType::Float {
                CodegenValue::RawF64(read_float(body, value_ref, pos, &field))
            } else if field.ty.reads_as_integer() {
                let whole_bytes = literal.as_ref().and_then(BitMatchField::whole_byte_integer_width);
                let loaded = match (start.load(), whole_bytes) {
                    (Some(load), Some(bytes)) => {
                        let base = *base.get_or_insert_with(|| emit_binary_base(body.b, value_ref));
                        Some(match load {
                            FieldLoad::FromFirstByte(offset) => big_endian_load(body.b, base, offset, bytes),
                            FieldLoad::AtPosition => int_read_at_bit(body.b, base, pos, bytes),
                        })
                    }
                    _ => None,
                };
                CodegenValue::RawInt(match loaded {
                    Some(loaded) => loaded,
                    None => read_int(body, value_ref, pos, &field),
                })
            } else {
                CodegenValue::AnyRef(emit_field_window(body, ctx, value_ref, bit_len, pos, &field)?)
            };
            state.values.insert(*field_subject, extracted);
        }
        let reads_to_end = field.size.is_none() && matches!(field.ty, BitType::Binary | BitType::Bits);
        if reads_to_end {
            pos = bit_len;
            start = FieldStart::Unknown;
        } else if let Some(end) = runtime_end {
            pos = end;
            start = start.advanced_by(literal.as_ref().and_then(BitMatchField::static_bits));
        } else {
            pos = field_next(body.b, pos, &field);
            start = start.advanced_by(literal.as_ref().and_then(BitMatchField::static_bits));
        }
        state.field_ends.insert(*field_subject, (pos, start));
    }

    if !shape.require_done {
        body.b.ins().jump(true_b, &[]);
        return Ok(());
    }
    let done = body.b.ins().icmp(IntCC::Equal, bit_len, pos);
    body.b.ins().brif(done, true_b, &[], false_b, &[]);
    Ok(())
}

/// Leave for `miss` unless `field` fits at `pos`, and continue in the block
/// where it does. A field the runtime decodes (`asks_runtime`) is held when its
/// bytes decode, so the runtime answers where it ends; that end is returned.
fn emit_field_fit<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value_ref: ir::Value,
    bit_len: ir::Value,
    pos: ir::Value,
    field: &OperandField,
    asks_runtime: bool,
    miss: ir::Block,
) -> Result<Option<ir::Value>, CodegenError> {
    let (fits, runtime_end) = if asks_runtime {
        let end = field_end(body, value_ref, pos, field);
        (
            body.b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, end, 0),
            Some(end),
        )
    } else {
        (field_fits(body.b, pos, bit_len, field), None)
    };
    let next_b = body.b.create_block();
    body.b.ins().brif(fits, next_b, &[], miss, &[]);
    body.b.switch_to_block(next_b);
    body.b.seal_block(next_b);
    Ok(runtime_end)
}

/// The `binary` or `bits` field that fits at `pos`, as a binary.
fn emit_field_window<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    value_ref: ir::Value,
    bit_len: ir::Value,
    pos: ir::Value,
    field: &OperandField,
) -> Result<ir::Value, CodegenError> {
    let window = window_bits(body.b, bit_len, pos, field);
    let call = runtime_call!(body, fz_bs_slice_ref, [ctx.process, value_ref, pos, window]);
    Ok(body.sole_result(call))
}

fn emit_struct_get_field<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    struct_value: CodegenValue,
    field_index: u32,
) -> Result<CodegenValue, CodegenError> {
    emit_struct_get_field_value(body, ctx, struct_value, field_index)
}

fn emit_struct_get_field_value<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    struct_value: CodegenValue,
    field_index: u32,
) -> Result<CodegenValue, CodegenError> {
    let field_offset = body.b.ins().iconst(types::I32, field_index as i64 * SLOT_BYTES as i64);
    let struct_ref = emit_receive_value_ref(body, ctx, struct_value)?;
    let out_ref = runtime_call1!(body, fz_struct_get_field_ref, [ctx.process, struct_ref, field_offset]);
    Ok(receive_value_from_ref_word(body.b, out_ref))
}

fn emit_bitstring_like_guard<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    val: CodegenValue,
    miss: ir::Block,
) -> Result<(), CodegenError> {
    let tag8 = receive_value_tag(body, val)?;
    let tag = body.b.ins().uextend(types::I64, tag8);
    let cont = body.b.create_block();
    let ptr_path = body.b.create_block();
    let is_strict_bs = body
        .b
        .ins()
        .icmp_imm_s(IntCC::Equal, tag, ValueKind::BITSTRING.tag() as i64);
    let is_strict_proc = body
        .b
        .ins()
        .icmp_imm_s(IntCC::Equal, tag, ValueKind::BINVIEW.tag() as i64);
    let is_strict = body.b.ins().bor(is_strict_bs, is_strict_proc);
    body.b.ins().brif(is_strict, cont, &[], ptr_path, &[]);
    body.b.switch_to_block(ptr_path);
    body.b.seal_block(ptr_path);
    body.b.ins().jump(miss, &[]);
    body.b.switch_to_block(cont);
    body.b.seal_block(cont);
    Ok(())
}

/// The field of `spec` with its size resolved to an operand. A guard that
/// fails leaves through `miss`.
fn emit_operand_field<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    spec: &crate::dispatch_matrix::BitstringFieldShape,
    is_last: bool,
    miss: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<OperandField, CodegenError> {
    Ok(OperandField {
        ty: spec.runtime_kind(),
        size: emit_dispatch_bit_size(body, ctx, spec, miss, state)?,
        endian: spec.endian,
        signed: spec.signed,
        unit: spec.unit,
        is_last,
    })
}

fn emit_dispatch_bit_size<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    field: &crate::dispatch_matrix::BitstringFieldShape,
    miss: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<Option<SizeOperand>, CodegenError> {
    let size = match &field.size {
        None => return Ok(None),
        Some(BitstringFieldSize::Literal(n)) => return Ok(Some(SizeOperand::Literal(*n))),
        Some(BitstringFieldSize::Binding(subject)) => {
            let value = state
                .values
                .get(subject)
                .copied()
                .ok_or_else(|| CodegenError::new(format!("bitstring size subject {:?} not available", subject)))?;
            strict_int_i32(body, value)?
        }
        // A size bound before the pattern began arrives as a PIN.
        Some(BitstringFieldSize::Pinned(pinned)) => {
            let value = load_pinned_dispatch_value(ctx, *pinned)?;
            strict_int_i32(body, value)?
        }
        Some(BitstringFieldSize::PinnedByteSize(pinned)) => {
            let CodegenValue::AnyRef(binary) = load_pinned_dispatch_value(ctx, *pinned)? else {
                // A scalar is no binary, so the segment gets a size no subject can hold.
                return Ok(Some(SizeOperand::Literal(u32::MAX)));
            };
            runtime_call1!(body, fz_pinned_binary_segment_size, [binary])
        }
        Some(BitstringFieldSize::Guard(guard)) => {
            let expr = ctx
                .dispatch
                .guards
                .get(guard.0 as usize)
                .ok_or_else(|| CodegenError::new(format!("bitstring size guard {:?} out of bounds", guard)))?;
            let value = emit_dispatch_guard_expr(body, ctx, expr, miss, state)?;
            strict_int_i32(body, value)?
        }
    };
    Ok(Some(SizeOperand::Runtime(body.b.ins().uextend(types::I64, size))))
}

fn strict_int_i32<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    v: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    let raw = receive_value_int(body, v)?;
    Ok(body.b.ins().ireduce(types::I32, raw))
}

fn emit_dispatch_guard_expr<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    expr: &ReceiveGuardExpr,
    fail: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<CodegenValue, CodegenError> {
    Ok(match expr {
        PatternGuardExpr::Const(c) => {
            let Some(value) = dispatch_const_value(ctx.fz_module, c)? else {
                return Err(CodegenError::new(format!(
                    "guard const {:?} cannot be materialized in receive dispatch",
                    c
                )));
            };
            dispatch_const_receive_value(body.b, value)
        }
        PatternGuardExpr::EmptyList => {
            let word = AnyValueRef::empty_list().raw_word() as i64;
            CodegenValue::AnyRef(body.b.ins().iconst(types::I64, word))
        }
        PatternGuardExpr::Subject(subject) => resolve_dispatch_subject(body, ctx, *subject, state)?,
        PatternGuardExpr::Pinned(pinned) => load_pinned_dispatch_value(ctx, *pinned)?,
        PatternGuardExpr::Unary {
            op: PatternGuardUnaryOp::Not,
            expr,
        } => {
            let v = emit_dispatch_guard_expr(body, ctx, expr, fail, state)?;
            let is_true = emit_guard_boolean(body, ctx, v, fail)?;
            emit_bool_value_from_truthy(body.b, is_true, true)
        }
        PatternGuardExpr::Binary { op, lhs, rhs } => {
            if matches!(op, PatternGuardBinOp::And | PatternGuardBinOp::Or) {
                return emit_short_circuit_guard(body, ctx, *op, lhs, rhs, fail, state);
            }
            let l = emit_dispatch_guard_expr(body, ctx, lhs, fail, state)?;
            let r = emit_dispatch_guard_expr(body, ctx, rhs, fail, state)?;
            match op {
                PatternGuardBinOp::Eq => {
                    let cmp = emit_typed_eq_cmp(body, ctx, Equality::Loose, l, r)?;
                    emit_bool_value(body.b, cmp)
                }
                PatternGuardBinOp::Neq => {
                    let eq = emit_typed_eq_cmp(body, ctx, Equality::Loose, l, r)?;
                    let neq = body.b.ins().bxor_imm_u(eq, 1);
                    emit_bool_value(body.b, neq)
                }
                PatternGuardBinOp::Lt => emit_ordering_cmp_value(body, ctx, IntCC::SignedLessThan, l, r)?,
                PatternGuardBinOp::LtEq => emit_ordering_cmp_value(body, ctx, IntCC::SignedLessThanOrEqual, l, r)?,
                PatternGuardBinOp::Gt => emit_ordering_cmp_value(body, ctx, IntCC::SignedGreaterThan, l, r)?,
                PatternGuardBinOp::GtEq => emit_ordering_cmp_value(body, ctx, IntCC::SignedGreaterThanOrEqual, l, r)?,
                PatternGuardBinOp::And => {
                    unreachable!("short-circuit guard op handled before eager operands")
                }
                PatternGuardBinOp::Or => {
                    unreachable!("short-circuit guard op handled before eager operands")
                }
            }
        }
        PatternGuardExpr::Dispatch {
            inputs,
            prepared,
            dispatch,
        } => {
            let values = inputs
                .iter()
                .map(|input| emit_dispatch_guard_expr(body, ctx, input, fail, state))
                .collect::<Result<Vec<_>, _>>()?;
            emit_guard_dispatch(body, ctx, dispatch, prepared, values, fail)?
        }
        PatternGuardExpr::Fails => fail_guard(body, fail),
        PatternGuardExpr::Extern { extern_fn, args } => {
            let values = args
                .iter()
                .map(|arg| emit_dispatch_guard_expr(body, ctx, arg, fail, state))
                .collect::<Result<Vec<_>, _>>()?;
            emit_guard_extern(body, ctx, extern_fn, values, fail)?
        }
    })
}

/// Leaves the guard through its failure block. What follows is unreachable,
/// and goes on in a block nothing enters.
fn leave_guard<M: cranelift_module::Module>(body: &mut DispatchBody<'_, '_, M>, fail: ir::Block) {
    body.b.ins().jump(fail, &[]);
    let dead = body.b.create_block();
    body.b.switch_to_block(dead);
    body.b.seal_block(dead);
}

/// A guard expression that fails the guard. The rest of the expression is
/// lowered in the unreachable block, so it is handed a value to work on.
fn fail_guard<M: cranelift_module::Module>(body: &mut DispatchBody<'_, '_, M>, fail: ir::Block) -> CodegenValue {
    leave_guard(body, fail);
    bool_const_value(body.b, false)
}

/// A call to an extern, made from the receive matcher.
///
/// The matcher holds its values as refs or raw words, so the call carries four
/// classes of operand: an integer, a float, a reference word, and a stored word
/// with its kind; a binary that a `binary_cursor` parameter reads is a
/// reference word and a position. A result is
/// one of those or a boolean word, answered as the atom `true` or `false`. The
/// guard's extern was admitted on that rule where the node was made, so no
/// other class reaches here. A checked return's failure leaves through `fail`: the clause does not
/// match.
fn emit_guard_extern<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    extern_fn: &GuardExtern,
    values: Vec<CodegenValue>,
    fail: ir::Block,
) -> Result<CodegenValue, CodegenError> {
    let mut sig = body.module.make_signature();
    let mut call_args = Vec::with_capacity(values.len() + 1);
    if extern_fn.abi.takes_process() {
        sig.params.push(ir::AbiParam::new(types::I64));
        call_args.push(ctx.process);
    }
    for (value, ty) in values.into_iter().zip(&extern_fn.params) {
        let (class, word) = match ty {
            ExternTy::I64 => (types::I64, receive_value_int(body, value)?),
            ExternTy::Opaque(kind) => {
                let value_ref = emit_receive_value_ref(body, ctx, value)?;
                if *kind == ValueKind::PID {
                    (types::I64, address_field(body.b, value_ref))
                } else {
                    let kind = body.b.ins().iconst(types::I64, kind.tag() as i64);
                    (types::I64, runtime_call1!(body, fz_unbox_opaque, [value_ref, kind]))
                }
            }
            ExternTy::F64 => (types::F64, receive_value_float(body, value)?),
            ExternTy::Any => (types::I64, emit_receive_value_ref(body, ctx, value)?),
            // Only an `fz` extern is admitted with a `binary` parameter, which
            // crosses as the binary's tagged word.
            ExternTy::Binary => (types::I64, emit_receive_value_ref(body, ctx, value)?),
            ExternTy::StoredValue => {
                let [word, kind] = receive_value_stored_parts(body.b, value);
                sig.params.push(ir::AbiParam::new(types::I64));
                call_args.push(word);
                (types::I64, kind)
            }
            ExternTy::BinaryCursor => {
                // A guard holds the binary whole: its view starts at 0.
                let whole = emit_receive_value_ref(body, ctx, value)?;
                let from_the_start = body.b.ins().iconst(types::I64, 0);
                sig.params.push(ir::AbiParam::new(types::I64));
                call_args.push(whole);
                (types::I64, from_the_start)
            }
            other => {
                return Err(CodegenError::new(format!(
                    "guard extern `{}` has a {other:?} parameter, which the receive matcher does not carry",
                    extern_fn.symbol
                )));
            }
        };
        sig.params.push(ir::AbiParam::new(class));
        call_args.push(word);
    }
    let checked_types;
    let scalar_type;
    let (lane, physical): (ExternTy, &[ir::Type]) = match &extern_fn.ret {
        ExternReturn::Checked(lane, _) => {
            checked_types = c_pair_return_types(body.module.isa().triple(), [*lane, ExternTy::Bool])?;
            (*lane, &checked_types)
        }
        ExternReturn::Scalar(lane) => {
            scalar_type = [lane.lane().unwrap_or(types::I64)];
            (*lane, &scalar_type)
        }
    };
    sig.returns.extend(physical.iter().copied().map(ir::AbiParam::new));
    let func_id = body
        .module
        .declare_function(&extern_fn.symbol, Linkage::Import, &sig)
        .map_err(|e| CodegenError::new(format!("declare guard extern `{}`: {e}", extern_fn.symbol)))?;
    let callee = import_call_ref(body.module, func_id, body.b.func);
    let call = body.b.ins().call(callee, &call_args);
    let (raw, failed) = {
        let results = body.b.inst_results(call);
        (results[0], results.get(1).copied())
    };
    let raw = match failed {
        Some(failed) => emit_checked_return(body, raw, failed, physical[0], lane, fail),
        None => raw,
    };
    match lane {
        ExternTy::I64 => Ok(CodegenValue::RawInt(raw)),
        ExternTy::Opaque(kind) => {
            if kind == ValueKind::PID {
                return Ok(CodegenValue::AnyRef(immediate_ref_word(body.b, raw, kind)));
            }
            let kind = body.b.ins().iconst(types::I64, kind.tag() as i64);
            let call = runtime_call!(body, fz_box_opaque_for_any, [ctx.process, raw, kind]);
            Ok(CodegenValue::AnyRef(body.sole_result(call)))
        }
        ExternTy::F64 => Ok(CodegenValue::RawF64(raw)),
        ExternTy::Any => Ok(CodegenValue::AnyRef(raw)),
        ExternTy::Bool => {
            let truthy = body.b.ins().icmp_imm_s(IntCC::NotEqual, raw, 0);
            Ok(emit_bool_value(body.b, truthy))
        }
        other => Err(CodegenError::new(format!(
            "guard extern `{}` returns {other:?}, which the receive matcher does not carry",
            extern_fn.symbol
        ))),
    }
}

/// Leaves through `fail` when the checked return's flag word is set, and
/// answers the value in its own lane otherwise.
fn emit_checked_return<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: ir::Value,
    failed: ir::Value,
    physical: ir::Type,
    lane: ExternTy,
    fail: ir::Block,
) -> ir::Value {
    let failed = body.b.ins().icmp_imm_s(IntCC::NotEqual, failed, 0);
    let ok = body.b.create_block();
    body.b.ins().brif(failed, fail, &[], ok, &[]);
    body.b.switch_to_block(ok);
    body.b.seal_block(ok);
    if lane == ExternTy::F64 && physical == types::I64 {
        body.b.ins().bitcast(types::F64, MemFlagsData::new(), value)
    } else {
        value
    }
}

fn emit_guard_dispatch<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    parent: &DispatchCtx<'_>,
    dispatch: &ReceiveGuardDispatch,
    prepared_keys: &[crate::dispatch_matrix::PreparedKeyId],
    inputs: Vec<CodegenValue>,
    fail: ir::Block,
) -> Result<CodegenValue, CodegenError> {
    let ctx = DispatchCtx {
        process: parent.process,
        fz_module: parent.fz_module,
        tuple_schema_ids: parent.tuple_schema_ids,
        named_schema_ids: parent.named_schema_ids,
        outcome_reads: guard_body_subjects(&dispatch.bodies),
        bindings: crate::compiler2::DispatchBindings {
            pinned: Vec::new(),
            prepared: prepared_keys
                .iter()
                .map(|id| {
                    parent.bindings.prepared.get(id.0 as usize).copied().ok_or_else(|| {
                        CodegenError::new(format!("guard prepared operand {:?} is missing from its caller", id))
                    })
                })
                .collect::<Result<Vec<_>, _>>()?,
        },
        roots: Vec::new(),
        out_ptr: parent.out_ptr,
        dispatch: &dispatch.plan,
        inputs,
        bitstring_literals: parent.bitstring_literals,
    };
    let mut state = DispatchEmitState::default();
    let mut arrivals = Vec::new();
    emit_dispatch_graph(body, &ctx, &mut state, &mut |body, leaf, state| {
        emit_guard_dispatch_leaf(body, &ctx, &dispatch.bodies, &mut arrivals, fail, leaf, state)
    })?;
    join_guard_arrivals(body, &ctx, arrivals)
}

/// A guard body's value on its way to the join of its dispatch: the block that
/// jumps to the join, and the value it carries.
struct GuardArrival {
    stub: ir::Block,
    value: CodegenValue,
}

/// Joins the values the bodies of a guard dispatch produced, in the lane they
/// share. Bodies that all answer a raw integer, float or atom hand it over raw,
/// so a consumer that wants the raw word never sees a box. Any other mix is
/// joined as refs. A dispatch no body answers joins nothing and its result is
/// never read.
fn join_guard_arrivals<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    arrivals: Vec<GuardArrival>,
) -> Result<CodegenValue, CodegenError> {
    let shared = shared_raw_lane(&arrivals);
    let done = body.b.create_block();
    let lane_type = match shared {
        Some(CodegenValue::RawF64(_)) => types::F64,
        _ => types::I64,
    };
    body.b.append_block_param(done, lane_type);
    for GuardArrival { stub, value } in arrivals {
        body.b.switch_to_block(stub);
        body.b.seal_block(stub);
        let word = match value {
            CodegenValue::RawInt(raw) | CodegenValue::RawF64(raw) | CodegenValue::RawAtom(raw) if shared.is_some() => {
                raw
            }
            other => emit_receive_value_ref(body, ctx, other)?,
        };
        body.b.ins().jump(done, &[ir::BlockArg::Value(word)]);
    }
    let dead = body.b.create_block();
    body.b.switch_to_block(dead);
    body.b.seal_block(dead);
    body.b.switch_to_block(done);
    body.b.seal_block(done);
    let joined = body.b.block_params(done)[0];
    Ok(match shared {
        Some(CodegenValue::RawInt(_)) => CodegenValue::RawInt(joined),
        Some(CodegenValue::RawF64(_)) => CodegenValue::RawF64(joined),
        Some(CodegenValue::RawAtom(_)) => CodegenValue::RawAtom(joined),
        _ => CodegenValue::AnyRef(joined),
    })
}

/// A value of the raw lane every arrival carries, when they all carry the same
/// one. Its payload is a stand-in: only the lane is read.
fn shared_raw_lane(arrivals: &[GuardArrival]) -> Option<CodegenValue> {
    let first = arrivals.first()?.value;
    let raw = matches!(
        first,
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_)
    );
    let same = arrivals
        .iter()
        .all(|a| std::mem::discriminant(&a.value) == std::mem::discriminant(&first));
    (raw && same).then_some(first)
}

fn emit_guard_dispatch_leaf<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    bodies: &[ReceiveGuardExpr],
    arrivals: &mut Vec<GuardArrival>,
    fail: ir::Block,
    leaf: DispatchLeaf,
    state: &mut DispatchEmitState,
) -> Result<(), CodegenError> {
    let DispatchLeaf::Outcome(outcome) = leaf else {
        leave_guard(body, fail);
        return Ok(());
    };
    let outcome = ctx
        .dispatch
        .outcome(outcome)
        .ok_or_else(|| CodegenError::new(format!("guard dispatch outcome {:?} out of bounds", outcome)))?;
    let guard_body = bodies
        .get(outcome.body_id as usize)
        .ok_or_else(|| CodegenError::new(format!("guard dispatch body {} out of bounds", outcome.body_id)))?;
    if matches!(guard_body, PatternGuardExpr::Fails) {
        // A body that fails the guard answers nothing to the join.
        leave_guard(body, fail);
        return Ok(());
    }
    let value = emit_dispatch_guard_expr(body, ctx, guard_body, fail, state)?;
    let stub = body.b.create_block();
    body.b.ins().jump(stub, &[]);
    arrivals.push(GuardArrival { stub, value });
    let dead = body.b.create_block();
    body.b.switch_to_block(dead);
    body.b.seal_block(dead);
    Ok(())
}

fn emit_short_circuit_guard<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    op: PatternGuardBinOp,
    lhs: &ReceiveGuardExpr,
    rhs: &ReceiveGuardExpr,
    fail: ir::Block,
    state: &mut DispatchEmitState,
) -> Result<CodegenValue, CodegenError> {
    let lhs_value = emit_dispatch_guard_expr(body, ctx, lhs, fail, state)?;
    let lhs_truthy = emit_guard_boolean(body, ctx, lhs_value, fail)?;
    let rhs_b = body.b.create_block();
    let done_b = body.b.create_block();
    body.b.append_block_param(done_b, types::I64);

    let true_value = bool_const_value(body.b, true);
    let false_value = bool_const_value(body.b, false);
    let true_ref = emit_receive_value_ref(body, ctx, true_value)?;
    let false_ref = emit_receive_value_ref(body, ctx, false_value)?;
    match op {
        PatternGuardBinOp::And => body
            .b
            .ins()
            .brif(lhs_truthy, rhs_b, &[], done_b, &[ir::BlockArg::Value(false_ref)]),
        PatternGuardBinOp::Or => body
            .b
            .ins()
            .brif(lhs_truthy, done_b, &[ir::BlockArg::Value(true_ref)], rhs_b, &[]),
        _ => unreachable!("non-short-circuit guard op"),
    };

    body.b.switch_to_block(rhs_b);
    body.b.seal_block(rhs_b);
    let mut rhs_state = state.clone();
    let rhs_value = emit_dispatch_guard_expr(body, ctx, rhs, fail, &mut rhs_state)?;
    let rhs_true = emit_guard_boolean(body, ctx, rhs_value, fail)?;
    let rhs_bool = emit_bool_value_from_truthy(body.b, rhs_true, false);
    let rhs_ref = emit_receive_value_ref(body, ctx, rhs_bool)?;
    body.b.ins().jump(done_b, &[ir::BlockArg::Value(rhs_ref)]);

    body.b.switch_to_block(done_b);
    body.b.seal_block(done_b);
    Ok(CodegenValue::AnyRef(body.b.block_params(done_b)[0]))
}

fn bool_const_value(b: &mut FunctionBuilder<'_>, value: bool) -> CodegenValue {
    let raw = if value { TRUE_ATOM_ID } else { FALSE_ATOM_ID };
    CodegenValue::RawAtom(b.ins().iconst(types::I64, raw as i64))
}

/// `<`, `<=`, `>` and `>=`. Two integers compare as machine words; anything
/// else asks `fz_value_cmp_ref`, the one dynamic ordering a body uses too, so a
/// float, a mixed pair or a value of unknown type gets the answer a body gives.
fn emit_ordering_cmp_value<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    cc: IntCC,
    lhs: CodegenValue,
    rhs: CodegenValue,
) -> Result<CodegenValue, CodegenError> {
    let cmp = match (&lhs, &rhs) {
        (CodegenValue::RawInt(l), CodegenValue::RawInt(r)) => body.b.ins().icmp(cc, *l, *r),
        (CodegenValue::AnyRef(left), CodegenValue::AnyRef(right)) => {
            let which = binary_ordering(cc);
            emit_comparison_of_refs(body, ctx.process, which, *left, *right, |body| {
                emit_runtime_ordering(body, ctx, cc, lhs, rhs)
            })
        }
        _ => emit_runtime_ordering(body, ctx, cc, lhs, rhs),
    };
    Ok(emit_bool_value(body.b, cmp))
}

/// The binary comparison that answers the same question as the signed
/// condition `cc` over the comparator's ordering.
fn binary_ordering(cc: IntCC) -> BinaryCompare {
    match cc {
        IntCC::SignedLessThan => BinaryCompare::Lt,
        IntCC::SignedLessThanOrEqual => BinaryCompare::Lte,
        IntCC::SignedGreaterThan => BinaryCompare::Gt,
        IntCC::SignedGreaterThanOrEqual => BinaryCompare::Gte,
        other => panic!("a receive ordering is a signed comparison, got {other:?}"),
    }
}

/// The runtime comparator's ordering of two values of any kind, tested by `cc`.
fn emit_runtime_ordering<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    cc: IntCC,
    lhs: CodegenValue,
    rhs: CodegenValue,
) -> ir::Value {
    let [lhs_word, lhs_kind] = receive_value_stored_parts(body.b, lhs);
    let [rhs_word, rhs_kind] = receive_value_stored_parts(body.b, rhs);
    let ordering = runtime_call1!(
        body,
        fz_value_cmp_ref,
        [ctx.process, lhs_word, lhs_kind, rhs_word, rhs_kind]
    );
    body.b.ins().icmp_imm_s(cc, ordering, 0)
}

fn emit_bool_value(b: &mut FunctionBuilder<'_>, cmp: ir::Value) -> CodegenValue {
    emit_bool_value_from_truthy(b, cmp, false)
}

fn emit_bool_value_from_truthy(b: &mut FunctionBuilder<'_>, truthy: ir::Value, invert: bool) -> CodegenValue {
    let t = b.ins().iconst(types::I64, TRUE_ATOM_ID as i64);
    let f = b.ins().iconst(types::I64, FALSE_ATOM_ID as i64);
    let raw = if invert {
        b.ins().select(truthy, f, t)
    } else {
        b.ins().select(truthy, t, f)
    };
    CodegenValue::RawAtom(raw)
}

/// An operand of `and`, `or` or `not` in a guard: whether it is `true`. An
/// error fails the guard, and a non-boolean operand is an error, so anything
/// but `true` and `false` leaves through the failure block.
fn emit_guard_boolean<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    v: CodegenValue,
    fail: ir::Block,
) -> Result<ir::Value, CodegenError> {
    let true_value = bool_const_value(body.b, true);
    let false_value = bool_const_value(body.b, false);
    let is_true = emit_typed_eq_cmp(body, ctx, Equality::Strict, v, true_value)?;
    let is_false = emit_typed_eq_cmp(body, ctx, Equality::Strict, v, false_value)?;
    let is_boolean = body.b.ins().bor(is_true, is_false);
    let boolean_b = body.b.create_block();
    body.b.ins().brif(is_boolean, boolean_b, &[], fail, &[]);
    body.b.switch_to_block(boolean_b);
    body.b.seal_block(boolean_b);
    Ok(is_true)
}

fn emit_truthy_cmp<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    v: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match v {
        CodegenValue::AnyRef(value_ref) => Ok(runtime_condition!(body, fz_truthy_ref, [value_ref])),
        CodegenValue::RawAtom(raw) => {
            let is_false = body.b.ins().icmp_imm_s(IntCC::Equal, raw, FALSE_ATOM_ID as i64);
            let is_nil = body.b.ins().icmp_imm_s(IntCC::Equal, raw, NIL_ATOM_ID as i64);
            let false_or_nil = body.b.ins().bor(is_false, is_nil);
            Ok(body.b.ins().bxor_imm_u(false_or_nil, 1))
        }
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) => Ok(body.b.ins().iconst(types::I8, 1)),
        CodegenValue::Stored { word, kind } => {
            let not_atom = body
                .b
                .ins()
                .icmp_imm_s(IntCC::NotEqual, kind, ValueKind::ATOM.tag() as i64);
            let is_false = body.b.ins().icmp_imm_s(IntCC::Equal, word, FALSE_ATOM_ID as i64);
            let is_nil = body.b.ins().icmp_imm_s(IntCC::Equal, word, NIL_ATOM_ID as i64);
            let false_or_nil = body.b.ins().bor(is_false, is_nil);
            let truthy_atom = body.b.ins().bxor_imm_u(false_or_nil, 1);
            Ok(body.b.ins().bor(not_atom, truthy_atom))
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

/// Which equality a comparison asks. A guard's `==` and `!=` are `Loose`: an
/// integer equals the float of the same value, and `0.0` equals `-0.0`. A
/// pinned match and a literal pattern are `Strict` identity, which tells `1`
/// from `1.0` and `0.0` from `-0.0`.
#[derive(Clone, Copy)]
enum Equality {
    Loose,
    Strict,
}

fn emit_typed_eq_cmp<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    equality: Equality,
    lhs: CodegenValue,
    rhs: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match (lhs, rhs) {
        (CodegenValue::RawInt(a), CodegenValue::RawInt(bv)) | (CodegenValue::RawAtom(a), CodegenValue::RawAtom(bv)) => {
            return Ok(body.b.ins().icmp(IntCC::Equal, a, bv));
        }
        (CodegenValue::RawF64(a), CodegenValue::RawF64(bv)) => {
            return Ok(match equality {
                Equality::Loose => body.b.ins().fcmp(FloatCC::Equal, a, bv),
                Equality::Strict => {
                    let a = body.b.ins().bitcast(types::I64, MemFlagsData::new(), a);
                    let bv = body.b.ins().bitcast(types::I64, MemFlagsData::new(), bv);
                    body.b.ins().icmp(IntCC::Equal, a, bv)
                }
            });
        }
        _ => {}
    }
    if let (CodegenValue::AnyRef(left), CodegenValue::AnyRef(right)) = (lhs, rhs) {
        return Ok(emit_comparison_of_refs(
            body,
            ctx.process,
            BinaryCompare::Eq,
            left,
            right,
            |body| emit_runtime_eq(body, ctx, equality, lhs, rhs),
        ));
    }
    Ok(emit_runtime_eq(body, ctx, equality, lhs, rhs))
}

/// The runtime comparator's answer for two values of any kind, as a condition.
fn emit_runtime_eq<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    equality: Equality,
    lhs: CodegenValue,
    rhs: CodegenValue,
) -> ir::Value {
    let [lhs_word, lhs_kind] = receive_value_stored_parts(body.b, lhs);
    let [rhs_word, rhs_kind] = receive_value_stored_parts(body.b, rhs);
    let eq = match equality {
        Equality::Loose => runtime_call1!(
            body,
            fz_value_eq_widening_ref,
            [ctx.process, lhs_word, lhs_kind, rhs_word, rhs_kind]
        ),
        Equality::Strict => runtime_call1!(
            body,
            fz_value_eq_ref,
            [ctx.process, lhs_word, lhs_kind, rhs_word, rhs_kind]
        ),
    };
    body.b.ins().icmp_imm_s(IntCC::NotEqual, eq, 0)
}

fn emit_typed_eq_branch<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    lhs: CodegenValue,
    rhs: CodegenValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    let cmp = emit_typed_eq_cmp(body, ctx, Equality::Strict, lhs, rhs)?;
    body.b.ins().brif(cmp, match_b, &[], next_b, &[]);
    Ok(())
}

fn emit_not_dispatch_map_miss<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    value: CodegenValue,
) -> Result<ir::Value, CodegenError> {
    match value {
        CodegenValue::AnyRef(_) => {
            let tag = receive_value_tag(body, value)?;
            let tag64 = body.b.ins().uextend(types::I64, tag);
            Ok(body
                .b
                .ins()
                .icmp_imm_s(IntCC::NotEqual, tag64, ValueKind::NULL.tag() as i64))
        }
        CodegenValue::Stored { kind, .. } => {
            Ok(body
                .b
                .ins()
                .icmp_imm_s(IntCC::NotEqual, kind, ValueKind::NULL.tag() as i64))
        }
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) => {
            Ok(body.b.ins().iconst(types::I8, 1))
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

/// Branch on a property a total runtime reader answered, which is -1 for a
/// value that has no such property, so no size matches it.
fn emit_branch_on_size<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    property: ir::Value,
    size: u32,
    match_b: ir::Block,
    next_b: ir::Block,
) {
    let is_size = body.b.ins().icmp_imm_s(IntCC::Equal, property, i64::from(size));
    body.b.ins().brif(is_size, match_b, &[], next_b, &[]);
}

fn emit_map_kind_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    val: CodegenValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    let map_ref = emit_receive_value_ref(body, ctx, val)?;
    let ok = runtime_call1!(body, fz_map_is_map, [ctx.process, map_ref]);
    let zero = body.b.ins().iconst(types::I8, 0);
    let cmp = body.b.ins().icmp(IntCC::NotEqual, ok, zero);
    body.b.ins().brif(cmp, match_b, &[], next_b, &[]);
    Ok(())
}

/// Emit the call sequence that compares `val` against a constant byte
/// literal via `fz_binary_equals_literal`, reading the literal's bytes where
/// the module's literal table keeps them. Branches to `match_b` when the
/// helper returns 1, `next_b` when it returns 0.
fn emit_binary_literal_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    val: ir::Value,
    bytes: &[u8],
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    let bit_len = bytes.len() as u64 * 8;
    let at = ctx
        .bitstring_literals
        .borrow_mut()
        .bytes_at(body.module, bytes, bit_len)?;
    let object = data_addr(body.module, at.data, body.b);
    let bytes_ptr = body.b.ins().iadd_imm_s(object, at.offset);
    let bit_len = body.b.ins().iconst(types::I64, bit_len as i64);
    let res = runtime_call1!(body, fz_binary_equals_literal, [val, bytes_ptr, bit_len]);
    let zero = body.b.ins().iconst(types::I32, 0);
    let cmp = body.b.ins().icmp(IntCC::NotEqual, res, zero);
    body.b.ins().brif(cmp, match_b, &[], next_b, &[]);
    Ok(())
}

/// Verify `val` is the canonical empty list (`[]`). The empty list is a
/// single interned sentinel ref (`ValueKind::LIST` with raw word `0`), so
/// this compares directly instead of routing through a runtime predicate.
fn emit_list_empty_test(b: &mut FunctionBuilder<'_>, val: CodegenValue, match_b: ir::Block, next_b: ir::Block) {
    match val {
        CodegenValue::AnyRef(value_ref) => {
            let empty = b.ins().iconst(types::I64, AnyValueRef::empty_list().raw_word() as i64);
            let ok = b.ins().icmp(IntCC::Equal, value_ref, empty);
            b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        CodegenValue::Stored { word, kind } => {
            let (is_list, is_empty) = stored_list_flags(b, word, kind);
            let ok = b.ins().band(is_list, is_empty);
            b.ins().brif(ok, match_b, &[], next_b, &[]);
        }
        CodegenValue::RawInt(_) | CodegenValue::RawF64(_) | CodegenValue::RawAtom(_) => {
            b.ins().jump(next_b, &[]);
        }
        CodegenValue::Known { .. } | CodegenValue::Condition(_) => unreachable!("{NOT_RECEIVABLE}"),
    }
}

/// Verify `val` is a List cons cell. A list cell has no header; the ref
/// word's kind says it is a list, so this routes through the runtime
/// predicate instead of reading a prefix kind.
fn emit_list_cons_test<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    val: CodegenValue,
    match_b: ir::Block,
    next_b: ir::Block,
) -> Result<(), CodegenError> {
    let list_ref = emit_receive_value_ref(body, ctx, val)?;
    let ok = runtime_call1!(body, fz_list_is_cons, [list_ref]);
    let zero = body.b.ins().iconst(types::I64, 0);
    let cmp = body.b.ins().icmp(IntCC::NotEqual, ok, zero);
    body.b.ins().brif(cmp, match_b, &[], next_b, &[]);
    Ok(())
}

#[cfg(test)]
#[path = "receive_test.rs"]
mod receive_test;
