//! Receive projector codegen.
//!
//! A receive's matcher is an IR function, lowered like any other dispatch;
//! what is emitted here is the projector some of its clauses need. The matcher
//! writes the winning clause's roots, the outermost subjects its arguments
//! read (see `OutcomeRoots`), and returns the 1-based clause index. A clause
//! whose arguments are not its roots has a projector the receiver calls with
//! the roots to read the arguments out of them:
//!
//! ```text
//! extern "C" fn(process: *mut Process, roots: *const Stored, out: *mut Stored)
//! ```
//!
//! It writes each argument at the receiving parameter slot in `out`.
//!
//! The matcher is entered as `fz_runtime::park::MatcherFn`:
//!
//! ```text
//! extern "C" fn(msg_word: u64, msg_kind: u64, pinned: *const Stored, out: *mut Stored) -> u32
//! ```
//!
//! with the process in the pinned register, as it is for all compiled code.

use super::fn_ctx::stored_ref_of;
use super::struct_field::{self, FieldCount, FieldReader};
use super::value::{CodegenValue, LowerOut};
use crate::dispatch_matrix::joins::ArrivalState;
use crate::dispatch_matrix::pattern::{OutcomeRoots, PatternDispatchPlan};
use crate::dispatch_matrix::{
    ComparisonValue, DispatchNode, GroundValue, PinnedValueId, ProjectionKind, Region, SubjectId, SubjectSource,
};
use crate::fz_ir::{FieldStart, Module, ReceiveClause};
use crate::types::ValueLane;

use crate::fast_hash::HashMap;
use crate::runtime_type_predicate::RuntimeTypePredicate;
use cranelift_codegen::ir::{self, AbiParam, InstBuilder, MemFlagsData, Signature, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage};
use fz_runtime::any_value::{FALSE_ATOM_ID, NIL_ATOM_ID, Stored, TRUE_ATOM_ID, ValueKind};
use fz_runtime::ir_runtime::read_as;
use fz_runtime::ir_runtime::{fz_box_float_for_any, fz_box_int_for_any};

use super::list_cell::{ListShape, emit_head_ref, emit_tail_ref};
use super::prim::call_map_read;
use super::runtime_call::{RuntimeCaller, RuntimeFn, runtime_call, runtime_call_ref};
use super::{Absent, CodegenError, Lookup, WordKeyFind, emit_fn_body, immediate_ref_word};

type ReceiveDispatchPlan = PatternDispatchPlan<RuntimeTypePredicate>;
/// A receive matcher's signature. The runtime keeps a matcher's address in a
/// `fz_runtime::park::MatcherFn` pointer and calls it as a C function, so the
/// target names the convention.
pub(crate) fn receive_dispatch_signature<M: cranelift_module::Module>(module: &mut M) -> Signature {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64)); // msg_word
    sig.params.push(AbiParam::new(types::I64)); // msg_kind
    sig.params.push(AbiParam::new(types::I64)); // pinned values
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

/// The projectors of a receive site: one for each clause whose arguments are
/// not its roots. Declared before the fns that park at the site, so a park site
/// can take the address of a function not yet emitted.
pub(crate) struct ReceiveFns {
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

/// The tuple arities a receive's patterns ask about. A message built by the
/// runtime, such as a `:DOWN`, is a tuple of an arity no compiled code need
/// build, so the receive that matches it must have its schema registered.
pub(crate) fn receive_tuple_arities(dispatch: &ReceiveDispatchPlan) -> std::collections::BTreeSet<usize> {
    let mut arities = std::collections::BTreeSet::new();
    for node in &dispatch.graph.nodes {
        let DispatchNode::Test { predicate, .. } = node else {
            continue;
        };
        match &predicate.region {
            Region::TupleArity(arity) => {
                arities.insert(*arity as usize);
            }
            Region::Type(ty) => arities.extend(ty.tuple_arities_at_every_depth()),
            _ => {}
        }
    }
    arities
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

/// The dispatch body under construction: the module that declares a runtime
/// helper's symbol, the builder that emits the call, and the helpers this
/// body has already declared. A helper is declared on first use and reused
/// afterwards, so a body names each symbol once however often it calls it.
///
/// The dispatch body is not a `CodegenFn`. It holds its `Process*` as a value
/// read once at entry: a matcher reads the pinned register, and a projector
/// takes the process as a parameter (see [`DispatchCtx::process`]).
struct DispatchBody<'a, 'fb, M: cranelift_module::Module> {
    b: &'a mut FunctionBuilder<'fb>,
    module: &'a mut M,
    runtime_funcs: HashMap<&'static str, ir::FuncRef>,
    process: ir::Value,
    header_counts: HashMap<(ir::Block, ir::Value), ir::Value>,
}

impl<'a, 'fb, M: cranelift_module::Module> DispatchBody<'a, 'fb, M> {
    fn new(b: &'a mut FunctionBuilder<'fb>, module: &'a mut M, process: ir::Value) -> Self {
        Self {
            b,
            module,
            runtime_funcs: HashMap::default(),
            process,
            header_counts: HashMap::default(),
        }
    }
}

impl<M: cranelift_module::Module> FieldReader for DispatchBody<'_, '_, M> {
    fn process(&mut self) -> ir::Value {
        self.process
    }

    fn header_counts(&mut self) -> &mut HashMap<(ir::Block, ir::Value), ir::Value> {
        &mut self.header_counts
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

/// Emit a clause's projector: it reads each of the clause's arguments out of
/// the roots the matcher wrote, following the same structural projections the
/// matcher would have.
pub(crate) fn emit_receive_projector_body<M: cranelift_module::Module>(
    module: &mut M,
    fbctx: &mut FunctionBuilderContext,
    projector_id: FuncId,
    fz_module: &Module,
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
        let mut body = DispatchBody::new(b, m, process);
        let ctx = DispatchCtx {
            process,
            fz_module,
            bindings: crate::compiler2::DispatchBindings {
                pinned: Vec::new(),
                prepared: Vec::new(),
            },
            dispatch,
            inputs: Vec::new(),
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
    /// The `Process*` the body runs under. Field projections that need heap
    /// state (struct fields via the schema registry, map values) pass it to
    /// their BIFs.
    process: ir::Value,
    fz_module: &'a Module,
    bindings: crate::compiler2::DispatchBindings<CodegenValue>,
    dispatch: &'a ReceiveDispatchPlan,
    inputs: Vec<CodegenValue>,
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
        CodegenValue::Stored { word, kind } => Ok(stored_ref_of(body, ctx.process, word, kind)),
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
                emit_tuple_field(body, ctx, parent, FieldCount::TupleHeader, *index as usize)?
            }
            ProjectionKind::StructField(field) => {
                let parent = resolve_dispatch_subject(body, ctx, projection.source, state)?;
                let atom_id = ctx
                    .fz_module
                    .atoms
                    .id_of(field.as_str())
                    .ok_or_else(|| CodegenError::new(format!("field atom `{field}` not interned")))?;
                let parent = emit_receive_value_ref(body, ctx, parent)?;
                let key = [
                    body.b.ins().iconst(types::I64, atom_id as i64),
                    body.b.ins().iconst(types::I64, i64::from(ValueKind::ATOM.tag())),
                ];
                let [word, kind] = call_map_read(body, ctx.process, parent, key, read_as::FIELD);
                CodegenValue::Stored { word, kind }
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
    .map(|(word, kind)| {
        let lookup = Lookup {
            key_word: word,
            key_kind: kind,
            absent: Absent::NOTHING,
            proven_map: false,
        };
        WordKeyFind::emit(body.b, ctx.process, map_ref, lookup)
    });
    let [key_word, key_kind] = receive_value_stored_parts(body.b, key);
    let answer = call_map_read(body, ctx.process, map_ref, [key_word, key_kind], read_as::MATCHER);
    let [word, kind] = match scan {
        Some(scan) => scan.finish(body.b, answer),
        None => answer,
    };
    Ok(CodegenValue::Stored { word, kind })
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

/// Field `index` of the tuple `tuple`, read where the read stands, as the
/// stored word and kind a container holds.
fn emit_tuple_field<M: cranelift_module::Module>(
    body: &mut DispatchBody<'_, '_, M>,
    ctx: &DispatchCtx<'_>,
    tuple: CodegenValue,
    count: FieldCount,
    index: usize,
) -> Result<CodegenValue, CodegenError> {
    let tuple_ref = emit_receive_value_ref(body, ctx, tuple)?;
    match struct_field::read(body, tuple_ref, count, index, ValueLane::Stored) {
        LowerOut::Strict(stored @ CodegenValue::Stored { .. }) => Ok(stored),
        _ => unreachable!("a stored lane reads a stored value"),
    }
}

#[cfg(test)]
#[path = "receive_test.rs"]
mod receive_test;
