//! Compiler2 body-lowering jobs and helpers.
//!
//! This module lowers one defined function at a time into Compiler2's
//! structured body form. It owns the local lowering algorithm, lambda capture
//! discovery, and generated-function definition path.

use crate::compiler2::{ValueMap, ValueSet};
use crate::fast_hash::{HashMap, HashSet};
use std::borrow::Cow;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ast::{
    AfterClause, BinOp, BitField, BitSize, CallableName, CatchClause, Expr, FnClause, LambdaClause, MatchClause,
    Pattern, PatternBitSize, QuoteForm, RaisingForm, RescueClause, Spanned, TryForm, UnOp, Var, WithBinding,
};
use crate::diag::Diagnostic;
use crate::diag::codes;
use crate::diag::driver::emit_through;
use crate::dispatch_matrix::pattern::{
    LastResort, PatternBodyId, PatternDispatchError, PatternRow, PatternSubjectRef, RowTarget, SourcePatternError,
    SourcePatternRows, pattern_dispatch_from_source, pattern_dispatch_from_source_with_resolver,
};
use fz_runtime::any_value::ValueKind;
use fz_runtime::module_name::{RESOURCE_PAYLOAD_FIELD, STRUCT_MODULE_FIELD};

use crate::function_surface::FunctionSurface;
use crate::ground_value::GroundValue;
use crate::literal_term::LiteralTerm;
use crate::modules::identity::ModuleName;
use crate::source::{SourceMap, Span};

use super::super::body::{
    BuiltItem, CallArg, CallSiteId, ControlDestination, ControlDispatch, ControlEntryId, ControlEntryOrigin,
    DirectCallee, DispatchBindings, HandlerBinds, LoweredBitField, LoweredBitFieldSpec, LoweredBitSize, LoweredBody,
    LoweredClause, LoweredEntry, LoweredMapKey, LoweredStep, LoweredTail, MapAccess, MapBaseSite, OutcomeArgument,
    ReceiveAfter, SubjectOriginRoot, SubjectOwner, SubjectPath, ValueId, step_used_values,
};
use super::super::code::SourceOwner;
use super::super::drive::{FactKey, JobEffects, current_uses, emit_job_diagnostic, unsettled_grounds};
use super::super::identity::{FunctionId, FunctionSource, ModuleId};
use super::super::module_interface::{InterfaceCallableKind, InterfaceRequester};
use super::super::namespace::{BareCallable, Namespace, NamespaceSymbol};
use super::super::quoted_expander::{emit_surface_read_error, is_compiler_define_call};
use super::super::source::{QuotedAstNode, QuotedSourceCursor, QuotedSourceError};
use super::super::world::{BareUser, World};
use super::dispatch::{
    collect_guard_calls_in_expr, hoist_zero_argument_guard_calls, resolve_guard_callee, resolve_guard_callee_checked,
};
use fz_engine::{FactUse, FatalError};

mod constant_fields;
mod construction_contract;
mod storage_roots;
use storage_roots::{LaterUses, StorageRootIndex, entries_reached_from};

type Output = FactKey;
type Changed = FactKey;

#[derive(Debug)]
struct ExprClause {
    span: Span,
    params: Vec<ValueId>,
    arguments: Box<[super::super::body::OutcomeArgument]>,
    body: ExprBlock,
}

#[derive(Debug)]
struct ExprBlock {
    span: Span,
    steps: Vec<ExprStep>,
    result: ValueId,
}

impl ExprBlock {
    fn into_pending(self) -> PendingBlock {
        PendingBlock {
            span: self.span,
            steps: self.steps.into_iter(),
            result: self.result,
            unplaced: Unplaced::default(),
        }
    }
}

/// The steps of a block still to be planned, taken front to back. What is
/// left after a step is the block that resumes there.
struct PendingBlock {
    span: Span,
    steps: std::vec::IntoIter<ExprStep>,
    result: ValueId,
    /// Ground constants an earlier block met and left for the first step
    /// here that reads one.
    unplaced: Unplaced,
}

impl PendingBlock {
    /// Whether nothing remains but the value of the step that was just taken.
    fn resumes_nothing_after(&self, value: ValueId) -> bool {
        self.steps.len() == 0 && value == self.result
    }
}

/// A block planned up to the control step that ends it, waiting for the
/// destination of that step's value.
struct Segment {
    span: Span,
    origin: ControlEntryOrigin,
    params: Vec<ValueId>,
    captures: Vec<ValueId>,
    steps: Vec<LoweredStep>,
    end: SegmentEnd,
}

enum SegmentEnd {
    /// The block ran out of steps; its result is its value.
    Result(ValueId),
    /// A control step ends the block.
    Control(ExprStep),
}

/// The control step that ends a block's straight steps, with the constants
/// left for the block that resumes after it.
struct Control {
    step: ExprStep,
    value: ValueId,
    carried: Unplaced,
}

/// Plans `block`'s straight steps up to the control step that ends them,
/// placing each ground constant ahead of its first reader. A call places the
/// constants it reads and leaves the rest to the block that resumes after it;
/// any other control step places them all, since its nested blocks may read
/// any.
fn plan_segment(block: &mut PendingBlock) -> (Vec<LoweredStep>, Option<Control>) {
    let mut lowered = Vec::new();
    let mut unplaced = std::mem::take(&mut block.unplaced);
    while let Some(step) = block.steps.next() {
        match step {
            ExprStep::Const {
                value,
                literal: literal @ LiteralTerm::Ground(_),
            } => unplaced.hold(value, literal),
            step => match control_value(&step) {
                Some(value) => {
                    match call_operands(&step) {
                        Some(operands) => unplaced.place_before_call(&operands, block, value, &mut lowered),
                        None => unplaced.place_all(&mut lowered),
                    }
                    return (
                        lowered,
                        Some(Control {
                            step,
                            value,
                            carried: unplaced,
                        }),
                    );
                }
                None => {
                    let step = lower_straight_step(step);
                    let mut operands = Vec::new();
                    step_used_values(&step, |value| operands.push(value));
                    unplaced.place_read_by(&operands, &mut lowered);
                    lowered.push(step);
                }
            },
        }
    }
    unplaced.place_all(&mut lowered);
    (lowered, None)
}

/// The value of a step that ends a block's straight steps: a call, or a step
/// with blocks nested in it.
fn control_value(step: &ExprStep) -> Option<ValueId> {
    match step {
        ExprStep::DirectCall { value, .. } | ExprStep::ClosureCall { value, .. } | ExprStep::Dispatch { value, .. } => {
            Some(*value)
        }
        ExprStep::Receive(receive) => Some(receive.value),
        ExprStep::Try(try_step) => Some(try_step.value),
        _ => None,
    }
}

/// What a call reads: its module value, if it names one, or its callee, then
/// its arguments. `None` for a step that is not a call.
fn call_operands(step: &ExprStep) -> Option<Vec<ValueId>> {
    match step {
        ExprStep::DirectCall { callee, args, .. } => Some(
            callee
                .module_value()
                .into_iter()
                .chain(args.iter().map(|arg| arg.value))
                .collect(),
        ),
        ExprStep::ClosureCall { callee, args, .. } => Some(
            std::iter::once(*callee)
                .chain(args.iter().map(|arg| arg.value))
                .collect(),
        ),
        _ => None,
    }
}

/// Ground constants whose definition waits for the step that reads them. A
/// constant has no effect, so it is computed where it is used: ahead of its
/// first reader in the block, or in the block that resumes after a call when
/// the call does not read it, instead of in a frame carried across the call.
#[derive(Default)]
struct Unplaced(Vec<(ValueId, LiteralTerm)>);

impl Unplaced {
    fn hold(&mut self, value: ValueId, literal: LiteralTerm) {
        self.0.push((value, literal));
    }

    /// Places the constants among `operands` ahead of the step that reads them.
    fn place_read_by(&mut self, operands: &[ValueId], lowered: &mut Vec<LoweredStep>) {
        let (read, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.0)
            .into_iter()
            .partition(|(value, _)| operands.contains(value));
        self.0 = rest;
        lowered.extend(
            read.into_iter()
                .map(|(value, literal)| LoweredStep::Const { value, literal }),
        );
    }

    /// Places the constants a call reads ahead of it, and, when no block
    /// resumes after the call, the rest as well.
    fn place_before_call(
        &mut self,
        operands: &[ValueId],
        rest: &PendingBlock,
        call: ValueId,
        lowered: &mut Vec<LoweredStep>,
    ) {
        if rest.resumes_nothing_after(call) {
            self.place_all(lowered);
        } else {
            self.place_read_by(operands, lowered);
        }
    }

    /// Places every constant, for a step whose nested blocks may read any.
    fn place_all(&mut self, lowered: &mut Vec<LoweredStep>) {
        lowered.extend(
            std::mem::take(&mut self.0)
                .into_iter()
                .map(|(value, literal)| LoweredStep::Const { value, literal }),
        );
    }
}

#[derive(Debug)]
struct ExprDispatch {
    plan: Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>>,
    arm_blocks: Vec<ExprOutcome>,
    /// Where a subject no arm claims goes, or `None` when the plan raises
    /// its last resort instead.
    miss_block: Option<ExprBlock>,
    /// Set when this dispatch is a map update's test that its base is a map.
    map_base: Option<MapBaseSite>,
    /// What the body built each input from, as `ControlDispatch` records it.
    input_items: Vec<Box<[BuiltItem]>>,
}

#[derive(Debug)]
struct ExprOutcome {
    arguments: Box<[super::super::body::OutcomeArgument]>,
    block: ExprBlock,
}

#[derive(Debug)]
struct ExprReceiveAfter {
    span: Span,
    timeout: ValueId,
    body: ExprBlock,
}

#[derive(Debug)]
struct ExprReceive {
    value: ValueId,
    bindings: DispatchBindings,
    dispatch: Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>>,
    outcomes: Vec<ExprOutcome>,
    after: Option<ExprReceiveAfter>,
    captures: Vec<ValueId>,
}

/// A `try` body run under a handler. The handler block receives the raise's
/// kind, value, reason and exception name as `params`; the body block pops the handler
/// it ran under before anything that must not be protected, such as `else`
/// clauses.
#[derive(Debug)]
struct ExprTry {
    value: ValueId,
    body: ExprBlock,
    handler: ExprBlock,
    params: Vec<ValueId>,
    captures: Vec<ValueId>,
    /// Whether the handler is the program's bottom handler: the `try` of the
    /// program's entry.
    bottom: bool,
    binds: HandlerBinds,
}

/// The clause of a `try` whose body a handler row runs.
#[derive(Debug, Clone, Copy)]
enum HandlerClause {
    Rescue { clause: usize },
    Catch { clause: usize },
}

/// One dispatch row of a handler, and the clause whose body it runs.
#[derive(Debug, Clone)]
struct HandlerArm {
    row: PatternRow<super::super::types::Ty>,
    clause: HandlerClause,
}

impl HandlerArm {
    fn rescue(row: PatternRow<super::super::types::Ty>, clause: usize) -> Self {
        Self {
            row,
            clause: HandlerClause::Rescue { clause },
        }
    }

    fn catch(row: PatternRow<super::super::types::Ty>, clause: usize) -> Self {
        Self {
            row,
            clause: HandlerClause::Catch { clause },
        }
    }
}

/// The clauses of one `try`, as the source wrote them.
struct TrySections<'a> {
    body: &'a Spanned<Expr>,
    rescue: &'a [RescueClause],
    catch: &'a [CatchClause],
    else_clauses: &'a [MatchClause],
    after: Option<&'a Spanned<Expr>>,
    form: TryForm,
}

const ERROR_KIND: &str = "error";
/// The kind, the value, the reason and the exception name a raise delivers.
const DELIVERED_SUBJECTS: usize = 4;
const REREAISE_OUTSIDE_A_HANDLER_CLAUSE: &str =
    "__reraise__() continues the raise a catch or rescue clause was delivered, and is available only inside one";
const STACKTRACE_OUTSIDE_A_HANDLER_CLAUSE: &str =
    "__STACKTRACE__ is available only inside catch and rescue clauses of try expressions";

#[derive(Debug)]
enum ExprStep {
    Const {
        value: ValueId,
        literal: LiteralTerm,
    },
    Tuple {
        value: ValueId,
        items: Vec<ValueId>,
    },
    List {
        value: ValueId,
        items: Vec<ValueId>,
        tail: Option<ValueId>,
    },
    Map {
        value: ValueId,
        entries: Vec<(LoweredMapKey, ValueId)>,
    },
    /// `%{base | k: v, ...}`. `value` is the updated map when `ok`, which is
    /// false when `base` lacks one of the keys.
    MapUpdate {
        value: ValueId,
        ok: ValueId,
        base: ValueId,
        entries: Vec<(LoweredMapKey, ValueId)>,
    },
    Struct {
        value: ValueId,
        module: super::super::identity::ModuleId,
        fields: Vec<(String, ValueId)>,
    },
    Bitstring {
        value: ValueId,
        fields: Vec<LoweredBitField>,
    },
    FunctionRef {
        value: ValueId,
        function: FunctionId,
    },
    DirectCall {
        value: ValueId,
        callsite: CallSiteId,
        callee: DirectCallee,
        args: Vec<CallArg>,
    },
    ClosureCall {
        value: ValueId,
        callsite: CallSiteId,
        callee: ValueId,
        args: Vec<CallArg>,
    },
    Lambda {
        value: ValueId,
        function: FunctionId,
        captures: Vec<ValueId>,
    },
    BinaryOp {
        value: ValueId,
        op: crate::ast::BinOp,
        left: ValueId,
        right: ValueId,
    },
    UnaryOp {
        value: ValueId,
        op: crate::ast::UnOp,
        input: ValueId,
    },
    MapIndex {
        value: ValueId,
        base: ValueId,
        key: LoweredMapKey,
    },
    FieldAccess {
        value: ValueId,
        base: ValueId,
        field: String,
    },
    Dispatch {
        value: ValueId,
        inputs: Vec<ValueId>,
        bindings: DispatchBindings,
        dispatch: Box<ExprDispatch>,
    },
    Receive(Box<ExprReceive>),
    Try(Box<ExprTry>),
    PopHandler,
}

/// The facts `lower_function` cannot conclude without: the function's own
/// definition, and the entry plan that hands each clause the values its
/// pattern binds.
pub(super) fn lower_function_gates(world: &World, function: FunctionId) -> Vec<FactKey> {
    if world.function_defined_revision(function).is_none() {
        return vec![FactKey::FunctionDefined(function)];
    }
    let entry_plan = FactKey::EntryDispatch(function);
    if !world.has_fact(&entry_plan) {
        return vec![entry_plan];
    }
    Vec::new()
}

/// Lowers one demanded function into Compiler2's structured body form.
///
/// This job reads the frozen function definition and emits one reusable body
/// fact keyed by `FunctionId`. It lowers only that function, plus any lambda
/// definitions it syntactically owns, and leaves unrelated bodies cold.
///
/// An extern has no body of its own -- its wire ABI is resolved once, by its
/// own `FunctionContract` (`jobs/contract.rs`) -- so nothing ever demands
/// `LoweredBody` for one, and this job never runs for one either.
pub(super) fn lower_function(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
) -> Result<JobEffects, FatalError> {
    if let Some(gate) = lower_function_gates(world, function).into_iter().next() {
        return Ok(JobEffects::wait_on_current(gate));
    }
    let (source, surface) = world.function_definition(function);
    let (source, surface) = (Rc::clone(source), Rc::clone(surface));
    debug_assert!(
        surface.extern_abi.is_none(),
        "an extern has no LoweredBody; nothing should ever demand one for {function:?}"
    );

    let user = BareUser {
        module: source.owner_module,
        function,
    };
    let mut reads = vec![FactKey::FunctionDefined(function)];
    let mut waits = HashSet::default();
    for clause in &surface.clauses {
        for param in &clause.params {
            collect_local_pattern_requirements(
                world,
                tel,
                source.namespace(),
                user,
                source.owner,
                param,
                &mut reads,
                &mut waits,
            )?;
        }
        if let Some(guard) = &clause.guard {
            collect_local_dispatch_requirements(
                world,
                tel,
                source.namespace(),
                user,
                source.owner,
                guard,
                &mut reads,
                &mut waits,
            )?;
        }
        collect_local_dispatch_requirements(
            world,
            tel,
            source.namespace(),
            user,
            source.owner,
            &clause.body,
            &mut reads,
            &mut waits,
        )?;
    }
    if !waits.is_empty() {
        return Ok(JobEffects {
            reads: current_uses(reads),
            waits: waits.into_iter().collect(),
            ..JobEffects::default()
        });
    }

    for diagnostic in super::scope::variable_diagnostics(&surface.clauses) {
        super::super::drive::ExecutionContext::new(world, tel).emit_warning_once(diagnostic);
    }
    let entry_plan = world.entry_dispatch(function);
    let mut lowerer = Lowerer::new(world, tel, function, &source, &surface);
    let (body, mut outputs, mut changed) = lowerer.lower(entry_plan)?;
    emit_ownership_work(
        tel,
        function,
        lowerer.ownership_steps_scanned,
        lowerer.ownership_pairs_compared,
    );
    let body_changed =
        super::super::drive::ExecutionContext::new(lowerer.world, tel).define_lowered_body(function, body);
    outputs.push(FactKey::LoweredBody(function));
    if body_changed {
        changed.push(FactKey::LoweredBody(function));
    }
    // The plan is read as a concluded answer: a redefinition outdates it before
    // its own job has re-run, and a body lowered against the outdated plan
    // would bind names the new head does not have.
    let mut reads = current_uses(reads);
    reads.push(FactUse::concluded(FactKey::EntryDispatch(function)));
    Ok(JobEffects {
        reads,
        outputs,
        changed,
        ..JobEffects::default()
    })
}

/// What ownership construction did while lowering this function.
/// `steps_scanned` counts the steps it read in sequence; everything else it
/// asks -- where a value is defined, what a later step uses -- is a table
/// lookup, so the count stays proportional to the body instead of to the
/// constructions the body contains. `pairs_compared` counts the tuple items
/// it set against a later use to decide whether the two can overlap.
fn emit_ownership_work(
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    steps_scanned: u64,
    pairs_compared: u64,
) {
    tel.dispatch(
        &["fz", "compiler2", "lowered_body", "ownership"],
        &crate::measurements! { steps_scanned: steps_scanned, pairs_compared: pairs_compared },
        &crate::metadata! { function_id: u64::from(function.as_u32()) },
    );
}

fn collect_local_dispatch_requirements(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    user: BareUser,
    owner: SourceOwner,
    expr: &Spanned<Expr>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    match &expr.node {
        Expr::Case(subject, clauses) => {
            if let Some(subject) = subject {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, subject, reads, waits)?;
            }
            for clause in clauses {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, &clause.pattern, reads, waits)?;
                if let Some(guard) = &clause.guard {
                    collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
        }
        Expr::With(bindings, body, else_clauses) => {
            for binding in bindings {
                match binding {
                    WithBinding::Match { pattern, guard, expr } => {
                        collect_local_pattern_requirements(world, tel, namespace, user, owner, pattern, reads, waits)?;
                        if let Some(guard) = guard {
                            collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                        }
                        collect_local_dispatch_requirements(world, tel, namespace, user, owner, expr, reads, waits)?;
                    }
                    WithBinding::Bare(expr) => {
                        collect_local_dispatch_requirements(world, tel, namespace, user, owner, expr, reads, waits)?;
                    }
                }
            }
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, body, reads, waits)?;
            for clause in else_clauses {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, &clause.pattern, reads, waits)?;
                if let Some(guard) = &clause.guard {
                    collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
        }
        Expr::If(cond, then_expr, else_expr) => {
            collect_condition_requirements(world, tel, namespace, user, cond, reads, waits)?;
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, cond, reads, waits)?;
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, then_expr, reads, waits)?;
            if let Some(else_expr) = else_expr {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, else_expr, reads, waits)?;
            }
        }
        Expr::Cond(arms) => {
            for (cond, body) in arms {
                collect_condition_requirements(world, tel, namespace, user, cond, reads, waits)?;
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, cond, reads, waits)?;
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, body, reads, waits)?;
            }
        }
        Expr::Try {
            body,
            rescue,
            catch,
            else_clauses,
            after,
            form: _,
        } => {
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, body, reads, waits)?;
            for clause in catch {
                for pattern in [&clause.kind, &clause.value] {
                    collect_local_pattern_requirements(world, tel, namespace, user, owner, pattern, reads, waits)?;
                }
                if let Some(guard) = &clause.guard {
                    collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
            for clause in rescue {
                for exception in &clause.exceptions {
                    let module = world.resolve_module_target(namespace, &exception.node);
                    record_struct_reference(
                        world,
                        tel,
                        user.module,
                        owner,
                        module,
                        std::iter::empty(),
                        exception.span,
                        reads,
                        waits,
                    )?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
            for clause in else_clauses {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, &clause.pattern, reads, waits)?;
                if let Some(guard) = &clause.guard {
                    collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
            if let Some(after) = after {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, after, reads, waits)?;
            }
        }
        Expr::Receive { clauses, after } => {
            for clause in clauses {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, &clause.pattern, reads, waits)?;
                if let Some(guard) = &clause.guard {
                    collect_local_guard_requirements(world, tel, namespace, user, guard, reads, waits)?;
                }
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &clause.body, reads, waits)?;
            }
            if let Some(after) = after {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &after.timeout, reads, waits)?;
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &after.body, reads, waits)?;
            }
        }
        Expr::Match(pattern, rhs) => {
            collect_local_pattern_requirements(world, tel, namespace, user, owner, pattern, reads, waits)?;
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, rhs, reads, waits)?;
        }
        Expr::Ascribe(rhs, _) | Expr::UnOp(_, rhs) | Expr::Capture(rhs) | Expr::Unquote(rhs) => {
            if matches!(expr.node, Expr::UnOp(UnOp::Not, _)) {
                collect_condition_requirements(world, tel, namespace, user, rhs, reads, waits)?;
            }
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, rhs, reads, waits)?;
        }
        Expr::Quote(_, _, splices) => {
            // The quote's own text is data, not code, until whatever it
            // expands into is spliced somewhere and decoded on its own; only
            // its already-decoded `unquote` splices run here, so only they
            // can need a fact.
            for expr in splices {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, expr, reads, waits)?;
            }
        }
        Expr::Field(base, _) => {
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, base, reads, waits)?;
        }
        Expr::BinOp(_, left, right) | Expr::Index(left, right) => {
            if matches!(expr.node, Expr::BinOp(BinOp::And | BinOp::Or, _, _)) {
                collect_condition_requirements(world, tel, namespace, user, left, reads, waits)?;
                collect_condition_requirements(world, tel, namespace, user, right, reads, waits)?;
            }
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, left, reads, waits)?;
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, right, reads, waits)?;
        }
        Expr::Call(target, args) | Expr::ClosureCall(target, args) => {
            collect_local_dispatch_requirements(world, tel, namespace, user, owner, target, reads, waits)?;
            for arg in args {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, arg, reads, waits)?;
            }
        }
        Expr::List(items, tail) => {
            for item in items {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, item, reads, waits)?;
            }
            if let Some(tail) = tail {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, tail, reads, waits)?;
            }
        }
        Expr::Tuple(items) => {
            for item in items {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, item, reads, waits)?;
            }
        }
        Expr::Bitstring(fields) => {
            for field in fields {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, &field.value, reads, waits)?;
                if let Some(BitSize::Expr(size)) = &field.spec.size {
                    collect_local_dispatch_requirements(world, tel, namespace, user, owner, size, reads, waits)?;
                }
            }
            let segment_values: Vec<Var> = (0..fields.len()).map(segment_value).collect();
            let segment_sizes: Vec<Var> = (0..fields.len()).map(segment_size).collect();
            let names = construction_contract::SegmentNames {
                values: &segment_values,
                sizes: &segment_sizes,
            };
            if let Some(check) = construction_contract::construction_check(fields, names, expr.span) {
                collect_local_guard_requirements(world, tel, namespace, user, &check.test, reads, waits)?;
            }
        }
        Expr::Map(entries) | Expr::MapUpdate(_, entries) => {
            if let Expr::MapUpdate(base, _) = &expr.node {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, base, reads, waits)?;
            }
            for (key, value) in entries {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, key, reads, waits)?;
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, value, reads, waits)?;
            }
        }
        Expr::Struct { module, fields } => {
            let module = world.resolve_module_target(namespace, module);
            record_struct_reference(
                world,
                tel,
                user.module,
                owner,
                module,
                fields.iter().map(|(name, _)| name.as_str()),
                expr.span,
                reads,
                waits,
            )?;
            for (_, value) in fields {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, value, reads, waits)?;
            }
        }
        Expr::Block(exprs) => {
            for expr in exprs {
                collect_local_dispatch_requirements(world, tel, namespace, user, owner, expr, reads, waits)?;
            }
        }
        Expr::Lambda { .. } => {}
        Expr::CaptureArg(_)
        | Expr::Alias(_)
        | Expr::FnRef { .. }
        | Expr::Var(_)
        | Expr::Int(_)
        | Expr::Float(_)
        | Expr::Binary(_)
        | Expr::Atom(_)
        | Expr::Bool(_)
        | Expr::Nil => {}
    }
    Ok(())
}

/// Walks one pattern for the same reason `collect_local_dispatch_requirements`
/// walks expressions: a `%Mod{field: pattern, ...}` struct pattern needs
/// `Mod`'s schema before executable pattern dispatch or body binding can use its
/// fields. Entry, guard-helper, and body jobs share these field obligations and
/// the `StructDefined` wait, mirroring the `Expr::Struct` arm above.
/// A pattern's only dispatch calls are the ones in a bitstring field's size
/// expression, which is a guard; every other guard is walked separately. So
/// this recurses far enough to find nested struct patterns and those sizes.
pub(super) fn collect_local_pattern_requirements(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    user: BareUser,
    owner: SourceOwner,
    pattern: &Spanned<Pattern>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    match &pattern.node {
        Pattern::Struct { module, fields } => {
            let module = world.resolve_module_target(namespace, module);
            record_struct_reference(
                world,
                tel,
                user.module,
                owner,
                module,
                fields.iter().map(|(name, _)| name.as_str()),
                pattern.span,
                reads,
                waits,
            )?;
            for (_, field_pattern) in fields {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, field_pattern, reads, waits)?;
            }
        }
        Pattern::Tuple(items) => {
            for item in items {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, item, reads, waits)?;
            }
        }
        Pattern::List(items, tail) => {
            for item in items {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, item, reads, waits)?;
            }
            if let Some(tail) = tail {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, tail, reads, waits)?;
            }
        }
        Pattern::Map(entries) => {
            for (_, value) in entries {
                collect_local_pattern_requirements(world, tel, namespace, user, owner, value, reads, waits)?;
            }
        }
        Pattern::Both(left, right) => {
            collect_local_pattern_requirements(world, tel, namespace, user, owner, left, reads, waits)?;
            collect_local_pattern_requirements(world, tel, namespace, user, owner, right, reads, waits)?;
        }
        Pattern::Bitstring(fields) => {
            for field in fields {
                if let Some(PatternBitSize::Expr { expr: size, .. }) = &field.spec.size {
                    collect_local_guard_requirements(world, tel, namespace, user, size, reads, waits)?;
                }
                collect_local_pattern_requirements(world, tel, namespace, user, owner, &field.value, reads, waits)?;
            }
        }
        Pattern::Wildcard
        | Pattern::Var(_)
        | Pattern::Int(_)
        | Pattern::Float(_)
        | Pattern::Binary(_)
        | Pattern::Atom(_)
        | Pattern::Bool(_)
        | Pattern::AnyAtom
        | Pattern::Nil
        | Pattern::Pinned(_) => {}
    }
    Ok(())
}

/// One `%Mod{...}` a function body writes, as a literal or a pattern. The body
/// needs `Mod`'s struct for the order of its fields, so it reads
/// `StructDefined(Mod)`, or waits for it, and refuses a field that struct does
/// not declare. `reads` already holds the definition the reference is written
/// in, so the refusal waits for both to settle.
///
/// `module_id` is the module the name resolves to in the reference's own
/// namespace, the same one the later `Lowerer` pass consumes.
#[allow(clippy::too_many_arguments)]
pub(super) fn record_struct_reference<'a>(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    owner_module: ModuleId,
    owner: SourceOwner,
    module_id: ModuleId,
    written: impl Iterator<Item = &'a str>,
    span: Span,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    let requester = InterfaceRequester {
        owner,
        module: owner_module,
        span,
    };
    world.note_struct_reference_expectation(module_id, requester);
    let fact = FactKey::StructDefined(module_id);
    if !world.has_fact(&fact) {
        waits.insert(FactUse::current(fact));
        return Ok(());
    }
    reads.push(fact);
    let undeclared = world.undeclared_struct_fields(module_id, written);
    if undeclared.is_empty() {
        return Ok(());
    }
    let unsettled = unsettled_grounds(world, reads);
    if unsettled.is_empty() {
        let refused = |msg| Diagnostic::error(codes::RESOLVE_UNKNOWN_STRUCT_FIELD, msg, span);
        emit_through(tel, &undeclared.into_iter().map(refused).collect::<Vec<_>>());
        return Err(FatalError);
    }
    waits.extend(unsettled);
    Ok(())
}

/// A condition that is a question is decided as a guard, and needs what a
/// guard does.
fn collect_condition_requirements(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    user: BareUser,
    cond: &Spanned<Expr>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    if !super::condition::require_question(world, namespace, cond, reads, waits) {
        return Ok(());
    }
    collect_local_guard_requirements(world, tel, namespace, user, cond, reads, waits)
}

fn collect_local_guard_requirements(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    user: BareUser,
    guard: &Spanned<Expr>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    let mut calls = Vec::new();
    collect_guard_calls_in_expr(guard, &mut calls).map_err(|span| {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                "compiler2 case/with guards must be dispatch-pure".to_string(),
                span,
            ),
        )
    })?;
    for call in calls {
        let callee = resolve_guard_callee(world, tel, namespace, user, &call)?;
        super::type_predicate::require_guard_callee(world, tel, callee, reads, waits)?;
    }
    Ok(())
}

/// What decides a branch: the values it reads and the plan over them.
struct Decider {
    inputs: Vec<ValueId>,
    bindings: DispatchBindings,
    plan: crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>,
}

struct Lowerer<'w, 'tel, 'f, T: crate::telemetry::Telemetry> {
    world: &'w mut World,
    telemetry: &'tel T,
    owner: FunctionId,
    namespace: Namespace,
    source: &'f FunctionSource,
    surface: &'f FunctionSurface,
    next_value: u32,
    next_callsite: u32,
    handlers: Vec<super::super::body::LocalHandler>,
    generated: Vec<Output>,
    generated_changed: Vec<Changed>,
    generated_ids: Vec<FunctionId>,
    capture_seeds: Vec<(ControlEntryId, Vec<ValueId>)>,
    ownership_steps_scanned: u64,
    ownership_pairs_compared: u64,
    /// The kind, value and reason each enclosing `catch` or `rescue` clause was
    /// delivered, innermost last.
    delivered: Vec<Vec<ValueId>>,
}

struct QuoteLowerer<'a, 'w, 'tel, 'f, 'env, 'steps, 'q, T: crate::telemetry::Telemetry> {
    lowerer: &'a mut Lowerer<'w, 'tel, 'f, T>,
    env: &'env mut HashMap<Var, ValueId>,
    steps: &'steps mut Vec<ExprStep>,
    form: QuoteForm,
    /// Every `unquote(e)` inside this quote, already decoded in the same
    /// walk order this lowering walk encounters them. `next_splice` tracks
    /// how many have been taken so far.
    splices: &'q [Spanned<Expr>],
    next_splice: usize,
    /// How many `quote`s enclose the node being lowered inside this one. An
    /// `unquote` inside one of them belongs to it, so it stays quoted code.
    nested_quotes: usize,
}

impl<'a, 'w, 'tel, 'f, 'env, 'steps, 'q, T: crate::telemetry::Telemetry>
    QuoteLowerer<'a, 'w, 'tel, 'f, 'env, 'steps, 'q, T>
{
    fn new(
        lowerer: &'a mut Lowerer<'w, 'tel, 'f, T>,
        env: &'env mut HashMap<Var, ValueId>,
        steps: &'steps mut Vec<ExprStep>,
        form: QuoteForm,
        splices: &'q [Spanned<Expr>],
    ) -> Self {
        Self {
            lowerer,
            env,
            steps,
            form,
            splices,
            next_splice: 0,
            nested_quotes: 0,
        }
    }

    /// Walks a quoted-source node and reconstructs the equivalent quoted
    /// value: literals and lists and 2-tuples recurse structurally, and every
    /// `{head, meta, args}` node either splices an `unquote`, binds a call to
    /// its callable, or builds a variable reference. One case per shape, not
    /// one per language construct, so anything Elixir can quote, fz can too.
    ///
    /// Everything but an `unquote` is known here, so a subtree that holds none
    /// is one constant and only the nodes above an `unquote` are built.
    fn lower(&mut self, cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<ValueId, FatalError> {
        let quoted = self.quoted(cursor, sources)?;
        Ok(self.value(quoted))
    }

    fn quoted(&mut self, cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Quoted, FatalError> {
        match self.ast_node(cursor, sources)? {
            Some(node) => self.lower_ast_node(&node, sources),
            None => self.lower_literal(cursor, sources),
        }
    }

    fn each_quoted(&mut self, cursors: &[QuotedSourceCursor], sources: &SourceMap) -> Result<Vec<Quoted>, FatalError> {
        cursors.iter().map(|cursor| self.quoted(cursor, sources)).collect()
    }

    fn ast_node(&self, cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Option<QuotedAstNode>, FatalError> {
        cursor.ast_node(sources).map_err(|error| self.surface_error(error))
    }

    fn surface_error(&self, error: QuotedSourceError) -> FatalError {
        emit_surface_read_error(self.lowerer.telemetry, "compiler2 quote lowering", &error)
    }

    fn lower_literal(&mut self, cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Quoted, FatalError> {
        let ground = match cursor.root().value_kind() {
            ValueKind::INT => GroundValue::Int(cursor.int_value().map_err(|error| self.surface_error(error))?),
            ValueKind::FLOAT => GroundValue::from_f64(cursor.float_value().map_err(|error| self.surface_error(error))?),
            ValueKind::ATOM => {
                let atom = cursor.atom_name().map_err(|error| self.surface_error(error))?;
                match atom.as_str() {
                    "true" => GroundValue::Bool(true),
                    "false" => GroundValue::Bool(false),
                    "nil" => GroundValue::Nil,
                    _ => GroundValue::Atom(atom.to_string()),
                }
            }
            ValueKind::BITSTRING | ValueKind::BINVIEW => {
                GroundValue::Binary(cursor.raw_bytes().map_err(|error| self.surface_error(error))?)
            }
            ValueKind::LIST => {
                let items = cursor.list_items().map_err(|error| self.surface_error(error))?;
                return self.items(&items, sources);
            }
            ValueKind::STRUCT => {
                let items = cursor.tuple_items().map_err(|error| self.surface_error(error))?;
                if self.any_splice(&items, sources)? {
                    return self.splicing_pair(&items, sources);
                }
                let items = self.each_quoted(&items, sources)?;
                return Ok(self.tuple(items));
            }
            other => {
                return Err(self.surface_error(QuotedSourceError::new(format!(
                    "unsupported quoted source runtime kind {other:?}"
                ))));
            }
        };
        Ok(Quoted::Constant(ground.into()))
    }

    fn lower_ast_node(&mut self, node: &QuotedAstNode, sources: &SourceMap) -> Result<Quoted, FatalError> {
        if node.tail.root().value_kind() != ValueKind::LIST {
            let name = node.head.atom_name().map_err(|error| self.surface_error(error))?;
            return self.lower_variable(node, &name);
        }

        let args = node.tail.list_items().map_err(|error| self.surface_error(error))?;

        if node.head.root().value_kind() == ValueKind::ATOM {
            let name = node.head.atom_name().map_err(|error| self.surface_error(error))?;
            if name == "unquote" && args.len() == 1 && self.nested_quotes == 0 {
                return self.lower_checked_unquote().map(Quoted::Built);
            }
            if name == "unquote_splicing" && args.len() == 1 && self.nested_quotes == 0 {
                return Err(self.splice_outside_arguments(node));
            }
            let nested = name == "quote";
            self.nested_quotes += usize::from(nested);
            let values = self.items(&args, sources);
            self.nested_quotes -= usize::from(nested);
            let values = values?;
            let meta = self.node_meta(node)?;
            return Ok(self.lower_call_node(&name, meta, values));
        }

        let head = self.quoted(&node.head, sources)?;
        let tail = if is_compiler_define_call(node, args.len(), sources).map_err(|error| self.surface_error(error))? {
            self.define_args(&args, sources)?
        } else {
            self.items(&args, sources)?
        };
        let meta = self.node_meta(node)?;
        Ok(self.tuple(vec![head, Quoted::Constant(meta), tail]))
    }

    /// The quoted list of `cursors`, in which each `unquote_splicing(e)` puts
    /// the elements of `e`'s list in its place, as in Elixir: a call's
    /// arguments, a list's elements, a block's statements and a tuple's
    /// elements are all such lists. `[a, unquote_splicing(x) | t]` splices
    /// before the tail `t`. A list with no splice is one constant or one
    /// built list; with one, the pieces join through `:elixir_quote`.
    fn items(&mut self, cursors: &[QuotedSourceCursor], sources: &SourceMap) -> Result<Quoted, FatalError> {
        let mut chunks = Vec::with_capacity(cursors.len());
        for (index, cursor) in cursors.iter().enumerate() {
            chunks.push(self.chunk(cursor, index + 1 == cursors.len(), sources)?);
        }
        let tail = match chunks.last() {
            Some(Chunk::TailSplice { .. }) => chunks.pop(),
            _ => None,
        };
        let prefix = self.join_chunks(chunks)?;
        let Some(Chunk::TailSplice { spliced, tail, span }) = tail else {
            return Ok(prefix);
        };
        let tail = self.value(tail);
        let prefix = self.value(prefix);
        self.call_quote_runtime("tail_list", vec![spliced, tail, prefix], span)
            .map(Quoted::Built)
    }

    fn chunk(&mut self, cursor: &QuotedSourceCursor, last: bool, sources: &SourceMap) -> Result<Chunk, FatalError> {
        if self.splice_node(cursor, sources)?.is_some() {
            let span = self.next_splice_span();
            return Ok(Chunk::Splice {
                spliced: self.lower_unquote()?,
                span,
            });
        }
        if last && let Some(tail) = self.tail_splice(cursor, sources)? {
            let span = self.next_splice_span();
            let spliced = self.lower_unquote()?;
            let tail = self.quoted(&tail, sources)?;
            return Ok(Chunk::TailSplice { spliced, tail, span });
        }
        self.quoted(cursor, sources).map(Chunk::Item)
    }

    /// The chunks as one list, built from the right: each splice is
    /// prepended to everything after it by `:elixir_quote.list/2`.
    fn join_chunks(&mut self, chunks: Vec<Chunk>) -> Result<Quoted, FatalError> {
        let mut rest: Option<Quoted> = None;
        let mut pending: Vec<Quoted> = Vec::new();
        for chunk in chunks.into_iter().rev() {
            match chunk {
                Chunk::Item(item) => pending.push(item),
                Chunk::Splice { spliced, span } => {
                    pending.reverse();
                    let after = self.list_before(std::mem::take(&mut pending), rest.take());
                    let after = self.value(after);
                    let joined = self.call_quote_runtime("list", vec![spliced, after], span)?;
                    rest = Some(Quoted::Built(joined));
                }
                Chunk::TailSplice { .. } => unreachable!("only the last element of a list splices before a tail"),
            }
        }
        pending.reverse();
        Ok(self.list_before(pending, rest))
    }

    /// `items` followed by the list `rest`, when there is one.
    fn list_before(&mut self, items: Vec<Quoted>, rest: Option<Quoted>) -> Quoted {
        let Some(rest) = rest else {
            return self.list(items);
        };
        if items.is_empty() {
            return rest;
        }
        let items = items.into_iter().map(|item| self.value(item)).collect();
        let tail = Some(self.value(rest));
        let value = self.lowerer.fresh_value();
        self.steps.push(ExprStep::List { value, items, tail });
        Quoted::Built(value)
    }

    /// A pair with an `unquote_splicing` in it is quoted as the `{}` call
    /// Elixir makes of it, so the splice can supply any number of elements.
    fn splicing_pair(&mut self, items: &[QuotedSourceCursor], sources: &SourceMap) -> Result<Quoted, FatalError> {
        let args = self.items(items, sources)?;
        Ok(self.lower_call_node("{}", LiteralTerm::List(Vec::new()), args))
    }

    fn any_splice(&self, cursors: &[QuotedSourceCursor], sources: &SourceMap) -> Result<bool, FatalError> {
        for cursor in cursors {
            if self.splice_node(cursor, sources)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The `unquote_splicing(e)` node `cursor` holds, when it belongs to the
    /// quote being lowered.
    fn splice_node(
        &self,
        cursor: &QuotedSourceCursor,
        sources: &SourceMap,
    ) -> Result<Option<QuotedAstNode>, FatalError> {
        if self.nested_quotes > 0 {
            return Ok(None);
        }
        Ok(self
            .ast_node(cursor, sources)?
            .filter(|node| self.is_call_named(node, "unquote_splicing", 1)))
    }

    /// The tail `t` of the last element `unquote_splicing(e) | t`.
    fn tail_splice(
        &self,
        cursor: &QuotedSourceCursor,
        sources: &SourceMap,
    ) -> Result<Option<QuotedSourceCursor>, FatalError> {
        if self.nested_quotes > 0 {
            return Ok(None);
        }
        let Some(node) = self.ast_node(cursor, sources)? else {
            return Ok(None);
        };
        if !self.is_call_named(&node, "|", 2) {
            return Ok(None);
        }
        let parts = node.tail.list_items().map_err(|error| self.surface_error(error))?;
        Ok(self.splice_node(&parts[0], sources)?.map(|_| parts[1].clone()))
    }

    fn is_call_named(&self, node: &QuotedAstNode, name: &str, arity: usize) -> bool {
        node.head.root().value_kind() == ValueKind::ATOM
            && node.head.atom_name().is_ok_and(|head| head == name)
            && node.tail.root().value_kind() == ValueKind::LIST
            && node.tail.list_len().is_ok_and(|len| len == arity)
    }

    fn splice_outside_arguments(&self, node: &QuotedAstNode) -> FatalError {
        emit_job_diagnostic(
            self.lowerer.telemetry,
            Diagnostic::error(
                codes::MACRO_INVALID_QUOTED_EXPR,
                "unquote_splicing only works inside arguments and block contexts, wrap it in parens if you want it to work with one-liners",
                node.span.unwrap_or(Span::DUMMY),
            ),
        )
    }

    /// The arguments of `Fz.Compiler.define(source, env)`: `source` is quoted
    /// code and is checked, `env` is the `Macro.Env` the compiler reads back,
    /// the one value a quote may embed unchecked (see `first_invalid_quoted_expr`).
    fn define_args(&mut self, args: &[QuotedSourceCursor], sources: &SourceMap) -> Result<Quoted, FatalError> {
        let source = self.quoted(&args[0], sources)?;
        let env = match self.ast_node(&args[1], sources)? {
            Some(node) if self.nested_quotes == 0 && self.is_call_named(&node, "unquote", 1) => {
                Quoted::Built(self.lower_unquote()?)
            }
            _ => self.quoted(&args[1], sources)?,
        };
        Ok(self.list(vec![source, env]))
    }

    /// `unquote(e)` as Elixir's `quote` builds it: the value of `e` is spliced
    /// in only if it is quoted code, and `unquote` raises `ArgumentError` on
    /// anything else. The test and the raise are the runtime's externs, called
    /// directly, so a macro that unquotes analyses two externs and no wrapper.
    /// A bootstrap quote is built without the check, and so is an unquote
    /// fragment: Elixir never calls `unquote/1` for one, and the expander
    /// refuses an invalid value in it as `macro/invalid-quoted-expr`.
    fn lower_checked_unquote(&mut self) -> Result<ValueId, FatalError> {
        let span = self.next_splice_span();
        let value = self.lower_unquote()?;
        if self.form == QuoteForm::Fragment || self.quotes_bootstrap_code() {
            return Ok(value);
        }
        let kernel = self
            .lowerer
            .world
            .reference_module(ModuleName::from_segments(vec!["Kernel".to_string()]));
        let valid = self.lowerer.world.reference_function(kernel, "fz_shallow_valid_ast", 1);
        let raise = self.lowerer.world.reference_function(kernel, "fz_unquote_raise", 1);
        let (ok, check) = self.direct_call(valid, vec![value], span);
        self.steps.push(check);
        let (raised, raise) = self.direct_call(raise, vec![value], span);
        let then_block = ExprBlock {
            span,
            steps: Vec::new(),
            result: value,
        };
        let else_block = ExprBlock {
            span,
            steps: vec![raise],
            result: raised,
        };
        let decider = self.lowerer.decide_on_value(span, ok, None)?;
        Ok(self
            .lowerer
            .push_decision(decider, then_block, Some(else_block), self.steps))
    }

    /// Whether the quote is written in the prelude or the runtime library.
    /// Elixir builds its own bootstrap quotes without the check too.
    fn quotes_bootstrap_code(&self) -> bool {
        self.lowerer.world.is_bootstrap(self.lowerer.source.owner)
    }

    fn next_splice_span(&self) -> Span {
        self.splices[self.next_splice].span
    }

    /// A call of one of `:elixir_quote`'s functions, the runtime half of the
    /// splice.
    fn call_quote_runtime(&mut self, name: &str, args: Vec<ValueId>, span: Span) -> Result<ValueId, FatalError> {
        let callee = CallableName {
            module: Some(crate::ast::ModuleTarget::Exact(ModuleName::bare_atom("elixir_quote"))),
            name: name.to_string(),
        };
        let function = self
            .lowerer
            .resolve_callee(&callee, args.len(), span, "unquote_splicing")?;
        let (value, call) = self.direct_call(function, args, span);
        self.steps.push(call);
        Ok(value)
    }

    /// A call of `function` on `args`, and the value it produces.
    fn direct_call(&mut self, function: FunctionId, args: Vec<ValueId>, span: Span) -> (ValueId, ExprStep) {
        let value = self.lowerer.fresh_value();
        let callsite = self.lowerer.fresh_callsite(span);
        let call = ExprStep::DirectCall {
            value,
            callsite,
            callee: DirectCallee::Function(function),
            args: args.into_iter().map(shared_arg).collect(),
        };
        (value, call)
    }

    /// `unquote(e)` splices `e`'s runtime value in place: `e` was already
    /// decoded alongside the quote itself, so lowering just takes the next
    /// one in walk order and lowers it as an ordinary expression, in the
    /// surrounding scope, exactly as if it had been written there directly.
    fn lower_unquote(&mut self) -> Result<ValueId, FatalError> {
        let index = self.next_splice;
        self.next_splice += 1;
        let splices = self.splices;
        self.lowerer.lower_expr(&splices[index], self.env, self.steps)
    }

    /// The entries of `node`'s metadata a quote keeps, in the order the
    /// source carries them: `from_interpolation`, `no_parens`, and Elixir's
    /// `context:`, `imports:` and `alias:`. A quoted node carries no span: it takes the
    /// span of the macro call that expands it. A fragment keeps every entry.
    fn node_meta(&self, node: &QuotedAstNode) -> Result<LiteralTerm, FatalError> {
        let kept = [
            super::super::source::META_FROM_INTERPOLATION_KEY,
            super::super::source::META_NO_PARENS_KEY,
            super::super::source::META_CONTEXT_KEY,
            super::super::source::META_IMPORTS_KEY,
            super::super::source::META_ALIAS_KEY,
        ];
        let entries = node.meta.meta_entries().map_err(|error| self.surface_error(error))?;
        let mut kept_entries = Vec::new();
        for (key, value) in entries {
            let key = key.atom_name().map_err(|error| self.surface_error(error))?;
            if self.form == QuoteForm::Fragment || kept.contains(&key.as_str()) {
                let value = meta_literal(&value).map_err(|error| self.surface_error(error))?;
                kept_entries.push(LiteralTerm::Tuple(vec![
                    GroundValue::Atom(key.to_string()).into(),
                    value,
                ]));
            }
        }
        Ok(LiteralTerm::List(kept_entries))
    }

    /// A variable node. Its tail is its context, which the expander wrote
    /// where the source gave none.
    fn lower_variable(&mut self, node: &QuotedAstNode, name: &str) -> Result<Quoted, FatalError> {
        let head = Quoted::Constant(GroundValue::Atom(name.to_string()).into());
        let meta = self.node_meta(node)?;
        let tail = meta_literal(&node.tail).map_err(|error| self.surface_error(error))?;
        Ok(self.tuple(vec![head, Quoted::Constant(meta), Quoted::Constant(tail)]))
    }

    /// A call node whose head is display spelling and whose metadata is the
    /// node's own.
    fn lower_call_node(&mut self, spelling: &str, meta: LiteralTerm, args: Quoted) -> Quoted {
        let head = Quoted::Constant(GroundValue::Atom(spelling.to_string()).into());
        self.tuple(vec![head, Quoted::Constant(meta), args])
    }

    /// The step value that holds `quoted`.
    fn value(&mut self, quoted: Quoted) -> ValueId {
        match quoted {
            Quoted::Constant(term) => self.lowerer.push_literal(self.steps, term),
            Quoted::Built(value) => value,
        }
    }

    fn tuple(&mut self, items: Vec<Quoted>) -> Quoted {
        match all_constant(items) {
            Ok(terms) => Quoted::Constant(LiteralTerm::Tuple(terms)),
            Err(items) => {
                let items = items.into_iter().map(|item| self.value(item)).collect();
                let value = self.lowerer.fresh_value();
                self.steps.push(ExprStep::Tuple { value, items });
                Quoted::Built(value)
            }
        }
    }

    fn list(&mut self, items: Vec<Quoted>) -> Quoted {
        match all_constant(items) {
            Ok(terms) => Quoted::Constant(LiteralTerm::List(terms)),
            Err(items) => {
                let items = items.into_iter().map(|item| self.value(item)).collect();
                let value = self.lowerer.fresh_value();
                self.steps.push(ExprStep::List {
                    value,
                    items,
                    tail: None,
                });
                Quoted::Built(value)
            }
        }
    }
}

/// One element of a quoted list: a quoted item, an `unquote_splicing(e)`
/// holding the value of `e`, or the last element `unquote_splicing(e) | tail`.
enum Chunk {
    Item(Quoted),
    Splice { spliced: ValueId, span: Span },
    TailSplice { spliced: ValueId, tail: Quoted, span: Span },
}

/// A quoted subtree: a constant when nothing in it is unquoted, and otherwise
/// the step value that builds it.
enum Quoted {
    Constant(LiteralTerm),
    Built(ValueId),
}

/// The terms of `items` when every one is a constant, and `items` back when
/// one of them is built.
fn all_constant(items: Vec<Quoted>) -> Result<Vec<LiteralTerm>, Vec<Quoted>> {
    if items.iter().any(|item| matches!(item, Quoted::Built(_))) {
        return Err(items);
    }
    Ok(items
        .into_iter()
        .map(|item| match item {
            Quoted::Constant(term) => term,
            Quoted::Built(_) => unreachable!("every item is a constant"),
        })
        .collect())
}

/// A metadata value as the literal it is: an integer, an atom, or a list or
/// tuple of those.
fn meta_literal(cursor: &QuotedSourceCursor) -> Result<LiteralTerm, QuotedSourceError> {
    Ok(match cursor.root().value_kind() {
        ValueKind::INT => GroundValue::Int(cursor.int_value()?).into(),
        ValueKind::ATOM => match cursor.atom_name()?.as_str() {
            "true" => GroundValue::Bool(true).into(),
            "false" => GroundValue::Bool(false).into(),
            "nil" => GroundValue::Nil.into(),
            atom => GroundValue::Atom(atom.to_string()).into(),
        },
        ValueKind::LIST => LiteralTerm::List(
            cursor
                .list_iter()
                .map(|item| meta_literal(&item?))
                .collect::<Result<_, _>>()?,
        ),
        ValueKind::STRUCT => LiteralTerm::Tuple(
            cursor
                .tuple_items()?
                .iter()
                .map(meta_literal)
                .collect::<Result<_, _>>()?,
        ),
        ValueKind::MAP => LiteralTerm::Map(
            cursor
                .map_entries()?
                .iter()
                .map(|(key, value)| Ok((meta_literal(key)?, meta_literal(value)?)))
                .collect::<Result<_, QuotedSourceError>>()?,
        ),
        other => {
            return Err(QuotedSourceError::new(format!(
                "quoted metadata holds a {other:?}, which is no integer, atom, list, tuple or map"
            )));
        }
    })
}

impl<'w, 'tel, 'f, T: crate::telemetry::Telemetry> Lowerer<'w, 'tel, 'f, T> {
    fn new(
        world: &'w mut World,
        telemetry: &'tel T,
        owner: FunctionId,
        source: &'f FunctionSource,
        surface: &'f FunctionSurface,
    ) -> Self {
        let namespace = source.namespace();
        Self {
            world,
            telemetry,
            owner,
            namespace,
            source,
            surface,
            next_value: 0,
            next_callsite: 0,
            handlers: Vec::new(),
            generated: Vec::new(),
            generated_changed: Vec::new(),
            generated_ids: Vec::new(),
            capture_seeds: Vec::new(),
            ownership_steps_scanned: 0,
            ownership_pairs_compared: 0,
            delivered: Vec::new(),
        }
    }

    fn lower(
        &mut self,
        entry_plan: Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>>,
    ) -> Result<(LoweredBody, Vec<Output>, Vec<Changed>), FatalError> {
        let mut clause_defs = Vec::new();
        for (index, clause) in self.surface.clauses.iter().enumerate() {
            clause_defs.push(self.lower_clause(clause, &entry_plan, index as u32)?);
        }
        let body = self.plan_clauses(clause_defs, entry_plan);

        Ok((
            body,
            std::mem::take(&mut self.generated),
            std::mem::take(&mut self.generated_changed),
        ))
    }

    /// A clause takes the function's inputs, and a name its head binds to one
    /// of them is that input. The winning outcome of the entry plan hands it
    /// the value of every other name its head binds. The macro's caller and a
    /// lambda's captures arrive as leading inputs.
    fn lower_clause(
        &mut self,
        clause: &FnClause,
        entry_plan: &crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>,
        body_id: u32,
    ) -> Result<ExprClause, FatalError> {
        let input_count = usize::from(self.surface.is_macro) + self.source.capture_params.len() + clause.params.len();
        let params: Vec<ValueId> = (0..input_count).map(|_| self.fresh_value()).collect();
        let mut env = HashMap::default();
        let arguments = self.bind_outcome_arguments(
            entry_plan
                .outcome_of_body(body_id)
                .expect("every source body has the outcome its row made"),
            |subject| entry_plan.subject_input(subject).map(|ordinal| params[ordinal]),
            &mut env,
        );
        let body = self.lower_expr_as_block(&clause.body, env)?;

        Ok(ExprClause {
            span: clause.span,
            params,
            arguments,
            body,
        })
    }

    fn lower_expr_as_block(
        &mut self,
        expr: &Spanned<Expr>,
        env: HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        match &expr.node {
            Expr::Block(statements) if !statements.is_empty() => self.lower_statements(expr.span, statements, env),
            _ => self.lower_statements(expr.span, std::slice::from_ref(expr), env),
        }
    }

    /// Lowers a body's statements in order. A match among them is a decision
    /// whose one arm is the rest of the statements, so the names it binds are
    /// the arm's and its value waits at no join; the arm's result is the
    /// body's, or the matched value when the match comes last.
    fn lower_statements(
        &mut self,
        span: Span,
        statements: &[Spanned<Expr>],
        mut env: HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        let mut steps = Vec::new();
        let mut result = None;
        for (index, statement) in statements.iter().enumerate() {
            let Expr::Match(pattern, rhs) = &statement.node else {
                result = Some(self.lower_expr(statement, &mut env, &mut steps)?);
                continue;
            };
            let value = self.lower_expr(rhs, &mut env, &mut steps)?;
            let rest = &statements[index + 1..];
            match self.lower_match(pattern, value, &mut env, &mut steps, MatchArm::Rest(span, rest))? {
                Some(decided) => {
                    return Ok(ExprBlock {
                        span,
                        steps,
                        result: decided,
                    });
                }
                None => result = Some(value),
            }
        }
        Ok(ExprBlock {
            span,
            steps,
            result: result.expect("a body has at least one statement"),
        })
    }

    fn lower_expr(
        &mut self,
        expr: &Spanned<Expr>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        match &expr.node {
            Expr::Int(value) => Ok(self.push_const(steps, GroundValue::Int(*value))),
            Expr::Float(value) => Ok(self.push_const(steps, GroundValue::from_f64(*value))),
            Expr::Binary(value) => Ok(self.push_const(steps, GroundValue::Binary(value.clone()))),
            Expr::Atom(value) => Ok(self.push_const(steps, GroundValue::Atom(value.clone()))),
            Expr::Bool(value) => Ok(self.push_const(steps, GroundValue::Bool(*value))),
            Expr::Nil => Ok(self.push_const(steps, GroundValue::Nil)),
            Expr::Alias(alias) => Ok(self.lower_alias(alias, steps)),
            Expr::Var(name) => {
                if let Some(value) = env.get(name) {
                    return Ok(*value);
                }
                if name.name == crate::ast::STACKTRACE {
                    return Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(codes::LOWER_UNBOUND, STACKTRACE_OUTSIDE_A_HANDLER_CLAUSE, expr.span),
                    ));
                }
                if !name.context.is_user() {
                    let context = name
                        .context
                        .context
                        .as_ref()
                        .map_or("nil", |atom| atom.strip_prefix("Elixir.").unwrap_or(atom));
                    return Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(
                            codes::LOWER_UNBOUND,
                            format!(
                                "compiler2 lowering found unbound variable `{}` (context {context})",
                                name.name
                            ),
                            expr.span,
                        ),
                    ));
                }
                match self.world.lookup_namespace(self.namespace, &name.name) {
                    Some(NamespaceSymbol::Function(function)) => {
                        let value = self.fresh_value();
                        steps.push(ExprStep::FunctionRef { value, function });
                        Ok(value)
                    }
                    Some(NamespaceSymbol::Callable(function)) => {
                        let module = self.world.function_module(function);
                        if let Some(interface) = self.world.module_interface_if_present(module)
                            && let Some(callable) = interface
                                .callables()
                                .iter()
                                .find(|callable| callable.function == function)
                        {
                            return match callable.kind {
                                InterfaceCallableKind::PublicFunction => {
                                    let value = self.fresh_value();
                                    steps.push(ExprStep::FunctionRef { value, function });
                                    Ok(value)
                                }
                                InterfaceCallableKind::Macro => Err(emit_job_diagnostic(
                                    self.telemetry,
                                    Diagnostic::error(
                                        codes::LOWER_UNSUPPORTED,
                                        format!("macro `{name}` cannot be used as a runtime value"),
                                        expr.span,
                                    ),
                                )),
                                InterfaceCallableKind::Callable => unreachable!(
                                    "settled module interfaces should not publish unresolved callable kinds"
                                ),
                            };
                        }
                        Err(emit_job_diagnostic(
                            self.telemetry,
                            Diagnostic::error(
                                codes::LOWER_UNSUPPORTED,
                                format!(
                                    "compiler2 lowering needs the callable kind for `{name}` before it can use it as a runtime value"
                                ),
                                expr.span,
                            ),
                        ))
                    }
                    Some(NamespaceSymbol::Macro(_)) => Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(
                            codes::LOWER_UNSUPPORTED,
                            format!("macro `{name}` cannot be used as a runtime value"),
                            expr.span,
                        ),
                    )),
                    Some(NamespaceSymbol::Module(_))
                    | Some(NamespaceSymbol::Type(_))
                    | Some(NamespaceSymbol::Splice(_))
                    | None => Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(
                            codes::LOWER_UNBOUND,
                            format!("compiler2 lowering found unresolved value `{name}`"),
                            expr.span,
                        ),
                    )),
                }
            }
            Expr::FnRef { name, arity } => {
                if let Some((code, message)) =
                    crate::function_surface::arity_refusal(format!("the capture `&{name}/{arity}`"), *arity)
                {
                    return Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(code, message, expr.span),
                    ));
                }
                let value = self.fresh_value();
                let function = self.resolve_callable_name(name, *arity, expr.span, "captured runtime function")?;
                steps.push(ExprStep::FunctionRef { value, function });
                Ok(value)
            }
            Expr::List(..) | Expr::Tuple(_) | Expr::Map(_)
                if let Some(constant) = LiteralTerm::constant(&expr.node) =>
            {
                Ok(self.push_literal(steps, constant))
            }
            Expr::List(items, tail) => {
                let mut lowered = Vec::with_capacity(items.len());
                for item in items {
                    lowered.push(self.lower_expr(item, env, steps)?);
                }
                let tail = tail
                    .as_ref()
                    .map(|tail| self.lower_expr(tail, env, steps))
                    .transpose()?;
                let value = self.fresh_value();
                steps.push(ExprStep::List {
                    value,
                    items: lowered,
                    tail,
                });
                Ok(value)
            }
            Expr::Tuple(items) => {
                let mut lowered = Vec::with_capacity(items.len());
                for item in items {
                    lowered.push(self.lower_expr(item, env, steps)?);
                }
                let value = self.fresh_value();
                steps.push(ExprStep::Tuple { value, items: lowered });
                Ok(value)
            }
            Expr::Map(entries) => {
                let mut lowered = Vec::with_capacity(entries.len());
                for (key, value) in entries {
                    let lowered_key = LoweredMapKey {
                        value: self.lower_expr(key, env, steps)?,
                        literal: expr_literal(&key.node),
                    };
                    lowered.push((lowered_key, self.lower_expr(value, env, steps)?));
                }
                let value = self.fresh_value();
                steps.push(ExprStep::Map {
                    value,
                    entries: lowered,
                });
                Ok(value)
            }
            Expr::MapUpdate(base_expr, entries) => {
                let base = self.lower_expr(base_expr, env, steps)?;
                let mut lowered = Vec::with_capacity(entries.len());
                for (key, value) in entries {
                    let lowered_key = LoweredMapKey {
                        value: self.lower_expr(key, env, steps)?,
                        literal: expr_literal(&key.node),
                    };
                    lowered.push((lowered_key, self.lower_expr(value, env, steps)?));
                }
                let site = MapBaseSite {
                    span: expr.span,
                    base: written_base(base_expr),
                    access: MapAccess::Update,
                };
                self.lower_map_update(site, base, lowered, steps)
            }
            Expr::Struct { module, fields } => self.lower_struct_expr(expr.span, module, fields, env, steps),
            Expr::Bitstring(fields) => self.lower_bitstring_expr(expr.span, fields, env, steps),
            Expr::Field(base_expr, field) => {
                let base = self.lower_expr(base_expr, env, steps)?;
                let site = MapBaseSite {
                    span: expr.span,
                    base: written_base(base_expr),
                    access: MapAccess::FieldRead { field: field.clone() },
                };
                self.lower_field_read(site, base, steps)
            }
            Expr::Index(base_expr, key) => {
                let base = self.lower_expr(base_expr, env, steps)?;
                let key = LoweredMapKey {
                    value: self.lower_expr(key, env, steps)?,
                    literal: expr_literal(&key.node),
                };
                self.lower_index_read(expr.span, base, key, steps)
            }
            Expr::Call(target, args) => {
                let form =
                    CallableName::for_call(&target.node, args.len()).and_then(|callee| callee.raising_form(args.len()));
                if let Some(form) = form {
                    let inputs = self
                        .lower_call_args(args, env, steps)?
                        .iter()
                        .map(|arg| arg.value)
                        .collect();
                    return self.lower_raising_form(form, expr.span, inputs, steps);
                }
                let callee = direct_callee(target, args.len(), env);
                let module = match (&callee, module_value_callee(target)) {
                    (None, Some((module, function))) => Some((self.lower_expr(module, env, steps)?, function)),
                    _ => None,
                };
                let lowered_args = self.lower_call_args(args, env, steps)?;
                let callsite = self.fresh_callsite(expr.span);
                if let Some(callee) = callee {
                    let value = self.fresh_value();
                    let callee = self.resolve_callee(&callee, args.len(), target.span, "direct runtime callee")?;
                    steps.push(ExprStep::DirectCall {
                        value,
                        callsite,
                        callee: DirectCallee::Function(callee),
                        args: lowered_args,
                    });
                    return Ok(value);
                }
                if let Some((module, function)) = module {
                    let value = self.fresh_value();
                    steps.push(ExprStep::DirectCall {
                        value,
                        callsite,
                        callee: DirectCallee::ModuleValue {
                            module,
                            function: function.to_string(),
                            struct_argument: None,
                        },
                        args: lowered_args,
                    });
                    return Ok(value);
                }
                let callee = self.lower_expr(target, env, steps)?;
                let value = self.fresh_value();
                steps.push(ExprStep::ClosureCall {
                    value,
                    callsite,
                    callee,
                    args: lowered_args,
                });
                Ok(value)
            }
            Expr::ClosureCall(target, args) => {
                let callee = self.lower_expr(target, env, steps)?;
                let lowered_args = self.lower_call_args(args, env, steps)?;
                let value = self.fresh_value();
                steps.push(ExprStep::ClosureCall {
                    value,
                    callsite: self.fresh_callsite(expr.span),
                    callee,
                    args: lowered_args,
                });
                Ok(value)
            }
            Expr::BinOp(op @ (BinOp::And | BinOp::Or), left, right) => {
                self.lower_strict_boolean_binop(*op, expr.span, left, right, env, steps)
            }
            Expr::UnOp(UnOp::Not, input) => self.lower_strict_not(expr.span, input, env, steps),
            Expr::BinOp(op, left, right) => {
                let (left_span, right_span) = (left.span, right.span);
                let left = self.lower_expr(left, env, steps)?;
                let right = self.lower_expr(right, env, steps)?;
                if let Some(name) = direct_operator_name(*op) {
                    let value = self.fresh_value();
                    steps.push(ExprStep::DirectCall {
                        value,
                        callsite: self.fresh_callsite(expr.span),
                        callee: DirectCallee::Function(self.resolve_direct_callee(name, 2, expr.span)?),
                        args: vec![
                            CallArg {
                                value: left,
                                span: left_span,
                                ascription: None,
                                ownership: crate::fz_ir::OwnershipMode::Share,
                            },
                            CallArg {
                                value: right,
                                span: right_span,
                                ascription: None,
                                ownership: crate::fz_ir::OwnershipMode::Share,
                            },
                        ],
                    });
                    Ok(value)
                } else {
                    let value = self.fresh_value();
                    steps.push(ExprStep::BinaryOp {
                        value,
                        op: *op,
                        left,
                        right,
                    });
                    Ok(value)
                }
            }
            Expr::UnOp(op, input) => {
                let input = self.lower_expr(input, env, steps)?;
                let value = self.fresh_value();
                steps.push(ExprStep::UnaryOp { value, op: *op, input });
                Ok(value)
            }
            Expr::Ascribe(inner, _) => self.lower_expr(inner, env, steps),
            Expr::Match(pattern, rhs) => {
                let value = self.lower_expr(rhs, env, steps)?;
                self.lower_match(pattern, value, env, steps, MatchArm::Value)?;
                Ok(value)
            }
            Expr::Block(exprs) => {
                if exprs.is_empty() {
                    return Ok(self.push_const(steps, GroundValue::Nil));
                }
                let mut last = None;
                for expr in exprs {
                    last = Some(self.lower_expr(expr, env, steps)?);
                }
                Ok(last.expect("non-empty block should yield a result"))
            }
            Expr::If(cond, then_expr, else_expr) => {
                let decider = self.lower_condition(cond, None, env, steps)?;
                let then_block = self.lower_expr_as_block(then_expr, env.clone())?;
                let else_block = if let Some(else_expr) = else_expr {
                    self.lower_expr_as_block(else_expr, env.clone())?
                } else {
                    self.literal_block(expr.span, GroundValue::Nil)
                };
                Ok(self.push_decision(decider, then_block, Some(else_block), steps))
            }
            Expr::Case(Some(subject), clauses) => self.lower_case(expr.span, subject, clauses, env, steps),
            Expr::Case(None, _) => Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    "source-only headless `case` reached body lowering without a pipe subject".to_string(),
                    expr.span,
                ),
            )),
            Expr::Cond(arms) => self.lower_cond(expr.span, arms, env, steps),
            Expr::With(bindings, body, else_clauses) => {
                self.lower_with(expr.span, bindings, body, else_clauses, env, steps)
            }
            Expr::Receive { clauses, after } => self.lower_receive(expr.span, clauses, after.as_deref(), env, steps),
            Expr::Try {
                body,
                rescue,
                catch,
                else_clauses,
                after,
                form,
            } => self.lower_try(
                expr.span,
                TrySections {
                    body,
                    rescue,
                    catch,
                    else_clauses,
                    after: after.as_deref(),
                    form: *form,
                },
                env,
                steps,
            ),
            Expr::Lambda { occurrence, clauses } => self.lower_lambda(*occurrence, expr.span, clauses, env, steps),
            Expr::Quote(form, cursor, splices) => {
                let source_map = self.world.source_map();
                QuoteLowerer::new(self, env, steps, *form, splices).lower(cursor, &source_map.borrow())
            }
            Expr::Unquote(_) => Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    "compiler2 lowering found `unquote` outside `quote`".to_string(),
                    expr.span,
                ),
            )),
            Expr::Capture(_) | Expr::CaptureArg(_) => Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    format!("compiler2 does not lower `{}` yet", expr_name(&expr.node)),
                    expr.span,
                ),
            )),
        }
    }

    fn resolve_direct_callee(&mut self, name: &str, arity: usize, span: Span) -> Result<FunctionId, FatalError> {
        let function = self.resolve_runtime_function(name, arity, span, "direct runtime callee")?;
        Ok(function)
    }

    fn resolve_callee(
        &mut self,
        callee: &CallableName,
        arity: usize,
        span: Span,
        context: &str,
    ) -> Result<FunctionId, FatalError> {
        let name = callee;
        self.resolve_callable_name(name, arity, span, context)
    }

    fn resolve_callable_name(
        &mut self,
        name: &CallableName,
        arity: usize,
        span: Span,
        context: &str,
    ) -> Result<FunctionId, FatalError> {
        match self.world.callable_name_qualifier(self.namespace, name) {
            None => self.resolve_runtime_function(&name.name, arity, span, context),
            Some(module) => self.resolve_module_callee(module, &name.name, arity, span),
        }
    }

    fn resolve_module_callee(
        &mut self,
        module: ModuleId,
        name: &str,
        arity: usize,
        span: Span,
    ) -> Result<FunctionId, FatalError> {
        let minimum = self.world.min_module_variadic_arity(module, name);
        if minimum.is_some_and(|minimum| arity < minimum) {
            let label = format!(
                "{}.{}",
                self.world.module_name(module).expect("qualified callee module"),
                name
            );
            self.check_variadic_arity(&label, arity, span, minimum)?;
        }
        let requester = self.interface_requester(span);
        self.world
            .module_public_function(module, name, arity, requester)
            .map_err(|diagnostic| emit_job_diagnostic(self.telemetry, *diagnostic))
    }

    fn resolve_runtime_function(
        &mut self,
        name: &str,
        arity: usize,
        span: Span,
        context: &str,
    ) -> Result<FunctionId, FatalError> {
        let callable = self.world.lookup_bare_callable(self.namespace, name, arity);
        match callable.as_ref().map(|callable| &callable.reached) {
            Some(NamespaceSymbol::Function(function)) | Some(NamespaceSymbol::Callable(function)) => {
                let function = *function;
                self.refuse_import_conflict(name, arity, callable.as_ref(), span)?;
                Ok(function)
            }
            Some(NamespaceSymbol::Macro(_)) => Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    format!("macro call `{name}/{arity}` reached body lowering without source expansion"),
                    span,
                ),
            )),
            Some(NamespaceSymbol::Module(_))
            | Some(NamespaceSymbol::Type(_))
            | Some(NamespaceSymbol::Splice(_))
            | None => {
                self.reject_too_few_variadic_args(name, arity, span)?;
                Err(self.unbound_runtime_function(name, arity, span, context))
            }
        }
    }

    /// Refuses the bare name `name/arity` when the module being lowered
    /// defines it and an import names it too.
    fn refuse_import_conflict(
        &self,
        name: &str,
        arity: usize,
        callable: Option<&BareCallable>,
        used_at: Span,
    ) -> Result<(), FatalError> {
        let user = BareUser {
            module: self.source.owner_module,
            function: self.owner,
        };
        match callable.and_then(|callable| self.world.bare_use_refusal(user, name, arity, callable, used_at)) {
            Some(refusal) => Err(emit_job_diagnostic(self.telemetry, refusal)),
            None => Ok(()),
        }
    }

    fn reject_too_few_variadic_args(&mut self, name: &str, arity: usize, span: Span) -> Result<(), FatalError> {
        let minimum = self.world.min_variadic_arity(self.namespace, name);
        self.check_variadic_arity(name, arity, span, minimum)
    }

    fn check_variadic_arity(
        &self,
        name: &str,
        arity: usize,
        span: Span,
        minimum: Option<usize>,
    ) -> Result<(), FatalError> {
        if let Some(fixed_arity) = minimum
            && arity < fixed_arity
        {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    format!(
                        "variadic fn `{}` expects at least {} arg(s), but this call provides {}",
                        name, fixed_arity, arity
                    ),
                    span,
                ),
            ));
        }
        Ok(())
    }

    fn interface_requester(&self, span: Span) -> InterfaceRequester {
        InterfaceRequester {
            owner: self.source.owner,
            module: self.source.owner_module,
            span,
        }
    }

    fn unbound_runtime_function(&mut self, name: &str, arity: usize, span: Span, context: &str) -> FatalError {
        emit_job_diagnostic(
            self.telemetry,
            Diagnostic::error(
                codes::LOWER_UNBOUND,
                format!("compiler2 lowering found unresolved {context} `{name}/{arity}`"),
                span,
            ),
        )
    }

    fn lower_call_args(
        &mut self,
        args: &[Spanned<Expr>],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<Vec<CallArg>, FatalError> {
        let mut lowered = Vec::with_capacity(args.len());
        for arg in args {
            let (expr, ascription) = match &arg.node {
                Expr::Ascribe(inner, ty) => (inner.as_ref(), Some(ty.clone())),
                _ => (arg, None),
            };
            lowered.push(CallArg {
                value: self.lower_expr(expr, env, steps)?,
                span: arg.span,
                ascription,
                ownership: crate::fz_ir::OwnershipMode::Share,
            });
        }
        Ok(lowered)
    }

    fn lower_struct_expr(
        &mut self,
        span: Span,
        module: &crate::ast::ModuleTarget,
        fields: &[(String, Spanned<Expr>)],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let module_id = self.world.resolve_module_target(self.namespace, module);
        self.name_module_as_value(module_id);
        // `record_struct_reference` waited for the struct and checked the
        // fields written here before this `Lowerer` was built.
        let order = self
            .world
            .struct_def_fields(module_id)
            .expect("a struct literal is lowered once its struct is defined")
            .to_vec();
        let mut by_name = fields
            .iter()
            .map(|(name, expr)| (name.as_str(), expr))
            .collect::<HashMap<_, _>>();
        let mut lowered = Vec::with_capacity(order.len());
        for field in order {
            let value = match by_name.remove(field.as_str()) {
                Some(expr) => self.lower_expr(expr, env, steps)?,
                None => self.lower_omitted_struct_field(module_id, &field, span, steps)?,
            };
            lowered.push((field, value));
        }
        let value = self.fresh_value();
        steps.push(ExprStep::Struct {
            value,
            module: module_id,
            fields: lowered,
        });
        Ok(value)
    }

    /// The value a struct literal gives a field it does not name: the
    /// field's declared default, or nil.
    fn lower_omitted_struct_field(
        &mut self,
        module: ModuleId,
        field: &str,
        span: Span,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let default = self
            .world
            .struct_def(module)
            .and_then(|def| def.defaults.get(field))
            .map(|default| default.expr(span));
        match default {
            Some(default) => self.lower_expr(&default, &mut HashMap::default(), steps),
            None => Ok(self.push_const(steps, GroundValue::Nil)),
        }
    }

    /// A construction evaluates its segments' values in order, then tests
    /// every segment's contract the program text leaves open. The test is the
    /// guard of one dispatch row whose patterns bind the values, so a term the
    /// values' types prove is decided by the plan and costs nothing. The row's
    /// arm builds; the miss calls `Kernel.__construction_failed__/1`, which
    /// raises Elixir's `ArgumentError`.
    ///
    /// Constant fields are written out where the program is compiled: a
    /// construction of constants is a literal, and a run of them among other
    /// fields is one literal field (see `constant_fields`). The test and the
    /// report of a failure still read every field as written, so a segment is
    /// numbered as the program numbers it.
    fn lower_bitstring_expr(
        &mut self,
        span: Span,
        fields: &[BitField<Spanned<Expr>>],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let pieces = match constant_fields::fold(fields) {
            constant_fields::Folded::Literal(bytes) => return Ok(self.push_const(steps, GroundValue::Binary(bytes))),
            constant_fields::Folded::Pieces(pieces) => pieces,
        };
        let segment_values: Vec<Var> = (0..fields.len()).map(segment_value).collect();
        let segment_sizes: Vec<Var> = (0..fields.len()).map(segment_size).collect();
        let names = construction_contract::SegmentNames {
            values: &segment_values,
            sizes: &segment_sizes,
        };
        let check = construction_contract::construction_check(fields, names, span);
        let mut written = vec![true; fields.len()];
        for piece in &pieces {
            if let constant_fields::Piece::Literal { first, len, .. } = piece {
                written[*first..first + len].fill(check.is_some());
            }
        }
        let mut lowered: Vec<Option<LoweredBitField>> = Vec::with_capacity(fields.len());
        for (index, field) in fields.iter().enumerate() {
            if !written[index] {
                lowered.push(None);
                continue;
            }
            if let Some(BitSize::Expr(size)) = &field.spec.size {
                let size_value = self.lower_expr(size, env, steps)?;
                env.insert(segment_size(index), size_value);
            }
            let literal = match &field.value.node {
                Expr::Binary(bytes) => Some(bytes.clone()),
                _ => None,
            };
            lowered.push(Some(LoweredBitField {
                literal,
                value: self.lower_expr(&field.value, env, steps)?,
                spec: self.lower_bitfield_spec(
                    index,
                    &field.spec.size,
                    field.spec.ty,
                    field.spec.endian,
                    field.spec.signed,
                    field.spec.unit,
                    field.value.span,
                    env,
                )?,
            }));
        }
        let Some(check) = check else {
            let built = self.build_pieces(&pieces, &lowered, steps);
            return Ok(self.push_bitstring(built, steps));
        };
        let inputs: Vec<ValueId> = lowered.iter().flatten().map(|field| field.value).collect();
        let row = PatternRow {
            patterns: segment_values
                .iter()
                .map(|value| Spanned::new(Pattern::Var(value.clone()), span))
                .collect(),
            preconditions: Vec::new(),
            guard: Some(check.test),
            target: RowTarget::Body(0),
        };
        let plan = self.compile_match_dispatch("construction", span, inputs.len(), vec![row], None)?;
        let bindings = self.lower_dispatch_bindings(&plan, env, steps)?;
        let mut build_steps = Vec::new();
        let built_fields = self.build_pieces(&pieces, &lowered, &mut build_steps);
        let built = self.push_bitstring(built_fields, &mut build_steps);
        let build = ExprOutcome {
            arguments: self.bind_outcome_arguments(&plan.outcomes[0], |_| None, &mut env.clone()),
            block: ExprBlock {
                span,
                steps: build_steps,
                result: built,
            },
        };
        let mut failure_env = env.clone();
        failure_env.extend(segment_values.into_iter().zip(inputs.iter().copied()));
        let miss_block = self.lower_expr_as_block(&check.failure, failure_env)?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs,
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: vec![build],
                miss_block: Some(miss_block),
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(value)
    }

    /// The fields a construction builds: each field as lowered, and each run of
    /// constants as one literal binary field.
    fn build_pieces(
        &mut self,
        pieces: &[constant_fields::Piece],
        lowered: &[Option<LoweredBitField>],
        steps: &mut Vec<ExprStep>,
    ) -> Vec<LoweredBitField> {
        pieces
            .iter()
            .map(|piece| match piece {
                constant_fields::Piece::Field(index) => lowered[*index]
                    .clone()
                    .expect("a field the construction builds as written is lowered"),
                constant_fields::Piece::Literal { bytes, .. } => LoweredBitField {
                    value: self.push_const(steps, GroundValue::Binary(bytes.clone())),
                    spec: LoweredBitFieldSpec {
                        ty: crate::ast::BitType::Binary,
                        size: None,
                        endian: crate::ast::Endian::Big,
                        signed: false,
                        unit: None,
                    },
                    literal: Some(bytes.clone()),
                },
            })
            .collect()
    }

    fn push_bitstring(&mut self, fields: Vec<LoweredBitField>, steps: &mut Vec<ExprStep>) -> ValueId {
        let value = self.fresh_value();
        steps.push(ExprStep::Bitstring { value, fields });
        value
    }

    fn lower_bitfield_spec(
        &mut self,
        index: usize,
        size: &Option<BitSize>,
        ty: crate::ast::BitType,
        endian: crate::ast::Endian,
        signed: bool,
        unit: Option<u32>,
        span: Span,
        env: &HashMap<Var, ValueId>,
    ) -> Result<LoweredBitFieldSpec, FatalError> {
        Ok(LoweredBitFieldSpec {
            ty,
            size: self.lower_bit_size(index, size, span, env)?,
            endian,
            signed,
            unit,
        })
    }

    fn lower_bit_size(
        &mut self,
        index: usize,
        size: &Option<BitSize>,
        span: Span,
        env: &HashMap<Var, ValueId>,
    ) -> Result<Option<LoweredBitSize>, FatalError> {
        Ok(match size {
            None => None,
            Some(BitSize::Literal(value)) => Some(LoweredBitSize::Literal(*value)),
            Some(BitSize::Var(name)) => Some(LoweredBitSize::Value(self.bit_size_value(&name.node, span, env)?)),
            Some(BitSize::Expr(_)) => Some(LoweredBitSize::Value(self.bit_size_value(
                &segment_size(index),
                span,
                env,
            )?)),
        })
    }

    fn bit_size_value(&mut self, name: &Var, span: Span, env: &HashMap<Var, ValueId>) -> Result<ValueId, FatalError> {
        env.get(name).copied().ok_or_else(|| {
            emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNBOUND,
                    format!("compiler2 lowering found unbound bit size name `{name}`"),
                    span,
                ),
            )
        })
    }

    fn lower_alias(&mut self, alias: &crate::ast::ModuleTarget, steps: &mut Vec<ExprStep>) -> ValueId {
        let module = self.world.resolve_module_target(self.namespace, alias);
        let atom = self
            .world
            .module_name(module)
            .expect("a resolved module name is a named module")
            .atom_name();
        self.name_module_as_value(module);
        self.push_const(steps, GroundValue::Atom(atom))
    }

    /// This body writes `module`'s name as a value, so a value can name it.
    fn name_module_as_value(&mut self, module: super::super::identity::ModuleId) {
        self.generated.push(FactKey::NameableModules);
        if self.world.note_nameable_module(module) {
            self.generated_changed.push(FactKey::NameableModules);
        }
    }

    fn lower_case(
        &mut self,
        span: Span,
        subject: &Spanned<Expr>,
        clauses: &[MatchClause],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        self.lower_case_raising(span, subject, clauses, LastResort::case_clause(), env, steps)
    }

    /// `left and right` and `left or right` are a `case` on `left`: the one
    /// boolean that does not decide hands over to `right`, which is evaluated
    /// only then, and a left that is no boolean at all raises
    /// `BadBooleanError`. A left whose type is a boolean cannot reach that
    /// raise, so the dispatch leaves it out.
    fn lower_strict_boolean_binop(
        &mut self,
        op: BinOp,
        span: Span,
        left: &Spanned<Expr>,
        right: &Spanned<Expr>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let decides_on = matches!(op, BinOp::Or);
        let right = self.answered_by_decision(right);
        if let Some(question) = self.lower_question(left, None, env, steps)? {
            let decided = self.literal_block(span, GroundValue::Bool(decides_on));
            let right = self.lower_expr_as_block(&right, env.clone())?;
            let (holds, fails) = if decides_on { (decided, right) } else { (right, decided) };
            return Ok(self.push_decision(question, holds, Some(fails), steps));
        }
        let arms = [
            (decides_on, Spanned::new(Expr::Bool(decides_on), span)),
            (!decides_on, right),
        ];
        let operator = if decides_on { "or" } else { "and" };
        self.lower_boolean_case(span, left, arms, LastResort::bad_boolean(operator), env, steps)
    }

    /// A question as `if question, do: true, else: false`, so each answer
    /// carries what it proves to whatever is decided on it. Any other operand
    /// is itself.
    fn answered_by_decision(&mut self, operand: &Spanned<Expr>) -> Spanned<Expr> {
        if !super::condition::is_question(self.world, self.namespace, operand, &mut Vec::new()) {
            return operand.clone();
        }
        let answer = |holds| Box::new(Spanned::new(Expr::Bool(holds), operand.span));
        Spanned::new(
            Expr::If(Box::new(operand.clone()), answer(true), Some(answer(false))),
            operand.span,
        )
    }

    /// `not input` is a `case` on `input` that swaps the two booleans and
    /// raises `ArgumentError` on anything else.
    fn lower_strict_not(
        &mut self,
        span: Span,
        input: &Spanned<Expr>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        if let Some(question) = self.lower_question(input, None, env, steps)? {
            let holds = self.literal_block(span, GroundValue::Bool(false));
            let fails = self.literal_block(span, GroundValue::Bool(true));
            return Ok(self.push_decision(question, holds, Some(fails), steps));
        }
        let arms = [
            (true, Spanned::new(Expr::Bool(false), span)),
            (false, Spanned::new(Expr::Bool(true), span)),
        ];
        self.lower_boolean_case(span, input, arms, LastResort::argument_error(), env, steps)
    }

    fn lower_boolean_case(
        &mut self,
        span: Span,
        subject: &Spanned<Expr>,
        arms: [(bool, Spanned<Expr>); 2],
        last_resort: LastResort,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let clauses = arms.map(|(literal, body)| MatchClause {
            pattern: Spanned::new(Pattern::Bool(literal), span),
            guard: None,
            body,
            span,
        });
        self.lower_case_raising(span, subject, &clauses, last_resort, env, steps)
    }

    fn lower_case_raising(
        &mut self,
        span: Span,
        subject: &Spanned<Expr>,
        clauses: &[MatchClause],
        last_resort: LastResort,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let subject_steps = steps.len();
        let subject_value = self.lower_expr(subject, env, steps)?;
        let subject_items = built_items(&steps[subject_steps..], subject_value);
        let plan = self.compile_match_dispatch("case", span, 1, match_rows(clauses), Some(last_resort))?;
        let bindings = self.lower_dispatch_bindings(&plan, env, steps)?;
        let arm_blocks = clauses
            .iter()
            .enumerate()
            .map(|(index, clause)| {
                self.lower_match_clause_block(&plan, &plan.outcomes[index], clause, Some(subject_value), env.clone())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: vec![subject_value],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks,
                miss_block: None,
                map_base: None,
                input_items: vec![subject_items],
            }),
        });
        Ok(value)
    }

    /// How a condition is decided: as the question it asks of the names it
    /// reads, or else on the value it runs to.
    fn lower_condition(
        &mut self,
        cond: &Spanned<Expr>,
        last_resort: Option<LastResort>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<Decider, FatalError> {
        if let Some(question) = self.lower_question(cond, last_resort.clone(), env, steps)? {
            return Ok(question);
        }
        let value = self.lower_expr(cond, env, steps)?;
        self.decide_on_value(cond.span, value, last_resort)
    }

    /// A condition that is a question, as the one-row dispatch `names when
    /// cond` over the values of the names it reads. `None` when it is no
    /// question, or reads a name nothing binds, which lowering it reports.
    fn lower_question(
        &mut self,
        cond: &Spanned<Expr>,
        last_resort: Option<LastResort>,
        env: &HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<Option<Decider>, FatalError> {
        if !super::condition::is_question(self.world, self.namespace, cond, &mut Vec::new()) {
            return Ok(None);
        }
        let Some(mut names) = super::scope::free_names(cond)
            .into_iter()
            .map(|name| env.get(&name).map(|value| (*value, name)))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        names.sort_by_key(|(value, _)| value.as_u32());
        let inputs: Vec<ValueId> = names.iter().map(|(value, _)| *value).collect();
        let row = PatternRow {
            patterns: names
                .into_iter()
                .map(|(_, name)| Spanned::new(Pattern::Var(name), cond.span))
                .collect(),
            preconditions: Vec::new(),
            guard: Some(cond.clone()),
            target: RowTarget::Body(0),
        };
        let plan = self.compile_match_dispatch("condition", cond.span, inputs.len(), vec![row], last_resort)?;
        let bindings = self.lower_dispatch_bindings(&plan, env, steps)?;
        Ok(Some(Decider { inputs, bindings, plan }))
    }

    /// `nil` and `false` fail a condition; every other value holds.
    fn decide_on_value(
        &mut self,
        span: Span,
        value: ValueId,
        last_resort: Option<LastResort>,
    ) -> Result<Decider, FatalError> {
        Ok(Decider {
            inputs: vec![value],
            bindings: DispatchBindings {
                pinned: Vec::new(),
                prepared: Vec::new(),
            },
            plan: self.compile_truthiness_dispatch(span, last_resort)?,
        })
    }

    /// The branch on a condition. With no `fails` block the plan's own last
    /// resort answers a condition that fails.
    fn push_decision(
        &mut self,
        decider: Decider,
        holds: ExprBlock,
        fails: Option<ExprBlock>,
        steps: &mut Vec<ExprStep>,
    ) -> ValueId {
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: decider.inputs,
            bindings: decider.bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(decider.plan),
                arm_blocks: vec![ExprOutcome {
                    arguments: Box::default(),
                    block: holds,
                }],
                miss_block: fails,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        value
    }

    fn literal_block(&mut self, span: Span, literal: GroundValue) -> ExprBlock {
        let result = self.fresh_value();
        ExprBlock {
            span,
            steps: vec![ExprStep::Const {
                value: result,
                literal: literal.into(),
            }],
            result,
        }
    }

    fn lower_cond(
        &mut self,
        span: Span,
        arms: &[(Spanned<Expr>, Spanned<Expr>)],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let block = self.lower_cond_block(span, arms, env.clone())?;
        steps.extend(block.steps);
        Ok(block.result)
    }

    fn lower_with(
        &mut self,
        span: Span,
        bindings: &[WithBinding],
        body: &Spanned<Expr>,
        else_clauses: &[MatchClause],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let block = self.lower_with_block(span, bindings, body, else_clauses, env.clone())?;
        steps.extend(block.steps);
        Ok(block.result)
    }

    fn lower_cond_block(
        &mut self,
        span: Span,
        arms: &[(Spanned<Expr>, Spanned<Expr>)],
        mut env: HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        let Some(((cond, body), rest)) = arms.split_first() else {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    "expected -> clauses for :do in \"cond\"".to_string(),
                    span,
                ),
            ));
        };

        let mut steps = Vec::new();
        let last_resort = rest.is_empty().then(LastResort::cond_clause);
        let decider = self.lower_condition(cond, last_resort, &mut env, &mut steps)?;
        let arm_block = self.lower_expr_as_block(body, env.clone())?;
        let miss_block = if rest.is_empty() {
            None
        } else {
            Some(self.lower_cond_block(span, rest, env)?)
        };
        let value = self.push_decision(decider, arm_block, miss_block, &mut steps);
        Ok(ExprBlock {
            span,
            steps,
            result: value,
        })
    }

    /// `%{base | k: v}` is a dispatch on the pattern `%{}` over `base`, as
    /// `case base do %{} -> ... end` is: the map arm updates and checks the
    /// keys, and any other base goes to [`Self::lower_update_failure_block`].
    /// A base whose type is a map takes the arm with no test, and a base that
    /// can never be one is an error where the update is written.
    fn lower_map_update(
        &mut self,
        site: MapBaseSite,
        base: ValueId,
        entries: Vec<(LoweredMapKey, ValueId)>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let span = site.span;
        let keys: Vec<ValueId> = entries.iter().map(|(key, _)| key.value).collect();
        let updated = self.fresh_value();
        let ok = self.fresh_value();
        let mut arm_steps = vec![ExprStep::MapUpdate {
            value: updated,
            ok,
            base,
            entries,
        }];
        self.lower_update_key_check(span, ok, base, keys.clone(), &mut arm_steps)?;
        let miss_block = self.lower_update_failure_block(span, base, keys)?;
        self.push_map_base_dispatch(
            site,
            base,
            ExprBlock {
                span,
                steps: arm_steps,
                result: updated,
            },
            miss_block,
            steps,
        )
    }

    /// `base.field` is a dispatch on the pattern `%{field: v}` over `base`, the
    /// key match `Map.fetch!/2` makes: its one lookup tests the key and binds
    /// the value, which the arm answers. A second row, `%{}`, takes a map that
    /// lacks the key to the `KeyError` raise, and any other base fails to the
    /// plan's `BadMapError`. A base whose type holds the key takes the arm
    /// with no test, and a base that can never hold it takes a raise when the
    /// read runs, as in Elixir.
    ///
    /// A resource has one field, `value`, which is its payload; that field's
    /// read has a second arm for a resource, so a resource handle's payload is
    /// read without a raise, and that dispatch is no map-base site.
    fn lower_field_read(
        &mut self,
        site: MapBaseSite,
        base: ValueId,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let span = site.span;
        let MapAccess::FieldRead { field } = &site.access else {
            unreachable!("a field read's site is a field read")
        };
        let field = field.clone();
        let reads_payload = field == RESOURCE_PAYLOAD_FIELD;
        let found = Var::user("__field__");
        let mut rows = vec![Self::map_holds_field_row(&field, &found, span)];
        if reads_payload {
            rows.push(self.resource_row(span));
        }
        let missing_body = if reads_payload { 2 } else { 1 };
        rows.push(Self::any_map_row(span, missing_body));
        let missing = single_arm(self.missing_field_block(span, base, &field)?);
        let plan = self.compile_match_dispatch("field read", span, 1, rows, Some(LastResort::bad_map()))?;
        let mut env = HashMap::default();
        let arguments = self.bind_outcome_arguments(&plan.outcomes[0], |_| None, &mut env);
        let mut arms = vec![ExprOutcome {
            arguments,
            block: ExprBlock {
                span,
                steps: Vec::new(),
                result: env[&found],
            },
        }];
        if reads_payload {
            let read = self.fresh_value();
            arms.push(ExprOutcome {
                arguments: Box::default(),
                block: ExprBlock {
                    span,
                    steps: vec![ExprStep::FieldAccess {
                        value: read,
                        base,
                        field,
                    }],
                    result: read,
                },
            });
        }
        arms.push(missing);
        let judged = (!reads_payload).then_some(site);
        let bindings = self.lower_dispatch_bindings(&plan, &HashMap::default(), steps)?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: vec![base],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: arms,
                miss_block: None,
                map_base: judged,
                input_items: Vec::new(),
            }),
        });
        Ok(value)
    }

    /// The raise of a field read whose map lacks the key: the `KeyError`.
    fn missing_field_block(&mut self, span: Span, base: ValueId, field: &str) -> Result<ExprBlock, FatalError> {
        let plan = self.compile_match_dispatch(
            "missing field",
            span,
            1,
            Vec::new(),
            Some(LastResort::missing_field(field)),
        )?;
        let mut steps = Vec::new();
        let bindings = self.lower_dispatch_bindings(&plan, &HashMap::default(), &mut steps)?;
        let raised = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value: raised,
            inputs: vec![base],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: Vec::new(),
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(ExprBlock {
            span,
            steps,
            result: raised,
        })
    }

    fn any_map_row(span: Span, body_id: u32) -> PatternRow<super::super::types::Ty> {
        PatternRow {
            patterns: vec![Spanned::new(Pattern::Map(Vec::new()), span)],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(body_id),
        }
    }

    fn map_holds_field_row(field: &str, found: &Var, span: Span) -> PatternRow<super::super::types::Ty> {
        let key = Spanned::new(Pattern::Atom(field.to_string()), span);
        let value = Spanned::new(Pattern::Var(found.clone()), span);
        PatternRow {
            patterns: vec![Spanned::new(Pattern::Map(vec![(key, value)]), span)],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(0),
        }
    }

    fn resource_row(&mut self, span: Span) -> PatternRow<super::super::types::Ty> {
        let types = self.world.types_mut();
        let any = types.any();
        let resource = types.resource(any);
        let envelope = types.runtime_type_test_envelope(resource);
        PatternRow {
            patterns: vec![Spanned::new(Pattern::Wildcard, span)],
            preconditions: vec![vec![(PatternSubjectRef::Input(0), envelope)]],
            guard: None,
            target: RowTarget::Body(1),
        }
    }

    /// `base[key]` is `Access.get(base, key, nil)`: a dispatch on whether
    /// `base` is a map, whose arm reads the key inline and whose miss arm
    /// calls `Access.get/3`, which answers for the bases that are no map. No
    /// base makes this an error, so the dispatch carries no site.
    fn lower_index_read(
        &mut self,
        span: Span,
        base: ValueId,
        key: LoweredMapKey,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let read = self.fresh_value();
        let answered = self.fresh_value();
        let mut miss_steps = Vec::new();
        let default = self.push_const(&mut miss_steps, GroundValue::Nil);
        self.push_library_call(
            &mut miss_steps,
            answered,
            ACCESS_GET,
            span,
            vec![base, key.value, default],
        );
        let miss_block = ExprBlock {
            span,
            steps: miss_steps,
            result: answered,
        };
        let arm = ExprBlock {
            span,
            steps: vec![ExprStep::MapIndex { value: read, base, key }],
            result: read,
        };
        let plan = self.compile_map_base_dispatch("index read", span)?;
        self.push_dispatch_on_base(plan, base, vec![single_arm(arm)], miss_block, None, steps)
    }

    fn push_map_base_dispatch(
        &mut self,
        site: MapBaseSite,
        base: ValueId,
        arm: ExprBlock,
        miss_block: ExprBlock,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let plan = self.compile_map_base_dispatch("map update", site.span)?;
        self.push_dispatch_on_base(plan, base, vec![single_arm(arm)], miss_block, Some(site), steps)
    }

    fn push_dispatch_on_base(
        &mut self,
        plan: crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>,
        base: ValueId,
        arms: Vec<ExprOutcome>,
        miss_block: ExprBlock,
        site: Option<MapBaseSite>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let bindings = self.lower_dispatch_bindings(&plan, &HashMap::default(), steps)?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: vec![base],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: arms,
                miss_block: Some(miss_block),
                map_base: site,
                input_items: Vec::new(),
            }),
        });
        Ok(value)
    }

    /// The decision that sends a map to the one arm and everything else to the
    /// miss.
    fn compile_map_base_dispatch(
        &mut self,
        label: &str,
        span: Span,
    ) -> Result<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>, FatalError> {
        self.compile_single_pattern_dispatch(label, &Spanned::new(Pattern::Map(Vec::new()), span), None, span, None)
    }

    /// The update of a map answers the updated map when `base` has every key,
    /// and raises `KeyError` naming a missing one otherwise, as Elixir's
    /// `put_map_exact` does. The update itself reports the miss, so the check
    /// is one test of `ok`; only a miss pays for finding which key it was.
    ///
    /// The check is a guard: code after it reads the update's own value, which
    /// the guard's passing arm proves is the updated map. The guard's result is
    /// only its verdict, so the raise on the miss arm never joins the map.
    fn lower_update_key_check(
        &mut self,
        span: Span,
        ok: ValueId,
        base: ValueId,
        keys: Vec<ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<(), FatalError> {
        let miss_block = self.lower_update_failure_block(span, base, keys)?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: vec![ok],
            bindings: DispatchBindings {
                pinned: Vec::new(),
                prepared: Vec::new(),
            },
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(self.compile_bool_true_dispatch(span)?),
                arm_blocks: vec![ExprOutcome {
                    arguments: Box::default(),
                    block: ExprBlock {
                        span,
                        steps: Vec::new(),
                        result: ok,
                    },
                }],
                miss_block: Some(miss_block),
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(())
    }

    /// The block that raises what a failed update raises: `Map.update_failure`
    /// of the base and the keys the update names.
    fn lower_update_failure_block(
        &mut self,
        span: Span,
        base: ValueId,
        keys: Vec<ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        let key_list = self.fresh_value();
        let raised = self.fresh_value();
        let mut steps = vec![ExprStep::List {
            value: key_list,
            items: keys,
            tail: None,
        }];
        self.push_library_call(&mut steps, raised, UPDATE_FAILURE, span, vec![base, key_list]);
        Ok(ExprBlock {
            span,
            steps,
            result: raised,
        })
    }

    fn lower_with_block(
        &mut self,
        span: Span,
        bindings: &[WithBinding],
        body: &Spanned<Expr>,
        else_clauses: &[MatchClause],
        mut env: HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        let Some((binding, rest)) = bindings.split_first() else {
            return self.lower_expr_as_block(body, env);
        };
        match binding {
            WithBinding::Bare(expr) => {
                let mut steps = Vec::new();
                let _ = self.lower_expr(expr, &mut env, &mut steps)?;
                let rest_block = self.lower_with_block(span, rest, body, else_clauses, env)?;
                steps.extend(rest_block.steps);
                Ok(ExprBlock {
                    span,
                    steps,
                    result: rest_block.result,
                })
            }
            WithBinding::Match { pattern, guard, expr } => {
                let mut steps = Vec::new();
                let matched = self.lower_expr(expr, &mut env, &mut steps)?;
                let plan = self.compile_single_pattern_dispatch("with", pattern, guard.as_deref(), span, None)?;
                let mut success_env = env.clone();
                let arguments = self.bind_outcome_arguments(&plan.outcomes[0], |_| None, &mut success_env);
                let success_block = self.lower_with_block(span, rest, body, else_clauses, success_env)?;
                let miss_block = Some(self.lower_with_fail_block(span, matched, else_clauses, &env)?);
                let bindings = self.lower_dispatch_bindings(&plan, &env, &mut steps)?;
                let value = self.fresh_value();
                steps.push(ExprStep::Dispatch {
                    value,
                    inputs: vec![matched],
                    bindings,
                    dispatch: Box::new(ExprDispatch {
                        plan: Rc::new(plan),
                        arm_blocks: vec![ExprOutcome {
                            arguments,
                            block: success_block,
                        }],
                        miss_block,
                        map_base: None,
                        input_items: Vec::new(),
                    }),
                });
                Ok(ExprBlock {
                    span,
                    steps,
                    result: value,
                })
            }
        }
    }

    fn lower_with_fail_block(
        &mut self,
        span: Span,
        failed: ValueId,
        else_clauses: &[MatchClause],
        env: &HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        if else_clauses.is_empty() {
            return Ok(ExprBlock {
                span,
                steps: Vec::new(),
                result: failed,
            });
        }
        self.lower_clause_dispatch_block("with else", span, failed, else_clauses, LastResort::with_clause(), env)
    }

    /// A case over `subject` whose arms are `clauses`; `last_resort` is what
    /// is raised when none matches.
    fn lower_clause_dispatch_block(
        &mut self,
        label: &str,
        span: Span,
        subject: ValueId,
        clauses: &[MatchClause],
        last_resort: LastResort,
        env: &HashMap<Var, ValueId>,
    ) -> Result<ExprBlock, FatalError> {
        let plan = self.compile_match_dispatch(label, span, 1, match_rows(clauses), Some(last_resort))?;
        let mut steps = Vec::new();
        let bindings = self.lower_dispatch_bindings(&plan, env, &mut steps)?;
        let arm_blocks = clauses
            .iter()
            .enumerate()
            .map(|(index, clause)| {
                self.lower_match_clause_block(&plan, &plan.outcomes[index], clause, Some(subject), env.clone())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs: vec![subject],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks,
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(ExprBlock {
            span,
            steps,
            result: value,
        })
    }

    fn lower_receive(
        &mut self,
        span: Span,
        clauses: &[MatchClause],
        after: Option<&AfterClause>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        if clauses.is_empty() && after.is_none() {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(
                    codes::LOWER_UNSUPPORTED,
                    "compiler2 does not lower `receive` with no clauses and no `after`".to_string(),
                    span,
                ),
            ));
        }

        let timeout = after
            .map(|after| self.lower_expr(&after.timeout, env, steps))
            .transpose()?;
        let mut rows = match_rows(clauses);
        let mut hoisted = Vec::new();
        for row in &mut rows {
            row.guard = row
                .guard
                .as_ref()
                .map(|guard| hoist_zero_argument_guard_calls(guard, &mut hoisted));
        }
        for call in hoisted {
            let value = self.lower_expr(&call.call, env, steps)?;
            env.insert(call.name, value);
        }
        let plan = self.compile_match_dispatch("receive", span, 1, rows, None)?;
        let bindings = self.lower_dispatch_bindings(&plan, env, steps)?;
        let captures = self.receive_capture_values(clauses, after, env);
        let outcomes = plan
            .outcomes
            .iter()
            .map(|outcome| {
                self.lower_match_clause_block(&plan, outcome, &clauses[outcome.body_id as usize], None, env.clone())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let after = after
            .map(|after| self.lower_receive_after(after, timeout.expect("receive after should have a timeout"), env))
            .transpose()?;
        let value = self.fresh_value();
        steps.push(ExprStep::Receive(Box::new(ExprReceive {
            value,
            bindings,
            dispatch: Rc::new(plan),
            outcomes,
            after,
            captures,
        })));
        Ok(value)
    }

    /// `try` in its general form, as the nesting Erlang's `try` compiles to:
    /// `after` is the outermost layer and `rescue` the next; `else` is a case
    /// over the body's value that runs once the rescue handler is popped.
    ///
    /// The `after` layer runs its expression twice over, once per way out: on
    /// the success path right after its handler is popped, and in the handler
    /// itself, which then re-raises what it was handed.
    fn lower_try(
        &mut self,
        span: Span,
        sections: TrySections<'_>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let TrySections {
            body,
            rescue,
            catch,
            else_clauses,
            after,
            form,
        } = sections;
        let Some(after) = after else {
            if rescue.is_empty() && catch.is_empty() {
                self.warn_try_else_only(span, form);
            }
            return self.lower_handled(span, body, (rescue, catch), else_clauses, env, steps);
        };
        let mut protected_steps = Vec::new();
        let result = self.lower_handled(span, body, (rescue, catch), else_clauses, env, &mut protected_steps)?;
        protected_steps.push(ExprStep::PopHandler);
        let protected = ExprBlock {
            span,
            steps: protected_steps,
            result,
        };

        let params = self.fresh_handler_params();
        let mut handler_steps = Vec::new();
        self.lower_expr(after, &mut env.clone(), &mut handler_steps)?;
        let reraise = self.compile_match_dispatch("after", span, 3, Vec::new(), Some(LastResort::reraise()))?;
        let bindings = self.lower_dispatch_bindings(&reraise, env, &mut handler_steps)?;
        let reraised = self.fresh_value();
        handler_steps.push(ExprStep::Dispatch {
            value: reraised,
            inputs: params[..3].to_vec(),
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(reraise),
                arm_blocks: Vec::new(),
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        let handler = ExprBlock {
            span,
            steps: handler_steps,
            result: reraised,
        };

        let free = super::scope::free_names(after);
        let captures = self.capture_values(free, env);
        let value = self.fresh_value();
        steps.push(ExprStep::Try(Box::new(ExprTry {
            value,
            body: protected,
            handler,
            params,
            captures,
            bottom: self.world.is_program_entry(self.owner),
            binds: HandlerBinds::Modules(Vec::new()),
        })));
        self.lower_expr(after, &mut env.clone(), steps)?;
        Ok(value)
    }

    /// Elixir's own warning for a `try` that has an `else` and nothing else
    /// to protect or run: a `case` says the same thing.
    fn warn_try_else_only(&mut self, span: Span, form: TryForm) {
        let diagnostic = super::super::source_diagnostics::try_else_only_diagnostic(span, form);
        super::super::drive::ExecutionContext::new(self.world, self.telemetry).emit_warning_once(diagnostic);
    }

    /// `try do body rescue clauses catch clauses else clauses end`: the body
    /// runs under a handler whose block dispatches over the delivered (kind,
    /// value, exception name) whose last resort is the re-raise: a raise no
    /// clause matches continues, with its kind, to the next handler out. The
    /// `else` clauses match the body's
    /// value after the handler is popped, so neither the handler's clauses nor
    /// a miss reach them.
    /// `__raise__(exception, reason)` raises the exception as an error whose
    /// Erlang reason is `reason`; `__reraise__()` continues the raise the
    /// enclosing `catch` or `rescue` clause was delivered, as it arrived. Each
    /// is a dispatch with no clause, whose last resort is the raise, so the
    /// values it raises are the dispatch's inputs and no callee is keyed by
    /// them.
    fn lower_raising_form(
        &mut self,
        form: RaisingForm,
        span: Span,
        inputs: Vec<ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let (label, last_resort, inputs) = match form {
            RaisingForm::Raise => ("raise", LastResort::raise(), inputs),
            RaisingForm::Reraise => {
                let Some(delivered) = self.delivered.last() else {
                    return Err(emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(
                            codes::LOWER_UNBOUND,
                            REREAISE_OUTSIDE_A_HANDLER_CLAUSE.to_string(),
                            span,
                        ),
                    ));
                };
                ("reraise", LastResort::reraise(), delivered.clone())
            }
        };
        let plan = self.compile_match_dispatch(label, span, inputs.len(), Vec::new(), Some(last_resort))?;
        let bindings = self.lower_dispatch_bindings(&plan, &HashMap::default(), steps)?;
        let value = self.fresh_value();
        steps.push(ExprStep::Dispatch {
            value,
            inputs,
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: Vec::new(),
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(value)
    }

    fn lower_handled(
        &mut self,
        span: Span,
        body: &Spanned<Expr>,
        (rescue, catch): (&[RescueClause], &[CatchClause]),
        else_clauses: &[MatchClause],
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let start = self.next_callsite;
        let mut body = self.lower_expr_as_block(body, env.clone())?;
        if rescue.is_empty() && catch.is_empty() {
            steps.extend(body.steps);
            return self.push_try_else(span, body.result, else_clauses, env, steps);
        }
        if start != self.next_callsite && !self.world.is_program_entry(self.owner) {
            let reasons = catch
                .iter()
                .filter_map(|arm| {
                    if arm.guard.is_some()
                        || !matches!(&arm.kind.node, Pattern::Atom(k) if k == "error")
                            && !matches!(arm.kind.node, Pattern::Wildcard | Pattern::Var(_))
                    {
                        return None;
                    }
                    match &arm.value.node {
                        Pattern::Atom(reason) => Some(Some(reason.clone())),
                        Pattern::Wildcard | Pattern::Var(_) => Some(None),
                        _ => None,
                    }
                })
                .collect();
            let rescue = self.rescued_modules(rescue.iter());
            self.handlers.push(super::super::body::LocalHandler {
                sites: start..self.next_callsite,
                rescue,
                reasons,
            });
        }
        let params = self.fresh_handler_params();
        body.steps.push(ExprStep::PopHandler);
        body.result = self.push_try_else(span, body.result, else_clauses, env, &mut body.steps)?;

        let (rows, clauses): (Vec<_>, Vec<_>) = self
            .handler_arms(rescue, catch)
            .into_iter()
            .map(|arm| (arm.row, arm.clause))
            .unzip();
        let plan = self.compile_match_dispatch(
            if catch.is_empty() { "rescue" } else { "catch" },
            span,
            DELIVERED_SUBJECTS,
            rows,
            Some(LastResort::reraise()),
        )?;
        let mut handler_steps = Vec::new();
        let bindings = self.lower_dispatch_bindings(&plan, env, &mut handler_steps)?;
        let free = super::scope::handler_free_names(rescue, catch);
        let captures = self.capture_values(free, env);
        self.delivered.push(params[..3].to_vec());
        let arm_blocks = plan
            .outcomes
            .iter()
            .map(|outcome| {
                let clause = clauses[outcome.body_id as usize];
                self.lower_handler_arm(outcome, clause, (rescue, catch), env.clone())
            })
            .collect::<Result<Vec<_>, _>>();
        self.delivered.pop();
        let arm_blocks = arm_blocks?;
        let dispatch_value = self.fresh_value();
        handler_steps.push(ExprStep::Dispatch {
            value: dispatch_value,
            inputs: params.clone(),
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks,
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        let handler = ExprBlock {
            span,
            steps: handler_steps,
            result: dispatch_value,
        };

        let value = self.fresh_value();
        steps.push(ExprStep::Try(Box::new(ExprTry {
            value,
            body,
            handler,
            params,
            captures,
            bottom: self.world.is_program_entry(self.owner),
            binds: self.handler_binds(rescue),
        })));
        Ok(value)
    }

    /// The `else` clauses of a `try` as a case over the body's value. A value
    /// no clause matches raises `TryClauseError`. With no `else` clauses the
    /// value is the try's own.
    fn push_try_else(
        &mut self,
        span: Span,
        value: ValueId,
        else_clauses: &[MatchClause],
        env: &HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        if else_clauses.is_empty() {
            return Ok(value);
        }
        let block =
            self.lower_clause_dispatch_block("try else", span, value, else_clauses, LastResort::try_clause(), env)?;
        steps.extend(block.steps);
        Ok(block.result)
    }

    /// The values a handler receives: the raise's kind, value, reason and
    /// exception name.
    fn fresh_handler_params(&mut self) -> Vec<ValueId> {
        (0..DELIVERED_SUBJECTS).map(|_| self.fresh_value()).collect()
    }

    /// The handler's dispatch rows over its subjects: the rescue rows, then
    /// one row per catch clause, as Elixir orders them.
    fn handler_arms(&mut self, rescue: &[RescueClause], catch: &[CatchClause]) -> Vec<HandlerArm> {
        let mut arms = self.rescue_arms(rescue);
        arms.extend(catch.iter().enumerate().map(|(clause, catch)| {
            let ignored = || Spanned::new(Pattern::Wildcard, catch.span);
            let patterns = vec![catch.kind.clone(), ignored(), catch.value.clone(), ignored()];
            HandlerArm::catch(
                PatternRow {
                    patterns,
                    preconditions: Vec::new(),
                    guard: catch.guard.clone(),
                    target: RowTarget::Body(0),
                },
                clause,
            )
        }));
        for (index, arm) in arms.iter_mut().enumerate() {
            arm.row.target = RowTarget::Body(index as PatternBodyId);
        }
        arms
    }

    /// The exceptions whose value a rescue clause binds. A catch clause binds
    /// the reason, so it adds none.
    fn handler_binds(&mut self, rescue: &[RescueClause]) -> HandlerBinds {
        self.rescued_modules(rescue.iter().filter(|clause| clause.binding.is_some()))
    }

    fn rescued_modules<'a>(&mut self, clauses: impl Iterator<Item = &'a RescueClause>) -> HandlerBinds {
        let mut modules = Vec::new();
        for rescue in clauses {
            if rescue.exceptions.is_empty() {
                return HandlerBinds::Every;
            }
            for exception in &rescue.exceptions {
                modules.push(self.world.resolve_module_target(self.namespace, &exception.node));
            }
        }
        HandlerBinds::Modules(modules)
    }

    /// One dispatch row per exception a rescue clause names. Rescue rows match
    /// kind `error` only, so a throw or an exit never reaches a rescue clause.
    fn rescue_arms(&mut self, rescue: &[RescueClause]) -> Vec<HandlerArm> {
        let mut arms = Vec::new();
        for (clause, rescue) in rescue.iter().enumerate() {
            let span = rescue.span;
            let pattern = |pattern: Pattern| Spanned::new(pattern, span);
            let bound = rescue
                .binding
                .as_ref()
                .map_or(Pattern::Wildcard, |binding| Pattern::Var(binding.node.clone()));
            let row = |name: Pattern, bound: Pattern| PatternRow {
                patterns: vec![
                    pattern(Pattern::Atom(ERROR_KIND.to_string())),
                    pattern(bound),
                    pattern(Pattern::Wildcard),
                    pattern(name),
                ],
                preconditions: Vec::new(),
                guard: None,
                target: RowTarget::Body(0),
            };
            if rescue.exceptions.is_empty() {
                arms.push(HandlerArm::rescue(row(Pattern::Wildcard, bound.clone()), clause));
            }
            for exception in &rescue.exceptions {
                let module = self.world.resolve_module_target(self.namespace, &exception.node);
                let atom = self
                    .world
                    .module_name(module)
                    .expect("a rescued exception is a named module")
                    .atom_name();
                let named = Pattern::Struct {
                    module: exception.node.clone(),
                    fields: Vec::new(),
                };
                let value = match rescue.binding {
                    Some(_) => Pattern::Both(Box::new(pattern(bound.clone())), Box::new(pattern(named))),
                    None => Pattern::Wildcard,
                };
                arms.push(HandlerArm::rescue(row(Pattern::Atom(atom), value), clause));
            }
        }
        arms
    }

    fn lower_handler_arm(
        &mut self,
        outcome: &crate::dispatch_matrix::pattern::PatternDispatchOutcome,
        arm: HandlerClause,
        (rescue, catch): (&[RescueClause], &[CatchClause]),
        mut env: HashMap<Var, ValueId>,
    ) -> Result<ExprOutcome, FatalError> {
        let arguments = self.bind_outcome_arguments(outcome, |_| None, &mut env);
        let mut steps = Vec::new();
        let body = match arm {
            HandlerClause::Rescue { clause } => &rescue[clause].body,
            HandlerClause::Catch { clause } => &catch[clause].body,
        };
        self.bind_stacktrace_where_read(body, &mut env, &mut steps);
        let result = self.lower_expr(body, &mut env, &mut steps)?;
        Ok(ExprOutcome {
            arguments,
            block: ExprBlock {
                span: body.span,
                steps,
                result,
            },
        })
    }

    /// `__STACKTRACE__` is a variable a rescue or catch clause binds. fz keeps
    /// no stacktraces, so the clause binds it to the empty list, and only when
    /// its body reads the name. A closure inside the clause captures it as it
    /// captures any other variable.
    fn bind_stacktrace_where_read(
        &mut self,
        body: &Spanned<Expr>,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) {
        let stacktrace = Var::user(crate::ast::STACKTRACE);
        if !super::scope::free_names(body).contains(&stacktrace) {
            return;
        }
        let value = self.fresh_value();
        steps.push(ExprStep::List {
            value,
            items: Vec::new(),
            tail: None,
        });
        env.insert(stacktrace, value);
    }

    fn capture_values(&mut self, free: HashSet<Var>, env: &HashMap<Var, ValueId>) -> Vec<ValueId> {
        let mut captures = free
            .into_iter()
            .filter_map(|name| env.get(&name).copied())
            .collect::<Vec<_>>();
        captures.sort_by_key(|value| value.as_u32());
        captures.dedup();
        captures
    }

    /// A clause's block. A name its pattern binds to the dispatch's `input`
    /// is that value, as a function head's name is its parameter; `None` is a
    /// dispatch whose input no value of the enclosing body stands for, such as
    /// a mailbox message.
    fn lower_match_clause_block(
        &mut self,
        plan: &crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>,
        outcome: &crate::dispatch_matrix::pattern::PatternDispatchOutcome,
        clause: &MatchClause,
        input: Option<ValueId>,
        mut env: HashMap<Var, ValueId>,
    ) -> Result<ExprOutcome, FatalError> {
        let arguments = self.bind_outcome_arguments(
            outcome,
            |subject| input.filter(|_| plan.subject_input(subject).is_some()),
            &mut env,
        );
        let block = self.lower_expr_as_block(&clause.body, env)?;
        Ok(ExprOutcome { arguments, block })
    }

    /// Binds each name an outcome's pattern binds. A name whose subject
    /// `input_of` finds is bound to that value as it stands; every other name
    /// is a fresh parameter, and the edge hands it the subject's value.
    fn bind_outcome_arguments(
        &mut self,
        outcome: &crate::dispatch_matrix::pattern::PatternDispatchOutcome,
        input_of: impl Fn(crate::dispatch_matrix::SubjectId) -> Option<ValueId>,
        env: &mut HashMap<Var, ValueId>,
    ) -> Box<[super::super::body::OutcomeArgument]> {
        let mut arguments = Vec::new();
        for binding in &outcome.bindings {
            if let Some(input) = input_of(binding.source) {
                env.insert(binding.name.clone(), input);
                continue;
            }
            let parameter = self.fresh_value();
            env.insert(binding.name.clone(), parameter);
            arguments.push(super::super::body::OutcomeArgument {
                subject: binding.source,
                parameter,
                role: super::super::body::ValueRole::Semantic,
            });
        }
        arguments.into_boxed_slice()
    }

    fn compile_match_dispatch(
        &mut self,
        label: &str,
        span: Span,
        input_count: usize,
        rows: Vec<PatternRow<super::super::types::Ty>>,
        last_resort: Option<LastResort>,
    ) -> Result<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>, FatalError> {
        let source = SourcePatternRows::lexical(input_count, rows);
        let source = match last_resort {
            Some(last_resort) => source.raising(last_resort),
            None => source,
        };
        let namespace = self.namespace;
        let mut resolver = super::super::dispatch::SourcePatternResolver {
            world: self.world,
            namespace,
            guard: |world: &mut World, callee: &CallableName, arity: usize| {
                let callee = resolve_guard_callee_checked(world, namespace, callee, arity);
                Ok(Some(world.guard_callee(callee)))
            },
        };
        let plan = pattern_dispatch_from_source_with_resolver(&source, &mut resolver)
            .map_err(|error| emit_local_dispatch_error(self.telemetry, label, span, error))?;
        if source.rows.len() > 1 {
            let redundant_rows = crate::dispatch_matrix::pattern::source::find_redundant_rows_with_resolver(
                &source,
                &plan,
                &mut resolver,
            );
            for redundant in redundant_rows {
                let covering = &source.rows[redundant.covered_by];
                let covering = super::super::source_diagnostics::CoveringClause {
                    line: self.world.source_map().borrow().locate(covering.patterns[0].span).line,
                    always_matches: redundant.cover_always_matches,
                };
                let diagnostic = super::super::source_diagnostics::redundant_clause_diagnostic(
                    source.rows[redundant.row].patterns[0].span,
                    &covering,
                    None,
                );
                super::super::drive::ExecutionContext::new(self.world, self.telemetry).emit_warning_once(diagnostic);
            }
        }
        Ok(plan)
    }

    fn compile_single_pattern_dispatch(
        &mut self,
        label: &str,
        pattern: &Spanned<Pattern>,
        guard: Option<&Spanned<Expr>>,
        span: Span,
        last_resort: Option<LastResort>,
    ) -> Result<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>, FatalError> {
        self.compile_match_dispatch(
            label,
            span,
            1,
            vec![PatternRow {
                patterns: vec![pattern.clone()],
                preconditions: Vec::new(),
                guard: guard.cloned(),
                target: RowTarget::Body(0),
            }],
            last_resort,
        )
    }

    fn compile_bool_true_dispatch(
        &mut self,
        span: Span,
    ) -> Result<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>, FatalError> {
        let rows = SourcePatternRows::lexical(
            1,
            vec![PatternRow {
                patterns: vec![Spanned::new(Pattern::Bool(true), span)],
                preconditions: Vec::new(),
                guard: None,
                target: RowTarget::Body(0),
            }],
        );
        pattern_dispatch_from_source(rows)
            .map_err(|error| emit_local_dispatch_error(self.telemetry, "map update", span, error))
    }

    /// A `cond` clause's decision on its condition: `nil` and `false` lead to
    /// the miss, the rest of the cond or `last_resort` after the last clause,
    /// and every other value enters body 0. A condition whose type excludes
    /// `nil` and `false` is entered with no test.
    fn compile_truthiness_dispatch(
        &mut self,
        span: Span,
        last_resort: Option<LastResort>,
    ) -> Result<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>, FatalError> {
        let row = |pattern: Pattern, target: RowTarget| PatternRow {
            patterns: vec![Spanned::new(pattern, span)],
            preconditions: Vec::new(),
            guard: None,
            target,
        };
        let rows = SourcePatternRows::lexical(
            1,
            vec![
                row(Pattern::Nil, RowTarget::Miss),
                row(Pattern::Bool(false), RowTarget::Miss),
                row(Pattern::Wildcard, RowTarget::Body(0)),
            ],
        );
        let rows = match last_resort {
            Some(last_resort) => rows.raising(last_resort),
            None => rows,
        };
        pattern_dispatch_from_source(rows)
            .map_err(|error| emit_local_dispatch_error(self.telemetry, "cond", span, error))
    }

    /// Local dispatch rows carry no prematch, so every pin names a binding the
    /// enclosing environment already holds and resolves there by name.
    fn lower_dispatch_bindings(
        &mut self,
        plan: &crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>,
        env: &HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<DispatchBindings, FatalError> {
        let pinned = plan
            .pinned
            .iter()
            .map(|pinned| {
                env.get(&pinned.name).copied().ok_or_else(|| {
                    emit_job_diagnostic(
                        self.telemetry,
                        Diagnostic::error(codes::LOWER_UNBOUND, pinned.undefined_message(), pinned.span),
                    )
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let prepared = plan
            .prepared_keys
            .iter()
            .map(|key| self.materialize_dispatch_const(key, steps))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(DispatchBindings { pinned, prepared })
    }

    fn materialize_dispatch_const(
        &mut self,
        key: &crate::dispatch_matrix::GroundValue,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        use crate::ground_value::DispatchShape;
        let literal = match key
            .as_dispatch_shape()
            .expect("materialize_dispatch_const only ever sees a dispatch-matrix const")
        {
            DispatchShape::Int(n) => GroundValue::Int(n),
            DispatchShape::Float(bits) => GroundValue::Float(bits),
            DispatchShape::Utf8Binary(bytes) => GroundValue::Binary(bytes.to_vec()),
            DispatchShape::Atom(name) => GroundValue::Atom(name.to_string()),
            DispatchShape::Bool(flag) => GroundValue::Bool(flag),
            DispatchShape::Nil => GroundValue::Nil,
        };
        Ok(self.push_const(steps, literal))
    }

    fn receive_capture_values(
        &mut self,
        clauses: &[MatchClause],
        after: Option<&AfterClause>,
        env: &HashMap<Var, ValueId>,
    ) -> Vec<ValueId> {
        let free = super::scope::receive_free_names(clauses, after.map(|after| (&after.timeout, &after.body)));
        let mut captures = free
            .into_iter()
            .filter_map(|name| env.get(&name).copied())
            .collect::<Vec<_>>();
        captures.sort_by_key(|value| value.as_u32());
        captures.dedup();
        captures
    }

    fn lower_receive_after(
        &mut self,
        after: &AfterClause,
        timeout: ValueId,
        env: &HashMap<Var, ValueId>,
    ) -> Result<ExprReceiveAfter, FatalError> {
        Ok(ExprReceiveAfter {
            span: after.span,
            timeout,
            body: self.lower_expr_as_block(&after.body, env.clone())?,
        })
    }

    fn lower_lambda(
        &mut self,
        occurrence: crate::ast::LambdaOccurrence,
        span: Span,
        clauses: &[LambdaClause],
        env: &HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
    ) -> Result<ValueId, FatalError> {
        let arity = clauses.first().map_or(0, |clause| clause.params.len());
        if let Some((code, message)) = crate::function_surface::arity_refusal("a closure", arity) {
            return Err(emit_job_diagnostic(
                self.telemetry,
                Diagnostic::error(code, message, span),
            ));
        }
        let value = self.fresh_value();
        let surface = FunctionSurface {
            name: "#lambda".to_string(),
            name_span: span,
            clauses: clauses
                .iter()
                .map(|clause| FnClause {
                    params: clause.params.clone(),
                    guard: clause.guard.clone(),
                    body: clause.body.clone(),
                    specs: Default::default(),
                    declared_failure: None,
                    span: clause.span,
                })
                .collect(),
            is_macro: false,
            extern_abi: None,
            extern_param_tokens: Vec::new(),
            extern_ret_tokens: crate::ast::TypeExprBody(Vec::new()),
            extern_constraints: Vec::new(),
            extern_raises: None,
            extern_delivers: None,
            extern_borrows: false,
            extern_projects: None,
            extern_reads: None,
            variadic: false,
            specs: Vec::new(),
            span,
        };
        let mut capture_params = super::scope::lambda_free_names(clauses)
            .into_iter()
            .filter(|name| env.contains_key(name))
            .collect::<Vec<_>>();
        capture_params.sort();
        let captures = capture_params
            .iter()
            .map(|name| *env.get(name).expect("captured names should resolve in the local env"))
            .collect::<Vec<_>>();

        let (function, changed) = super::super::drive::ExecutionContext::new(self.world, self.telemetry)
            .define_generated_function(self.owner, occurrence, self.namespace, capture_params, surface);
        self.generated.push(FactKey::FunctionDefined(function));
        if changed {
            self.generated_changed.push(FactKey::FunctionDefined(function));
        }
        self.generated_ids.push(function);

        steps.push(ExprStep::Lambda {
            value,
            function,
            captures,
        });
        Ok(value)
    }

    fn plan_clauses(
        &mut self,
        clauses: Vec<ExprClause>,
        entry_plan: Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<super::super::types::Ty>>,
    ) -> LoweredBody {
        let mut lowered = Vec::with_capacity(clauses.len());
        let mut entries = Vec::new();
        for clause in clauses {
            let params = clause.arguments.iter().map(|argument| argument.parameter).collect();
            let entry = self.plan_block(
                clause.body.into_pending(),
                ControlEntryOrigin::Clause,
                ControlDestination::Return,
                params,
                Vec::new(),
                &mut entries,
            );
            lowered.push(LoweredClause {
                span: clause.span,
                params: clause.params,
                arguments: clause.arguments,
                entry,
            });
        }
        let mut body = LoweredBody::clauses(
            lowered,
            entries,
            std::mem::take(&mut self.generated_ids),
            self.next_value as usize,
        )
        .with_entry_plan(entry_plan);
        let LoweredBody::Clauses { handlers, .. } = &mut body;
        *handlers = std::mem::take(&mut self.handlers);
        drop_unread_outcome_arguments(&mut body);
        self.construct_entry_captures(&mut body);
        record_struct_arguments(&mut body);
        body
    }

    fn construct_entry_captures(&mut self, body: &mut LoweredBody) {
        use super::super::executable_facts::{TransportOrigin, collect_value_origins};
        use crate::fz_ir::RewritePermission;
        let scanned = Cell::new(0);
        let compared = Cell::new(0);
        let origins = collect_value_origins(body, None);
        let LoweredBody::Clauses { entries, .. } = &*body;
        let mut sources = Vec::new();
        let mut updates = Vec::new();
        for (entry, step, instruction) in scan_steps(entries, &scanned) {
            match instruction {
                LoweredStep::List { items, .. } => {
                    let Some(&head) = items.first().filter(|_| items.len() == 1) else {
                        continue;
                    };
                    if let Some(origin) = list_source_origin(body, &origins, head) {
                        sources.push((entry, step, head, origin));
                    }
                }
                LoweredStep::MapUpdate { .. } => updates.push((entry, step)),
                _ => {}
            }
        }
        for (entry, step, head, origin) in &sources {
            let source = match origin {
                TransportOrigin::LocalValue(source) => *source,
                TransportOrigin::OutcomeSubject { owner, subject }
                    if let Some(input) = decision_input_value(body, *owner, *subject) =>
                {
                    input
                }
                TransportOrigin::OutcomeSubject { owner, subject } => {
                    let (target, existing) = body.decision_edge_of(*owner, *head, *subject);
                    if let Some(existing) = existing {
                        existing
                    } else {
                        let parameter = self.fresh_value();
                        let LoweredBody::Clauses {
                            entries, value_count, ..
                        } = body;
                        *value_count = self.next_value as usize;
                        entries[target.as_u32() as usize].params.push(parameter);
                        entries[target.as_u32() as usize].physical_params.push(parameter);
                        let arguments = body.decision_arguments_mut(*owner, target);
                        let mut handed = std::mem::take(arguments).into_vec();
                        handed.push(super::super::body::OutcomeArgument {
                            subject: *subject,
                            parameter,
                            role: super::super::body::ValueRole::Physical,
                        });
                        *arguments = handed.into_boxed_slice();
                        parameter
                    }
                }
                _ => unreachable!("a list source is a local value or a plan-owned subject"),
            };
            body.retain_list_source(
                ControlEntryId::from_u32(*entry as u32),
                *step,
                source,
                RewritePermission::RetainOnly,
            );
        }
        record_entry_captures_of(body, self.capture_seeds.drain(..));
        let origins = collect_value_origins(body, None);
        let index = StorageRootIndex::new(body, &origins);
        construct_call_ownership(body, &origins, &index, &compared);
        construct_tuple_ownership(body, &origins, &index, &scanned, &compared);
        let rebuilds = sources
            .into_iter()
            .map(|(entry, step, _, _)| (entry, step))
            .chain(updates);
        for (entry, step) in rebuilds {
            let permission = if can_rewrite(body, &origins, entry, step) {
                RewritePermission::Rewrite
            } else {
                RewritePermission::RetainOnly
            };
            body.set_rewrite_permission(ControlEntryId::from_u32(entry as u32), step, permission);
        }
        self.ownership_steps_scanned += scanned.get();
        self.ownership_pairs_compared += compared.get();
    }

    /// Plans `block` and every block that resumes after one of its control
    /// steps, returning the entry that starts it. Each resuming block is
    /// planned before the block it resumes, so it has its entry when that
    /// block's control step is given its destination; blocks nested in a
    /// control step are planned after the block that resumes after it. The
    /// blocks that resume one after another are taken in a loop, so a body's
    /// length does not deepen the planner's stack; only nesting does.
    fn plan_block(
        &mut self,
        block: PendingBlock,
        origin: ControlEntryOrigin,
        dest: ControlDestination,
        params: Vec<ValueId>,
        captures: Vec<ValueId>,
        entries: &mut Vec<LoweredEntry>,
    ) -> ControlEntryId {
        let mut segments = Vec::new();
        let mut next = Some((block, origin, params, captures));
        while let Some((mut block, origin, params, captures)) = next.take() {
            let span = block.span;
            let (steps, control) = plan_segment(&mut block);
            let end = match control {
                None => SegmentEnd::Result(block.result),
                Some(Control { step, value, carried }) => {
                    if block.resumes_nothing_after(value) {
                        debug_assert!(
                            carried.0.is_empty(),
                            "a call that resumes nothing has placed its constants"
                        );
                    } else {
                        block.unplaced = carried;
                        next = Some((
                            block,
                            ControlEntryOrigin::DeliveredResume { value },
                            Vec::new(),
                            Vec::new(),
                        ));
                    }
                    SegmentEnd::Control(step)
                }
            };
            segments.push(Segment {
                span,
                origin,
                params,
                captures,
                steps,
                end,
            });
        }
        let mut dest = dest;
        let mut first = None;
        while let Some(segment) = segments.pop() {
            let tail = match segment.end {
                SegmentEnd::Result(value) => LoweredTail::Value { value, dest },
                SegmentEnd::Control(step) => self.finish_control(step, dest, entries),
            };
            let entry_id = ControlEntryId::from_u32(entries.len() as u32);
            if !segment.captures.is_empty() {
                self.capture_seeds.push((entry_id, segment.captures));
            }
            entries.push(LoweredEntry {
                span: segment.span,
                origin: segment.origin,
                params: segment.params,
                captures: Vec::new(),
                physical_captures: Vec::new(),
                physical_params: Vec::new(),
                steps: segment.steps,
                tail,
            });
            dest = ControlDestination::Deliver(entry_id);
            first = Some(entry_id);
        }
        first.expect("a block plans at least one entry")
    }

    /// The tail of a control step that ends a block, given where its value
    /// goes: the blocks nested in it are planned here, each delivering to
    /// `dest`.
    fn finish_control(
        &mut self,
        step: ExprStep,
        dest: ControlDestination,
        entries: &mut Vec<LoweredEntry>,
    ) -> LoweredTail {
        match step {
            ExprStep::DirectCall {
                value,
                callsite,
                callee,
                args,
            } => LoweredTail::DirectCall {
                value,
                callsite,
                callee,
                args,
                dest,
            },
            ExprStep::ClosureCall {
                value,
                callsite,
                callee,
                args,
            } => LoweredTail::ClosureCall {
                value,
                callsite,
                callee,
                args,
                dest,
            },
            ExprStep::Dispatch {
                inputs,
                bindings,
                dispatch,
                ..
            } => {
                let ExprDispatch {
                    plan,
                    arm_blocks,
                    miss_block,
                    map_base,
                    input_items,
                } = *dispatch;
                let outcomes = arm_blocks
                    .into_iter()
                    .map(|arm| {
                        let params = arm.arguments.iter().map(|argument| argument.parameter).collect();
                        let target = self.plan_block(
                            arm.block.into_pending(),
                            ControlEntryOrigin::Branch,
                            dest.clone(),
                            params,
                            Vec::new(),
                            entries,
                        );
                        super::super::body::OutcomeEdge {
                            target,
                            arguments: arm.arguments,
                        }
                    })
                    .collect::<Vec<_>>();
                let miss_entry = miss_block.map(|miss_block| {
                    self.plan_block(
                        miss_block.into_pending(),
                        ControlEntryOrigin::Branch,
                        dest,
                        Vec::new(),
                        Vec::new(),
                        entries,
                    )
                });
                LoweredTail::Dispatch {
                    inputs,
                    bindings,
                    dispatch: Box::new(
                        ControlDispatch::new(plan, outcomes, miss_entry)
                            .testing_a_map_base(map_base)
                            .narrowing_the_items_of_its_inputs(input_items),
                    ),
                }
            }
            ExprStep::Receive(receive) => {
                let ExprReceive {
                    bindings,
                    dispatch,
                    outcomes,
                    after,
                    captures,
                    ..
                } = *receive;
                let receive_dest = dest.clone();
                let outcomes = outcomes
                    .into_iter()
                    .map(|outcome| {
                        let target = self.plan_block(
                            outcome.block.into_pending(),
                            ControlEntryOrigin::ReceiveOutcome,
                            dest.clone(),
                            outcome.arguments.iter().map(|argument| argument.parameter).collect(),
                            captures.clone(),
                            entries,
                        );
                        super::super::body::OutcomeEdge {
                            arguments: outcome.arguments,
                            target,
                        }
                    })
                    .collect::<Vec<_>>();
                let after = after.map(|after| {
                    let entry = self.plan_block(
                        after.body.into_pending(),
                        ControlEntryOrigin::ReceiveOutcome,
                        dest,
                        Vec::new(),
                        captures,
                        entries,
                    );
                    ReceiveAfter {
                        span: after.span,
                        timeout: after.timeout,
                        entry,
                    }
                });
                LoweredTail::Receive(Box::new(super::super::body::LoweredReceive {
                    bindings,
                    dispatch,
                    outcomes,
                    after,
                    dest: receive_dest,
                }))
            }
            ExprStep::Try(try_step) => {
                let ExprTry {
                    body,
                    handler,
                    params,
                    captures,
                    bottom,
                    binds,
                    ..
                } = *try_step;
                let body = self.plan_block(
                    body.into_pending(),
                    ControlEntryOrigin::Branch,
                    dest.clone(),
                    Vec::new(),
                    Vec::new(),
                    entries,
                );
                let handler = self.plan_block(
                    handler.into_pending(),
                    ControlEntryOrigin::Handler,
                    dest,
                    params,
                    captures,
                    entries,
                );
                LoweredTail::Try {
                    body,
                    handler,
                    bottom,
                    binds,
                }
            }
            step => unreachable!("only a control step ends a block, not {step:?}"),
        }
    }

    /// `pattern = value` is a decision of one row that raises `MatchError`
    /// when the row does not match. Its arm binds the pattern's names, and
    /// what follows the match reads them there. A pattern that binds without
    /// asking anything, such as a lone name, needs no decision at all.
    /// Lowers `pattern = value`. A pattern that wins at its root binds in
    /// place and answers `None`. Otherwise the match is a decision: when its
    /// value is consumed, its arm binds the names into `env` and delivers the
    /// value onward; when the rest of a body follows it, that rest is its
    /// arm, and the decision's own value is the body's result.
    fn lower_match(
        &mut self,
        pattern: &Spanned<Pattern>,
        value: ValueId,
        env: &mut HashMap<Var, ValueId>,
        steps: &mut Vec<ExprStep>,
        arm: MatchArm<'_>,
    ) -> Result<Option<ValueId>, FatalError> {
        let plan = self.compile_single_pattern_dispatch(
            "match",
            pattern,
            None,
            pattern.span,
            Some(LastResort::match_error()),
        )?;
        if plan.is_direct_outcome() {
            bind_unasked_pattern(&pattern.node, value, env);
            return Ok(None);
        }
        let bindings = self.lower_dispatch_bindings(&plan, env, steps)?;
        let matched_value = ExprBlock {
            span: pattern.span,
            steps: Vec::new(),
            result: value,
        };
        let (arguments, block, decided) = match arm {
            MatchArm::Value => (
                self.bind_outcome_arguments(&plan.outcomes[0], |_| None, env),
                matched_value,
                None,
            ),
            MatchArm::Rest(span, rest) => {
                let mut arm_env = env.clone();
                let arguments = self.bind_outcome_arguments(&plan.outcomes[0], |_| None, &mut arm_env);
                let block = if rest.is_empty() {
                    matched_value
                } else {
                    self.lower_statements(span, rest, arm_env)?
                };
                (arguments, block, Some(self.fresh_value()))
            }
        };
        steps.push(ExprStep::Dispatch {
            value: decided.unwrap_or_else(|| self.fresh_value()),
            inputs: vec![value],
            bindings,
            dispatch: Box::new(ExprDispatch {
                plan: Rc::new(plan),
                arm_blocks: vec![ExprOutcome { arguments, block }],
                miss_block: None,
                map_base: None,
                input_items: Vec::new(),
            }),
        });
        Ok(decided)
    }

    /// A call of a library function named by its module's atom, so the module
    /// is requested only when the semantic walk reaches the call: a miss arm
    /// the types prove dead costs nothing. The atom names the module exactly,
    /// so no alias in scope can redirect it.
    fn push_library_call(
        &mut self,
        steps: &mut Vec<ExprStep>,
        value: ValueId,
        function: LibraryFunction,
        span: Span,
        args: Vec<ValueId>,
    ) {
        let module = self.push_const(steps, GroundValue::Atom(function.module_atom.to_string()));
        steps.push(ExprStep::DirectCall {
            value,
            callsite: self.fresh_callsite(span),
            callee: DirectCallee::ModuleValue {
                module,
                function: function.function.to_string(),
                struct_argument: None,
            },
            args: args.into_iter().map(shared_arg).collect(),
        });
    }

    fn push_const(&mut self, steps: &mut Vec<ExprStep>, literal: GroundValue) -> ValueId {
        self.push_literal(steps, literal.into())
    }

    fn push_literal(&mut self, steps: &mut Vec<ExprStep>, literal: LiteralTerm) -> ValueId {
        let value = self.fresh_value();
        steps.push(ExprStep::Const { value, literal });
        value
    }

    fn fresh_value(&mut self) -> ValueId {
        let value = ValueId::from_u32(self.next_value);
        self.next_value += 1;
        value
    }

    fn fresh_callsite(&mut self, span: Span) -> CallSiteId {
        let value = CallSiteId::new(self.next_callsite, span);
        self.next_callsite += 1;
        value
    }
}

/// Binds the names of a pattern that asks nothing: its dispatch is a
/// direct outcome, so every name is the matched value itself.
fn bind_unasked_pattern(pattern: &Pattern, source: ValueId, env: &mut HashMap<Var, ValueId>) {
    match pattern {
        Pattern::Wildcard
        | Pattern::Int(_)
        | Pattern::Float(_)
        | Pattern::Binary(_)
        | Pattern::Atom(_)
        | Pattern::Bool(_)
        | Pattern::AnyAtom
        | Pattern::Nil
        | Pattern::Pinned(_) => {}
        Pattern::Var(name) => {
            env.insert(name.clone(), source);
        }
        Pattern::Both(left, right) => {
            bind_unasked_pattern(&left.node, source, env);
            bind_unasked_pattern(&right.node, source, env);
        }
        Pattern::Tuple(_) | Pattern::List(..) | Pattern::Map(_) | Pattern::Struct { .. } | Pattern::Bitstring(_) => {
            unreachable!("a pattern that destructures asks a question; its dispatch is never a direct outcome")
        }
    }
}

fn lower_straight_step(step: ExprStep) -> LoweredStep {
    match step {
        ExprStep::Const { value, literal } => LoweredStep::Const { value, literal },
        ExprStep::Tuple { value, items } => LoweredStep::Tuple {
            value,
            items: items.into_iter().map(crate::fz_ir::OwnershipUse::share).collect(),
        },
        ExprStep::List { value, items, tail } => LoweredStep::List {
            value,
            items,
            tail,
            retention: None,
        },
        ExprStep::Map { value, entries } => LoweredStep::Map { value, entries },
        ExprStep::MapUpdate {
            value,
            ok,
            base,
            entries,
        } => LoweredStep::MapUpdate {
            value,
            ok,
            base,
            entries,
            rewrite: crate::fz_ir::RewritePermission::RetainOnly,
        },
        ExprStep::Struct { value, module, fields } => LoweredStep::Struct { value, module, fields },
        ExprStep::Bitstring { value, fields } => LoweredStep::Bitstring { value, fields },
        ExprStep::FunctionRef { value, function } => LoweredStep::FunctionRef { value, function },
        ExprStep::Lambda {
            value,
            function,
            captures,
        } => LoweredStep::Lambda {
            value,
            function,
            captures,
        },
        ExprStep::BinaryOp { value, op, left, right } => LoweredStep::BinaryOp { value, op, left, right },
        ExprStep::UnaryOp { value, op, input } => LoweredStep::UnaryOp { value, op, input },
        ExprStep::MapIndex { value, base, key } => LoweredStep::MapIndex { value, base, key },
        ExprStep::FieldAccess { value, base, field } => LoweredStep::FieldAccess { value, base, field },
        ExprStep::PopHandler => LoweredStep::PopHandler,
        ExprStep::DirectCall { .. }
        | ExprStep::ClosureCall { .. }
        | ExprStep::Dispatch { .. }
        | ExprStep::Receive(_)
        | ExprStep::Try(_) => {
            panic!("control steps should be lowered into tails before straight-line conversion")
        }
    }
}

/// What the arm of a match decision does once the pattern has bound.
enum MatchArm<'a> {
    /// The match's value is consumed where it stands: the arm delivers it.
    Value,
    /// The rest of a body follows the match: the arm is that rest.
    Rest(Span, &'a [Spanned<Expr>]),
}

/// The value a `case` decision was handed for `subject`, when `subject` is one
/// of its inputs: that value is the subject, and every arm still has it in
/// scope. A function's inputs are not in scope in its clauses, which see only
/// what the entry plan hands them.
fn decision_input_value(
    body: &LoweredBody,
    owner: SubjectOwner,
    subject: crate::dispatch_matrix::SubjectId,
) -> Option<ValueId> {
    if matches!(owner, SubjectOwner::Clause(_)) {
        return None;
    }
    match body.dispatch_subject_origin(owner, subject) {
        (SubjectOriginRoot::Value(input), path) if path.is_empty() => Some(input),
        _ => None,
    }
}

/// The values a clause binds before its entry runs: the clause parameters.
fn clause_bounds(body: &LoweredBody) -> HashMap<ControlEntryId, ValueSet> {
    let LoweredBody::Clauses { clauses, .. } = body;
    clauses
        .iter()
        .map(|clause| {
            let mut bound = ValueSet::for_values(body.value_count());
            bound.extend(clause.params.iter().copied());
            (clause.entry, bound)
        })
        .collect()
}

/// Every step in the body with its position, counted as the scan reads it.
///
/// Ownership construction is entitled to a fixed number of passes over the
/// steps; the count is published on the lowering job so a pass that starts
/// searching the body again says so in the telemetry.
fn scan_steps<'a>(
    entries: &'a [LoweredEntry],
    scanned: &'a Cell<u64>,
) -> impl Iterator<Item = (usize, usize, &'a LoweredStep)> + 'a {
    entries.iter().enumerate().flat_map(move |(entry, block)| {
        block.steps.iter().enumerate().map(move |(step, instruction)| {
            scanned.set(scanned.get() + 1);
            (entry, step, instruction)
        })
    })
}

pub(crate) fn record_entry_captures_of(
    body: &mut LoweredBody,
    seeds: impl IntoIterator<Item = (ControlEntryId, Vec<ValueId>)>,
) {
    let count = body.value_count();
    let bounds = clause_bounds(body);
    let LoweredBody::Clauses { entries, tables, .. } = body;
    super::capture_owners::install(entries, tables, &bounds, count, seeds);
}

fn list_source_origin(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    head: ValueId,
) -> Option<super::super::executable_facts::TransportOrigin> {
    use super::super::executable_facts::TransportOrigin;
    use crate::dispatch_matrix::{ProjectionKind, SubjectSource};
    match origins.get(&head)? {
        TransportOrigin::Projection {
            source,
            kind: ProjectionKind::ListHead,
        } => Some(TransportOrigin::LocalValue(*source)),
        TransportOrigin::OutcomeSubject { owner, subject } => {
            let SubjectSource::Projection(projection) = body.decision_plan(*owner).subject(*subject) else {
                return None;
            };
            matches!(projection.kind, ProjectionKind::ListHead).then_some(TransportOrigin::OutcomeSubject {
                owner: *owner,
                subject: projection.source,
            })
        }
        _ => None,
    }
}

type SourcePath = (SubjectOriginRoot, Vec<crate::dispatch_matrix::ProjectionKind>);

/// Marks each call `m.f(..)` whose module `m` is the `__struct__` of one of
/// its arguments, read from the same source the argument is.
fn record_struct_arguments(body: &mut LoweredBody) {
    use super::super::executable_facts::collect_value_origins;
    let LoweredBody::Clauses { entries, .. } = &*body;
    let module_calls = entries
        .iter()
        .enumerate()
        .filter_map(|(entry, lowered)| match &lowered.tail {
            LoweredTail::DirectCall {
                callee: DirectCallee::ModuleValue { module, .. },
                args,
                ..
            } => Some((ControlEntryId::from_u32(entry as u32), *module, args)),
            _ => None,
        })
        .collect::<Vec<_>>();
    if module_calls.is_empty() {
        return;
    }
    let origins = collect_value_origins(body, None);
    let struct_arguments = module_calls
        .into_iter()
        .filter_map(|(entry, module, args)| Some((entry, struct_argument(body, &origins, module, args)?)))
        .collect::<Vec<_>>();
    for (entry, argument) in struct_arguments {
        body.set_struct_argument(entry, argument);
    }
}

/// The position of the argument whose `__struct__` `module` is: the one read
/// from the source `module` was read from, one projection short of it.
fn struct_argument(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    module: ValueId,
    args: &[CallArg],
) -> Option<usize> {
    use super::super::executable_facts::TransportOrigin;
    let source_of = |value| origin_source_path(body, origins, &TransportOrigin::LocalValue(value));
    let (root, mut path) = source_of(module)?;
    if !path.pop().is_some_and(|last| names_struct_module(&last)) {
        return None;
    }
    let structure = Some((root, path));
    args.iter().position(|arg| source_of(arg.value) == structure)
}

/// Whether a projection reads a map's `__struct__`.
fn names_struct_module(kind: &crate::dispatch_matrix::ProjectionKind) -> bool {
    use crate::dispatch_matrix::{ComparisonValue, ProjectionKind};
    match kind {
        ProjectionKind::StructField(field) => field == STRUCT_MODULE_FIELD,
        ProjectionKind::MapValue {
            key: ComparisonValue::Const(GroundValue::Atom(key)),
        } => key == STRUCT_MODULE_FIELD,
        _ => false,
    }
}

fn origin_source_path(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    origin: &super::super::executable_facts::TransportOrigin,
) -> Option<SourcePath> {
    use super::super::executable_facts::TransportOrigin;
    let (value, suffix) = match origin {
        TransportOrigin::LocalValue(value) => (*value, SubjectPath::new()),
        TransportOrigin::Projection { source, kind } => (*source, SubjectPath::from_elem(kind, 1)),
        TransportOrigin::OutcomeSubject { owner, subject } => {
            let (source, path) = body.dispatch_subject_origin(*owner, *subject);
            match source {
                SubjectOriginRoot::Value(value) => (value, path),
                SubjectOriginRoot::MailboxMessage(_) => return Some((source, path.into_iter().cloned().collect())),
            }
        }
        TransportOrigin::Join(alternatives) => {
            let mut paths = alternatives
                .iter()
                .map(|origin| origin_source_path(body, origins, origin));
            let first = paths.next()??;
            return paths.all(|path| path.as_ref() == Some(&first)).then_some(first);
        }
        _ => return None,
    };
    let (mut root, mut path) = match origins.get(&value) {
        Some(
            TransportOrigin::ExecutableInput(_)
            | TransportOrigin::CallsiteReturn(_)
            | TransportOrigin::ClosureCallReturn { .. }
            | TransportOrigin::TupleValue(_)
            | TransportOrigin::CallableValue(_),
        )
        | None => (SubjectOriginRoot::Value(value), Vec::new()),
        Some(origin) => origin_source_path(body, origins, origin)?,
    };
    path.extend(suffix.into_iter().cloned());
    while let SubjectOriginRoot::Value(value) = root
        && let Some((item, consumed)) = construction_projection(body, origins, value, &path)
    {
        let (next_root, mut prefix) = origin_source_path(body, origins, &TransportOrigin::LocalValue(item))?;
        prefix.extend(path.into_iter().skip(consumed));
        root = next_root;
        path = prefix;
    }
    Some((root, path))
}

fn construction_projection(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    root: ValueId,
    path: &[crate::dispatch_matrix::ProjectionKind],
) -> Option<(ValueId, usize)> {
    use crate::dispatch_matrix::ProjectionKind;
    if let Some(ProjectionKind::TupleField(index)) = path.first()
        && let Some(super::super::executable_facts::TransportOrigin::TupleValue(items)) = origins.get(&root)
    {
        return items.get(*index as usize).map(|item| (*item, 1));
    }
    let LoweredStep::List { items, tail, .. } = body.value_definition(root)? else {
        return None;
    };
    let tails = path
        .iter()
        .take_while(|kind| matches!(kind, ProjectionKind::ListTail))
        .count();
    if tails >= items.len() && !items.is_empty() {
        return tail.map(|tail| (tail, items.len()));
    }
    if matches!(path.get(tails), Some(ProjectionKind::ListHead)) {
        return items.get(tails).map(|item| (*item, tails + 1));
    }
    None
}

/// Whether the construction at `step` of `entry` may store into the source
/// it rebuilds -- a list step's retained cell, an update's base -- rather than
/// allocate. Nothing it stores may hold the source, and nothing that can run
/// after it may use the source. The runtime asks the other half, whether
/// anything outside this body holds it.
fn can_rewrite(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    entry: usize,
    step: usize,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    let LoweredBody::Clauses { entries, .. } = body;
    let (value, source, operands): (ValueId, ValueId, Vec<ValueId>) = match &entries[entry].steps[step] {
        LoweredStep::List {
            value,
            items,
            tail,
            retention: Some(retention),
        } => (*value, retention.source, items.iter().chain(tail).copied().collect()),
        LoweredStep::MapUpdate {
            value, base, entries, ..
        } => (
            *value,
            *base,
            entries.iter().flat_map(|(key, value)| [key.value, *value]).collect(),
        ),
        _ => return false,
    };
    let Some(source) = origin_source_path(body, origins, &TransportOrigin::LocalValue(source)) else {
        return false;
    };
    !operands
        .iter()
        .any(|operand| value_retains_source(body, origins, *operand, &source, Some(value)))
        && !source_used_after(body, origins, entry, step, &source)
}

/// Whether anything that can run after `step` of `entry` uses `source`. The
/// step's own result does not count, nor does an update's verdict `ok`, an
/// atom that holds nothing.
fn source_used_after(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    entry: usize,
    step: usize,
    source: &SourcePath,
) -> bool {
    let LoweredBody::Clauses { entries, .. } = body;
    let (exempt, verdict) = match entries[entry].steps.get(step) {
        Some(LoweredStep::List { value, .. } | LoweredStep::Tuple { value, .. }) => (Some(*value), None),
        Some(LoweredStep::MapUpdate { value, ok, .. }) => (Some(*value), Some(*ok)),
        _ => (None, None),
    };
    let missed = update_miss_entry(body, entry, step);
    any_later_ownership_use(body, entry, step, missed, |value, role| match role {
        super::super::body::ValueRole::Semantic => {
            Some(value) != verdict && value_retains_source(body, origins, value, source, exempt)
        }
        super::super::body::ValueRole::Physical => origin_source_path(
            body,
            origins,
            &super::super::executable_facts::TransportOrigin::LocalValue(value),
        )
        .as_ref()
        .is_none_or(|identity| identity == source),
    })
}

/// The entry an update at `step` of `entry` falls to when a key is missing.
///
/// An update that misses writes nothing, so its base reaches that entry
/// untouched: the base's uses there never see a rewrite.
fn update_miss_entry(body: &LoweredBody, entry: usize, step: usize) -> Option<ControlEntryId> {
    let LoweredBody::Clauses { entries, .. } = body;
    let block = &entries[entry];
    let LoweredStep::MapUpdate { ok, .. } = block.steps.get(step)? else {
        return None;
    };
    let is_last_step = step + 1 == block.steps.len();
    match &block.tail {
        LoweredTail::Dispatch { inputs, dispatch, .. } if is_last_step && inputs.as_slice() == [*ok] => {
            dispatch.miss_entry
        }
        _ => None,
    }
}

/// Whether any use that can still happen after `step` of `entry` competes for
/// ownership.
///
/// Later means later in this entry, or anywhere in the entries it reaches: a
/// reached entry runs in full, so its first step is as "later" as its last.
/// Both questions are answered from the body's use tables, so the walk costs
/// one visit per reachable entry and one per use it offers, never a search
/// through the body's steps. The uses of `unclaimed`, an entry that runs only
/// when the step gave up its claim, are not counted; the entries it reaches are.
fn any_later_ownership_use(
    body: &LoweredBody,
    entry: usize,
    step: usize,
    unclaimed: Option<ControlEntryId>,
    mut competes: impl FnMut(ValueId, super::super::body::ValueRole) -> bool,
) -> bool {
    use super::super::body::ValueRole;
    let LoweredBody::Clauses { entries, tables, .. } = body;
    let mut pending = vec![(ControlEntryId::from_u32(entry as u32), step as u32 + 1)];
    let mut visited = HashSet::default();
    while let Some((block_id, start)) = pending.pop() {
        if !visited.insert(block_id) {
            continue;
        }
        let block = &entries[block_id.as_u32() as usize];
        pending.extend(child_entries(&block.tail).map(|child| (child, 0)));
        if unclaimed == Some(block_id) {
            continue;
        }
        if tables
            .entry_retentions_from(block_id, start)
            .any(|source| competes(source, ValueRole::Physical))
        {
            return true;
        }
        let mut used = ValueSet::for_values(body.value_count());
        used.extend(tables.entry_uses_from(block_id, start));
        if used.iter().any(|value| competes(value, ValueRole::Semantic)) {
            return true;
        }
    }
    false
}

fn value_is_new_owner_projection(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    value: ValueId,
    owner: ValueId,
) -> bool {
    value == owner
        || origins
            .get(&value)
            .is_some_and(|origin| origin_is_new_owner_projection(body, origins, origin, owner))
}

fn origin_is_new_owner_projection(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    origin: &super::super::executable_facts::TransportOrigin,
    owner: ValueId,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    match origin {
        TransportOrigin::LocalValue(value) | TransportOrigin::Projection { source: value, .. } => {
            value_is_new_owner_projection(body, origins, *value, owner)
        }
        TransportOrigin::OutcomeSubject {
            owner: dispatch,
            subject,
        } => match body.dispatch_subject_origin(*dispatch, *subject).0 {
            SubjectOriginRoot::Value(value) => value_is_new_owner_projection(body, origins, value, owner),
            SubjectOriginRoot::MailboxMessage(_) => false,
        },
        TransportOrigin::Join(alternatives) => {
            !alternatives.is_empty()
                && alternatives
                    .iter()
                    .all(|origin| origin_is_new_owner_projection(body, origins, origin, owner))
        }
        _ => false,
    }
}

fn value_retains_source(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    value: ValueId,
    source: &SourcePath,
    exempt: Option<ValueId>,
) -> bool {
    let mut visiting = ValueSet::for_values(body.value_count());
    value_may_retain_source(body, origins, value, source, exempt, &mut visiting)
}

fn value_may_retain_source(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    value: ValueId,
    source: &SourcePath,
    exempt: Option<ValueId>,
    visiting: &mut ValueSet,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    if exempt.is_some_and(|owner| value_is_new_owner_projection(body, origins, value, owner)) {
        return false;
    }
    if SubjectOriginRoot::Value(value) == source.0 || !visiting.mark(value) {
        return true;
    }
    if let Some((root, path)) = origin_source_path(body, origins, &TransportOrigin::LocalValue(value))
        && root == source.0
    {
        visiting.unmark(value);
        return source.1.starts_with(&path);
    }
    let retained = if let Some(origin) = origins.get(&value) {
        origin_may_retain_source(body, origins, origin, source, exempt, visiting)
    } else {
        match body.value_definition(value) {
            Some(
                LoweredStep::Const { .. }
                | LoweredStep::FunctionRef { .. }
                | LoweredStep::UnaryOp { .. }
                | LoweredStep::BinaryOp { .. }
                | LoweredStep::Bitstring { .. },
            ) => false,
            Some(step) => {
                let mut operands = Vec::new();
                step_used_values(step, |value| operands.push(value));
                if let LoweredStep::List {
                    retention: Some(retention),
                    ..
                } = step
                {
                    let identity = origin_source_path(body, origins, &TransportOrigin::LocalValue(retention.source));
                    if identity.as_ref().is_none_or(|identity| identity == source) {
                        visiting.unmark(value);
                        return true;
                    }
                }
                operands
                    .into_iter()
                    .any(|value| value_may_retain_source(body, origins, value, source, exempt, visiting))
            }
            None => true,
        }
    };
    visiting.unmark(value);
    retained
}

fn origin_may_retain_source(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    origin: &super::super::executable_facts::TransportOrigin,
    source: &SourcePath,
    exempt: Option<ValueId>,
    visiting: &mut ValueSet,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    if let Some((root, path)) = origin_source_path(body, origins, origin) {
        if Some(root) == exempt.map(SubjectOriginRoot::Value) {
            return false;
        }
        if root == source.0 {
            return source.1.starts_with(&path);
        }
    }
    match origin {
        TransportOrigin::LocalValue(value) | TransportOrigin::Projection { source: value, .. } => {
            value_may_retain_source(body, origins, *value, source, exempt, visiting)
        }
        TransportOrigin::OutcomeSubject { owner, subject } => {
            let (value, _) = body.dispatch_subject_origin(*owner, *subject);
            match value {
                SubjectOriginRoot::Value(value) => {
                    value_may_retain_source(body, origins, value, source, exempt, visiting)
                }
                SubjectOriginRoot::MailboxMessage(_) => false,
            }
        }
        TransportOrigin::Join(alternatives) => alternatives
            .iter()
            .any(|origin| origin_may_retain_source(body, origins, origin, source, exempt, visiting)),
        TransportOrigin::TupleValue(items) | TransportOrigin::OpenConstructor(items) => items
            .iter()
            .any(|value| value_may_retain_source(body, origins, *value, source, exempt, visiting)),
        TransportOrigin::CallableValue(producer) => producer
            .captures
            .iter()
            .any(|value| value_may_retain_source(body, origins, *value, source, exempt, visiting)),
        // Every producing call edge guards overlap with caller-retained values
        // before these independent roots enter a body. Unknown ingress without
        // a producing origin remains conservative in value_may_retain_source.
        TransportOrigin::ExecutableInput(_)
        | TransportOrigin::CallsiteReturn(_)
        | TransportOrigin::ClosureCallReturn { .. } => false,
    }
}

fn values_overlap(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    left: ValueId,
    right: ValueId,
) -> bool {
    values_overlap_inner(body, origins, left, right, None, &mut HashSet::default())
}

/// The deliverers of `value` when it is a join of several: each a local
/// value or the call that delivers it.
fn join_deliverers(
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    value: ValueId,
) -> Option<&[super::super::executable_facts::TransportOrigin]> {
    match origins.get(&value)? {
        super::super::executable_facts::TransportOrigin::Join(deliverers) => Some(deliverers),
        _ => None,
    }
}

/// The value a join receives from `deliverer`: the local value, or the result
/// of the delivering call.
fn delivered_value(body: &LoweredBody, deliverer: &super::super::executable_facts::TransportOrigin) -> Option<ValueId> {
    use super::super::executable_facts::TransportOrigin;
    match deliverer {
        TransportOrigin::LocalValue(value) => Some(*value),
        TransportOrigin::CallsiteReturn(callsite) | TransportOrigin::ClosureCallReturn { callsite, .. } => {
            match body.callsite_tail(*callsite)? {
                LoweredTail::DirectCall { value, .. } | LoweredTail::ClosureCall { value, .. } => Some(*value),
                _ => None,
            }
        }
        _ => None,
    }
}

fn values_overlap_inner(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    left: ValueId,
    right: ValueId,
    exempt: Option<ValueId>,
    visited: &mut HashSet<(ValueId, ValueId)>,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    if !visited.insert((left, right)) {
        return false;
    }
    if exempt.is_some_and(|owner| {
        value_is_new_owner_projection(body, origins, left, owner)
            || value_is_new_owner_projection(body, origins, right, owner)
    }) {
        return false;
    }
    if let Some(deliverers) = join_deliverers(origins, left) {
        return deliverers.iter().any(|deliverer| {
            delivered_value(body, deliverer)
                .is_none_or(|left| values_overlap_inner(body, origins, left, right, exempt, visited))
        });
    }
    if let Some(deliverers) = join_deliverers(origins, right) {
        return deliverers.iter().any(|deliverer| {
            delivered_value(body, deliverer)
                .is_none_or(|right| values_overlap_inner(body, origins, left, right, exempt, visited))
        });
    }
    let Some(left_path) = origin_source_path(body, origins, &TransportOrigin::LocalValue(left)) else {
        return true;
    };
    let Some(right_path) = origin_source_path(body, origins, &TransportOrigin::LocalValue(right)) else {
        return true;
    };
    value_retains_source(body, origins, left, &right_path, exempt)
        || value_retains_source(body, origins, right, &left_path, exempt)
        || construction_children(body, origins, left)
            .iter()
            .any(|&child| values_overlap_inner(body, origins, child, right, exempt, visited))
        || construction_children(body, origins, right)
            .iter()
            .any(|&child| values_overlap_inner(body, origins, left, child, exempt, visited))
}

fn construction_children<'a>(
    body: &'a LoweredBody,
    origins: &'a ValueMap<super::super::executable_facts::TransportOrigin>,
    value: ValueId,
) -> Cow<'a, [ValueId]> {
    use super::super::executable_facts::TransportOrigin;
    use crate::dispatch_matrix::ProjectionKind;
    let Some((value, path)) = origin_source_path(body, origins, &TransportOrigin::LocalValue(value)) else {
        return Cow::Borrowed(&[]);
    };
    let SubjectOriginRoot::Value(value) = value else {
        return Cow::Borrowed(&[]);
    };
    if path.is_empty() {
        match origins.get(&value) {
            Some(TransportOrigin::TupleValue(items)) => return Cow::Borrowed(items),
            Some(TransportOrigin::CallableValue(producer)) => return Cow::Borrowed(&producer.captures),
            _ => {}
        }
    }
    let owned = match body.value_definition(value) {
        Some(LoweredStep::List { items, tail, .. })
            if path.iter().all(|kind| matches!(kind, ProjectionKind::ListTail)) =>
        {
            items.iter().skip(path.len()).chain(tail).copied().collect()
        }
        Some(LoweredStep::Struct { fields, .. }) if path.is_empty() => fields.iter().map(|(_, value)| *value).collect(),
        Some(LoweredStep::Map { entries, .. }) if path.is_empty() => {
            entries.iter().flat_map(|(key, value)| [key.value, *value]).collect()
        }
        Some(LoweredStep::MapUpdate { base, entries, .. }) if path.is_empty() => std::iter::once(*base)
            .chain(entries.iter().flat_map(|(key, value)| [key.value, *value]))
            .collect(),
        _ => Vec::new(),
    };
    Cow::Owned(owned)
}

fn construct_call_ownership(
    body: &mut LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    index: &StorageRootIndex,
    compared: &Cell<u64>,
) {
    use crate::fz_ir::OwnershipMode;
    let LoweredBody::Clauses { entries, .. } = &*body;
    let entry_count = entries.len();
    for entry_index in 0..entry_count {
        let LoweredBody::Clauses { entries, .. } = &*body;
        let (args, dest) = match &entries[entry_index].tail {
            LoweredTail::DirectCall { args, dest, .. } | LoweredTail::ClosureCall { args, dest, .. } => (args, dest),
            _ => continue,
        };
        let peers = overlapping_peers(
            index,
            args,
            |arg| arg.value,
            |left, right| {
                compared.set(compared.get() + 1);
                values_overlap(body, origins, left, right)
            },
        );
        let modes = args
            .iter()
            .zip(peers)
            .map(|(arg, peers_overlap)| {
                let arg = arg.value;
                let retained_overlap = match dest {
                    ControlDestination::Deliver(target) => {
                        call_arg_overlaps_resume_captures(body, origins, index, compared, arg, *target)
                    }
                    _ => false,
                };
                if peers_overlap || retained_overlap {
                    OwnershipMode::Share
                } else {
                    OwnershipMode::Transfer
                }
            })
            .collect::<Vec<_>>();
        let LoweredBody::Clauses { entries, .. } = &mut *body;
        let args = match &mut entries[entry_index].tail {
            LoweredTail::DirectCall { args, .. } | LoweredTail::ClosureCall { args, .. } => args,
            _ => unreachable!(),
        };
        for (arg, mode) in args.iter_mut().zip(modes) {
            arg.ownership = mode;
        }
    }
}

/// For each of `items`, whether it overlaps another of them. Only items that
/// share a storage root can overlap, so each is set against the items its
/// roots lead to, and against every item when its provenance is open.
fn overlapping_peers<T>(
    index: &StorageRootIndex,
    items: &[T],
    value_of: impl Fn(&T) -> ValueId,
    mut overlaps: impl FnMut(ValueId, ValueId) -> bool,
) -> Vec<bool> {
    let mut positions: BTreeMap<ValueId, Vec<usize>> = BTreeMap::new();
    for (position, item) in items.iter().enumerate() {
        positions.entry(value_of(item)).or_default().push(position);
    }
    items
        .iter()
        .enumerate()
        .map(|(position, item)| {
            let item = value_of(item);
            let peers_of = |candidate: ValueId| positions.get(&candidate).into_iter().flatten().copied();
            let mut asked = HashSet::default();
            let mut ask =
                |peer: usize| position != peer && asked.insert(peer) && overlaps(item, value_of(&items[peer]));
            match index.sharing(item) {
                Some(candidates) => candidates.flat_map(peers_of).any(&mut ask),
                None => (0..items.len()).any(&mut ask),
            }
        })
        .collect()
}

/// Whether `arg` of a call that resumes in `target` can share storage with a
/// value `target` holds across the call. A value shares storage with `arg`
/// only when their roots meet, so only the holders `arg`'s roots lead to are
/// asked; an open `arg` is asked about every one.
fn call_arg_overlaps_resume_captures(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    index: &StorageRootIndex,
    compared: &Cell<u64>,
    arg: ValueId,
    target: ControlEntryId,
) -> bool {
    use super::super::executable_facts::TransportOrigin;
    let LoweredBody::Clauses { entries, .. } = body;
    let target = &entries[target.as_u32() as usize];
    let overlaps_capture = |capture: ValueId| {
        compared.set(compared.get() + 1);
        values_overlap(body, origins, arg, capture)
    };
    let retains_physical_capture = |capture: ValueId| {
        compared.set(compared.get() + 1);
        if let Some(deliverers) = join_deliverers(origins, capture) {
            return deliverers.iter().any(|deliverer| {
                delivered_value(body, deliverer)
                    .and_then(|value| origin_source_path(body, origins, &TransportOrigin::LocalValue(value)))
                    .is_none_or(|source| value_retains_source(body, origins, arg, &source, None))
            });
        }
        let Some(source) = origin_source_path(body, origins, &TransportOrigin::LocalValue(capture)) else {
            return true;
        };
        value_retains_source(body, origins, arg, &source, None)
    };
    match index.sharing(arg) {
        Some(candidates) => candidates.collect::<HashSet<_>>().into_iter().any(|candidate| {
            (target
                .captures
                .binary_search_by_key(&candidate.as_u32(), |c| c.value().as_u32())
                .is_ok()
                && overlaps_capture(candidate))
                || (target.physical_captures.binary_search(&candidate).is_ok() && retains_physical_capture(candidate))
        }),
        None => {
            target.captures.iter().any(|capture| overlaps_capture(capture.value()))
                || target
                    .physical_captures
                    .iter()
                    .any(|capture| retains_physical_capture(*capture))
        }
    }
}

fn construct_tuple_ownership(
    body: &mut LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    index: &StorageRootIndex,
    scanned: &Cell<u64>,
    compared: &Cell<u64>,
) {
    use crate::fz_ir::OwnershipMode;
    let LoweredBody::Clauses { entries, .. } = &*body;
    let tuples = scan_steps(entries, scanned)
        .filter_map(|(entry, step, instruction)| {
            matches!(instruction, LoweredStep::Tuple { .. }).then_some((entry, step))
        })
        .collect::<Vec<_>>();
    let mut reached = (usize::MAX, HashSet::default());
    for (entry, step) in tuples {
        let LoweredBody::Clauses { entries, .. } = &*body;
        let LoweredStep::Tuple { value: result, items } = &entries[entry].steps[step] else {
            unreachable!()
        };
        if reached.0 != entry {
            reached = (entry, entries_reached_from(body, entry));
        }
        let later = LaterUses::after(entry, step, &reached.1);
        let peers = overlapping_peers(
            index,
            items,
            |item| item.value,
            |left, right| {
                compared.set(compared.get() + 1);
                values_overlap(body, origins, left, right)
            },
        );
        let modes = items
            .iter()
            .zip(peers)
            .map(|(item, peers_overlap)| {
                let shares = peers_overlap
                    || tuple_item_has_old_owner(body, origins, index, &later, *result, item.value, compared);
                if shares {
                    OwnershipMode::Share
                } else {
                    OwnershipMode::Transfer
                }
            })
            .collect::<Vec<_>>();
        let LoweredBody::Clauses { entries, .. } = &mut *body;
        let LoweredStep::Tuple { items, .. } = &mut entries[entry].steps[step] else {
            unreachable!()
        };
        for (item, mode) in items.iter_mut().zip(modes) {
            item.mode = mode;
        }
    }
}

/// Whether a use after the step `later` follows can still reach the storage
/// the tuple `result` would hand over with `item`. An item with a bounded
/// footprint is set only against the later uses that share one of its roots; an
/// open item is set against every later use.
fn tuple_item_has_old_owner(
    body: &LoweredBody,
    origins: &ValueMap<super::super::executable_facts::TransportOrigin>,
    index: &StorageRootIndex,
    later: &LaterUses<'_>,
    result: ValueId,
    item: ValueId,
    compared: &Cell<u64>,
) -> bool {
    use super::super::body::ValueRole;
    let overlaps = |value: ValueId| {
        compared.set(compared.get() + 1);
        values_overlap_inner(body, origins, value, item, Some(result), &mut HashSet::default())
    };
    let retains = |value: ValueId| {
        origin_source_path(
            body,
            origins,
            &super::super::executable_facts::TransportOrigin::LocalValue(value),
        )
        .is_none_or(|source| value_retains_source(body, origins, item, &source, Some(result)))
    };
    let Some(competitors) = index.competitors_after(item, later) else {
        return any_later_ownership_use(body, later.entry(), later.step(), None, |value, role| match role {
            ValueRole::Semantic => overlaps(value),
            ValueRole::Physical => retains(value),
        });
    };
    later.retained_sources(body).any(retains) || competitors.into_iter().any(overlaps)
}

/// An outcome edge carries only what its target reads. A binding nothing in
/// the arm reads (`_x`, or a name only a guard reads, which the dispatch plan
/// reads from its subject itself) is dropped from the edge and from the
/// target's parameters, so it is neither extracted nor handed over. A receive
/// would otherwise box it into the park record's out-slot.
///
/// A function clause is an arm of the function's entry plan, and its
/// arguments are pruned the same way. Its parameters, the function's inputs,
/// are its calling convention and belong to no edge.
fn drop_unread_outcome_arguments(body: &mut LoweredBody) {
    use super::super::body::ValueRole;
    let LoweredBody::Clauses {
        clauses,
        entries,
        tables,
        ..
    } = body;
    let unread_in = |entries: &[LoweredEntry], target: ControlEntryId, arguments: &[OutcomeArgument]| {
        let read = values_read_from(entries, tables, target);
        arguments
            .iter()
            .filter(|argument| argument.role == ValueRole::Semantic && !read.contains(&argument.parameter))
            .map(|argument| argument.parameter)
            .collect::<HashSet<_>>()
    };
    let mut unread = Vec::new();
    for (owner, entry) in entries.iter().enumerate() {
        for (index, edge) in entry.tail.outcome_edges().enumerate() {
            unread.extend(
                unread_in(entries, edge.target, &edge.arguments)
                    .into_iter()
                    .map(|parameter| (owner, index, parameter)),
            );
        }
    }
    let unread_by_clause = clauses
        .iter()
        .map(|clause| unread_in(entries, clause.entry, &clause.arguments))
        .collect::<Vec<_>>();
    for (owner, index, parameter) in unread {
        let edge = entries[owner]
            .tail
            .outcome_edges_mut()
            .nth(index)
            .expect("an edge that was unread is still there");
        let target = edge.target.as_u32() as usize;
        edge.arguments = std::mem::take(&mut edge.arguments)
            .into_iter()
            .filter(|argument| argument.parameter != parameter)
            .collect();
        entries[target].params.retain(|param| *param != parameter);
    }
    for (clause, unread) in clauses.iter_mut().zip(unread_by_clause) {
        clause.arguments = std::mem::take(&mut clause.arguments)
            .into_iter()
            .filter(|argument| !unread.contains(&argument.parameter))
            .collect();
        entries[clause.entry.as_u32() as usize]
            .params
            .retain(|param| !unread.contains(param));
    }
}

/// The values read by `entry` or by any entry it can reach.
fn values_read_from(
    entries: &[LoweredEntry],
    tables: &super::super::body::BodyTables,
    entry: ControlEntryId,
) -> HashSet<ValueId> {
    let mut read = HashSet::default();
    let mut visited = HashSet::default();
    let mut pending = vec![entry];
    while let Some(entry) = pending.pop() {
        if !visited.insert(entry) {
            continue;
        }
        read.extend(tables.entry_uses_from(entry, 0));
        pending.extend(child_entries(&entries[entry.as_u32() as usize].tail));
    }
    read
}

pub(super) fn child_entries(tail: &LoweredTail) -> impl Iterator<Item = ControlEntryId> + '_ {
    let beside_the_outcomes = match tail {
        LoweredTail::Value { dest, .. }
        | LoweredTail::DirectCall { dest, .. }
        | LoweredTail::ClosureCall { dest, .. } => match dest {
            ControlDestination::Return => [None, None],
            ControlDestination::Deliver(entry) => [Some(*entry), None],
        },
        LoweredTail::Dispatch { dispatch, .. } => [dispatch.miss_entry, None],
        LoweredTail::Receive(receive) => [receive.after.as_ref().map(|after| after.entry), None],
        LoweredTail::Try { body, handler, .. } => [Some(*body), Some(*handler)],
        LoweredTail::Unreachable => [None, None],
    };
    tail.outcome_edges()
        .map(|edge| edge.target)
        .chain(beside_the_outcomes.into_iter().flatten())
}

/// The context of the names a construction's check gives its segments'
/// values: a compiler-minted context, so no name the program wrote meets one.
const CONSTRUCTION_CHECK_CONTEXT: &str = "fz_construction_check";

/// The name a construction's check gives the value of its segment `index`.
fn segment_value(index: usize) -> Var {
    Var {
        name: "segment".to_string(),
        context: crate::ast::VarContext::minted(CONSTRUCTION_CHECK_CONTEXT, index as i64),
    }
}

/// The name a construction's check gives the value of segment `index`'s size
/// when the program writes the size as an expression.
fn segment_size(index: usize) -> Var {
    Var {
        name: "size".to_string(),
        context: crate::ast::VarContext::minted(CONSTRUCTION_CHECK_CONTEXT, index as i64),
    }
}

/// The values `steps` built `value` from as a tuple literal, each with the
/// values it was built from in turn; empty when `steps` did not build `value`
/// as a tuple.
fn built_items(steps: &[ExprStep], value: ValueId) -> Box<[BuiltItem]> {
    let items = steps.iter().rev().find_map(|step| match step {
        ExprStep::Tuple { value: built, items } if *built == value => Some(items),
        _ => None,
    });
    items
        .into_iter()
        .flatten()
        .map(|&item| BuiltItem {
            value: item,
            items: built_items(steps, item),
        })
        .collect()
}

fn match_rows(clauses: &[MatchClause]) -> Vec<PatternRow<super::super::types::Ty>> {
    clauses
        .iter()
        .enumerate()
        .map(|(index, clause)| PatternRow {
            patterns: vec![clause.pattern.clone()],
            preconditions: Vec::new(),
            guard: clause.guard.clone(),
            target: RowTarget::Body(index as PatternBodyId),
        })
        .collect()
}

fn emit_local_dispatch_error(
    tel: &impl crate::telemetry::Telemetry,
    label: &str,
    span: Span,
    error: PatternDispatchError,
) -> FatalError {
    match error {
        PatternDispatchError::SourcePattern(SourcePatternError::UnsupportedGuardExpr) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} guards must be dispatch-pure"),
                span,
            ),
        ),
        PatternDispatchError::SourcePattern(SourcePatternError::UnknownPinned(name))
        | PatternDispatchError::SourcePattern(SourcePatternError::UnknownGuardVar(name)) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNBOUND,
                format!("compiler2 {label} guard references unknown name `{name}`"),
                span,
            ),
        ),
        PatternDispatchError::SourcePattern(SourcePatternError::UnsupportedMapKey) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} patterns require a map key to be a literal or a pinned variable"),
                span,
            ),
        ),
        PatternDispatchError::SourcePattern(SourcePatternError::DispatchMatrix(message)) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} dispatch could not be planned: {message}"),
                span,
            ),
        ),
        // Local rows are matched inside a live scope, so their pins are carried
        // to `lower_dispatch_bindings` and resolved by name there; the producer
        // never refuses one here.
        PatternDispatchError::SourcePattern(
            SourcePatternError::UnknownSubject(_)
            | SourcePatternError::UnresolvedStruct(_)
            | SourcePatternError::UnresolvedType
            | SourcePatternError::RowPatternArity { .. }
            | SourcePatternError::NonMonotonicBodyId { .. }
            | SourcePatternError::UndefinedPins(_)
            | SourcePatternError::GuardExternClass { .. },
        ) => {
            panic!("compiler2 built an invalid local dispatch row set: {error:?}")
        }
        PatternDispatchError::SourcePattern(SourcePatternError::GuardCallCycle(name, arity)) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} guard helper cycle detected through `{name}/{arity}`"),
                span,
            ),
        ),
        PatternDispatchError::MatrixBuild(error) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} dispatch matrix is invalid: {error:?}"),
                span,
            ),
        ),
        PatternDispatchError::Compile(error) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 {label} dispatch could not be compiled: {error:?}"),
                span,
            ),
        ),
    }
}

fn expr_name(expr: &Expr) -> &'static str {
    match expr {
        Expr::Int(_) => "Int",
        Expr::Float(_) => "Float",
        Expr::Binary(_) => "Binary",
        Expr::Atom(_) => "Atom",
        Expr::Bool(_) => "Bool",
        Expr::Nil => "Nil",
        Expr::Var(_) => "Var",
        Expr::FnRef { .. } => "FnRef",
        Expr::Alias(_) => "Alias",
        Expr::Capture(_) => "Capture",
        Expr::CaptureArg(_) => "CaptureArg",
        Expr::List(_, _) => "List",
        Expr::Tuple(_) => "Tuple",
        Expr::Bitstring(_) => "Bitstring",
        Expr::Map(_) => "Map",
        Expr::MapUpdate(_, _) => "MapUpdate",
        Expr::Struct { .. } => "Struct",
        Expr::Field(_, _) => "Field",
        Expr::Index(_, _) => "Index",
        Expr::Call(_, _) => "Call",
        Expr::ClosureCall(_, _) => "ClosureCall",
        Expr::Ascribe(_, _) => "Ascribe",
        Expr::BinOp(_, _, _) => "BinOp",
        Expr::UnOp(_, _) => "UnOp",
        Expr::If(_, _, _) => "If",
        Expr::Case(_, _) => "Case",
        Expr::Cond(_) => "Cond",
        Expr::With(_, _, _) => "With",
        Expr::Receive { .. } => "Receive",
        Expr::Try { .. } => "Try",
        Expr::Match(_, _) => "Match",
        Expr::Block(_) => "Block",
        Expr::Lambda { .. } => "Lambda",
        Expr::Quote(..) => "Quote",
        Expr::Unquote(_) => "Unquote",
    }
}

/// A function of a library module that a miss arm calls, named by its
/// module's atom.
struct LibraryFunction {
    module_atom: &'static str,
    function: &'static str,
}

/// `Map.update_failure/2`.
const UPDATE_FAILURE: LibraryFunction = LibraryFunction {
    module_atom: "Elixir.Map",
    function: "update_failure",
};

/// `Access.get/3`.
const ACCESS_GET: LibraryFunction = LibraryFunction {
    module_atom: "Elixir.Access",
    function: "get",
};

/// The name of the variable a map update or field read is written over, when
/// it is written over one.
fn written_base(base: &Spanned<Expr>) -> Option<String> {
    match &base.node {
        Expr::Var(var) => Some(var.name.clone()),
        _ => None,
    }
}

fn single_arm(block: ExprBlock) -> ExprOutcome {
    ExprOutcome {
        arguments: Box::default(),
        block,
    }
}

fn shared_arg(value: ValueId) -> CallArg {
    CallArg {
        value,
        span: crate::source::Span::DUMMY,
        ascription: None,
        ownership: crate::fz_ir::OwnershipMode::Share,
    }
}

/// The module expression and function name of a call on a module value:
/// `m.f(a)`, where `m` is any expression that is not a module name.
fn module_value_callee(target: &Spanned<Expr>) -> Option<(&Spanned<Expr>, &str)> {
    let Expr::Field(module, function) = &target.node else {
        return None;
    };
    Some((module, function))
}

fn direct_callee(expr: &Spanned<Expr>, arity: usize, env: &HashMap<Var, ValueId>) -> Option<CallableName> {
    if matches!(expr.node, Expr::Var(_)) {
        return CallableName::for_call(&expr.node, arity);
    }
    let mut current = &expr.node;
    loop {
        match current {
            Expr::Var(name) => {
                if env.contains_key(name) {
                    return None;
                }
                break;
            }
            Expr::Alias(_) => break,
            Expr::Atom(atom) if fz_runtime::module_name::is_alias_namespace_atom(atom) => break,
            Expr::Field(target, _) => {
                current = &target.node;
            }
            _ => return None,
        }
    }
    CallableName::for_call(&expr.node, arity)
}

fn direct_operator_name(op: crate::ast::BinOp) -> Option<&'static str> {
    match op {
        crate::ast::BinOp::Add
        | crate::ast::BinOp::Sub
        | crate::ast::BinOp::Mul
        | crate::ast::BinOp::Div
        | crate::ast::BinOp::Rem => op.arithmetic_function(),
        crate::ast::BinOp::Eq => Some("=="),
        crate::ast::BinOp::Neq => Some("!="),
        crate::ast::BinOp::Lt => Some("<"),
        crate::ast::BinOp::LtEq => Some("<="),
        crate::ast::BinOp::Gt => Some(">"),
        crate::ast::BinOp::GtEq => Some(">="),
        crate::ast::BinOp::And
        | crate::ast::BinOp::Or
        | crate::ast::BinOp::Cons
        | crate::ast::BinOp::ListConcat
        | crate::ast::BinOp::ListSubtract
        | crate::ast::BinOp::BinConcat
        | crate::ast::BinOp::Range
        | crate::ast::BinOp::RangeStep
        | crate::ast::BinOp::In
        | crate::ast::BinOp::NotIn => None,
    }
}

/// The compile-time constant of a literal expression, for positions where
/// the lowering records values alongside their known constants (map keys).
fn expr_literal(expr: &Expr) -> Option<GroundValue> {
    match expr {
        Expr::Int(value) => Some(GroundValue::Int(*value)),
        Expr::Float(value) => Some(GroundValue::from_f64(*value)),
        Expr::Binary(value) => Some(GroundValue::Binary(value.clone())),
        Expr::Atom(value) => Some(GroundValue::Atom(value.clone())),
        Expr::Bool(value) => Some(GroundValue::Bool(*value)),
        Expr::Nil => Some(GroundValue::Nil),
        _ => None,
    }
}
