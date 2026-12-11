//! Compiler2's artifact-side program projections.
//!
//! `BackendProgram` is the interpreter-ready handoff for one root: a pulled
//! executable inventory with settled clause-entry dispatch, direct executable
//! references, callable-boundary obligations, and concrete extern wire classes
//! attached to structured function bodies. Native codegen needs one more
//! Compiler2-owned projection above that: `NativeProgram`, a codegen-ready
//! CPS/native handoff that carries only backend-consumption facts and never
//! rebuilds `ModulePlan`, `PlannedProgram`, or `AbiFacts`.

use crate::compiler2::ValueMap;
use crate::fast_hash::{HashMap, HashSet, IndexMap};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use crate::ast::{BinOp, UnOp};
use crate::dispatch_matrix::OutcomeId;
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::fz_ir::{
    Block as IrBlock, CalleeCheck, CallsiteId as IrCallsiteId, CallsiteIdent, Cont as IrCont, ExternMarshalSite,
    ExternTy, ExternalCallEdge, FnId, FnIr as IrFn, Module as IrModule, Prim as IrPrim, ReceiveAfter as IrReceiveAfter,
    ReceiveClause as IrReceiveClause, Stmt as IrStmt, Term as IrTerm, Var,
};
use crate::literal_term::LiteralTerm;
use crate::runtime_type_predicate::CallableShape;
use crate::source::Span;
use fz_runtime::process::AtomName;

use super::body::{
    CallSiteId, ControlDestination, ControlDispatch, ControlEntryId, DispatchBindings, LoweredBitField, LoweredBody,
    LoweredExtern, OutcomeEdge, ReceiveAfter, ValueId,
};
use super::identity::{ExecutableKey, FieldRecipe, FunctionId};
use super::semantic::{ExecutableRuntimeDemand, UndefinedFunction};
use super::transport::{
    BoundaryId, CallableConstructionOwner, CallableId, ExecutableSymbol, LaneId, ShapeDescr, ShapeId, TransportCarrier,
    TransportLayout, TransportPosition,
};
use super::types::Ty;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallTarget<T> {
    Local(T),
    ProviderBoundary(FunctionId),
    /// No function: the call raises, showing the module value it was made on.
    Undefined(std::rc::Rc<UndefinedFunction>),
}

impl<T> CallTarget<T> {
    pub fn local(&self) -> Option<&T> {
        match self {
            Self::Local(value) => Some(value),
            Self::ProviderBoundary(_) | Self::Undefined(_) => None,
        }
    }
}

impl<T: Copy> CallTarget<T> {
    pub fn copied_local(&self) -> Option<T> {
        self.local().copied()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendConstructionWrapper {
    pub identity: TransportPosition,
    pub denotation: fz_runtime::any_value::ClosureDenotationId,
    pub source_origin: std::sync::Arc<fz_runtime::function_denotation::FunctionDenotation>,
    pub callable: CallableId,
    pub captures: Box<[BackendConstructionCapture]>,
    pub call_arity: usize,
    pub return_form: BackendCallableReturn,
    pub members: Box<[BackendConstructionMemberAdapter]>,
    pub(crate) selection: Option<Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<Ty>>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BackendCallableReturn {
    Diverges,
    Absent,
    Stored,
}

impl BackendCallableReturn {
    /// The lanes the boxed apply seam hands back, or `None` when it never
    /// hands anything back at all. This is the whole public convention: a
    /// caller past the seam reads exactly these, whatever its own members
    /// return behind it.
    ///
    /// A seam that returns no lanes and a seam that never returns are
    /// different facts, so they get different answers: an empty slice is a
    /// call that completes and delivers nothing, `None` is a call that does
    /// not come back.
    pub fn return_reprs(self) -> Option<Box<[AbiValueRepr]>> {
        match self {
            Self::Diverges => None,
            Self::Absent => Some(Box::default()),
            Self::Stored => Some(Box::new([AbiValueRepr::Stored])),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendConstructionMemberAdapter {
    pub boundary: BoundaryId,
    pub surface_inputs: Box<[Ty]>,
    pub surface_arg_shapes: Box<[ShapeId]>,
    pub target: ExecutableKey,
    pub capture_semantic_inputs: Box<[usize]>,
    pub surface_semantic_inputs: Box<[usize]>,
    pub target_inputs: Box<[BackendSemanticInputLayout]>,
    pub target_return: BackendReturnLayout,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendSemanticInputLayout {
    pub semantic_index: usize,
    pub layout: BackendValueLayout,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BackendValueLayout {
    pub structural: ShapeId,
    pub carrier: TransportCarrier,
    pub tys: Box<[Ty]>,
    pub reprs: Box<[AbiValueRepr]>,
}

impl BackendValueLayout {
    /// ABI width only: a zero-capture callable or a recursive tuple can
    /// publish no lanes while retaining a semantic value.
    pub fn publishes_no_lanes(&self) -> bool {
        self.reprs.is_empty()
    }
}

/// An executable's own return: its layout, and whether the executable never
/// returns. A payload or resume endpoint is a plain `BackendValueLayout`: those
/// flows exist only because their callee returned, so divergence is a fact of
/// the executable's return alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendReturnLayout {
    pub layout: BackendValueLayout,
    pub diverges: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendConstructionCapture {
    /// The source capture annotation, independent of its physical layout.
    pub ty: Ty,
    pub layout: BackendValueLayout,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbiExecutableTransport {
    pub executable: ExecutableSymbol,
    pub position_layouts: TransportLayouts,
    pub input_positions: Vec<TransportPosition>,
    pub return_position: TransportPosition,
    pub resume_positions: Vec<TransportPosition>,
    pub return_payload_positions: Vec<TransportPosition>,
    pub value_positions: Vec<TransportPosition>,
}

/// The settled layout of every transport position of one executable.
///
/// Positions are unique and iterate in the order they were collected, which is
/// semantic position order. A layout is found by its position without
/// visiting any other position.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TransportLayouts(IndexMap<TransportPosition, TransportLayout>);

impl TransportLayouts {
    pub fn layout_at(&self, position: &TransportPosition) -> Option<TransportLayout> {
        self.0.get(position).copied()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&TransportPosition, TransportLayout)> {
        self.0.iter().map(|(position, layout)| (position, *layout))
    }

    pub fn positions(&self) -> impl Iterator<Item = &TransportPosition> {
        self.0.keys()
    }
}

impl FromIterator<(TransportPosition, TransportLayout)> for TransportLayouts {
    fn from_iter<I: IntoIterator<Item = (TransportPosition, TransportLayout)>>(entries: I) -> Self {
        let mut layouts = IndexMap::default();
        for (position, layout) in entries {
            let previous = layouts.insert(position, layout);
            assert!(
                previous.is_none(),
                "one transport position must have one settled layout"
            );
        }
        Self(layouts)
    }
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq)]
pub struct MaterializedExecutable {
    pub entry_dispatch: Option<ExecutableDispatch>,
    pub return_ty: Ty,
    pub runtime_demand: Rc<ExecutableRuntimeDemand>,
    pub position_layouts: TransportLayouts,
    pub original_entry_ids: Vec<ControlEntryId>,
    pub value_types: ValueMap<Ty>,
    pub effects: EffectSummary,
    /// Struct schemas this pruned executable can construct, test, or name in
    /// its type surface, kept as typed compiler identities until root packaging.
    pub(crate) struct_modules: Box<[fz_runtime::module_name::ModuleName]>,
    pub body: LoweredBody,
    /// The wire ABI this executable's function resolved on its contract,
    /// once it names an extern. `None` for an ordinary function, whose
    /// `body` above carries its clauses instead.
    pub extern_wire: Option<LoweredExtern>,
    pub call_edges: HashMap<CallSiteId, MaterializedCallEdge>,
}

impl MaterializedExecutable {
    /// The id transport positions use for the body's entry `entry`: the id it
    /// had before unreachable entries were pruned and the rest renumbered.
    pub fn original_entry_id(&self, entry: ControlEntryId) -> ControlEntryId {
        self.original_entry_ids
            .get(entry.as_u32() as usize)
            .copied()
            .unwrap_or(entry)
    }
}

/// One callsite's materialized edge, and what kind of callsite it is.
///
/// A named callsite and a closure callsite are not the same call: only the
/// second one has a form to decide, so only the second one carries one. The
/// kind is the variant rather than an optional field, which is what keeps a
/// named call from ever being asked for a form it cannot have.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MaterializedCallEdge {
    /// A callsite whose callee the source names.
    Named {
        target: CallEdge<ExecutableKey>,
        return_ty: Ty,
    },
    /// A callsite that calls a VALUE, together with the form
    /// `closure_call_form` decided that call takes.
    Closure {
        form: ClosureCallEdge,
        target: CallEdge<ExecutableKey>,
        return_ty: Ty,
    },
}

impl MaterializedCallEdge {
    pub fn target(&self) -> &CallEdge<ExecutableKey> {
        match self {
            Self::Named { target, .. } | Self::Closure { target, .. } => target,
        }
    }

    pub fn return_ty(&self) -> Ty {
        match self {
            Self::Named { return_ty, .. } | Self::Closure { return_ty, .. } => *return_ty,
        }
    }
}

/// How one closure callsite's call is made: the whole answer, in three states.
///
/// A caller that holds the target's capture inputs calls that target directly
/// and hands it those captures. A caller holding one public word calls through
/// the boxed apply seam, which is the only thing that can open the word. A
/// callee that is neither reaches nothing, so the call never happens.
///
/// `closure_call_form` mints this beside the call edge, and every consumer --
/// the boxed-apply contract, native lowering and the backend interpreter --
/// reads it rather than asking the layout again.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosureCallEdge {
    Direct {
        target: ExecutableKey,
        /// How many of the target's inputs are captures the caller supplies,
        /// which is also where the surface arguments begin.
        capture_count: usize,
    },
    /// Through the callee value's own boundary, after the tests `check` names.
    Seam { check: CalleeCheck },
    /// A call that reaches nothing: the callee publishes no word to call.
    Dead,
}

impl ClosureCallEdge {
    /// What the call tests before it enters the callee. A direct call enters
    /// the one function it names and a dead call enters nothing, so neither
    /// tests anything.
    pub fn callee_check(&self) -> CalleeCheck {
        match self {
            Self::Seam { check } => *check,
            Self::Direct { .. } | Self::Dead => CalleeCheck::Proven,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallEdge<T, F = CallReturnFlow> {
    Direct(DirectCallEdge<T, F>),
    Dispatch(Box<DispatchCallEdge<T, F>>),
    /// A closure-call site whose positioned callee transport has a public
    /// `ValueRef` carrier. Invocation runs through the callee's runtime identity
    /// even when semantic resolution has one exact target; target cardinality
    /// does not redefine the transported physical representation.
    /// Explicit and settled — distinct from a callsite whose summary fact
    /// has not been computed yet (which stays `Ok(None)` at materialization).
    Indirect(F),
}

/// A call's answer to whether control comes back to the caller.
pub trait ReturnFlow {
    fn is_no_return(&self) -> bool;
}

impl ReturnFlow for CallReturnFlow {
    fn is_no_return(&self) -> bool {
        matches!(self, Self::NoReturn { .. })
    }
}

impl ReturnFlow for BackendReturnFlow {
    fn is_no_return(&self) -> bool {
        matches!(self, Self::NoReturn)
    }
}

impl<T, F: ReturnFlow> CallEdge<T, F> {
    /// Whether no target of the edge returns to the caller.
    pub fn never_returns(&self) -> bool {
        match self {
            Self::Direct(edge) => edge.return_flow.is_no_return(),
            Self::Dispatch(edge) => edge.arms.iter().all(|arm| arm.return_flow.is_no_return()),
            Self::Indirect(flow) => flow.is_no_return(),
        }
    }
}

impl<T, F> CallEdge<T, F> {
    /// Every local callee the edge can reach: the direct target, or all
    /// dispatch arms. Product formulas use this one projection to name their
    /// exact callee dependencies.
    pub fn local_callees(&self) -> Vec<&T> {
        self.callees().filter_map(CallTarget::local).collect()
    }

    /// Every callee of the edge when each is a local executable; `None` when
    /// the edge reaches nothing, or any target that is not one.
    pub fn only_local_callees(&self) -> Option<Vec<&T>> {
        let local = self.local_callees();
        (!local.is_empty() && local.len() == self.callees().count()).then_some(local)
    }

    /// Every target the edge can reach: the direct target, or all dispatch
    /// arms. A closure edge names none.
    pub fn callees(&self) -> impl Iterator<Item = &CallTarget<T>> {
        let (direct, arms) = match self {
            Self::Direct(direct) => (Some(&direct.callee), &[][..]),
            Self::Dispatch(dispatch) => (None, dispatch.arms.as_slice()),
            Self::Indirect(_) => (None, &[][..]),
        };
        direct.into_iter().chain(arms.iter().map(|arm| &arm.callee))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectCallEdge<T, F = CallReturnFlow> {
    pub callee: CallTarget<T>,
    pub return_flow: F,
    pub extern_marshals: Option<Vec<ExternTy>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchCallEdge<T, F = CallReturnFlow> {
    pub(crate) plan: Rc<PatternDispatchPlan<Ty>>,
    /// One artifact target slot per dense, plan-owned outcome.
    pub arms: Vec<DispatchCallArm<T, F>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchCallArm<T, F = CallReturnFlow> {
    pub callee: CallTarget<T>,
    pub return_flow: F,
    pub extern_marshals: Option<Vec<ExternTy>>,
}

impl<T, F> DispatchCallEdge<T, F> {
    pub(crate) fn new(plan: Rc<PatternDispatchPlan<Ty>>, arms: Vec<DispatchCallArm<T, F>>) -> Self {
        assert_eq!(
            arms.len(),
            plan.outcomes.len(),
            "a callsite dispatch owns one target slot per plan outcome"
        );
        Self { plan, arms }
    }

    pub(crate) fn arm(&self, outcome: OutcomeId) -> Option<&DispatchCallArm<T, F>> {
        self.arms.get(outcome.0 as usize)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallReturnFlow {
    NoReturn {
        local_source: Option<TransportPosition>,
    },
    Tail {
        source: TransportPosition,
        payload: TransportPosition,
        caller_return: TransportPosition,
    },
    Continue {
        source: TransportPosition,
        payload: TransportPosition,
        caller_return: TransportPosition,
    },
    Deliver {
        source: TransportPosition,
        resume: TransportPosition,
        entry: ControlEntryId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendReturnFlow {
    NoReturn,
    Tail,
    Continue {
        source: Box<BackendValueLayout>,
    },
    Deliver {
        source: Box<BackendValueLayout>,
        entry: ControlEntryId,
    },
}

pub use super::backend_program::BackendProgram;

#[cfg_attr(test, derive(Clone))]
#[derive(Debug)]
pub(crate) struct NativeProgram {
    /// The CPS/native entry body the shared JIT/AOT pipeline should start at.
    pub entry: FnId,
    /// Compiler2-owned CPS/native module handed to shared codegen. This
    /// replaces the old prepared `Module` input for Compiler2-native runs.
    pub module: IrModule,
    /// Every semantic executable in the closed backend program and the
    /// physical CPS/native entry that implements it. Several semantic keys may
    /// share one entry when their closed native graphs are equivalent.
    pub executable_entries: Vec<NativeExecutableEntry>,
    /// Per-body native facts that replace old planner-owned side tables such
    /// as `ModulePlan.effective_returns`, `SpecPlan.vars`, and continuation
    /// classification.
    pub bodies: Vec<NativeBody>,
    /// Closed callable-boundary inventory plus callable identity bodies. This
    /// replaces the old planner-side callable-entry lookup surface.
    pub callable_boundaries: Vec<NativeCallableBoundary>,
}

impl PartialEq for NativeProgram {
    fn eq(&self, other: &Self) -> bool {
        native_programs_equal(self, other)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct NativeExecutableEntry {
    pub key: ExecutableKey,
    pub fn_id: FnId,
}

impl NativeProgram {
    #[cfg(test)]
    pub(crate) fn executable_fn(&self, key: &ExecutableKey) -> Option<FnId> {
        self.executable_entries
            .iter()
            .find(|entry| &entry.key == key)
            .map(|entry| entry.fn_id)
    }

    #[cfg(test)]
    pub(crate) fn native_graph_fn_ids(&self, key: &ExecutableKey) -> HashSet<FnId> {
        let Some(index) = self.executable_entries.iter().position(|entry| &entry.key == key) else {
            return HashSet::default();
        };
        NativeGraphIndex::new(self).graphs[index]
            .bodies
            .values()
            .copied()
            .collect()
    }

    /// Compare the closed native graph owned by two semantic executables.
    ///
    /// The executable body and every clause/continuation it owns are compared
    /// structurally. Only the graph's own `FnId`s, diagnostic names, and
    /// same-span callsite allocation identities are alpha-renamed. Direct
    /// targets, construction words, ABI facts, effects, capture layouts, and
    /// every codegen-relevant value type remain exact comparands.
    #[cfg(test)]
    pub(crate) fn native_cps_graphs_equivalent(&self, left: &ExecutableKey, right: &ExecutableKey) -> bool {
        let Some(left) = self.executable_entries.iter().position(|entry| &entry.key == left) else {
            return false;
        };
        let Some(right) = self.executable_entries.iter().position(|entry| &entry.key == right) else {
            return false;
        };
        NativeGraphIndex::new(self)
            .mapping(left, right, &mut NativeGraphSharingWork::default())
            .is_some()
    }

    pub(crate) fn deduplicate_equivalent_sibling_graphs(&mut self) -> NativeGraphSharingWork {
        let groups = self.sibling_entry_groups();
        if groups.is_empty() {
            return NativeGraphSharingWork::default();
        }
        let mut work = NativeGraphSharingWork::default();
        while self.deduplicate_equivalent_sibling_graphs_once(&groups, &mut work) {}
        work
    }

    fn sibling_entry_groups(&self) -> Vec<Vec<usize>> {
        let mut groups = BTreeMap::<FunctionId, Vec<usize>>::new();
        for (index, entry) in self.executable_entries.iter().enumerate() {
            groups.entry(entry.key.activation.function).or_default().push(index);
        }
        groups.into_values().filter(|group| group.len() > 1).collect()
    }

    fn deduplicate_equivalent_sibling_graphs_once(
        &mut self,
        groups: &[Vec<usize>],
        work: &mut NativeGraphSharingWork,
    ) -> bool {
        let replacements = {
            let graphs = NativeGraphIndex::new(self);
            #[cfg(test)]
            {
                work.passes += 1;
                work.indexed_bodies += self.bodies.len();
                work.owned_graph_bodies += graphs.graphs.iter().map(|graph| graph.bodies.len()).sum::<usize>();
            }
            let replacements = graphs.replacements(groups, work);
            #[cfg(test)]
            {
                work.opaque_var_sets += graphs.opaque_var_sets.get();
            }
            replacements
        };
        if replacements.is_empty() {
            return false;
        }

        self.apply_native_graph_replacements(&replacements);
        true
    }

    fn apply_native_graph_replacements(&mut self, replacements: &HashMap<FnId, FnId>) {
        let remap = |fn_id: &mut FnId| {
            if let Some(representative) = replacements.get(fn_id) {
                *fn_id = *representative;
            }
        };
        remap(&mut self.entry);
        for entry in &mut self.executable_entries {
            remap(&mut entry.fn_id);
        }
        for boundary in &mut self.callable_boundaries {
            for member in &mut boundary.members {
                remap(&mut member.target_fn);
            }
        }
        self.bodies.retain(|body| !replacements.contains_key(&body.fn_id));
        for body in &mut self.bodies {
            if let NativeBodyOrigin::Continuation { owner } = &mut body.origin {
                remap(owner);
            }
        }
        self.module
            .fns
            .retain(|function| !replacements.contains_key(&function.id));
        for function in &mut self.module.fns {
            remap_ir_control_fn_ids(function, replacements);
        }
        self.module.fn_idx = self
            .module
            .fns
            .iter()
            .enumerate()
            .map(|(index, function)| (function.id, index))
            .collect();
    }
}

/// Deterministic cost of finding the physical native graphs a program can
/// share. A pass indexes each remaining body once; comparisons then follow the
/// indexed ownership paths rather than rescanning the body inventory.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct NativeGraphSharingWork {
    #[cfg(test)]
    pub passes: usize,
    #[cfg(test)]
    pub indexed_bodies: usize,
    #[cfg(test)]
    pub owned_graph_bodies: usize,
    #[cfg(test)]
    pub graph_comparisons: usize,
    #[cfg(test)]
    pub body_comparisons: usize,
    #[cfg(test)]
    pub body_copies: usize,
    #[cfg(test)]
    pub opaque_var_sets: usize,
}

/// The path of control-edge positions from an executable's own function to a
/// body it owns.
type NativeGraphRole = Vec<usize>;

struct NativeOwnedGraph {
    bodies: BTreeMap<NativeGraphRole, FnId>,
    complete: bool,
}

/// One-pass ownership index for structural graph comparison. Completed IR
/// control-edge paths identify each owned body's role. Lowering order and allocated function ids are not authorities.
struct NativeGraphIndex<'a> {
    program: &'a NativeProgram,
    bodies: HashMap<FnId, &'a NativeBody>,
    graphs: Vec<NativeOwnedGraph>,
    /// Each function's [`indirect_callee_only_vars`], worked out the first
    /// time a comparison needs them and kept for the rest of the pass.
    opaque_vars: RefCell<HashMap<FnId, Rc<HashSet<Var>>>>,
    #[cfg(test)]
    opaque_var_sets: std::cell::Cell<usize>,
}

impl<'a> NativeGraphIndex<'a> {
    fn new(program: &'a NativeProgram) -> Self {
        let mut bodies = HashMap::default();
        let mut continuations = HashMap::<FnId, Vec<FnId>>::default();
        for body in &program.bodies {
            assert!(
                bodies.insert(body.fn_id, body).is_none(),
                "native body {:?} must have one ownership record",
                body.fn_id,
            );
            match &body.origin {
                NativeBodyOrigin::Continuation { owner } => continuations.entry(*owner).or_default().push(body.fn_id),
                NativeBodyOrigin::Executable(_) | NativeBodyOrigin::CallableWrapper { .. } => {}
            }
        }
        let control_edges = program
            .module
            .fns
            .iter()
            .map(|function| (function.id, ir_control_fn_ids(function)))
            .collect::<HashMap<_, _>>();
        let graphs = program
            .executable_entries
            .iter()
            .map(|entry| NativeOwnedGraph::new(entry, &continuations, &control_edges))
            .collect();
        Self {
            program,
            bodies,
            graphs,
            opaque_vars: RefCell::default(),
            #[cfg(test)]
            opaque_var_sets: std::cell::Cell::default(),
        }
    }

    fn opaque_vars(&self, fn_id: FnId) -> Rc<HashSet<Var>> {
        let mut known = self.opaque_vars.borrow_mut();
        let vars = known.entry(fn_id).or_insert_with(|| {
            #[cfg(test)]
            self.opaque_var_sets.set(self.opaque_var_sets.get() + 1);
            Rc::new(indirect_callee_only_vars(self.program.module.fn_by_id(fn_id)))
        });
        Rc::clone(vars)
    }

    fn opaque_vars_of(&self, left: FnId, right: FnId) -> [Rc<HashSet<Var>>; 2] {
        [self.opaque_vars(left), self.opaque_vars(right)]
    }

    fn replacements(&self, groups: &[Vec<usize>], work: &mut NativeGraphSharingWork) -> HashMap<FnId, FnId> {
        let mut replacements = HashMap::default();
        for group in groups {
            let mut compared_roots = HashSet::default();
            for (offset, &left) in group.iter().enumerate() {
                let left_root = self.program.executable_entries[left].fn_id;
                if replacements.contains_key(&left_root) || !compared_roots.insert(left_root) {
                    continue;
                }
                for &right in &group[offset + 1..] {
                    let right_root = self.program.executable_entries[right].fn_id;
                    if right_root == left_root || replacements.contains_key(&right_root) {
                        continue;
                    }
                    if let Some(mapping) = self.mapping(left, right, work) {
                        replacements.extend(mapping);
                    }
                }
            }
        }
        replacements
    }

    fn mapping(&self, left: usize, right: usize, _work: &mut NativeGraphSharingWork) -> Option<HashMap<FnId, FnId>> {
        #[cfg(test)]
        {
            _work.graph_comparisons += 1;
        }
        let (left, right) = (&self.graphs[left], &self.graphs[right]);
        if !left.complete || !right.complete || !left.bodies.keys().eq(right.bodies.keys()) {
            return None;
        }
        let right_to_left = right
            .bodies
            .values()
            .copied()
            .zip(left.bodies.values().copied())
            .collect::<HashMap<_, _>>();
        for (right_fn, left_fn) in right.bodies.values().zip(left.bodies.values()) {
            #[cfg(test)]
            {
                _work.body_comparisons += 1;
            }
            let (left_body, right_body) = (self.bodies[left_fn], self.bodies[right_fn]);
            let left_ir = self.program.module.fn_by_id(*left_fn);
            let right_ir = self.program.module.fn_by_id(*right_fn);
            if !native_body_facts_equal(left_body, right_body, || self.opaque_vars_of(*left_fn, *right_fn)) {
                return None;
            }
            #[cfg(test)]
            {
                _work.body_copies += 1;
            }
            let mut normalized_right_ir = right_ir.clone();
            normalized_right_ir.id = *left_fn;
            normalized_right_ir.name = left_ir.name.clone();
            remap_ir_control_fn_ids(&mut normalized_right_ir, &right_to_left);
            align_ir_callsite_identities(left_ir, &mut normalized_right_ir);
            if left_ir != &normalized_right_ir {
                return None;
            }
        }
        Some(right_to_left)
    }
}

impl NativeOwnedGraph {
    fn new(
        entry: &NativeExecutableEntry,
        continuations: &HashMap<FnId, Vec<FnId>>,
        control_edges: &HashMap<FnId, Vec<FnId>>,
    ) -> Self {
        let roots = vec![(NativeGraphRole::new(), entry.fn_id)];

        let mut owned = HashSet::default();
        let mut ownership_frontier = roots.iter().map(|(_, fn_id)| *fn_id).collect::<Vec<_>>();
        while let Some(fn_id) = ownership_frontier.pop() {
            if owned.insert(fn_id) {
                ownership_frontier.extend(continuations.get(&fn_id).into_iter().flatten().copied());
            }
        }

        let mut bodies = BTreeMap::new();
        let mut reached = HashSet::default();
        let mut frontier = VecDeque::new();
        for (role, fn_id) in roots {
            assert!(
                bodies.insert(role.clone(), fn_id).is_none(),
                "native graph must not publish duplicate ownership role {role:?}",
            );
            assert!(
                reached.insert(fn_id),
                "native graph must not publish body {fn_id:?} under multiple entry roles",
            );
            frontier.push_back((role, fn_id));
        }
        while let Some((role, fn_id)) = frontier.pop_front() {
            for (index, child) in control_edges.get(&fn_id).into_iter().flatten().enumerate() {
                if !owned.contains(child) || !reached.insert(*child) {
                    continue;
                }
                let mut child_role = role.clone();
                child_role.push(index);
                assert!(
                    bodies.insert(child_role.clone(), *child).is_none(),
                    "native graph must not publish duplicate structural role {child_role:?}",
                );
                frontier.push_back((child_role, *child));
            }
        }
        Self {
            bodies,
            complete: reached.len() == owned.len(),
        }
    }
}

pub(super) fn ir_control_fn_ids(function: &IrFn) -> Vec<FnId> {
    let mut fn_ids = Vec::new();
    for block in &function.blocks {
        match &block.terminator {
            IrTerm::Call {
                callee, continuation, ..
            } => {
                if let crate::fz_ir::DirectCallTarget::Local(fn_id) = callee {
                    fn_ids.push(*fn_id);
                }
                fn_ids.push(continuation.fn_id);
            }
            IrTerm::TailCall { callee, .. } => {
                if let crate::fz_ir::DirectCallTarget::Local(fn_id) = callee {
                    fn_ids.push(*fn_id);
                }
            }
            IrTerm::CallClosure { continuation, .. } => fn_ids.push(continuation.fn_id),
            IrTerm::ReceiveMatched {
                matcher,
                clauses,
                after,
                ..
            } => {
                fn_ids.push(*matcher);
                for clause in clauses {
                    fn_ids.push(clause.body);
                    fn_ids.extend(clause.projector);
                }
                if let Some(after) = after {
                    fn_ids.push(after.body);
                }
            }
            IrTerm::Try { handler, .. } => fn_ids.push(*handler),
            IrTerm::Goto(..)
            | IrTerm::If { .. }
            | IrTerm::IfProperty { .. }
            | IrTerm::TailCallClosure { .. }
            | IrTerm::Return(_)
            | IrTerm::ReturnLanes(_)
            | IrTerm::ReceiveAnswer { .. }
            | IrTerm::Raise { .. }
            | IrTerm::Reraise { .. }
            | IrTerm::RaiseUndefined { .. }
            | IrTerm::Unreachable => {}
        }
    }
    fn_ids
}

/// Compares the facts a body carries beside its IR. They are all
/// side-effect-free equalities, so the cheap ones run first and `opaque_vars`
/// is asked for only when two value types differ.
fn native_body_facts_equal(
    left: &NativeBody,
    right: &NativeBody,
    opaque_vars: impl Fn() -> [Rc<HashSet<Var>>; 2],
) -> bool {
    left.entry_abi == right.entry_abi
        && left.param_reprs == right.param_reprs
        && left.return_ty == right.return_ty
        && left.return_reprs == right.return_reprs
        && left.block_param_reprs == right.block_param_reprs
        && left.extern_marshals == right.extern_marshals
        && left.effects == right.effects
        && native_value_types_equal(left, right, opaque_vars)
}

/// [`indirect_callee_only_vars`] reads variables, block parameters and `Goto`
/// targets only. Renaming a body's function id, name, control function ids and
/// call-site identities changes none of them, so the test reads each function
/// as it is.
fn native_value_types_equal(
    left: &NativeBody,
    right: &NativeBody,
    opaque_vars: impl Fn() -> [Rc<HashSet<Var>>; 2],
) -> bool {
    if left.value_types.len() != right.value_types.len() {
        return false;
    }
    let opaque = OnceCell::new();
    left.value_types.iter().all(|(var, left_ty)| {
        right.value_types.get(var).is_some_and(|right_ty| {
            left_ty == right_ty || {
                let [left_opaque, right_opaque] = opaque.get_or_init(&opaque_vars);
                left_opaque.contains(var)
                    && right_opaque.contains(var)
                    && left.block_param_reprs.get(var) == Some(&AbiValueRepr::ValueRef)
                    && right.block_param_reprs.get(var) == Some(&AbiValueRepr::ValueRef)
            }
        })
    })
}

/// A variable used only as the callee word of an indirect closure call has no
/// type-directed codegen decision below the native handoff, and neither has a
/// variable that only reaches such a callee through `Goto` arguments. Its
/// representation is already fixed by `block_param_reprs`; arguments, captures,
/// and results remain ordinary typed uses and therefore disqualify it.
pub(crate) fn indirect_callee_only_vars(function: &IrFn) -> HashSet<Var> {
    let mut candidates = HashSet::default();
    let mut other_uses = HashSet::default();
    let mut forwards = HashMap::<Var, Vec<Var>>::default();
    for block in &function.blocks {
        for stmt in &block.stmts {
            stmt.prim().for_each_used_var(&mut |v| {
                other_uses.insert(v);
            });
        }
        match &block.terminator {
            IrTerm::CallClosure {
                closure,
                args,
                continuation,
                ..
            } => {
                candidates.insert(*closure);
                other_uses.extend(args.iter().copied());
                other_uses.extend(continuation.captured.iter().copied());
            }
            IrTerm::TailCallClosure { closure, args, .. } => {
                candidates.insert(*closure);
                other_uses.extend(args.iter().copied());
            }
            IrTerm::Goto(target, args) => {
                let params = &function.block(*target).params;
                for (arg, param) in args.iter().zip(params) {
                    forwards.entry(*arg).or_default().push(*param);
                }
            }
            IrTerm::If { cond, .. } => {
                other_uses.insert(*cond);
            }
            IrTerm::IfProperty { subject, .. } => {
                other_uses.insert(*subject);
            }
            IrTerm::Call { args, continuation, .. } => {
                other_uses.extend(args.iter().copied());
                other_uses.extend(continuation.captured.iter().copied());
            }
            IrTerm::TailCall { args, .. } => other_uses.extend(args.iter().copied()),
            IrTerm::Return(var) => {
                other_uses.insert(*var);
            }
            IrTerm::Raise { value, reason } => {
                other_uses.insert(*value);
                other_uses.extend(*reason);
            }
            IrTerm::Reraise { kind, value, reason } => {
                other_uses.insert(*kind);
                other_uses.insert(*value);
                other_uses.insert(*reason);
            }
            IrTerm::RaiseUndefined {
                receiver,
                function,
                modules_without,
                arity: _,
            } => other_uses.extend([*receiver, *function, *modules_without]),
            IrTerm::Unreachable => {}
            IrTerm::ReturnLanes(vars) => other_uses.extend(vars.iter().copied()),
            IrTerm::ReceiveAnswer { values, .. } => other_uses.extend(values.iter().copied()),
            IrTerm::ReceiveMatched {
                pinned,
                captures,
                after,
                ..
            } => {
                other_uses.extend(pinned.iter().copied());
                other_uses.extend(captures.iter().copied());
                if let Some(after) = after {
                    other_uses.insert(after.timeout);
                }
            }
            IrTerm::Try { captures, .. } => other_uses.extend(captures.iter().copied()),
        }
    }
    let mut opaque: HashSet<Var> = candidates
        .iter()
        .chain(forwards.keys())
        .copied()
        .filter(|var| !other_uses.contains(var))
        .collect();
    loop {
        let escaping: Vec<Var> = opaque
            .iter()
            .copied()
            .filter(|var| {
                forwards
                    .get(var)
                    .is_some_and(|params| params.iter().any(|param| !opaque.contains(param)))
            })
            .collect();
        if escaping.is_empty() {
            break;
        }
        for var in escaping {
            opaque.remove(&var);
        }
    }
    opaque.retain(|var| {
        candidates.contains(var) || reaches_callee(*var, &forwards, &candidates, &mut HashSet::default())
    });
    opaque
}

/// Whether `var` is forwarded, through `Goto` arguments, to an indirect callee.
fn reaches_callee(
    var: Var,
    forwards: &HashMap<Var, Vec<Var>>,
    callees: &HashSet<Var>,
    seen: &mut HashSet<Var>,
) -> bool {
    callees.contains(&var)
        || (seen.insert(var)
            && forwards.get(&var).is_some_and(|params| {
                params
                    .iter()
                    .any(|param| reaches_callee(*param, forwards, callees, seen))
            }))
}

/// Visit CPS control edges, never callable construction words carried by
/// `MakeFnRef` or `MakeClosure`.
fn visit_ir_control_fn_ids(function: &mut IrFn, mut visit: impl FnMut(&mut FnId)) {
    for block in &mut function.blocks {
        match &mut block.terminator {
            IrTerm::Call {
                callee, continuation, ..
            } => {
                if let crate::fz_ir::DirectCallTarget::Local(fn_id) = callee {
                    visit(fn_id);
                }
                visit(&mut continuation.fn_id);
            }
            IrTerm::TailCall { callee, .. } => {
                if let crate::fz_ir::DirectCallTarget::Local(fn_id) = callee {
                    visit(fn_id);
                }
            }
            IrTerm::CallClosure { continuation, .. } => visit(&mut continuation.fn_id),
            IrTerm::ReceiveMatched {
                matcher,
                clauses,
                after,
                ..
            } => {
                visit(matcher);
                for clause in clauses {
                    visit(&mut clause.body);
                    if let Some(projector) = &mut clause.projector {
                        visit(projector);
                    }
                }
                if let Some(after) = after {
                    visit(&mut after.body);
                }
            }
            IrTerm::Try { handler, .. } => visit(handler),
            IrTerm::Goto(..)
            | IrTerm::If { .. }
            | IrTerm::IfProperty { .. }
            | IrTerm::TailCallClosure { .. }
            | IrTerm::Return(_)
            | IrTerm::ReturnLanes(_)
            | IrTerm::ReceiveAnswer { .. }
            | IrTerm::Raise { .. }
            | IrTerm::Reraise { .. }
            | IrTerm::RaiseUndefined { .. }
            | IrTerm::Unreachable => {}
        }
    }
}

fn remap_ir_control_fn_ids(function: &mut IrFn, ids: &HashMap<FnId, FnId>) {
    visit_ir_control_fn_ids(function, |fn_id| {
        if let Some(mapped) = ids.get(fn_id) {
            *fn_id = *mapped;
        }
    });
}

fn align_ir_callsite_identities(left: &IrFn, right: &mut IrFn) {
    let align = |left: &CallsiteIdent, right: &mut CallsiteIdent| {
        if left.span() == right.span() {
            *right = left.clone();
        }
    };
    for (left_block, right_block) in left.blocks.iter().zip(&mut right.blocks) {
        for (left_stmt, right_stmt) in left_block.stmts.iter().zip(&mut right_block.stmts) {
            let left_prim = left_stmt.prim();
            let right_prim = right_stmt.prim_mut();
            match (left_prim, right_prim) {
                (IrPrim::Extern(left, ..), IrPrim::Extern(right, ..))
                | (IrPrim::MakeFnRef(left, ..), IrPrim::MakeFnRef(right, ..))
                | (IrPrim::MakeClosure(left, ..), IrPrim::MakeClosure(right, ..)) => align(left, right),
                _ => {}
            }
        }
        match (&left_block.terminator, &mut right_block.terminator) {
            (IrTerm::Call { ident: left, .. }, IrTerm::Call { ident: right, .. })
            | (IrTerm::TailCall { ident: left, .. }, IrTerm::TailCall { ident: right, .. })
            | (IrTerm::CallClosure { ident: left, .. }, IrTerm::CallClosure { ident: right, .. })
            | (IrTerm::TailCallClosure { ident: left, .. }, IrTerm::TailCallClosure { ident: right, .. }) => {
                align(left, right);
            }
            (
                IrTerm::ReceiveMatched {
                    ident: left_ident,
                    clauses: left_clauses,
                    after: left_after,
                    ..
                },
                IrTerm::ReceiveMatched {
                    ident: right_ident,
                    clauses: right_clauses,
                    after: right_after,
                    ..
                },
            ) => {
                align(left_ident, right_ident);
                for (left_clause, right_clause) in left_clauses.iter().zip(right_clauses) {
                    align(&left_clause.ident, &mut right_clause.ident);
                }
                if let (Some(left_after), Some(right_after)) = (left_after, right_after) {
                    align(&left_after.ident, &mut right_after.ident);
                }
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum NativeEntryAbi {
    Direct,
    /// A function that returns its result lanes in registers to a machine
    /// call. It takes no continuation.
    Machine,
    Continuation {
        extra_params: usize,
    },
    /// A continuation the runtime resumes, a receive's outcome or a `try`'s
    /// handler. It takes no extra parameters: the runtime puts the `arguments`
    /// lanes it delivers into the frame it resumes, as stored pairs, ahead of
    /// the body's captures.
    RuntimeResume {
        arguments: usize,
    },
    /// A receive matcher, which the runtime enters as a C function for each
    /// message it tries (`fz_runtime::park::MatcherFn`). Its first parameter
    /// is the message; the rest are the values the receive pins, which it
    /// loads from the stored pairs the runtime points it at. It ends in
    /// `ReceiveAnswer` on every path.
    Matcher,
    /// A receive clause's projector, which the runtime enters as a C function
    /// once the winning message is the receiver's
    /// (`fz_runtime::park::ProjectorFn`). Its parameters are the clause's
    /// roots, read out of the buffer the matcher filled. It ends in
    /// `ReceiveAnswer`, whose values are the clause's arguments.
    Projector,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum NativeBodyOrigin {
    Executable(ExecutableKey),
    Continuation { owner: FnId },
    CallableWrapper { identity: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct NativeCallableBoundaryId(pub u32);

impl NativeCallableBoundaryId {
    pub(crate) fn as_u32(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct NativeBody {
    /// Body identity inside `module`.
    pub fn_id: FnId,
    /// Why this CPS/native body exists.
    pub origin: NativeBodyOrigin,
    /// ABI shape at the entry seam.
    pub entry_abi: NativeEntryAbi,
    /// ABI lanes at the entry seam.
    pub param_reprs: Vec<AbiValueRepr>,
    pub return_ty: Ty,
    pub return_reprs: Vec<AbiValueRepr>,
    pub block_param_reprs: HashMap<Var, AbiValueRepr>,
    /// Final per-value types after Compiler2 lowering into CPS/native form.
    pub value_types: HashMap<Var, Ty>,
    /// Concrete extern marshal classes keyed by CPS/native extern site.
    pub extern_marshals: HashMap<ExternMarshalSite, ExternTy>,
    pub effects: EffectSummary,
    /// The body frame this continuation runs in, if it runs in one.
    pub frame: Option<BodyFrame>,
}

/// A continuation's place in its body's frame: the one record that holds every
/// value of the body that lives across a call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BodyFrame {
    pub role: FrameRole,
    /// How each slot after slot 0 holds its value, in slot order. Slot 0 holds
    /// the continuation the body returns to; the body's values fill the rest.
    pub lanes: Vec<crate::fz_ir::FrameLane>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FrameRole {
    /// Every descriptor of this continuation is built with all the frame's
    /// slots; its own captures fill the first of them.
    Root,
    /// Built at exactly one site, inside its builder's frame, this
    /// continuation receives that frame and reads its values from it.
    Member,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NativeCallableBoundary {
    pub id: NativeCallableBoundaryId,
    pub denotation: fz_runtime::any_value::ClosureDenotationId,
    pub source_origin: std::sync::Arc<fz_runtime::function_denotation::FunctionDenotation>,
    pub identity_fn: FnId,
    /// The physical specialization: function, arity and ordered capture layouts.
    /// Several construction positions may share it. Runtime captures retain
    /// complete values in source order, independent of these ABI layouts.
    pub callable: CallableId,
    /// The CONSTRUCTION this boundary mints, as a runtime test names it: the
    /// function the lattice's closure literal names, plus the projected
    /// capture types the callable closed over. The runtime word a minted value
    /// carries is `identity_fn`, which is this backend's own numbering; a
    /// dispatch that asks WHICH construction a value is asks in the lattice's
    /// terms, and this is the translation (fz-kdt.125, fz-kdt.127). `None`
    /// where the callable names no function, which no finite test can list.
    pub shape: Option<CallableShape>,
    pub wrapper_fn: FnId,
    pub captures: Box<[BackendConstructionCapture]>,
    pub capture_reprs: Box<[AbiValueRepr]>,
    pub call_arity: usize,
    pub return_form: BackendCallableReturn,
    pub task_halt_repr: Option<AbiValueRepr>,
    pub members: Box<[NativeConstructionMember]>,
    pub(crate) selection: Option<Rc<crate::dispatch_matrix::pattern::PatternDispatchPlan<Ty>>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NativeConstructionMember {
    pub boundary: BoundaryId,
    pub target_fn: FnId,
    pub target: ExecutableKey,
    pub surface_inputs: Box<[Ty]>,
    pub capture_semantic_inputs: Box<[usize]>,
    pub surface_semantic_inputs: Box<[usize]>,
    pub target_inputs: Box<[BackendSemanticInputLayout]>,
    pub target_return: BackendReturnLayout,
}

impl NativeCallableBoundary {
    pub(crate) fn id(&self) -> NativeCallableBoundaryId {
        self.id
    }
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq)]
pub struct AbiReadyExecutable {
    pub materialized: Rc<MaterializedExecutable>,
    pub param_reprs: Vec<AbiValueRepr>,
    pub semantic_inputs: Box<[BackendSemanticInputLayout]>,
    pub return_layout: BackendReturnLayout,
    /// The layouts of the payload and resume positions, which carry one
    /// delivered value each. The executable's own return is `return_layout`.
    pub return_endpoints: Box<[(TransportPosition, BackendValueLayout)]>,
    pub transport: AbiExecutableTransport,
    pub value_layouts: ValueMap<BackendValueLayout>,
    pub effects: EffectSummary,
    pub call_edges: HashMap<CallSiteId, AbiReadyCallEdge>,
    pub callable_owners: Box<[PositionedCallableConstructionOwner]>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PositionedCallableConstructionOwner {
    pub position: TransportPosition,
    pub owner: Rc<CallableConstructionOwner>,
}

/// The same call, once its executable's ABI is settled. The kind and the
/// closure form travel unchanged from `MaterializedCallEdge`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbiReadyCallEdge {
    Named {
        target: CallEdge<ExecutableKey>,
        return_ty: Ty,
    },
    Closure {
        form: ClosureCallEdge,
        target: CallEdge<ExecutableKey>,
        return_ty: Ty,
    },
}

impl AbiReadyCallEdge {
    pub fn target(&self) -> &CallEdge<ExecutableKey> {
        match self {
            Self::Named { target, .. } | Self::Closure { target, .. } => target,
        }
    }

    pub fn return_ty(&self) -> Ty {
        match self {
            Self::Named { return_ty, .. } | Self::Closure { return_ty, .. } => *return_ty,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BackendExecutable {
    pub key: ExecutableKey,
    pub abi: Rc<AbiReadyExecutable>,
    pub body: BackendBody,
    /// The frame size an interpreter needs: one past the largest value id the lowering allocated.
    pub value_count: usize,
    pub construction_wrappers: Box<[Rc<BackendConstructionWrapper>]>,
    pub(crate) atom_names: Box<[AtomName]>,
    pub(crate) boxed_apply_requirements: Box<[super::backend_program::boxed_contract::BoxedApplyRequirement]>,
}

#[cfg(test)]
impl BackendExecutable {
    /// Hand-built test executables have no lowering to count their values, so they get room for every id a test names.
    pub(crate) const TEST_VALUE_COUNT: usize = 16;

    pub(crate) fn for_test(key: ExecutableKey, return_ty: Ty, nothing: ShapeId) -> Self {
        let symbol = ExecutableSymbol::new(&key);
        let transport = AbiExecutableTransport {
            executable: symbol.clone(),
            position_layouts: TransportLayouts::default(),
            input_positions: Vec::new(),
            return_position: TransportPosition::ExecutableReturn { executable: symbol },
            resume_positions: Vec::new(),
            return_payload_positions: Vec::new(),
            value_positions: Vec::new(),
        };
        let materialized = Rc::new(MaterializedExecutable {
            entry_dispatch: None,
            return_ty,
            runtime_demand: Rc::default(),
            position_layouts: transport.position_layouts.clone(),
            original_entry_ids: Vec::new(),
            value_types: ValueMap::new(),
            effects: EffectSummary::default(),
            struct_modules: Box::default(),
            body: LoweredBody::clauses(Vec::new(), Vec::new(), Vec::new()),
            extern_wire: None,
            call_edges: HashMap::default(),
        });
        let abi = Rc::new(AbiReadyExecutable {
            materialized,
            param_reprs: Vec::new(),
            semantic_inputs: Box::default(),
            return_layout: BackendReturnLayout {
                layout: BackendValueLayout {
                    structural: nothing,
                    carrier: TransportCarrier::Absent,
                    tys: Box::default(),
                    reprs: Box::default(),
                },
                diverges: false,
            },
            return_endpoints: Box::default(),
            transport,
            value_layouts: ValueMap::new(),
            effects: EffectSummary::default(),
            call_edges: HashMap::default(),
            callable_owners: Box::default(),
        });
        Self {
            key,
            abi,
            value_count: Self::TEST_VALUE_COUNT,
            body: BackendBody::Clauses {
                clauses: Vec::new(),
                entries: Vec::new(),
                generated: Vec::new(),
            },
            construction_wrappers: Box::default(),
            atom_names: Box::default(),
            boxed_apply_requirements: Box::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum BackendBody {
    Extern {
        signature: LoweredExtern,
    },
    Clauses {
        clauses: Vec<BackendClause>,
        entries: Vec<BackendEntry>,
        generated: Vec<FunctionId>,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub struct ExecutableDispatch {
    plan: Rc<PatternDispatchPlan<Ty>>,
    clause_index_by_outcome: Box<[Option<usize>]>,
}

impl ExecutableDispatch {
    pub(crate) fn new(plan: Rc<PatternDispatchPlan<Ty>>, materialized_clause_ids: Vec<u32>) -> Self {
        let mut clause_indexes = HashMap::default();
        for (index, body_id) in materialized_clause_ids.iter().copied().enumerate() {
            assert!(
                clause_indexes.insert(body_id, index).is_none(),
                "an executable dispatch may route each source body once"
            );
        }
        let clause_index_by_outcome = plan
            .outcomes
            .iter()
            .map(|outcome| clause_indexes.get(&outcome.body_id).copied())
            .collect();
        Self {
            plan,
            clause_index_by_outcome,
        }
    }

    pub(crate) fn plan(&self) -> &PatternDispatchPlan<Ty> {
        &self.plan
    }

    /// Whether running this dispatch asks anything of the inputs: a plan that
    /// wins its one outcome at the root tests nothing and only hands over.
    #[cfg(test)]
    pub(crate) fn asks_anything(&self) -> bool {
        !self.plan.is_direct_outcome()
    }

    /// Source body ids for the retained target slots, in source-plan order.
    /// This is presentation metadata derived from the one retained route table.
    pub(crate) fn clause_ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.clause_index_by_outcome
            .iter()
            .enumerate()
            .filter_map(|(outcome, clause)| clause.map(|_| self.plan.outcomes[outcome].body_id))
    }

    /// The executable target selected for one graph-owned outcome. `None`
    /// means semantic reachability did not materialize that source body.
    pub(crate) fn clause_index(&self, outcome: OutcomeId) -> Option<usize> {
        self.clause_index_by_outcome.get(outcome.0 as usize).copied().flatten()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BackendClause {
    pub span: Span,
    pub params: Vec<ValueId>,
    /// The subject each parameter of `entry` is handed when the executable's
    /// entry dispatch selects this clause, as an arm's outcome edge hands them.
    pub(crate) arguments: Box<[super::body::OutcomeArgument]>,
    pub entry: ControlEntryId,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BackendEntry {
    pub span: Span,
    pub origin: BackendEntryOrigin,
    pub params: Vec<ValueId>,
    pub captures: Vec<BackendEntryCapture>,
    pub physical_captures: Vec<ValueId>,
    pub physical_params: Vec<ValueId>,
    pub steps: Vec<BackendStep>,
    pub tail: BackendTail,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BackendEntryCapture {
    pub value: ValueId,
    pub layout: BackendValueLayout,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BackendReceive {
    pub bindings: DispatchBindings,
    pub(crate) outcomes: Vec<OutcomeEdge>,
    pub after: Option<ReceiveAfter>,
    pub dest: ControlDestination,
    pub(crate) dispatch: Rc<PatternDispatchPlan<Ty>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendEntryOrigin {
    Clause,
    Branch,
    ReceiveOutcome,
    Handler,
    DeliveredResume { value: ValueId, layout: BackendValueLayout },
}

impl BackendEntryOrigin {
    pub fn input_value(&self) -> Option<ValueId> {
        match self {
            Self::Clause | Self::Branch | Self::ReceiveOutcome | Self::Handler => None,
            Self::DeliveredResume { value, .. } => Some(*value),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendCallArg {
    pub value: ValueId,
    pub ownership: crate::fz_ir::OwnershipMode,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BackendTail {
    Value {
        value: ValueId,
        dest: ControlDestination,
    },
    DirectCall {
        value: ValueId,
        callsite: CallSiteId,
        target: CallEdge<ExecutableKey, BackendReturnFlow>,
        /// The module value of a call made on one. A dispatch among targets
        /// reads it ahead of the arguments; no target receives it.
        selector: Option<ValueId>,
        args: Vec<BackendCallArg>,
        dest: ControlDestination,
    },
    ClosureCall {
        value: ValueId,
        callsite: CallSiteId,
        callee: ValueId,
        edge: ClosureCallEdge,
        args: Vec<BackendCallArg>,
        dest: ControlDestination,
        return_flow: Option<BackendReturnFlow>,
    },
    If {
        cond: ValueId,
        then_entry: ControlEntryId,
        else_entry: ControlEntryId,
    },
    Dispatch {
        inputs: Vec<ValueId>,
        bindings: DispatchBindings,
        dispatch: Box<ControlDispatch>,
    },
    Receive(Box<BackendReceive>),
    /// Control that analysis proved no execution reaches. Reaching it anyway
    /// is a compiler fault, never a program's failure.
    Unreachable,
    Try {
        body: ControlEntryId,
        handler: ControlEntryId,
        /// Whether the handler is the program's bottom handler.
        bottom: bool,
    },
}

/// How control reaches an entry from the tail that names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntryTransfer {
    /// The tail hands control over itself: an `if` arm, a decision's outcome
    /// or miss, or a value delivered to the entry that continues with it.
    Direct,
    /// A call's return resumes the entry.
    CallReturn,
    /// The runtime enters it: a received message's clause, the receive's
    /// timeout, or the entry the receive's value continues in; a try's body
    /// and the handler a raise unwinds to.
    Runtime,
}

impl BackendTail {
    /// Every entry this tail can hand control to, and how control gets there.
    pub(crate) fn transfers(&self) -> Vec<(ControlEntryId, EntryTransfer)> {
        let delivered = |dest: &ControlDestination, transfer| match dest {
            ControlDestination::Return => Vec::new(),
            ControlDestination::Deliver(entry) => vec![(*entry, transfer)],
        };
        match self {
            Self::Value { dest, .. } => delivered(dest, EntryTransfer::Direct),
            Self::DirectCall { dest, .. } | Self::ClosureCall { dest, .. } => {
                delivered(dest, EntryTransfer::CallReturn)
            }
            Self::If {
                then_entry, else_entry, ..
            } => vec![
                (*then_entry, EntryTransfer::Direct),
                (*else_entry, EntryTransfer::Direct),
            ],
            Self::Dispatch { dispatch, .. } => dispatch
                .successors()
                .map(|entry| (entry, EntryTransfer::Direct))
                .collect(),
            Self::Receive(receive) => receive
                .outcomes
                .iter()
                .map(|edge| edge.target)
                .chain(receive.after.iter().map(|after| after.entry))
                .map(|entry| (entry, EntryTransfer::Runtime))
                .chain(delivered(&receive.dest, EntryTransfer::Runtime))
                .collect(),
            // The body is entered by the function that pushes the handler record;
            // only a raise, delivered by the runtime, reaches the handler.
            Self::Try { body, handler, .. } => vec![(*body, EntryTransfer::Direct), (*handler, EntryTransfer::Runtime)],
            Self::Unreachable => Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum BackendStep {
    Omitted {
        value: ValueId,
    },
    Const {
        value: ValueId,
        literal: LiteralTerm,
    },
    Tuple {
        value: ValueId,
        items: Vec<crate::fz_ir::OwnershipUse<ValueId>>,
    },
    List {
        value: ValueId,
        items: Vec<ValueId>,
        tail: Option<ValueId>,
        retention: Option<crate::fz_ir::ListRetention<ValueId>>,
    },
    /// A map literal. `in_key_order` says `entries` are already in the
    /// runtime's key order with no key repeated, so the map is published as
    /// written; otherwise they are in source order and the runtime sorts
    /// them, a later entry replacing an earlier one with the same key.
    Map {
        value: ValueId,
        entries: Vec<(ValueId, ValueId)>,
        in_key_order: bool,
    },
    /// `%{base | k: v, ...}`. `value` is the updated map when `ok`, which is
    /// false when `base` lacks one of the keys.
    MapUpdate {
        value: ValueId,
        ok: ValueId,
        base: ValueId,
        entries: Vec<(ValueId, ValueId)>,
    },
    /// `%{base | field: v, ...}` where the types say `base` is the `module`
    /// struct, of `arity` fields, and every key names one of them. In the
    /// struct layout each slot is replaced in `base` itself when `rewrite`
    /// permits and the runtime finds nothing else holding it, otherwise in a
    /// copy; in the entries layout each key is replaced. It cannot miss, so
    /// `ok` is true.
    StructUpdate {
        value: ValueId,
        ok: ValueId,
        base: ValueId,
        module: fz_runtime::module_name::ModuleName,
        arity: u32,
        stores: Vec<crate::fz_ir::SlotStore<ValueId>>,
        rewrite: crate::fz_ir::RewritePermission,
    },
    Struct {
        value: ValueId,
        module_name: fz_runtime::module_name::ModuleName,
        fields: Vec<(String, ValueId)>,
    },
    Bitstring {
        value: ValueId,
        fields: Vec<LoweredBitField>,
    },
    FunctionRef {
        value: ValueId,
        function: FunctionId,
        construction: Option<TransportPosition>,
    },
    Lambda {
        value: ValueId,
        function: FunctionId,
        captures: Vec<ValueId>,
        construction: Option<TransportPosition>,
    },
    BinaryOp {
        value: ValueId,
        op: BinOp,
        left: ValueId,
        right: ValueId,
    },
    UnaryOp {
        value: ValueId,
        op: UnOp,
        input: ValueId,
    },
    MapIndex {
        value: ValueId,
        base: ValueId,
        key: ValueId,
    },
    /// `base.field` found by the field's name at run time: `base` may be a
    /// map, a resource, or one of several structs.
    FieldAccess {
        value: ValueId,
        base: ValueId,
        field: String,
    },
    /// `base.field` where `base` is one known struct: the field is the
    /// struct's `slot`th.
    /// Read a field of `base`, which the types say is a `module` struct.
    /// The types say which map it is, not how it is laid out: in the struct
    /// layout the field is `slot`, in any other it is found as `field`.
    StructSlot {
        value: ValueId,
        base: ValueId,
        module: fz_runtime::module_name::ModuleName,
        slot: u32,
        field: String,
    },
    /// A constructor built with one field open, and the destination that
    /// closes it.
    Open {
        value: ValueId,
        dest: ValueId,
        constructor: BackendOpen,
    },
    /// Write `value` into the open field `dest` names.
    Fill {
        dest: ValueId,
        value: ValueId,
        recipe: FieldRecipe,
        mode: crate::fz_ir::OwnershipMode,
    },
    PopHandler,
}

/// A constructor with the field a callee fills left out.
#[derive(Debug, Clone, PartialEq)]
pub enum BackendOpen {
    List {
        items: Vec<ValueId>,
        retention: Option<crate::fz_ir::ListRetention<ValueId>>,
    },
    Tuple {
        items: Vec<Option<crate::fz_ir::OwnershipUse<ValueId>>>,
    },
    Struct {
        module_name: fz_runtime::module_name::ModuleName,
        fields: Vec<(String, Option<ValueId>)>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbiValueRepr {
    ValueRef,
    RawInt,
    RawF64,
    RawAtom,
    /// The word a container stores for the value, beside its kind: two
    /// words. A value whose type admits a number alongside another kind
    /// travels this way, so no number is boxed to cross a call.
    Stored,
    /// The one word that names a field an executable fills, beside no kind:
    /// it is always of kind `DESTINATION`.
    Destination,
}

impl AbiValueRepr {
    /// The physical form a value of this type travels in: its `ValueLane`,
    /// with every ref lane boxed as the one word. This is the single rule
    /// every lane repr is read from.
    pub(crate) fn for_ty(world: &mut super::world::World, ty: Ty) -> Self {
        use crate::types::{Types as _, ValueLane};
        match world.types_mut().value_lane(&ty) {
            ValueLane::Float => Self::RawF64,
            ValueLane::Int => Self::RawInt,
            ValueLane::Atom => Self::RawAtom,
            ValueLane::Destination => Self::Destination,
            ValueLane::Stored => Self::Stored,
            ValueLane::List | ValueLane::Word => Self::ValueRef,
        }
    }
}

/// Whether a value laid out as `from` is, lane for lane, already a value laid
/// out as `to`: the same carrier, the same tree of tuples and unions (field
/// counts, variant tags and arities), and the same repr in every lane. A
/// lane's type does not matter, only the form its value travels in; so a
/// callee whose return type is narrower than its caller's, and travels in the
/// same lanes, returns its value as the caller's without moving a word.
///
/// A callable shape is its function and captures, which a lane cannot
/// restate, so two callable shapes agree only when they are the same shape.
pub(crate) fn same_physical_layout(
    world: &mut super::world::World,
    from: TransportLayout,
    to: TransportLayout,
) -> bool {
    match (from.carrier, to.carrier) {
        (TransportCarrier::ValueRef(from), TransportCarrier::ValueRef(to)) => same_lane_repr(world, from, to),
        (TransportCarrier::Absent, TransportCarrier::Absent) => {
            same_physical_shape(world, from.structural, to.structural)
        }
        (TransportCarrier::ValueRef(_), TransportCarrier::Absent)
        | (TransportCarrier::Absent, TransportCarrier::ValueRef(_)) => false,
    }
}

fn same_physical_shape(world: &mut super::world::World, from: ShapeId, to: ShapeId) -> bool {
    if from == to {
        return true;
    }
    match (world.shape(from).clone(), world.shape(to).clone()) {
        (ShapeDescr::Nothing, ShapeDescr::Nothing) => true,
        (ShapeDescr::Lane(from), ShapeDescr::Lane(to)) => same_lane_repr(world, from, to),
        (
            ShapeDescr::Cursor {
                source: from_source,
                position: from_position,
            },
            ShapeDescr::Cursor {
                source: to_source,
                position: to_position,
            },
        ) => same_lane_repr(world, from_source, to_source) && same_lane_repr(world, from_position, to_position),
        (ShapeDescr::Tuple(from), ShapeDescr::Tuple(to)) => same_physical_fields(world, &from, &to),
        (
            ShapeDescr::Union {
                fields: from_fields,
                variants: from_variants,
            },
            ShapeDescr::Union {
                fields: to_fields,
                variants: to_variants,
            },
        ) => from_variants == to_variants && same_physical_fields(world, &from_fields, &to_fields),
        _ => false,
    }
}

fn same_physical_fields(world: &mut super::world::World, from: &[TransportLayout], to: &[TransportLayout]) -> bool {
    from.len() == to.len()
        && from
            .iter()
            .zip(to)
            .all(|(from, to)| same_physical_layout(world, *from, *to))
}

fn same_lane_repr(world: &mut super::world::World, from: LaneId, to: LaneId) -> bool {
    let from = world.lane(from).ty;
    let to = world.lane(to).ty;
    AbiValueRepr::for_ty(world, from) == AbiValueRepr::for_ty(world, to)
}

/// Which parameters of an executable it only reads. Bit `i` is parameter `i`;
/// a parameter past the mask's width is never borrowed.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BorrowedParams(u64);

impl BorrowedParams {
    pub const ALL: Self = Self(u64::MAX);

    pub fn contains(self, position: usize) -> bool {
        position < u64::BITS as usize && self.0 & (1 << position) != 0
    }

    pub fn with(self, position: usize) -> Self {
        if position < u64::BITS as usize {
            Self(self.0 | 1 << position)
        } else {
            self
        }
    }
}

/// What the effects product answers for one executable: its transitive
/// effects, and which of its parameters it only reads.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ExecutableSummary {
    pub effects: EffectSummary,
    pub borrowed: BorrowedParams,
}

#[cfg(test)]
impl From<EffectSummary> for ExecutableSummary {
    fn from(effects: EffectSummary) -> Self {
        Self {
            effects,
            borrowed: BorrowedParams::default(),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EffectSummary {
    pub allocates: bool,
    pub observable: bool,
    pub halts: bool,
    pub calls_opaque: bool,
}

impl EffectSummary {
    pub fn union_with(&mut self, other: EffectSummary) -> bool {
        let before = *self;
        self.allocates |= other.allocates;
        self.observable |= other.observable;
        self.halts |= other.halts;
        self.calls_opaque |= other.calls_opaque;
        *self != before
    }
}

pub(crate) fn native_programs_equal(left: &NativeProgram, right: &NativeProgram) -> bool {
    left.entry == right.entry
        && left.executable_entries == right.executable_entries
        && left.bodies == right.bodies
        && left.callable_boundaries == right.callable_boundaries
        && native_modules_equal(&left.module, &right.module)
}

fn native_modules_equal(left: &IrModule, right: &IrModule) -> bool {
    left.module_path == right.module_path
        && left.fns.len() == right.fns.len()
        && left
            .fns
            .iter()
            .zip(right.fns.iter())
            .all(|(left, right)| native_fns_equal(left, right))
        && left.fn_idx == right.fn_idx
        && left.atoms == right.atoms
        && left.externs == right.externs
        && left.extern_idx == right.extern_idx
        && left.struct_schemas == right.struct_schemas
        && left.external_call_edges().len() == right.external_call_edges().len()
        && left
            .external_call_edges()
            .iter()
            .zip(right.external_call_edges().iter())
            .all(|(left, right)| native_external_call_edges_equal(left, right))
        && left.protocol_call_targets == right.protocol_call_targets
}

fn native_fns_equal(left: &IrFn, right: &IrFn) -> bool {
    left.id == right.id
        && left.name == right.name
        && left.entry == right.entry
        && left.category == right.category
        && left.owner_module == right.owner_module
        && left.ignored_entry_params == right.ignored_entry_params
        && left.physical_entry_params == right.physical_entry_params
        && left.blocks.len() == right.blocks.len()
        && left
            .blocks
            .iter()
            .zip(right.blocks.iter())
            .all(|(left, right)| native_blocks_equal(left, right))
}

fn native_blocks_equal(left: &IrBlock, right: &IrBlock) -> bool {
    left.id == right.id
        && left.params == right.params
        && left.stmts.len() == right.stmts.len()
        && left
            .stmts
            .iter()
            .zip(right.stmts.iter())
            .all(|(left, right)| native_stmts_equal(left, right))
        && native_terms_equal(&left.terminator, &right.terminator)
}

fn native_stmts_equal(left: &IrStmt, right: &IrStmt) -> bool {
    match (left, right) {
        (IrStmt::Let(left_var, left_prim), IrStmt::Let(right_var, right_prim)) => {
            left_var == right_var && native_prims_equal(left_prim, right_prim)
        }
        (IrStmt::LetMany(left_vars, left_prim), IrStmt::LetMany(right_vars, right_prim)) => {
            left_vars == right_vars && native_prims_equal(left_prim, right_prim)
        }
        _ => false,
    }
}

fn native_prims_equal(left: &IrPrim, right: &IrPrim) -> bool {
    match (left, right) {
        (IrPrim::Extern(left_ident, left_extern, left_args), IrPrim::Extern(right_ident, right_extern, right_args)) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_extern == right_extern
                && left_args == right_args
        }
        (IrPrim::MakeFnRef(left_ident, left_fn), IrPrim::MakeFnRef(right_ident, right_fn)) => {
            native_callsite_idents_equal(left_ident, right_ident) && left_fn == right_fn
        }
        (
            IrPrim::MakeClosure(left_ident, left_fn, left_captured),
            IrPrim::MakeClosure(right_ident, right_fn, right_captured),
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_fn == right_fn
                && left_captured == right_captured
        }
        _ => left == right,
    }
}

fn native_terms_equal(left: &IrTerm, right: &IrTerm) -> bool {
    match (left, right) {
        (IrTerm::Goto(left_block, left_args), IrTerm::Goto(right_block, right_args)) => {
            left_block == right_block && left_args == right_args
        }
        (
            IrTerm::If {
                cond: left_cond,
                then_b: left_then,
                else_b: left_else,
                origin: left_origin,
            },
            IrTerm::If {
                cond: right_cond,
                then_b: right_then,
                else_b: right_else,
                origin: right_origin,
            },
        ) => {
            left_cond == right_cond && left_then == right_then && left_else == right_else && left_origin == right_origin
        }
        (
            IrTerm::IfProperty {
                subject: left_subject,
                property: left_property,
                then_b: left_then,
                else_b: left_else,
            },
            IrTerm::IfProperty {
                subject: right_subject,
                property: right_property,
                then_b: right_then,
                else_b: right_else,
            },
        ) => {
            left_subject == right_subject
                && left_property == right_property
                && left_then == right_then
                && left_else == right_else
        }
        (
            IrTerm::Call {
                ident: left_ident,
                callee: left_callee,
                args: left_args,
                continuation: left_cont,
            },
            IrTerm::Call {
                ident: right_ident,
                callee: right_callee,
                args: right_args,
                continuation: right_cont,
            },
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_callee == right_callee
                && left_args == right_args
                && native_conts_equal(left_cont, right_cont)
        }
        (
            IrTerm::TailCall {
                ident: left_ident,
                callee: left_callee,
                args: left_args,
                is_back_edge: left_back_edge,
            },
            IrTerm::TailCall {
                ident: right_ident,
                callee: right_callee,
                args: right_args,
                is_back_edge: right_back_edge,
            },
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_callee == right_callee
                && left_args == right_args
                && left_back_edge == right_back_edge
        }
        (
            IrTerm::CallClosure {
                ident: left_ident,
                closure: left_closure,
                args: left_args,
                continuation: left_cont,
                check: left_check,
            },
            IrTerm::CallClosure {
                ident: right_ident,
                closure: right_closure,
                args: right_args,
                continuation: right_cont,
                check: right_check,
            },
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_closure == right_closure
                && left_check == right_check
                && left_args == right_args
                && native_conts_equal(left_cont, right_cont)
        }
        (
            IrTerm::TailCallClosure {
                ident: left_ident,
                closure: left_closure,
                args: left_args,
                check: left_check,
            },
            IrTerm::TailCallClosure {
                ident: right_ident,
                closure: right_closure,
                args: right_args,
                check: right_check,
            },
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_closure == right_closure
                && left_check == right_check
                && left_args == right_args
        }
        (IrTerm::Return(left_var), IrTerm::Return(right_var)) => left_var == right_var,
        (left @ IrTerm::Raise { .. }, right @ IrTerm::Raise { .. }) => left == right,
        (left @ IrTerm::Reraise { .. }, right @ IrTerm::Reraise { .. }) => left == right,
        (left @ IrTerm::RaiseUndefined { .. }, right @ IrTerm::RaiseUndefined { .. }) => left == right,
        (IrTerm::Unreachable, IrTerm::Unreachable) => true,
        (IrTerm::ReturnLanes(left_lanes), IrTerm::ReturnLanes(right_lanes)) => left_lanes == right_lanes,
        (
            IrTerm::ReceiveAnswer {
                clause: left_clause,
                values: left_values,
            },
            IrTerm::ReceiveAnswer {
                clause: right_clause,
                values: right_values,
            },
        ) => left_clause == right_clause && left_values == right_values,
        (
            IrTerm::Try {
                handler: left_handler,
                captures: left_captures,
                body: left_body,
                bottom: left_bottom,
            },
            IrTerm::Try {
                handler: right_handler,
                captures: right_captures,
                body: right_body,
                bottom: right_bottom,
            },
        ) => {
            left_handler == right_handler
                && left_captures == right_captures
                && left_body == right_body
                && left_bottom == right_bottom
        }
        (
            IrTerm::ReceiveMatched {
                ident: left_ident,
                matcher: left_matcher,
                clauses: left_clauses,
                after: left_after,
                pinned: left_pinned,
                captures: left_captures,
            },
            IrTerm::ReceiveMatched {
                ident: right_ident,
                matcher: right_matcher,
                clauses: right_clauses,
                after: right_after,
                pinned: right_pinned,
                captures: right_captures,
            },
        ) => {
            native_callsite_idents_equal(left_ident, right_ident)
                && left_matcher == right_matcher
                && left_clauses.len() == right_clauses.len()
                && left_clauses
                    .iter()
                    .zip(right_clauses.iter())
                    .all(|(left, right)| native_receive_clauses_equal(left, right))
                && native_receive_after_equal(left_after.as_ref(), right_after.as_ref())
                && left_pinned == right_pinned
                && left_captures == right_captures
        }
        _ => false,
    }
}

fn native_conts_equal(left: &IrCont, right: &IrCont) -> bool {
    left.fn_id == right.fn_id && left.captured == right.captured
}

fn native_receive_clauses_equal(left: &IrReceiveClause, right: &IrReceiveClause) -> bool {
    native_callsite_idents_equal(&left.ident, &right.ident)
        && left.arguments == right.arguments
        && left.roots == right.roots
        && left.projector == right.projector
        && left.body == right.body
        && left.span == right.span
}

fn native_receive_after_equal(left: Option<&IrReceiveAfter>, right: Option<&IrReceiveAfter>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => {
            native_callsite_idents_equal(&left.ident, &right.ident)
                && left.timeout == right.timeout
                && left.body == right.body
                && left.span == right.span
        }
        _ => false,
    }
}

fn native_external_call_edges_equal(left: &ExternalCallEdge, right: &ExternalCallEdge) -> bool {
    native_callsite_ids_equal(&left.callsite, &right.callsite) && left.target == right.target
}

fn native_callsite_ids_equal(left: &IrCallsiteId, right: &IrCallsiteId) -> bool {
    left.caller == right.caller && left.slot == right.slot && native_callsite_idents_equal(&left.ident, &right.ident)
}

fn native_callsite_idents_equal(left: &CallsiteIdent, right: &CallsiteIdent) -> bool {
    left.span() == right.span()
}
