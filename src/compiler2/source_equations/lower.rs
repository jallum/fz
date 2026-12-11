use super::stack::data::Primitive;
use super::stack::{ArgumentSlot, CellIndex};
use crate::ast::BitType;
use crate::compiler2::body::{ControlDestination, DirectCallee, SubjectOwner};
use crate::compiler2::{
    ControlEntryId, FactKey, FunctionId, LibraryModule, LoweredBody, LoweredStep, LoweredTail, ModuleId,
    NamespaceSymbol, Ty, Types, ValueId, ValueMap, World,
};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{
    ComparisonValue, DispatchNode, ListRegion, OutcomeId, ProjectionKind, Region, SubjectSource,
};
use crate::fast_hash::HashSet;
use crate::ground_value::GroundValue;
use crate::literal_term::LiteralTerm;
use crate::modules::identity::ModuleName;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    rc::Rc,
};

/// Why the stack solver declined a cycle. A seed's solution and a route's
/// `Reachable` keep it; the variants record which fact of the lowered cycle
/// the solver could not follow.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum StackProofFailure {
    /// A payload that is not the stack nests recursively.
    PayloadNestsRecursively,
    /// A module expression is not a known atom.
    ModuleExpressionUnknown,
    /// A module expression's atom is not a module name.
    ModuleExpressionInvalid,
    /// The named module has no settled interface.
    ModuleInterfaceUnsettled,
    /// The named module has no function binding for the call.
    ModuleFunctionUnbound,
    /// A lowered constructor in a stack component is not one the solver follows.
    UnsupportedConstructor,
    /// A closure call in a stack component has no known callee.
    UnknownClosureCall,
    /// A recursive call is not in tail position.
    RecursiveCallKeepsContinuation,
    /// A control exit is not one the solver follows.
    UnhandledControlExit,
    /// A result has no input value.
    MissingResultInput,
    /// The entry function is not a member of the stack component.
    EntryOutsideComponent,
    /// The stack carrier slot is beyond the function's arity.
    CarrierOutsideArity,
    /// Calls to one function inside a stack component differ in operand count.
    CallOperandCountChanges,
    /// An operand of the seed or of a call in the cycle holds a value the
    /// solver has no label for: the operand's place, and the value it saw.
    UnsupportedFiniteOperand { place: OperandPlace, value: Value },
    /// A finite operand index is beyond the operand list.
    OperandIndexOutOfRange,
    /// An observed function is not in the stack graph.
    ObservedFunctionOutsideGraph,
    /// An edge's destination is not in the stack graph.
    EdgeDestinationOutsideGraph,
    /// An edge's source is not in the stack graph.
    EdgeSourceOutsideGraph,
    /// The stack carrier slot is read by finite operand control.
    CarrierInFiniteControl,
    /// A guard on a whole stack suffix tests something other than empty or cons.
    UnsupportedStackGuard,
    /// A guard's subject is not a stack, argument or cell.
    UnsupportedGuardSubject,
    /// A transfer or entry has a different operand count than its function's arity.
    OperandCountDiffersFromArity,
    /// The carrier or a live operand slot is beyond the function's arity.
    OperandOutsideArity,
    /// An entry's function is not in the stack graph.
    EntryOutsideGraph,
    /// An entry's stack is not a finite proper list.
    EntryStackNotFiniteList,
    /// An outgoing stack does not keep the preserved suffix.
    OutgoingStackReplacesSuffix,
    /// The finite stack solver rejected its graph.
    Stack(super::stack::Error),
    /// Materializing the finite data equations failed.
    Data(super::stack::data::DataError),
}

/// Where an operand the stack solver reads sits.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum OperandPlace {
    /// The seed's live operand in this argument slot.
    SeedArgument(ArgumentSlot),
    /// The seed stack's cell at this depth.
    SeedCell(usize),
    /// An operand of a call in the cycle: the calling function, the call's
    /// control entry, and the path from the call's arguments to the operand.
    Call {
        function: FunctionId,
        entry: ControlEntryId,
        path: Vec<usize>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Value {
    Literal(GroundValue),
    Empty,
    Tuple(Vec<Value>),
    Cons(Rc<(Value, Value)>),
    Map(Vec<(Value, Value)>),
    Callable(FunctionId, usize, Ty),
    Kind(Ty),
    Argument(ArgumentSlot),
    Stack(CellIndex),
    Cell(CellIndex),
    Primitive(Primitive, Rc<Value>),
    Opaque,
}
#[derive(Default)]
pub(super) struct ProofReads {
    sources: BTreeSet<FunctionId>,
    bodies: BTreeSet<FunctionId>,
    settled_bodies: BTreeSet<FunctionId>,
    contracts: BTreeSet<FunctionId>,
    interfaces: BTreeSet<ModuleId>,
}

impl ProofReads {
    pub(super) fn requires_settlement(&self, fact: &FactKey) -> bool {
        matches!(fact, FactKey::LoweredBody(function) if self.settled_bodies.contains(function))
    }

    pub(super) fn facts(&self) -> impl Iterator<Item = FactKey> + '_ {
        self.sources
            .iter()
            .copied()
            .map(FactKey::FunctionSource)
            .chain(self.bodies.iter().copied().map(FactKey::LoweredBody))
            .chain(self.interfaces.iter().copied().map(FactKey::ModuleInterface))
            .chain(self.contracts.iter().copied().map(FactKey::FunctionContract))
    }
}

// Dispatch can spell one runtime atom or byte-aligned binary in two ways.
// An arbitrary bitstring is still a separate abstract type, never a literal.
pub(super) fn runtime_literal(value: &GroundValue) -> GroundValue {
    match value {
        GroundValue::Atom(name) => GroundValue::from_atom_name(name),
        GroundValue::Utf8Binary(bytes) => GroundValue::Binary(bytes.clone()),
        _ => value.clone(),
    }
}

impl Value {
    fn list(items: impl DoubleEndedIterator<Item = Value>, tail: Value) -> Value {
        items.rfold(tail, |tail, head| Value::Cons(Rc::new((head, tail))))
    }
    fn literal(term: &LiteralTerm) -> Self {
        match term {
            LiteralTerm::Ground(g) => Self::Literal(runtime_literal(g)),
            LiteralTerm::Tuple(xs) => Self::Tuple(xs.iter().map(Self::literal).collect()),
            LiteralTerm::List(xs) => Self::list(xs.iter().map(Self::literal), Self::Empty),
            LiteralTerm::Map(xs) => Self::Map(xs.iter().map(|(k, v)| (Self::literal(k), Self::literal(v))).collect()),
            LiteralTerm::Function { .. } => Self::Opaque,
        }
    }
    /// Field `index` of this value: a tuple literal's own field, or a
    /// projection of a cell or argument the solver tracks.
    fn field(&self, index: usize) -> Self {
        match self {
            Self::Tuple(fields) => fields.get(index).cloned().unwrap_or(Self::Opaque),
            Self::Cell(_) | Self::Argument(_) => Self::Primitive(Primitive::Field(index), Rc::new(self.clone())),
            _ => Self::Opaque,
        }
    }
    /// Whether a test on this value is a test on something the solver
    /// follows: the stack, one of its cells, an argument, or a field of a
    /// cell or argument.
    fn is_followed(&self) -> bool {
        match self {
            Self::Stack(_) | Self::Cell(_) | Self::Argument(_) => true,
            Self::Primitive(Primitive::Field(_), whole) => matches!(**whole, Self::Cell(_) | Self::Argument(_)),
            _ => false,
        }
    }
    fn binary(&self, world: &mut World) -> bool {
        match self {
            Self::Literal(GroundValue::Binary(_) | GroundValue::Utf8Binary(_)) => true,
            Self::Kind(ty) => {
                let t = world.types_mut();
                let b = t.str_t();
                t.is_subtype(ty, &b)
            }
            _ => false,
        }
    }
    fn project(&self, world: &mut World, kind: &ProjectionKind) -> Self {
        match (self, kind) {
            (s, ProjectionKind::TupleField(i)) => s.field(*i as usize),
            (Self::Stack(i), ProjectionKind::ListTail) => Self::Stack(CellIndex(i.0 + 1)),
            (Self::Stack(i), ProjectionKind::ListHead) => Self::Cell(*i),
            (Self::Cons(pair), ProjectionKind::ListTail) => pair.1.clone(),
            (Self::Cons(pair), ProjectionKind::ListHead) => pair.0.clone(),
            (_, ProjectionKind::BitstringField(e)) => Self::Kind(match e.spec.kind {
                BitType::Binary => world.types_mut().str_t(),
                BitType::Bits => world.types_mut().bitstring(),
                BitType::Float => world.types_mut().float(),
                _ => world.types_mut().int(),
            }),
            _ => Self::Opaque,
        }
    }
    fn category(&self, world: &mut World) -> Option<Ty> {
        let t = world.types_mut();
        Some(match self {
            Self::Kind(ty) => *ty,
            Self::Callable(_, _, ty) => *ty,
            Self::Literal(value) => ground_type(t, value),
            Self::Map(_) => t.map_top(),
            Self::Empty => t.empty_list(),
            Self::Tuple(xs) => {
                let any = t.any();
                t.tuple(&vec![any; xs.len()])
            }
            Self::Cons(_) => {
                let any = t.any();
                t.cons_cell(any, any)
            }
            _ => return None,
        })
    }
    fn ground(&self) -> bool {
        match self {
            Self::Literal(_) | Self::Empty | Self::Callable(..) => true,
            Self::Tuple(xs) => xs.iter().all(Self::ground),
            _ => false,
        }
    }
}

/// The type a ground value is classified under: its own atom, boolean or nil,
/// but the whole kind for numbers and binaries.
pub(super) fn ground_type(types: &mut Types, value: &GroundValue) -> Ty {
    match value {
        GroundValue::Int(_) => types.int(),
        GroundValue::Float(_) => types.float(),
        GroundValue::Atom(name) => types.atom_lit(name),
        GroundValue::Bool(value) => types.bool_lit(*value),
        GroundValue::Nil => types.nil(),
        GroundValue::Binary(_) | GroundValue::Utf8Binary(_) => types.str_t(),
    }
}

/// What the solver knows of whether a value passes a guard's region.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardAnswer {
    /// Neither outcome is proven.
    Unknown,
    /// The value passes the region.
    Holds,
    /// The value fails the region.
    Fails,
}

impl GuardAnswer {
    pub(super) fn proven(holds: bool) -> Self {
        if holds { Self::Holds } else { Self::Fails }
    }

    /// What the guard type `guard` says of a value known to have type `ty`.
    pub(super) fn of_type(types: &mut Types, ty: &Ty, guard: &Ty) -> Self {
        if types.is_subtype(ty, guard) {
            Self::Holds
        } else if types.is_disjoint(ty, guard) {
            Self::Fails
        } else {
            Self::Unknown
        }
    }

    /// Whether the branch taken when the guard's outcome is `pass` cannot be taken.
    pub(super) fn rules_out(self, pass: bool) -> bool {
        matches!((self, pass), (Self::Holds, false) | (Self::Fails, true))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(super) struct Guard(pub Value, pub Region<Ty>, pub bool);
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Edge {
    pub source: FunctionId,
    pub destination: FunctionId,
    pub site: ControlEntryId,
    pub tests: Vec<Guard>,
    pub operands: Vec<Value>,
}

struct DecisionPaths {
    subjects: Vec<Value>,
    branches: Vec<(Option<OutcomeId>, Vec<Guard>)>,
}

fn decide(world: &mut World, plan: &PatternDispatchPlan<Ty>, inputs: &[Value]) -> DecisionPaths {
    let mut subjects: Vec<Value> = vec![];
    for s in &plan.graph.subjects {
        let value = match &s.source {
            SubjectSource::Input { ordinal } => inputs.get(*ordinal as usize).cloned().unwrap_or(Value::Opaque),
            SubjectSource::Projection(p) => subjects[p.source.0 as usize].project(world, &p.kind),
        };
        subjects.push(value);
    }
    let mut todo = vec![(plan.graph.root, Vec::new())];
    let mut branches = Vec::new();
    // The caller consumes the decisions in reverse. Keep the first
    // occurrence it would have seen when equivalent paths meet.
    let mut joins = HashSet::default();
    while let Some((node, tests)) = todo.pop() {
        if plan.graph.is_join(node) && !joins.insert((node, tests.clone())) {
            continue;
        }
        match plan.graph.node(node).unwrap() {
            DispatchNode::Fail => branches.push((None, tests)),
            DispatchNode::Outcome { outcome, .. } => branches.push((Some(*outcome), tests)),
            DispatchNode::Test {
                predicate,
                on_match,
                on_miss,
            } => {
                let subject = &subjects[predicate.subject.0 as usize];
                let region = &predicate.region;
                let known = known_guard(world, subject, region);
                for (branch, pass) in [(on_miss, false), (on_match, true)] {
                    if known.rules_out(pass) {
                        continue;
                    }
                    let mut next = tests.clone();
                    if subject.is_followed() {
                        next.push(Guard(subject.clone(), region.clone(), pass));
                    }
                    todo.push((branch.target, next));
                }
            }
        }
    }
    branches.reverse();
    DecisionPaths { subjects, branches }
}

fn known_guard(world: &mut World, subject: &Value, region: &Region<Ty>) -> GuardAnswer {
    match (subject, region) {
        (Value::Literal(v), Region::Equal(ComparisonValue::Const(x))) => {
            GuardAnswer::proven(runtime_literal(v) == runtime_literal(x))
        }
        (Value::Tuple(xs), Region::TupleArity(k)) => GuardAnswer::proven(xs.len() == *k as usize),
        (Value::Callable(_, actual, _), Region::Arity(k)) => GuardAnswer::proven(*actual == *k as usize),
        (Value::Empty | Value::Cons(_), Region::List(kind)) => GuardAnswer::proven(matches!(
            (subject, kind),
            (Value::Empty, ListRegion::Empty) | (Value::Cons(_), ListRegion::Cons)
        )),
        (v, Region::Type(k)) => v
            .category(world)
            .map(|t| GuardAnswer::of_type(world.types_mut(), &t, k))
            .unwrap_or(GuardAnswer::Unknown),
        (Value::Kind(ty), Region::Equal(ComparisonValue::Const(g))) => Value::Literal(g.clone())
            .category(world)
            .filter(|t| world.types_mut().is_disjoint(ty, t))
            .map_or(GuardAnswer::Unknown, |_| GuardAnswer::Fails),
        (Value::Literal(_) | Value::Empty | Value::Tuple(_) | Value::Cons(_) | Value::Map(_), Region::Arity(_)) => {
            GuardAnswer::Fails
        }
        (Value::Literal(_) | Value::Callable(..), Region::TupleArity(_) | Region::List(_)) => GuardAnswer::Fails,
        (
            Value::Callable(..) | Value::Tuple(_) | Value::Cons(_) | Value::Empty | Value::Map(_),
            Region::Equal(ComparisonValue::Const(_)),
        ) => GuardAnswer::Fails,
        _ => GuardAnswer::Unknown,
    }
}

fn builtin_name<'a>(
    world: &'a World,
    function: FunctionId,
    reads: &mut ProofReads,
) -> Option<(Option<LibraryModule>, &'a str)> {
    reads.sources.insert(function);
    let source = world.function_source(function)?;
    if !world.is_bootstrap(source.owner) || source.variadic || source.declared_root().is_none() {
        return None;
    }
    let module = LibraryModule::of(world.module_name(source.owner_module)?);
    let name = world.function_ref(function).source_name()?;
    Some((module, name))
}

fn fixed_callee(
    world: &mut World,
    callee: &DirectCallee,
    env: &ValueMap<Value>,
    arity: usize,
    reads: &mut ProofReads,
) -> Result<FunctionId, StackProofFailure> {
    match callee {
        DirectCallee::Function(f) => Ok(*f),
        DirectCallee::ModuleValue { module, function } => {
            let Some(Value::Literal(GroundValue::Atom(atom))) = env.get(module) else {
                return Err(StackProofFailure::ModuleExpressionUnknown);
            };
            let name = ModuleName::from_atom_name(atom).ok_or(StackProofFailure::ModuleExpressionInvalid)?;
            let module = world.reference_module(name);
            reads.interfaces.insert(module);
            if world.module_interface_revision(module).is_none() {
                return Err(StackProofFailure::ModuleInterfaceUnsettled);
            }
            match world.lookup_module_callable(module, function, arity) {
                Some(NamespaceSymbol::Function(f)) => Ok(f),
                _ => Err(StackProofFailure::ModuleFunctionUnbound),
            }
        }
    }
}

fn constant_helper(world: &World, function: FunctionId, reads: &mut ProofReads) -> Option<Value> {
    if world.function_arity(function) != 0 {
        return None;
    }
    let fact = FactKey::LoweredBody(function);
    reads.bodies.insert(function);
    reads.settled_bodies.insert(function);
    if !world.fact_is_settled(&fact) {
        return None;
    }
    let body = world.lowered_body(function);
    let LoweredBody::Clauses { entries, clauses, .. } = &*body;
    let [clause] = clauses.as_slice() else {
        return None;
    };
    if !clause.params.is_empty() || !clause.arguments.is_empty() {
        return None;
    }
    let plan = body.decision_plan(SubjectOwner::Clause(0));
    let Some(DispatchNode::Outcome { outcome, .. }) = plan.graph.node(plan.graph.root) else {
        return None;
    };
    if plan.body_id(*outcome) != 0 {
        return None;
    }
    let entry = entries.get(clause.entry.as_u32() as usize)?;
    let [
        LoweredStep::Const {
            value,
            literal: LiteralTerm::Ground(literal),
        },
    ] = entry.steps.as_slice()
    else {
        return None;
    };
    let LoweredTail::Value {
        value: result,
        dest: ControlDestination::Return,
    } = &entry.tail
    else {
        return None;
    };
    (*result == *value).then(|| Value::Literal(runtime_literal(literal)))
}

fn scalar_bound(world: &mut World, value: &Value, inputs: &[ArgumentFact]) -> Option<Ty> {
    let ty = match value {
        Value::Argument(slot) => return inputs.get(slot.0)?.scalar,
        Value::Literal(_) | Value::Kind(_) => value.category(world)?,
        _ => return None,
    };
    let types = world.types();
    (types.is_integer(&ty) || types.is_floating(&ty) || types.is_bitstring(&ty) || types.is_atom_type(&ty))
        .then_some(ty)
}

/// What a call the solver does not follow can return, read from its declared
/// contract: the union of its clauses' results, when none of them names a type
/// variable. The arguments are not applied, so this is everything the contract
/// says the function may return.
fn contract_result(world: &mut World, reads: &mut ProofReads, function: FunctionId) -> Option<Ty> {
    if !world.function_declares_contract(function) {
        return None;
    }
    reads.contracts.insert(function);
    let (contract, types) = world.function_contract_and_types_mut(function)?;
    let results = contract
        .arrows
        .iter()
        .map(|clause| types.arrow_result(&clause.arrow))
        .collect::<Option<Vec<_>>>()?;
    if results.iter().any(|result| types.has_vars(result)) {
        return None;
    }
    let (&first, rest) = results.split_first()?;
    Some(rest.iter().fold(first, |union, &result| types.union(union, result)))
}

fn scalar_contract(
    world: &mut World,
    reads: &mut ProofReads,
    function: FunctionId,
    operands: &[Value],
    inputs: &[ArgumentFact],
) -> Option<Ty> {
    if !world.function_declares_contract(function) {
        return None;
    }
    let args = operands
        .iter()
        .map(|value| scalar_bound(world, value, inputs))
        .collect::<Option<Vec<_>>>()?;
    reads.contracts.insert(function);
    let (contract, types) = world.function_contract_and_types_mut(function)?;
    if contract
        .arrows
        .iter()
        .any(|clause| types.has_vars(&clause.arrow) || !clause.protocol_domain_obligations.is_empty())
    {
        return None;
    }
    let result = contract.apply(types, &args).result?;
    scalar_bound(world, &Value::Kind(result), &[])
}

fn call_result(
    function: FunctionId,
    args: &[Value],
    input_bounds: &[ArgumentFact],
    world: &mut World,
    reads: &mut ProofReads,
) -> Option<Value> {
    let Some((module, name)) = builtin_name(world, function, reads) else {
        let value = constant_helper(world, function, reads)
            .or_else(|| contract_result(world, reads, function).map(Value::Kind))
            .unwrap_or(Value::Opaque);
        return Some(value);
    };
    let result = match (module, name, args) {
        (Some(LibraryModule::Kernel), "__construction_failed__", _)
        | (Some(LibraryModule::Erlang), "error" | "raise", _) => return None,
        (Some(LibraryModule::Erlang), "element", [Value::Literal(GroundValue::Int(i)), v]) if *i > 0 => {
            v.field((*i - 1) as usize)
        }
        (Some(LibraryModule::Erlang), "setelement", [Value::Literal(GroundValue::Int(i)), Value::Tuple(xs), v]) => {
            let mut xs = xs.clone();
            let index = usize::try_from(*i).ok()?.checked_sub(1)?;
            *xs.get_mut(index)? = v.clone();
            Value::Tuple(xs)
        }
        (Some(LibraryModule::Lists), "reverse", [v]) => Value::Primitive(Primitive::Reverse, Rc::new(v.clone())),
        (Some(LibraryModule::Maps), "from_list", [v]) => Value::Primitive(Primitive::FromList, Rc::new(v.clone())),
        _ => scalar_contract(world, reads, function, args, input_bounds)
            .or_else(|| contract_result(world, reads, function))
            .map(Value::Kind)
            .unwrap_or(Value::Opaque),
    };
    Some(result)
}

fn named(world: &World, function: FunctionId, ty: Ty, reads: &mut ProofReads) -> Value {
    reads.sources.insert(function);
    match world.function_source(function) {
        Some(source) if !source.variadic && source.capture_params.is_empty() => {
            Value::Callable(function, world.function_arity(function), ty)
        }
        _ => Value::Opaque,
    }
}

fn lower_step(
    world: &mut World,
    step: &LoweredStep,
    env: &ValueMap<Value>,
    reads: &mut ProofReads,
) -> Result<Option<(ValueId, Value)>, StackProofFailure> {
    let load = |value: &ValueId| env.get(value).cloned().unwrap_or(Value::Opaque);
    Ok(Some(match step {
        LoweredStep::Const { value, literal } => (*value, Value::literal(literal)),
        LoweredStep::Tuple { value, items } => (
            *value,
            Value::Tuple(items.iter().map(|item| load(&item.value)).collect()),
        ),
        LoweredStep::List { value, items, tail, .. } => (
            *value,
            Value::list(items.iter().map(load), tail.as_ref().map(load).unwrap_or(Value::Empty)),
        ),
        LoweredStep::Map { value, entries } => (
            *value,
            Value::Map(
                entries
                    .iter()
                    .map(|(key, value)| (load(&key.value), load(value)))
                    .collect(),
            ),
        ),
        LoweredStep::FunctionRef { value, function } => {
            let ty = world.fn_ref_ty(*function);
            (*value, named(world, *function, ty, reads))
        }
        LoweredStep::Lambda {
            value,
            function,
            captures,
        } => (
            *value,
            if captures.is_empty() {
                let ty = world.closure_ty(*function, Vec::new());
                named(world, *function, ty, reads)
            } else {
                Value::Opaque
            },
        ),
        LoweredStep::Bitstring { value, fields } => {
            let alignment = fields.iter().try_fold(0, |bits, field| {
                let next = field.spec.bit_remainder(load(&field.value).binary(world))?;
                Some((bits + next % 8) % 8)
            });
            (*value, Value::Kind(world.types_mut().bitstring_of_len(alignment)))
        }
        LoweredStep::BinaryOp { value, .. } | LoweredStep::UnaryOp { value, .. } => (*value, Value::Opaque),
        LoweredStep::PopHandler => return Ok(None),
        _ => return Err(StackProofFailure::UnsupportedConstructor),
    }))
}

fn closure_callee(value: Value, arity: usize) -> Result<Option<FunctionId>, StackProofFailure> {
    match value {
        Value::Callable(function, function_arity, _) if function_arity == arity => Ok(Some(function)),
        Value::Callable(..) | Value::Literal(_) | Value::Empty | Value::Tuple(_) | Value::Cons(_) | Value::Map(_) => {
            Ok(None)
        }
        _ => Err(StackProofFailure::UnknownClosureCall),
    }
}

fn extract(
    world: &mut World,
    source: FunctionId,
    args: &[Value],
    members: &BTreeSet<FunctionId>,
    bounds: &[ArgumentFact],
    reads: &mut ProofReads,
) -> Result<Vec<Edge>, StackProofFailure> {
    reads.bodies.insert(source);
    let body = world.lowered_body(source);
    let LoweredBody::Clauses { entries, clauses, .. } = &*body;
    let plan = body.decision_plan(SubjectOwner::Clause(0));
    let mut todo = vec![];
    let decision = decide(world, plan, args);
    for (out, tests) in decision.branches {
        let Some(out) = out else { continue };
        let c = &clauses[plan.body_id(out) as usize];
        let mut env = ValueMap::with_capacity(body.value_count());
        for (p, v) in c.params.iter().zip(args) {
            env.insert(*p, v.clone());
        }
        for bind in &c.arguments {
            env.insert(bind.parameter, decision.subjects[bind.subject.0 as usize].clone());
        }
        todo.push((c.entry, env, tests));
    }
    let mut edges = vec![];
    let mut resumes = HashSet::default();
    while let Some((pc, mut env, tests)) = todo.pop() {
        let current = &entries[pc.as_u32() as usize];
        if let Some(result) = current.origin.input_value() {
            // Captures, parameters and the delivered result are the values
            // available on entry. Other environment bindings are out of scope.
            let inputs = current
                .captures
                .iter()
                .chain(&current.params)
                .chain([&result])
                .map(|id| env.get(id).cloned().unwrap_or(Value::Opaque))
                .collect::<Vec<_>>();
            if !resumes.insert((pc, inputs, tests.clone())) {
                continue;
            }
        }
        for step in &current.steps {
            if let Some((value, lowered)) = lower_step(world, step, &env, reads)? {
                env.insert(value, lowered);
            }
        }
        let load = |value: &ValueId| env.get(value).cloned().unwrap_or(Value::Opaque);
        let mut delivery = None;
        match &current.tail {
            LoweredTail::Dispatch { inputs, dispatch, .. } => {
                let inputs = inputs.iter().map(load).collect::<Vec<_>>();
                let decision = decide(world, &dispatch.plan, &inputs);
                for (out, conditions) in decision.branches {
                    let mut local = env.clone();
                    let target = if let Some(out) = out {
                        let arm = dispatch.outcome(out);
                        for bind in &arm.arguments {
                            local.insert(bind.parameter, decision.subjects[bind.subject.0 as usize].clone());
                        }
                        Some(arm.target)
                    } else {
                        dispatch.miss_entry
                    };
                    if let Some(target) = target {
                        todo.push((target, local, tests.iter().cloned().chain(conditions).collect()));
                    }
                }
            }
            LoweredTail::DirectCall { args, dest, .. } | LoweredTail::ClosureCall { args, dest, .. } => {
                let function = match &current.tail {
                    LoweredTail::DirectCall { callee, .. } => fixed_callee(world, callee, &env, args.len(), reads)?,
                    LoweredTail::ClosureCall { callee, .. } => {
                        let Some(function) = closure_callee(load(callee), args.len())? else {
                            continue;
                        };
                        function
                    }
                    _ => unreachable!("matched call tail"),
                };
                let operands = args.iter().map(|arg| load(&arg.value)).collect::<Vec<_>>();
                if members.contains(&function) {
                    if !matches!(dest, ControlDestination::Return) {
                        return Err(StackProofFailure::RecursiveCallKeepsContinuation);
                    }
                    edges.push(Edge {
                        source,
                        destination: function,
                        site: pc,
                        tests,
                        operands,
                    });
                } else if let ControlDestination::Deliver(next) = dest {
                    delivery =
                        call_result(function, &operands, bounds, world, reads).map(|value| (*next, value, tests));
                }
            }
            LoweredTail::Value {
                value,
                dest: ControlDestination::Deliver(next),
            } => delivery = Some((*next, load(value), tests)),
            LoweredTail::If {
                then_entry, else_entry, ..
            } => {
                todo.push((*then_entry, env.clone(), tests.clone()));
                todo.push((*else_entry, env, tests));
                continue;
            }
            LoweredTail::Try { body, handler, .. } => {
                todo.push((*body, env.clone(), tests.clone()));
                todo.push((*handler, env, tests));
                continue;
            }
            LoweredTail::Unreachable | LoweredTail::Value { .. } => {}
            _ => return Err(StackProofFailure::UnhandledControlExit),
        }
        if let Some((next, val, conditions)) = delivery {
            let result = entries[next.as_u32() as usize]
                .origin
                .input_value()
                .ok_or(StackProofFailure::MissingResultInput)?;
            env.insert(result, val);
            todo.push((next, env, conditions));
        }
    }
    Ok(edges)
}

/// The value and the scalar domain common to all arrivals. Losing a literal
/// can still leave a useful type, as when successive offsets are integers.
#[derive(Default)]
struct ArgumentFact {
    literal: Option<Value>,
    scalar: Option<Ty>,
}

impl ArgumentFact {
    fn of(world: &mut World, value: &Value, inputs: &[Self]) -> Self {
        Self {
            literal: value.ground().then(|| value.clone()),
            scalar: scalar_bound(world, value, inputs),
        }
    }

    fn add_arrival(&mut self, next: Self) -> bool {
        fn retain_common<T: PartialEq>(known: &mut Option<T>, next: Option<T>) -> bool {
            if known.is_some() && *known != next {
                *known = None;
                true
            } else {
                false
            }
        }
        let lost_literal = retain_common(&mut self.literal, next.literal);
        retain_common(&mut self.scalar, next.scalar) || lost_literal
    }
}

#[derive(Default)]
pub(super) struct ScalarBounds(BTreeMap<FunctionId, Vec<Option<Ty>>>);

impl ScalarBounds {
    pub(super) fn get(&self, function: FunctionId, slot: ArgumentSlot) -> Option<Ty> {
        self.0.get(&function)?.get(slot.0).copied().flatten()
    }
}

pub(super) fn templates(
    world: &mut World,
    members: &BTreeMap<FunctionId, ArgumentSlot>,
    from: FunctionId,
    operands: &[Value],
    reads: &mut ProofReads,
) -> Result<(Vec<Edge>, ScalarBounds), StackProofFailure> {
    let group = members.keys().copied().collect::<BTreeSet<_>>();
    let initial = operands
        .iter()
        .map(|value| ArgumentFact::of(world, value, &[]))
        .collect::<Vec<_>>();
    let mut known = BTreeMap::from([(from, initial)]);
    let mut pending = VecDeque::from([from]);
    let mut transfers = BTreeMap::new();
    while let Some(function) = pending.pop_front() {
        let inputs = &known[&function];
        let mut arguments = inputs
            .iter()
            .enumerate()
            .map(|(index, fact)| fact.literal.clone().unwrap_or(Value::Argument(ArgumentSlot(index))))
            .collect::<Vec<_>>();
        let carrier = *members.get(&function).ok_or(StackProofFailure::EntryOutsideComponent)?;
        *arguments
            .get_mut(carrier.0)
            .ok_or(StackProofFailure::CarrierOutsideArity)? = Value::Stack(CellIndex(0));
        let rows = extract(world, function, &arguments, &group, inputs, reads)?;
        let incoming = rows
            .iter()
            .map(|edge| {
                (
                    edge.destination,
                    edge.operands
                        .iter()
                        .map(|value| ArgumentFact::of(world, value, inputs))
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        for (destination, row) in incoming {
            let changed = match known.entry(destination) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(row);
                    true
                }
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    if entry.get().len() != row.len() {
                        return Err(StackProofFailure::CallOperandCountChanges);
                    }
                    let mut changed = false;
                    for (old, new) in entry.get_mut().iter_mut().zip(row) {
                        changed |= old.add_arrival(new);
                    }
                    changed
                }
            };
            if changed && !pending.contains(&destination) {
                pending.push_back(destination);
            }
        }
        transfers.insert(function, rows);
    }
    let bounds = ScalarBounds(
        known
            .into_iter()
            .map(|(function, args)| (function, args.into_iter().map(|fact| fact.scalar).collect()))
            .collect(),
    );
    let mut output = Vec::new();
    for edge in transfers.into_values().flatten() {
        if !output.contains(&edge) {
            output.push(edge);
        }
    }
    Ok((output, bounds))
}

pub(super) fn operand(world: &mut World, ty: Ty, open: &mut BTreeSet<Ty>, reads: &mut ProofReads) -> Value {
    if world.types_mut().empty_list() == ty {
        return Value::Empty;
    }
    if let Some(lit) = world.types().closure_lit_parts(&ty) {
        if lit.captures.is_empty() {
            return named(world, FunctionId::from_closure_target(lit.target), ty, reads);
        }
        return Value::Opaque;
    }
    let atoms = world.types().atom_literals(&ty);
    if let [atom] = atoms.as_slice() {
        let value = world.types_mut().atom_lit(atom);
        if world.types().is_equivalent(&ty, &value) {
            return Value::Literal(GroundValue::from_atom_name(atom));
        }
    }
    if let Some(arity) = world.types().exact_tuple_arity(&ty)
        && open.insert(ty)
    {
        let fields = (0..arity)
            .map(|n| world.types_mut().tuple_field_type(&ty, n))
            .collect::<Vec<_>>();
        let product = world.types_mut().tuple(&fields);
        let exact = world.types().is_equivalent(&ty, &product);
        let value = if exact {
            Value::Tuple(fields.into_iter().map(|f| operand(world, f, open, reads)).collect())
        } else {
            Value::Kind(ty)
        };
        open.remove(&ty);
        return value;
    }
    if let Some(cells) = world.types_mut().exact_list_cells(&ty) {
        let cells = cells
            .into_iter()
            .map(|cell| operand(world, cell, open, reads))
            .collect::<Vec<_>>();
        return Value::list(cells.into_iter(), Value::Empty);
    }
    Value::Kind(ty)
}

#[cfg(test)]
#[path = "lower_test.rs"]
mod lower_test;
