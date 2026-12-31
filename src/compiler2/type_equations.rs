//! One activation's type equations, as its analysis built them.
//!
//! A function's lowered body states the equations of its types. Every value
//! the body builds is a term over the function's parameters, every call hands
//! such terms to a callee and takes the callee's answer, and every returning
//! tail adds a term to the function's return. An activation's analysis gives
//! each of those terms a type. `ActivationEquations` reads both from `World`
//! and lays them side by side: the term the source states, and the type that
//! was built for it.
//!
//! Terms are written over `p0`, `p1`, ... for the function's parameters. A
//! value a pattern binds is the path it was read along (`p2.tail.head`), a
//! value a step builds is that step over its operands (`[p3 | p2]`), and a
//! value a call answers is the call (`J.key/3(p0.rest, [], p2)`). A value
//! none of these define is written by its id.

use crate::dispatch_matrix::ProjectionKind;
use crate::fast_hash::HashMap;

use std::rc::Rc;

use super::body::{
    CallArg, CallSiteId, ControlDestination, DirectCallee, LoweredBody, LoweredEntry, LoweredMapKey, LoweredStep,
    LoweredTail, OpenConstructor, OutcomeArgument, SubjectOriginRoot, SubjectOwner, ValueId,
};
use super::identity::ActivationKey;
use super::semantic::{ActivationAnalysis, CallSiteKey, PathResult};
use super::types::Ty;
use super::world::World;

/// A term over a function's parameters and the type an analysis gave it.
/// `ty` is `None` where the analysis typed nothing: a value in a clause its
/// inputs never reach.
#[derive(Debug)]
pub(crate) struct TypedTerm {
    pub(crate) term: String,
    pub(crate) ty: Option<Ty>,
}

/// One call the activation reaches: what it hands the callee, and what the
/// callee hands back.
#[derive(Debug)]
pub(crate) struct CallEquation {
    pub(crate) callee: String,
    pub(crate) arguments: Vec<TypedTerm>,
    /// `None` while the call names no callee.
    pub(crate) answer: Option<PathResult>,
}

/// What one analysis of one activation stood on: the rows it read, the type
/// it gave each term of the body those rows reach, and the return standing
/// when it was asked.
#[derive(Debug)]
pub(crate) struct ActivationEquations {
    pub(crate) function: String,
    /// The input rows the analysis read: one type per parameter in each.
    pub(crate) rows: Vec<Rc<[Ty]>>,
    /// Each parameter, and each value a reached pattern reads out of one.
    pub(crate) reads: Vec<TypedTerm>,
    /// Every value a reached step builds.
    pub(crate) built: Vec<TypedTerm>,
    pub(crate) calls: Vec<CallEquation>,
    /// What each reached returning tail hands back.
    pub(crate) answers: Vec<TypedTerm>,
    /// The activation's standing return: the join of every answer so far, or
    /// why there is none.
    pub(crate) return_answer: Option<PathResult>,
}

impl ActivationEquations {
    /// `None` until the activation has an analysis.
    pub(crate) fn of(world: &World, activation: &ActivationKey) -> Option<Self> {
        let analysis = world.activation_analysis(activation)?;
        let body = world.lowered_body_if_defined(activation.function)?;
        let reader = Reader {
            world,
            activation,
            analysis,
            body: &body,
            terms: Terms::of(world, &body),
        };
        Some(Self {
            function: super::canon::function_label(world, activation.function),
            rows: analysis.input_rows.clone(),
            reads: reader.reads(),
            built: reader.built(),
            calls: reader.calls(),
            answers: reader.answers(),
            return_answer: world.activation_return_evidence(activation),
        })
    }

    /// The equations as text, one statement a line, types in their display
    /// form: the function, then its rows, reads, builds, calls, answers and
    /// return.
    pub(crate) fn render(&self, world: &World) -> Vec<String> {
        let ty = |ty: &Option<Ty>| match ty {
            Some(ty) => world.types().display(ty),
            None => "-".to_string(),
        };
        let answered = |answer: &Option<PathResult>| match answer {
            Some(PathResult::Value(ty)) => world.types().display(ty),
            Some(PathResult::ValueSoFar(ty, why)) => {
                format!("{} so far ({})", world.types().display(ty), why.name())
            }
            Some(answer) => {
                let (kind, why) = answer.kind();
                format!("- ({kind}: {why})")
            }
            None => "-".to_string(),
        };
        let typed = |typed: &TypedTerm| format!("{} : {}", typed.term, ty(&typed.ty));
        let mut lines = vec![format!("function {}", self.function)];
        for row in &self.rows {
            let row: Vec<String> = row.iter().map(|column| world.types().display(column)).collect();
            lines.push(format!("row ({})", row.join(", ")));
        }
        lines.extend(self.reads.iter().map(|read| format!("read {}", typed(read))));
        lines.extend(self.built.iter().map(|built| format!("build {}", typed(built))));
        for call in &self.calls {
            let arguments: Vec<String> = call.arguments.iter().map(typed).collect();
            lines.push(format!(
                "call {}({}) -> {}",
                call.callee,
                arguments.join(", "),
                answered(&call.answer)
            ));
        }
        lines.extend(self.answers.iter().map(|answer| format!("answer {}", typed(answer))));
        lines.push(format!("return {}", answered(&self.return_answer)));
        lines
    }
}

struct Reader<'a> {
    world: &'a World,
    activation: &'a ActivationKey,
    analysis: &'a ActivationAnalysis,
    body: &'a LoweredBody,
    terms: Terms<'a>,
}

impl Reader<'_> {
    fn typed(&self, value: ValueId) -> TypedTerm {
        TypedTerm {
            term: self.terms.term(value),
            ty: self.analysis.value_types.get(&value).copied(),
        }
    }

    fn reached_entries(&self) -> impl Iterator<Item = &LoweredEntry> {
        let LoweredBody::Clauses { entries, .. } = self.body;
        self.analysis
            .reachable_entries
            .iter()
            .map(|entry| &entries[entry.as_u32() as usize])
    }

    fn reads(&self) -> Vec<TypedTerm> {
        let mut reads: Vec<ValueId> = self
            .terms
            .read
            .keys()
            .copied()
            .filter(|value| self.analysis.value_types.contains_key(value))
            .collect();
        reads.sort();
        reads.into_iter().map(|value| self.typed(value)).collect()
    }

    fn built(&self) -> Vec<TypedTerm> {
        self.reached_entries()
            .flat_map(|entry| entry.steps.iter().filter_map(built_value))
            .map(|value| self.typed(value))
            .collect()
    }

    fn calls(&self) -> Vec<CallEquation> {
        self.reached_entries()
            .filter_map(|entry| match &entry.tail {
                LoweredTail::DirectCall { callsite, args, .. } | LoweredTail::ClosureCall { callsite, args, .. } => {
                    Some(self.call(*callsite, &entry.tail, args))
                }
                _ => None,
            })
            .collect()
    }

    fn call(&self, callsite: CallSiteId, tail: &LoweredTail, args: &[CallArg]) -> CallEquation {
        let key = CallSiteKey {
            activation: self.activation.clone(),
            callsite,
        };
        CallEquation {
            callee: self.terms.callee(tail),
            arguments: args.iter().map(|arg| self.typed(arg.value)).collect(),
            answer: self.world.callsite_summary(&key).map(|summary| summary.return_ty),
        }
    }

    fn answers(&self) -> Vec<TypedTerm> {
        self.reached_entries()
            .filter_map(|entry| match &entry.tail {
                LoweredTail::Value {
                    value,
                    dest: ControlDestination::Return,
                }
                | LoweredTail::DirectCall {
                    value,
                    dest: ControlDestination::Return,
                    ..
                }
                | LoweredTail::ClosureCall {
                    value,
                    dest: ControlDestination::Return,
                    ..
                } => Some(self.typed(*value)),
                _ => None,
            })
            .collect()
    }
}

/// The value a step builds, when it builds one.
fn built_value(step: &LoweredStep) -> Option<ValueId> {
    match step {
        LoweredStep::Const { value, .. }
        | LoweredStep::Tuple { value, .. }
        | LoweredStep::List { value, .. }
        | LoweredStep::Map { value, .. }
        | LoweredStep::MapUpdate { value, .. }
        | LoweredStep::Struct { value, .. }
        | LoweredStep::Bitstring { value, .. }
        | LoweredStep::FunctionRef { value, .. }
        | LoweredStep::Lambda { value, .. }
        | LoweredStep::BinaryOp { value, .. }
        | LoweredStep::UnaryOp { value, .. }
        | LoweredStep::MapIndex { value, .. }
        | LoweredStep::FieldAccess { value, .. }
        | LoweredStep::Open { value, .. } => Some(*value),
        LoweredStep::Fill { .. } | LoweredStep::PopHandler => None,
    }
}

/// One step of the path a pattern reads a value along. A bitstring field is
/// named by where it sits, since its full layout says nothing about types.
fn path_step(kind: &ProjectionKind) -> String {
    match kind {
        ProjectionKind::BitstringField(extraction) if extraction.is_last => "rest".to_string(),
        ProjectionKind::BitstringField(_) => "bits".to_string(),
        kind => super::canon::projection_kind(kind),
    }
}

/// How a nested term is cut off: a body's values form no cycle, so this only
/// bounds how long one line can grow.
const TERM_DEPTH: usize = 12;

/// The term of each value of one body.
struct Terms<'a> {
    world: &'a World,
    body: &'a LoweredBody,
    /// A value read out of another: the value it was read from and the path.
    read: HashMap<ValueId, String>,
    /// The call each answered value comes from.
    called: HashMap<ValueId, &'a LoweredTail>,
    /// What closes each open constructor's field.
    filled: HashMap<ValueId, ValueId>,
}

impl<'a> Terms<'a> {
    fn of(world: &'a World, body: &'a LoweredBody) -> Self {
        let LoweredBody::Clauses { clauses, entries, .. } = body;
        let mut terms = Self {
            world,
            body,
            read: HashMap::default(),
            called: HashMap::default(),
            filled: HashMap::default(),
        };
        for clause in clauses {
            for (position, parameter) in clause.params.iter().enumerate() {
                terms.read.insert(*parameter, format!("p{position}"));
            }
        }
        for (index, clause) in clauses.iter().enumerate() {
            terms.read_arguments(SubjectOwner::Clause(index as u32), &clause.arguments);
        }
        for (index, entry) in entries.iter().enumerate() {
            terms.read_entry(super::body::ControlEntryId::from_u32(index as u32), entry);
        }
        terms
    }

    fn read_entry(&mut self, id: super::body::ControlEntryId, entry: &'a LoweredEntry) {
        for step in &entry.steps {
            if let LoweredStep::Fill { dest, value, .. } = step {
                self.filled.insert(*dest, *value);
            }
        }
        if let LoweredTail::DirectCall { value, .. } | LoweredTail::ClosureCall { value, .. } = &entry.tail {
            self.called.insert(*value, &entry.tail);
        }
        for edge in entry.tail.outcome_edges() {
            self.read_arguments(SubjectOwner::Entry(id), &edge.arguments);
        }
    }

    fn read_arguments(&mut self, owner: SubjectOwner, arguments: &[OutcomeArgument]) {
        for argument in arguments {
            let (root, path) = self.body.dispatch_subject_origin(owner, argument.subject);
            let SubjectOriginRoot::Value(root) = root else {
                continue;
            };
            if path.is_empty() {
                continue;
            }
            let path: Vec<String> = path.iter().map(|kind| path_step(kind)).collect();
            let read = format!("{}.{}", self.term(root), path.join("."));
            self.read.entry(argument.parameter).or_insert(read);
        }
    }

    fn term(&self, value: ValueId) -> String {
        self.term_within(value, TERM_DEPTH)
    }

    fn term_within(&self, value: ValueId, depth: usize) -> String {
        if let Some(read) = self.read.get(&value) {
            return read.clone();
        }
        if depth == 0 {
            return format!("v{}", value.as_u32());
        }
        if let Some(tail) = self.called.get(&value) {
            return self.call_term(tail, depth - 1);
        }
        match self.body.value_definition(value) {
            Some(step) => self.step_term(value, step, depth - 1),
            None => format!("v{}", value.as_u32()),
        }
    }

    fn all(&self, values: impl IntoIterator<Item = ValueId>, depth: usize) -> String {
        let terms: Vec<String> = values.into_iter().map(|value| self.term_within(value, depth)).collect();
        terms.join(", ")
    }

    fn callee(&self, tail: &LoweredTail) -> String {
        match tail {
            LoweredTail::DirectCall {
                callee: DirectCallee::Function(function),
                ..
            } => super::canon::function_label(self.world, *function),
            LoweredTail::DirectCall {
                callee: DirectCallee::ModuleValue { module, function, .. },
                ..
            } => format!("{}.{function}", self.term(*module)),
            LoweredTail::ClosureCall { callee, .. } => format!("{}.", self.term(*callee)),
            _ => unreachable!("only a call names a callee"),
        }
    }

    fn call_term(&self, tail: &LoweredTail, depth: usize) -> String {
        let (LoweredTail::DirectCall { args, .. } | LoweredTail::ClosureCall { args, .. }) = tail else {
            unreachable!("only a call answers a value");
        };
        format!(
            "{}({})",
            self.callee(tail),
            self.all(args.iter().map(|arg| arg.value), depth)
        )
    }

    fn step_term(&self, value: ValueId, step: &LoweredStep, depth: usize) -> String {
        match step {
            LoweredStep::Const { literal, .. } => super::canon::literal(literal),
            LoweredStep::Tuple { items, .. } => {
                format!("{{{}}}", self.all(items.iter().map(|item| item.value), depth))
            }
            LoweredStep::List { items, tail, .. } => self.list_term(items, *tail, depth),
            LoweredStep::Open { dest, constructor, .. } => self.open_term(*dest, constructor, depth),
            LoweredStep::Map { entries, .. } => format!("%{{{}}}", self.entries_term(entries, depth)),
            LoweredStep::MapUpdate { base, entries, .. } => format!(
                "%{{{} | {}}}",
                self.term_within(*base, depth),
                self.entries_term(entries, depth)
            ),
            LoweredStep::BinaryOp { op, left, right, .. } => format!(
                "({} {op:?} {})",
                self.term_within(*left, depth),
                self.term_within(*right, depth)
            ),
            LoweredStep::UnaryOp { op, input, .. } => format!("({op:?} {})", self.term_within(*input, depth)),
            LoweredStep::FieldAccess { base, field, .. } => format!("{}.{field}", self.term_within(*base, depth)),
            LoweredStep::FunctionRef { function, .. } | LoweredStep::Lambda { function, .. } => {
                format!("&{}", super::canon::function_label(self.world, *function))
            }
            LoweredStep::Struct { .. }
            | LoweredStep::Bitstring { .. }
            | LoweredStep::MapIndex { .. }
            | LoweredStep::Fill { .. }
            | LoweredStep::PopHandler => format!("v{}", value.as_u32()),
        }
    }

    fn list_term(&self, items: &[ValueId], tail: Option<ValueId>, depth: usize) -> String {
        let items = self.all(items.iter().copied(), depth);
        match tail {
            Some(tail) => format!("[{items} | {}]", self.term_within(tail, depth)),
            None => format!("[{items}]"),
        }
    }

    /// An open constructor reads as the closed one: its open field is the
    /// value that fills it.
    fn open_term(&self, dest: ValueId, constructor: &OpenConstructor, depth: usize) -> String {
        let filling = match self.filled.get(&dest) {
            Some(filling) => self.term_within(*filling, depth),
            None => "_".to_string(),
        };
        match constructor {
            OpenConstructor::List { items, .. } => {
                format!("[{} | {filling}]", self.all(items.iter().copied(), depth))
            }
            OpenConstructor::Tuple { items } => {
                let items: Vec<String> = items
                    .iter()
                    .map(|item| match item {
                        Some(item) => self.term_within(item.value, depth),
                        None => filling.clone(),
                    })
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            OpenConstructor::Struct { fields, .. } => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(name, field)| match field {
                        Some(field) => format!("{name}: {}", self.term_within(*field, depth)),
                        None => format!("{name}: {filling}"),
                    })
                    .collect();
                format!("%_{{{}}}", fields.join(", "))
            }
        }
    }

    fn entries_term(&self, entries: &[(LoweredMapKey, ValueId)], depth: usize) -> String {
        let entries: Vec<String> = entries
            .iter()
            .map(|(key, value)| {
                format!(
                    "{} => {}",
                    self.term_within(key.value, depth),
                    self.term_within(*value, depth)
                )
            })
            .collect();
        entries.join(", ")
    }
}
