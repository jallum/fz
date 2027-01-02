use self::literal_cuts::LiteralCuts;
use self::source::{collect_pinned_names, direct_bitfield_bindings};
#[cfg(test)]
use super::DispatchMatrix;
use super::{
    BitstringFieldShape, BitstringFieldSize, BitstringShape, ComparisonValue, DispatchCompileError, DispatchGraph,
    DispatchMatrixBuilder, DispatchMatrixError, EdgeEvidence, GraphNodeId, GroundValue, GuardId, GuardLeaf, LiveEdges,
    OutcomeId, OutcomeMultiplicity, PinnedValueId, PlanInputs, PreparedKeyId, ProjectedProperty, ProjectionKind,
    Region, RegionPredicate, RegionQuestion, SubjectId, compile_dispatch_matrix, demand::DispatchDemand,
};
use crate::ast::{Expr, Pattern, PatternBitSize, Spanned, Var};
use crate::fast_hash::HashMap;
use crate::function_surface::CallableSurface;
use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
use crate::source::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;
use std::rc::Rc;

pub(crate) mod guard_fact;
pub(crate) mod last_resort;
mod literal_cuts;
pub(crate) mod roots;
pub(crate) mod source;
pub(crate) mod unfold;
pub(crate) use last_resort::{FieldTerm, LastResort, RaisedField, ReasonTerm, atom_name};
pub(crate) use roots::OutcomeRoots;
pub(crate) use source::{PatternBodyId, PatternRow, RowTarget, SourcePatternError, SourcePatternRows};
use unfold::{Alternatives, ClauseFacts, Conjunction, GuardFacts};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PatternDispatchPlan<TypeHandle> {
    pub(crate) graph: DispatchGraph<TypeHandle>,
    #[cfg(test)]
    pub(crate) source_matrix: DispatchMatrix<TypeHandle>,
    pub(crate) input_count: usize,
    /// Shared by every plan narrowed from this one: narrowing keeps outcome ids.
    pub(crate) outcomes: Rc<[PatternDispatchOutcome]>,
    pub(crate) guards: Rc<[PatternGuardExpr<TypeHandle>]>,
    guard_leaves: Rc<[Vec<GuardLeaf>]>,
    pub(crate) pinned: Rc<[PatternPinnedInput]>,
    pub(crate) prepared_keys: Vec<GroundValue>,
    /// The exception a decision that ends with no outcome raises, or `None`
    /// when the construct that owns the plan takes such a decision elsewhere:
    /// a guard answers false, a `cond` tries its next condition, a `with`
    /// takes its `else`, a `receive` waits.
    pub(crate) last_resort: Option<LastResort>,
    /// The tuple arity a winning decision proves of each input, read from the
    /// graph as built. Narrowing may later drop the question that proved it,
    /// because the input's type already answers it; the proof still holds.
    proven_tuple_arities: Vec<Option<u32>>,
    /// Sparse `(input ordinal, cell depth)` pairs for list-tail tests.
    /// Narrowed plans retain the original plan's evidence.
    inspected_list_prefixes: Option<Rc<[(usize, usize)]>>,
}

impl<TypeHandle> PatternDispatchPlan<TypeHandle> {
    /// The tuple arity every outcome of this plan proves `ordinal` to have.
    pub(crate) fn proven_tuple_arity(&self, ordinal: usize) -> Option<usize> {
        self.proven_tuple_arities
            .get(ordinal)
            .copied()
            .flatten()
            .map(|arity| arity as usize)
    }

    pub(crate) fn outcome(&self, id: OutcomeId) -> Option<&PatternDispatchOutcome> {
        self.outcomes.get(id.0 as usize)
    }

    /// The ordinal of the input `subject` is, when it is one rather than a
    /// projection of one.
    pub(crate) fn subject_input(&self, subject: SubjectId) -> Option<usize> {
        match self.subject(subject) {
            super::SubjectSource::Input { ordinal } => Some(*ordinal as usize),
            super::SubjectSource::Projection(_) => None,
        }
    }

    /// The outcome that selects source body `body`: a body row has one
    /// outcome, and a row that leads to the miss has none. Outcomes are made in
    /// row order and body rows carry strictly increasing body ids, so the
    /// outcomes are sorted by body id even when the plan was made from a
    /// subset of a function's rows.
    pub(crate) fn outcome_of_body(&self, body: PatternBodyId) -> Option<&PatternDispatchOutcome> {
        self.outcomes
            .binary_search_by_key(&body, |outcome| outcome.body_id)
            .ok()
            .map(|index| &self.outcomes[index])
    }

    /// The body a winning outcome names. Every outcome the graph can reach is
    /// one this plan carries, so a decision always has a body.
    pub(crate) fn body_id(&self, outcome: OutcomeId) -> PatternBodyId {
        self.outcome(outcome).expect("a winning outcome names a body").body_id
    }

    pub(crate) fn subject(&self, id: SubjectId) -> &super::SubjectSource {
        &self
            .graph
            .subject(id)
            .expect("a plan subject must be retained by its graph")
            .source
    }

    /// What this plan reads of each of its inputs, one slot per declared input.
    pub(crate) fn input_demand(&self) -> &[DispatchDemand] {
        &self.graph.input_demand
    }

    /// Sparse `(input ordinal, cell depth)` pairs computed from the original plan.
    pub(crate) fn inspected_list_prefixes(&self) -> &[(usize, usize)] {
        self.inspected_list_prefixes.as_deref().unwrap_or_default()
    }

    /// Whether deciding a clause reads this input at all. A caller is free to
    /// pass anything else as nil.
    pub(crate) fn required_input(&self, ordinal: usize) -> bool {
        self.input_demand()
            .get(ordinal)
            .is_some_and(DispatchDemand::asks_anything)
    }

    pub(crate) fn prepared_key_id(&self, key: &GroundValue) -> Option<PreparedKeyId> {
        self.prepared_keys
            .iter()
            .position(|prepared| prepared == key)
            .map(|index| PreparedKeyId(index as u32))
    }

    pub(crate) fn bitstring_extraction(&self, id: SubjectId) -> &super::BitstringExtraction {
        let super::SubjectSource::Projection(projection) = self.subject(id) else {
            panic!("a bitstring extraction must be a projected subject");
        };
        let ProjectionKind::BitstringField(extraction) = &projection.kind else {
            panic!("a bitstring shape must name exact extraction subjects");
        };
        extraction
    }

    /// The bits a bitstring spans past a whole byte, when the question `shape`
    /// ends the pattern (its last field, or an unsized `binary` rest, which
    /// takes whatever remains) and every field up to it says how many it spans.
    pub(crate) fn bits_past_whole_bytes(&self, shape: &super::BitstringShape) -> Option<u64> {
        let Some(last) = shape.fields.last() else {
            return shape.require_done.then_some(0);
        };
        let rest = &self.bitstring_extraction(*last).spec;
        let takes_the_rest = rest.kind == crate::ast::BitType::Binary && rest.size.is_none();
        if !(shape.require_done || takes_the_rest) {
            return None;
        }
        self.bits_through(*last)
    }

    /// The bits the fields from the start of the bitstring up to and including
    /// `field` span past a whole byte, when every one of them says. The fields
    /// before a field were asked by earlier questions, so they are found by
    /// following where each one started.
    pub(crate) fn bits_through(&self, field: SubjectId) -> Option<u64> {
        let chain = std::iter::successors(Some(field), |id| self.bitstring_extraction(*id).previous);
        crate::ast::bits_past_whole_bytes(chain.map(|id| self.bitstring_extraction(id).spec.remainder()))
    }

    /// The bits the fields before `field` span past a whole byte, when every one
    /// of them says.
    pub(crate) fn bits_before(&self, field: SubjectId) -> Option<u64> {
        match self.bitstring_extraction(field).previous {
            Some(previous) => self.bits_through(previous),
            None => Some(0),
        }
    }

    /// Whether some decision of this plan ends with no outcome.
    pub(crate) fn can_fail(&self) -> bool {
        self.graph.can_fail()
    }

    /// Whether some decision of this plan ends with `outcome`.
    pub(crate) fn can_win(&self, outcome: OutcomeId) -> bool {
        self.graph.can_win(outcome)
    }

    /// Whether this plan wins its one outcome without asking anything.
    pub(crate) fn is_direct_outcome(&self) -> bool {
        self.graph.is_outcome_at_root()
    }

    /// This plan with every test `live` narrows replaced by the one child it
    /// keeps, and every bitstring test `rest_whole` names has its `binary` rest
    /// read as proven whole bytes; `None` when neither changes a thing. Subject
    /// ids, outcome ids, guards and pins are the plan's own, so everything that
    /// names them reads the trimmed plan unchanged.
    pub(crate) fn trimmed(
        &self,
        live: &impl Fn(GraphNodeId) -> LiveEdges,
        rest_whole: &impl Fn(GraphNodeId) -> bool,
        literal_blind: &dyn Fn(&TypeHandle) -> bool,
    ) -> Option<Self>
    where
        TypeHandle: Clone + Eq,
    {
        let pinned = self.pinned.iter().map(|pin| pin.input).collect::<Vec<_>>();
        let graph = self.graph.trimmed(
            PlanInputs {
                count: self.input_count,
                pinned: &pinned,
                guard_leaves: &self.guard_leaves,
                literal_blind,
            },
            live,
            rest_whole,
        )?;
        Some(Self {
            graph,
            #[cfg(test)]
            source_matrix: self.source_matrix.clone(),
            input_count: self.input_count,
            outcomes: Rc::clone(&self.outcomes),
            guards: Rc::clone(&self.guards),
            guard_leaves: Rc::clone(&self.guard_leaves),
            pinned: Rc::clone(&self.pinned),
            prepared_keys: self.prepared_keys.clone(),
            last_resort: self.last_resort.clone(),
            proven_tuple_arities: self.proven_tuple_arities.clone(),
            inspected_list_prefixes: self.inspected_list_prefixes.clone(),
        })
    }
}

fn inspected_list_prefixes<TypeHandle>(graph: &DispatchGraph<TypeHandle>, input_count: usize) -> Vec<(usize, usize)> {
    let mut tests = graph
        .nodes
        .iter()
        .filter_map(|node| {
            let super::DispatchNode::Test { predicate, .. } = node else {
                return None;
            };
            let super::Region::List(shape) = predicate.region else {
                return None;
            };
            let super::SubjectSource::Projection(projection) = &graph.subject(predicate.subject)?.source else {
                return None;
            };
            (projection.kind == ProjectionKind::ListTail).then_some((predicate.subject, shape))
        })
        .peekable();
    if tests.peek().is_none() {
        return Vec::new();
    }

    // The matrix appends a projection after its source. A single forward
    // pass finds each subject's distance along the tail of a root input.
    let mut paths: Vec<Option<(usize, usize)>> = Vec::with_capacity(graph.subjects.len());
    for subject in &graph.subjects {
        let path = match &subject.source {
            super::SubjectSource::Input { ordinal } => Some((*ordinal as usize, 0)),
            super::SubjectSource::Projection(p) if p.kind == ProjectionKind::ListTail => {
                paths[p.source.0 as usize].map(|(slot, depth)| (slot, depth + 1))
            }
            _ => None,
        };
        paths.push(path);
    }
    let mut prefix_by_input = vec![0; input_count];
    for (subject, shape) in tests {
        if let Some((slot, tails)) = paths[subject.0 as usize] {
            prefix_by_input[slot] = prefix_by_input[slot].max(tails + usize::from(shape == super::ListRegion::Cons));
        }
    }

    prefix_by_input
        .into_iter()
        .enumerate()
        .filter(|(_, depth)| *depth > 0)
        .collect()
}

/// A name a pattern reaches for but does not bind. Its value was bound before
/// the pattern began: `input` names the plan input that delivers that binding
/// when the rows carry a prematch, and is `None` when the lowerer resolves the
/// name in the scope enclosing the match instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PatternPinnedInput {
    pub(crate) name: Var,
    pub(crate) input: Option<u32>,
    pub(crate) span: Span,
    pub(crate) kind: PinnedKind,
}

impl PatternPinnedInput {
    /// What a reader is told when this name was never bound. The wording is
    /// Elixir's: a pin says which pin and why, a plain variable is just an
    /// undefined variable.
    pub(crate) fn undefined_message(&self) -> String {
        match self.kind {
            PinnedKind::Pin => format!(
                "undefined variable ^{}. No variable \"{}\" has been defined before the current pattern",
                self.name, self.name
            ),
            PinnedKind::Variable => format!("undefined variable \"{}\"", self.name),
        }
    }
}

/// How a pattern reached for the name, which is what a diagnostic has to say
/// back to the author.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PinnedKind {
    /// `^name` in a pattern.
    Pin,
    /// A name spelled without a pin: a guard variable no pattern in the same
    /// row binds, or a bitstring `size(name)` no earlier field binds.
    Variable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PatternDispatchOutcome {
    pub(crate) body_id: PatternBodyId,
    pub(crate) bindings: Vec<PatternDispatchBinding>,
    pub(crate) span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PatternDispatchBinding {
    pub(crate) name: Var,
    pub(crate) source: SubjectId,
    pub(crate) span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum PatternSubjectRef {
    Input(u32),
    TupleField {
        tuple: Box<PatternSubjectRef>,
        index: u32,
    },
    StructField {
        record: Box<PatternSubjectRef>,
        field: String,
    },
    ListHead(Box<PatternSubjectRef>),
    ListTail(Box<PatternSubjectRef>),
    MapValue {
        map: Box<PatternSubjectRef>,
        key: ComparisonValue,
    },
    Subject(SubjectId),
}

/// What a bitstring pattern that is one unsized field of unit 8 or 1 holds of.
/// Such a field reads every bit of its subject, so the pattern matches exactly
/// the binaries (unit 8) or every bitstring (unit 1), and its field is the
/// subject itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WholeRest {
    Binary,
    Bitstring,
}

impl WholeRest {
    /// The one field of `fields` and what it holds of, when it is a whole rest.
    fn of(fields: &[crate::ast::PatternField]) -> Option<(Self, &crate::ast::PatternField)> {
        let [field] = fields else {
            return None;
        };
        let spec = &field.spec;
        if spec.size.is_some() || !matches!(spec.ty, crate::ast::BitType::Binary | crate::ast::BitType::Bits) {
            return None;
        }
        match spec.unit.unwrap_or(spec.ty.default_unit()) {
            8 => Some((Self::Binary, field)),
            1 => Some((Self::Bitstring, field)),
            _ => None,
        }
    }
}

pub(crate) trait PatternResolver<TypeHandle> {
    /// The type a struct pattern tests before its fields: the maps whose
    /// `__struct__` is the module.
    fn struct_type(&mut self, module: &crate::ast::ModuleTarget) -> Result<TypeHandle, SourcePatternError>;

    /// The type of every atom, which `Pattern::AnyAtom` tests for.
    fn atom_type(&mut self) -> Result<TypeHandle, SourcePatternError>;

    /// The type a bitstring pattern that is one whole rest tests for: every
    /// binary, or every bitstring.
    fn whole_rest_type(&mut self, rest: WholeRest) -> Result<TypeHandle, SourcePatternError>;

    /// The atom a module alias written in a guard stands for.
    fn module_alias_atom(&mut self, alias: &crate::ast::ModuleTarget) -> Result<String, SourcePatternError>;

    fn guard_call(
        &mut self,
        callee: &crate::ast::CallableName,
        arity: usize,
    ) -> Result<Option<GuardCallee<TypeHandle>>, SourcePatternError>;

    /// Whether a type test over this type can tell one literal from another.
    /// It cannot when the type names no specific atom anywhere inside it.
    fn is_literal_blind(&self, ty: &TypeHandle) -> bool;

    /// Whether `region` holds of a literal by the literal's type alone, or
    /// `None` when its type does not decide it.
    fn holds_at_literal(&mut self, region: &Region<TypeHandle>, literal: &GroundValue) -> Option<bool>;

    /// The region that holds exactly where `regions`, asked of one subject, do
    /// not all hold, when one can be written: a type test over everything the
    /// types they pass leave out.
    fn complement(&mut self, regions: &[Region<TypeHandle>]) -> Option<Region<TypeHandle>>;

    /// The region that holds exactly where any one of `ways` holds, each the
    /// regions one side of an `or` asks of one subject, when one can be
    /// written: a type test over the union of the types the sides pass.
    fn union(&mut self, ways: &[Vec<Region<TypeHandle>>]) -> Option<Region<TypeHandle>>;

    /// The body ids some value of any type can reach in `plan`.
    fn reachable_bodies(&mut self, plan: &PatternDispatchPlan<TypeHandle>) -> BTreeSet<PatternBodyId>;
}

/// What a call in a guard reaches: a helper whose clauses are reified into
/// their own plan, an extern, which has no clauses and is called as it is, or
/// a raise, which names no function and only aborts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum GuardCallee<TypeHandle> {
    Helper(Rc<PatternGuardDispatch<TypeHandle>>),
    Extern(Rc<GuardExtern>),
    Raise,
}

impl<TypeHandle> GuardCallee<TypeHandle> {
    /// Whether a call can only abort: the extern returns `none`, or the
    /// helper has bodies and every one of them is a failing node.
    fn always_fails(&self) -> bool {
        match self {
            GuardCallee::Raise => true,
            GuardCallee::Extern(extern_fn) => extern_fn.fails_the_guard(),
            GuardCallee::Helper(dispatch) => {
                !dispatch.bodies.is_empty()
                    && dispatch
                        .bodies
                        .iter()
                        .all(|body| matches!(body, PatternGuardExpr::Fails))
            }
        }
    }
}

/// An extern a guard calls. Every parameter is one of the classes both
/// run-time guard evaluators can carry: an integer, a float, a reference word,
/// a stored word and kind, or, for an `fz` extern, a `binary`, which crosses as
/// its tagged word. A `C` extern's `binary` is a byte pointer with no length,
/// which no evaluator carries. The return is one of those or a boolean, which
/// the guard reads as `true` or `false`. A checked return cannot be a stored
/// word and kind: its failure flag has no register beside the two words. A
/// return of `none` is the call that fails the guard, and so is the failure a
/// checked return declares: either way the clause does not match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GuardExtern {
    /// The function the guard calls. Its declared contract, which `World`
    /// holds, answers what the call returns for its argument types. This is
    /// the one name from `compiler2` this module's own code takes: a handle,
    /// so the contract keeps its one owner and its one implementation.
    pub(crate) function: crate::compiler2::FunctionId,
    pub(crate) abi: ExternAbi,
    pub(crate) symbol: String,
    pub(crate) params: Vec<ExternTy>,
    pub(crate) ret: ExternReturn,
    /// The one property of its argument the declaration says this extern
    /// reads and nothing else.
    pub(crate) projects: Option<ProjectedProperty>,
}

impl GuardExtern {
    /// The extern a guard may call, or what keeps it out. The class rule lives
    /// here, where the node is made, so no evaluator is handed a call it
    /// cannot carry.
    pub(crate) fn new(
        function: crate::compiler2::FunctionId,
        abi: ExternAbi,
        symbol: &str,
        params: &[ExternTy],
        ret: ExternReturn,
        variadic: bool,
    ) -> Result<Self, SourcePatternError> {
        let refuse = |why: String| SourcePatternError::GuardExternClass {
            symbol: symbol.to_string(),
            why,
        };
        if variadic {
            return Err(refuse("a variadic extern has no fixed argument classes".to_string()));
        }
        if let Some(param) = params.iter().find(|ty| {
            !matches!(
                ty,
                ExternTy::I64
                    | ExternTy::Opaque(_)
                    | ExternTy::F64
                    | ExternTy::Any
                    | ExternTy::StoredValue
                    | ExternTy::BinaryCursor
            ) && !(**ty == ExternTy::Binary && abi == ExternAbi::Fz)
        }) {
            return Err(refuse(format!(
                "parameter class {param:?} is neither a number nor a reference word"
            )));
        }
        if let ExternReturn::Checked(ExternTy::StoredValue, _) = &ret {
            return Err(refuse(
                "a checked `stored_value` result is two words and a failure flag, and the checked return has no register for the failure flag beside them".to_string(),
            ));
        }
        let carried = match &ret {
            ExternReturn::Scalar(lane) | ExternReturn::Checked(lane, _) => {
                matches!(
                    lane,
                    ExternTy::I64
                        | ExternTy::Opaque(_)
                        | ExternTy::F64
                        | ExternTy::Any
                        | ExternTy::StoredValue
                        | ExternTy::Bool
                        | ExternTy::Never
                ) || (*lane == ExternTy::Binary && abi == ExternAbi::Fz)
            }
        };
        if !carried {
            return Err(refuse(format!(
                "return {ret:?} is neither a number, a boolean nor a reference word"
            )));
        }
        Ok(Self {
            function,
            abi,
            symbol: symbol.to_string(),
            params: params.to_vec(),
            ret,
            projects: None,
        })
    }

    /// This extern, declared to read `property` of its argument.
    pub(crate) fn projecting(mut self, property: Option<ProjectedProperty>) -> Self {
        self.projects = property;
        self
    }

    /// A call to this extern aborts the process, so in a guard it is the
    /// guard's failure. `guard_expr_from_ast` is the one place that reads this.
    fn fails_the_guard(&self) -> bool {
        self.ret == ExternTy::Never
    }
}

impl<TypeHandle, F> PatternResolver<TypeHandle> for F
where
    F: FnMut(&crate::ast::CallableName, usize) -> Result<Option<GuardCallee<TypeHandle>>, SourcePatternError>,
{
    fn struct_type(&mut self, module: &crate::ast::ModuleTarget) -> Result<TypeHandle, SourcePatternError> {
        Err(SourcePatternError::UnresolvedStruct(module.clone()))
    }

    fn atom_type(&mut self) -> Result<TypeHandle, SourcePatternError> {
        Err(SourcePatternError::UnresolvedType)
    }

    fn whole_rest_type(&mut self, _rest: WholeRest) -> Result<TypeHandle, SourcePatternError> {
        Err(SourcePatternError::UnresolvedType)
    }

    fn module_alias_atom(&mut self, _alias: &crate::ast::ModuleTarget) -> Result<String, SourcePatternError> {
        Err(SourcePatternError::UnsupportedGuardExpr)
    }

    fn guard_call(
        &mut self,
        callee: &crate::ast::CallableName,
        arity: usize,
    ) -> Result<Option<GuardCallee<TypeHandle>>, SourcePatternError> {
        self(callee, arity)
    }

    /// A bare closure resolver has no type calculator to ask, so it claims
    /// nothing: every type test is read as telling literals apart.
    fn is_literal_blind(&self, _ty: &TypeHandle) -> bool {
        false
    }

    /// A bare closure resolver has no types to subtract, so no region has a
    /// complement.
    fn complement(&mut self, _regions: &[Region<TypeHandle>]) -> Option<Region<TypeHandle>> {
        None
    }

    /// A bare closure resolver has no types to join, so no `or` is one region.
    fn union(&mut self, _ways: &[Vec<Region<TypeHandle>>]) -> Option<Region<TypeHandle>> {
        None
    }

    /// A bare closure resolver has no types to read a literal by, so no
    /// literal decides a question.
    fn holds_at_literal(&mut self, _region: &Region<TypeHandle>, _literal: &GroundValue) -> Option<bool> {
        None
    }

    /// A bare closure resolver has no types to prove a body dead with, so it
    /// claims every body is reachable.
    fn reachable_bodies(&mut self, plan: &PatternDispatchPlan<TypeHandle>) -> BTreeSet<PatternBodyId> {
        plan.outcomes.iter().map(|outcome| outcome.body_id).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PatternGuardExpr<TypeHandle> {
    Const(GroundValue),
    /// A tuple, list or map literal, built the way a body builds one, from
    /// parts that are evaluated as any operand is.
    Tuple(Vec<PatternGuardExpr<TypeHandle>>),
    List {
        items: Vec<PatternGuardExpr<TypeHandle>>,
        /// What follows the last item, `[]` when it is not written.
        tail: Option<Box<PatternGuardExpr<TypeHandle>>>,
    },
    Map(Vec<(PatternGuardExpr<TypeHandle>, PatternGuardExpr<TypeHandle>)>),
    Subject(SubjectId),
    Pinned(PinnedValueId),
    Unary {
        op: PatternGuardUnaryOp,
        expr: Box<PatternGuardExpr<TypeHandle>>,
    },
    Binary {
        op: PatternGuardBinOp,
        lhs: Box<PatternGuardExpr<TypeHandle>>,
        rhs: Box<PatternGuardExpr<TypeHandle>>,
    },
    Dispatch {
        inputs: Vec<PatternGuardExpr<TypeHandle>>,
        /// The caller-owned operands the helper call needs. A helper is fed
        /// only by its call arguments, so the one thing it borrows from its
        /// caller is the prepared constants its plan compares against.
        prepared: Vec<PreparedKeyId>,
        /// The helper this call decides. Every reference to a helper names the
        /// same plan, so the node shares it rather than carrying a copy.
        dispatch: Rc<PatternGuardDispatch<TypeHandle>>,
    },
    /// A call to an extern. Externs are assumed pure for now, so a guard may
    /// make the call; one that returns `none` fails the guard instead.
    Extern {
        extern_fn: Rc<GuardExtern>,
        args: Vec<PatternGuardExpr<TypeHandle>>,
    },
    /// A call that can only abort the process: an extern returning `none`,
    /// or a helper every body of which is itself this node. In a guard the
    /// abort is the guard's failure, so the node carries no arguments and no
    /// evaluator builds any.
    Fails,
}

impl<TypeHandle> PatternGuardExpr<TypeHandle> {
    /// The expressions whose values this one takes, in the order they are
    /// evaluated. A helper's own bodies are not among them.
    pub(crate) fn operands(&self) -> Vec<&Self> {
        match self {
            PatternGuardExpr::Const(_)
            | PatternGuardExpr::Subject(_)
            | PatternGuardExpr::Pinned(_)
            | PatternGuardExpr::Fails => Vec::new(),
            PatternGuardExpr::Unary { expr, .. } => vec![expr],
            PatternGuardExpr::Binary { lhs, rhs, .. } => vec![lhs, rhs],
            PatternGuardExpr::Tuple(items)
            | PatternGuardExpr::Dispatch { inputs: items, .. }
            | PatternGuardExpr::Extern { args: items, .. } => items.iter().collect(),
            PatternGuardExpr::List { items, tail } => items.iter().chain(tail.as_deref()).collect(),
            PatternGuardExpr::Map(entries) => entries.iter().flat_map(|(key, value)| [key, value]).collect(),
        }
    }

    /// Every value this expression reads: the subjects and pins that reach it.
    /// A nested helper call contributes only what its argument expressions
    /// read, because the helper's own plan is closed over its own input space.
    pub(crate) fn leaves(&self) -> Vec<GuardLeaf> {
        let mut leaves = Vec::new();
        self.collect_leaves(&mut leaves);
        leaves
    }

    fn collect_leaves(&self, leaves: &mut Vec<GuardLeaf>) {
        match self {
            PatternGuardExpr::Subject(subject) => leaves.push(GuardLeaf::Subject(*subject)),
            PatternGuardExpr::Pinned(pinned) => leaves.push(GuardLeaf::Pinned(*pinned)),
            _ => self
                .operands()
                .into_iter()
                .for_each(|operand| operand.collect_leaves(leaves)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PatternGuardDispatch<TypeHandle> {
    pub(crate) plan: Box<PatternDispatchPlan<TypeHandle>>,
    pub(crate) bodies: Vec<PatternGuardExpr<TypeHandle>>,
    /// The clauses as facts, when a call can be unfolded into its caller's
    /// matrix: the helper has no bitstring pattern, whose extraction names
    /// subjects of its own.
    pub(crate) facts: Option<GuardFacts<TypeHandle>>,
}

/// The subjects the bodies of a guard helper read when an outcome wins.
pub(crate) fn guard_body_subjects<TypeHandle>(bodies: &[PatternGuardExpr<TypeHandle>]) -> Vec<SubjectId> {
    bodies
        .iter()
        .flat_map(PatternGuardExpr::leaves)
        .filter_map(|leaf| match leaf {
            GuardLeaf::Subject(subject) => Some(subject),
            GuardLeaf::Pinned(_) => None,
        })
        .collect()
}

impl<TypeHandle> PatternGuardDispatch<TypeHandle> {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum PatternGuardUnaryOp {
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum PatternGuardBinOp {
    Eq,
    Neq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PatternDispatchError {
    SourcePattern(SourcePatternError),
    MatrixBuild(DispatchMatrixError),
    Compile(DispatchCompileError),
}

/// Reifies a helper from its clause rows. The caller builds the rows with the
/// same clause-to-row function an entry uses, so a helper's typed heads ask
/// the questions a direct call asks.
pub(crate) fn guard_dispatch_from_rows<F, TypeHandle>(
    surface: &impl CallableSurface,
    rows: Vec<PatternRow<TypeHandle>>,
    resolver: &mut F,
) -> Result<PatternGuardDispatch<TypeHandle>, SourcePatternError>
where
    F: PatternResolver<TypeHandle>,
    TypeHandle: Clone + Eq + Hash,
{
    let arity = surface.arity();
    if surface.clauses().is_empty() || surface.clauses().iter().any(|clause| clause.params.len() != arity) {
        return Err(SourcePatternError::UnsupportedGuardExpr);
    }

    // A helper is an ordinary function, entered with nothing bound before its
    // patterns, so a pin in one of its heads names a binding that never
    // existed and its own plan is where that is found.
    let source_patterns = SourcePatternRows::entry(arity, rows, Vec::new());
    let clause_bodies = surface.clauses().iter().map(|clause| &clause.body).collect::<Vec<_>>();
    let (mut plan, facts) =
        pattern_dispatch_with_facts(&source_patterns, &clause_bodies, resolver).map_err(|err| match err {
            PatternDispatchError::SourcePattern(err) => err,
            other => SourcePatternError::DispatchMatrix(format!("{other:?}")),
        })?;

    // The plan above carries no pin, because a helper's rows have nothing
    // bound before them. So a name in a helper body is either one its own head
    // bound or one that was never bound at all, and lowering the body says
    // which.
    let pinned_by_name = HashMap::default();

    let mut bodies = Vec::with_capacity(surface.clauses().len());
    for clause in surface.clauses() {
        let outcome = plan
            .outcome_of_body(bodies.len() as PatternBodyId)
            .ok_or(SourcePatternError::UnsupportedGuardExpr)?;
        let bindings = outcome
            .bindings
            .iter()
            .map(|binding| (binding.name.clone(), binding.source))
            .collect::<HashMap<_, _>>();
        bodies.push(guard_expr_from_ast(
            &clause.body.node,
            &bindings,
            &pinned_by_name,
            &mut plan.prepared_keys,
            resolver,
        )?);
    }

    Ok(PatternGuardDispatch {
        plan: Box::new(plan),
        bodies,
        facts,
    })
}

/// Builds one guard expression from its source form.
pub(super) fn guard_expr_from_ast<F, TypeHandle>(
    expr: &Expr,
    bindings: &HashMap<Var, SubjectId>,
    pinned_by_name: &HashMap<Var, PinnedValueId>,
    prepared_keys: &mut Vec<GroundValue>,
    resolver: &mut F,
) -> Result<PatternGuardExpr<TypeHandle>, SourcePatternError>
where
    F: PatternResolver<TypeHandle>,
{
    Ok(match expr {
        Expr::Int(value) => PatternGuardExpr::Const(GroundValue::Int(*value)),
        Expr::Float(value) => PatternGuardExpr::Const(GroundValue::Float(value.to_bits())),
        Expr::Binary(bytes) => PatternGuardExpr::Const(GroundValue::Utf8Binary(bytes.clone())),
        Expr::Atom(name) => PatternGuardExpr::Const(GroundValue::Atom(name.clone())),
        Expr::Bool(value) => PatternGuardExpr::Const(GroundValue::Bool(*value)),
        Expr::Nil => PatternGuardExpr::Const(GroundValue::Nil),
        Expr::Tuple(items) => PatternGuardExpr::Tuple(
            items
                .iter()
                .map(|item| guard_expr_from_ast(&item.node, bindings, pinned_by_name, prepared_keys, resolver))
                .collect::<Result<_, _>>()?,
        ),
        Expr::List(items, tail) => PatternGuardExpr::List {
            items: items
                .iter()
                .map(|item| guard_expr_from_ast(&item.node, bindings, pinned_by_name, prepared_keys, resolver))
                .collect::<Result<_, _>>()?,
            tail: tail
                .as_ref()
                .map(|tail| guard_expr_from_ast(&tail.node, bindings, pinned_by_name, prepared_keys, resolver))
                .transpose()?
                .map(Box::new),
        },
        Expr::Map(entries) => PatternGuardExpr::Map(
            entries
                .iter()
                .map(|(key, value)| {
                    Ok((
                        guard_expr_from_ast(&key.node, bindings, pinned_by_name, prepared_keys, resolver)?,
                        guard_expr_from_ast(&value.node, bindings, pinned_by_name, prepared_keys, resolver)?,
                    ))
                })
                .collect::<Result<_, _>>()?,
        ),
        Expr::Alias(alias) => PatternGuardExpr::Const(GroundValue::Atom(resolver.module_alias_atom(alias)?)),
        Expr::Var(name) => {
            if let Some(subject) = bindings.get(name) {
                PatternGuardExpr::Subject(*subject)
            } else if let Some(pinned) = pinned_by_name.get(name) {
                PatternGuardExpr::Pinned(*pinned)
            } else {
                return Err(SourcePatternError::UnknownGuardVar(name.to_string()));
            }
        }
        Expr::Ascribe(inner, _) => guard_expr_from_ast(&inner.node, bindings, pinned_by_name, prepared_keys, resolver)?,
        Expr::UnOp(crate::ast::UnOp::Not, arg) => PatternGuardExpr::Unary {
            op: PatternGuardUnaryOp::Not,
            expr: Box::new(guard_expr_from_ast(
                &arg.node,
                bindings,
                pinned_by_name,
                prepared_keys,
                resolver,
            )?),
        },
        Expr::UnOp(crate::ast::UnOp::Neg, arg) => guard_call_expr(
            crate::ast::CallableName::negation(),
            [&arg.node].into_iter(),
            bindings,
            pinned_by_name,
            prepared_keys,
            resolver,
        )?,
        Expr::BinOp(op, lhs, rhs) if op.arithmetic_function().is_some() => guard_call_expr(
            crate::ast::CallableName::source(op.arithmetic_function().expect("matched by the guard above")),
            [&lhs.node, &rhs.node].into_iter(),
            bindings,
            pinned_by_name,
            prepared_keys,
            resolver,
        )?,
        Expr::BinOp(op, lhs, rhs) => PatternGuardExpr::Binary {
            op: match op {
                crate::ast::BinOp::Eq => PatternGuardBinOp::Eq,
                crate::ast::BinOp::Neq => PatternGuardBinOp::Neq,
                crate::ast::BinOp::Lt => PatternGuardBinOp::Lt,
                crate::ast::BinOp::LtEq => PatternGuardBinOp::LtEq,
                crate::ast::BinOp::Gt => PatternGuardBinOp::Gt,
                crate::ast::BinOp::GtEq => PatternGuardBinOp::GtEq,
                crate::ast::BinOp::And => PatternGuardBinOp::And,
                crate::ast::BinOp::Or => PatternGuardBinOp::Or,
                crate::ast::BinOp::Add
                | crate::ast::BinOp::Sub
                | crate::ast::BinOp::Mul
                | crate::ast::BinOp::Div
                | crate::ast::BinOp::Rem => unreachable!("an arithmetic operator is a call"),
                crate::ast::BinOp::Cons
                | crate::ast::BinOp::ListConcat
                | crate::ast::BinOp::ListSubtract
                | crate::ast::BinOp::BinConcat
                | crate::ast::BinOp::Range
                | crate::ast::BinOp::RangeStep
                | crate::ast::BinOp::In
                | crate::ast::BinOp::NotIn => return Err(SourcePatternError::UnsupportedGuardExpr),
            },
            lhs: Box::new(guard_expr_from_ast(
                &lhs.node,
                bindings,
                pinned_by_name,
                prepared_keys,
                resolver,
            )?),
            rhs: Box::new(guard_expr_from_ast(
                &rhs.node,
                bindings,
                pinned_by_name,
                prepared_keys,
                resolver,
            )?),
        },
        Expr::Call(target, args) => {
            let Some(callee) = crate::ast::CallableName::for_call(&target.node, args.len()) else {
                return Err(SourcePatternError::UnsupportedGuardExpr);
            };
            guard_call_expr(
                callee,
                args.iter().map(|arg| &arg.node),
                bindings,
                pinned_by_name,
                prepared_keys,
                resolver,
            )?
        }
        _ => return Err(SourcePatternError::UnsupportedGuardExpr),
    })
}

/// The question whether `field`, which starts where `after` ended, fits the
/// bitstring `subject`; `None` for the empty pattern, which asks only for a
/// bitstring. A question that ends the pattern also asks that nothing follows.
fn bitstring_question<TypeHandle: Clone>(
    subject: SubjectId,
    after: Option<SubjectId>,
    field: Option<SubjectId>,
    require_done: bool,
) -> RegionQuestion<TypeHandle> {
    let predicate = RegionPredicate::new(
        subject,
        Region::Bitstring(BitstringShape {
            start: after,
            fields: field.into_iter().collect(),
            require_done,
        }),
    );
    let mut match_evidence = EdgeEvidence::from_proof(predicate.clone(), super::ProofSense::Holds);
    match_evidence.projections = field.into_iter().collect();
    RegionQuestion {
        predicate: predicate.clone(),
        match_evidence,
        miss_evidence: EdgeEvidence::from_proof(predicate, super::ProofSense::DoesNotHold),
    }
}

/// A guard's call: an operator or a named function, resolved through the same
/// namespace a body's call is.
fn guard_call_expr<'e, F, TypeHandle>(
    callee: crate::ast::CallableName,
    args: impl ExactSizeIterator<Item = &'e Expr>,
    bindings: &HashMap<Var, SubjectId>,
    pinned_by_name: &HashMap<Var, PinnedValueId>,
    prepared_keys: &mut Vec<GroundValue>,
    resolver: &mut F,
) -> Result<PatternGuardExpr<TypeHandle>, SourcePatternError>
where
    F: PatternResolver<TypeHandle>,
{
    let arity = args.len();
    let callee = resolver
        .guard_call(&callee, arity)?
        .ok_or(SourcePatternError::UnsupportedGuardExpr)?;
    if callee.always_fails() {
        return Ok(PatternGuardExpr::Fails);
    }
    let args = args
        .map(|arg| guard_expr_from_ast(arg, bindings, pinned_by_name, prepared_keys, resolver))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(match callee {
        GuardCallee::Helper(dispatch) => {
            let prepared = dispatch
                .plan
                .prepared_keys
                .iter()
                .map(|key| intern_prepared_key(prepared_keys, key))
                .collect();
            PatternGuardExpr::Dispatch {
                inputs: args,
                prepared,
                dispatch,
            }
        }
        GuardCallee::Extern(extern_fn) => PatternGuardExpr::Extern { extern_fn, args },
        GuardCallee::Raise => PatternGuardExpr::Fails,
    })
}

pub(crate) fn pattern_dispatch_from_source<TypeHandle: Clone + Eq + Hash>(
    patterns: SourcePatternRows<TypeHandle>,
) -> Result<PatternDispatchPlan<TypeHandle>, PatternDispatchError> {
    let mut resolver = |_callee: &crate::ast::CallableName,
                        _arity: usize|
     -> Result<Option<GuardCallee<TypeHandle>>, SourcePatternError> { Ok(None) };
    pattern_dispatch_from_source_with_resolver(&patterns, &mut resolver)
}

pub(crate) fn pattern_dispatch_from_source_with_resolver<F, TypeHandle>(
    patterns: &SourcePatternRows<TypeHandle>,
    resolver: &mut F,
) -> Result<PatternDispatchPlan<TypeHandle>, PatternDispatchError>
where
    F: PatternResolver<TypeHandle>,
    TypeHandle: Clone + Eq + Hash,
{
    pattern_dispatch_from_rows(
        patterns.input_count,
        &patterns.prematch,
        patterns.last_resort.as_ref(),
        patterns.rows.iter(),
        resolver,
    )
}

/// A dispatch plan over `rows`, which need not be contiguous in the source
/// rows they were taken from.
pub(crate) fn pattern_dispatch_from_rows<'a, F, TypeHandle>(
    input_count: usize,
    prematch: &source::Prematch,
    last_resort: Option<&LastResort>,
    rows: impl Iterator<Item = &'a PatternRow<TypeHandle>> + Clone,
    resolver: &mut F,
) -> Result<PatternDispatchPlan<TypeHandle>, PatternDispatchError>
where
    F: PatternResolver<TypeHandle>,
    TypeHandle: Clone + Eq + Hash + 'a,
{
    let mut producer = PatternDispatchProducer::new(input_count, prematch, last_resort, rows.clone(), false)
        .map_err(PatternDispatchError::SourcePattern)?;
    for row in rows {
        producer
            .add_row(row, None, resolver)
            .map_err(PatternDispatchError::SourcePattern)?;
    }
    producer.finish(&*resolver).map(|(plan, _)| plan)
}

/// A guard helper's plan, and its clauses as facts a caller can unfold. The
/// clause bodies are read beside the rows, in clause order.
fn pattern_dispatch_with_facts<F, TypeHandle>(
    patterns: &SourcePatternRows<TypeHandle>,
    bodies: &[&Spanned<Expr>],
    resolver: &mut F,
) -> Result<(PatternDispatchPlan<TypeHandle>, Option<GuardFacts<TypeHandle>>), PatternDispatchError>
where
    F: PatternResolver<TypeHandle>,
    TypeHandle: Clone + Eq + Hash,
{
    let rows = patterns.rows.iter();
    let mut producer = PatternDispatchProducer::new(
        patterns.input_count,
        &patterns.prematch,
        patterns.last_resort.as_ref(),
        rows.clone(),
        true,
    )
    .map_err(PatternDispatchError::SourcePattern)?;
    for (row, body) in rows.zip(bodies) {
        producer
            .add_row(row, Some(body), resolver)
            .map_err(PatternDispatchError::SourcePattern)?;
    }
    producer.finish(&*resolver)
}

struct PatternDispatchProducer<TypeHandle> {
    builder: DispatchMatrixBuilder<TypeHandle>,
    input_count: usize,
    prematch: source::Prematch,
    subjects: HashMap<PatternSubjectRef, SubjectId>,
    guard_subject: SubjectId,
    pinned: Vec<PatternPinnedInput>,
    pinned_by_name: HashMap<Var, PinnedValueId>,
    prepared_keys: Vec<GroundValue>,
    outcomes: Vec<PatternDispatchOutcome>,
    guards: Vec<PatternGuardExpr<TypeHandle>>,
    projections: HashMap<(SubjectId, ProjectionKind), SubjectId>,
    /// Where sibling rows' literal fields are cut so they share their reads.
    literal_cuts: LiteralCuts,
    last_resort: Option<LastResort>,
    /// Each row's facts, kept when the rows are a guard helper's clauses.
    clause_facts: Option<Vec<ClauseFacts<TypeHandle>>>,
}

impl<TypeHandle: Clone + Eq + Hash> PatternDispatchProducer<TypeHandle> {
    fn new<'a>(
        input_count: usize,
        prematch: &source::Prematch,
        last_resort: Option<&LastResort>,
        rows: impl Iterator<Item = &'a PatternRow<TypeHandle>> + Clone,
        keep_clause_facts: bool,
    ) -> Result<Self, SourcePatternError>
    where
        TypeHandle: 'a,
    {
        validate_source_rows(input_count, rows.clone())?;
        let mut builder = DispatchMatrixBuilder::typed();
        let mut subjects = HashMap::default();
        for ordinal in 0..input_count {
            let subject = builder.add_input_subject();
            let ordinal = ordinal as u32;
            subjects.insert(PatternSubjectRef::Input(ordinal), subject);
        }
        let guard_subject = subjects
            .get(&PatternSubjectRef::Input(0))
            .copied()
            .unwrap_or_else(|| builder.add_input_subject());
        let literal_cuts = LiteralCuts::of_rows(rows.clone());
        let pinned = collect_pinned_names(prematch, rows);
        let pinned_by_name = pinned
            .iter()
            .enumerate()
            .map(|(index, pin)| (pin.name.clone(), PinnedValueId(index as u32)))
            .collect();
        Ok(Self {
            builder,
            input_count,
            prematch: prematch.clone(),
            subjects,
            guard_subject,
            pinned,
            pinned_by_name,
            prepared_keys: Vec::new(),
            outcomes: Vec::new(),
            guards: Vec::new(),
            projections: HashMap::default(),
            literal_cuts,
            last_resort: last_resort.cloned(),
            clause_facts: keep_clause_facts.then(Vec::new),
        })
    }

    fn add_row<F>(
        &mut self,
        row: &PatternRow<TypeHandle>,
        body: Option<&Spanned<Expr>>,
        resolver: &mut F,
    ) -> Result<(), SourcePatternError>
    where
        F: PatternResolver<TypeHandle>,
    {
        let mut questions: Vec<RegionQuestion<TypeHandle>> = Vec::new();
        let mut bindings = Vec::new();
        for (ordinal, pattern) in row.patterns.iter().enumerate() {
            let subject = PatternSubjectRef::Input(ordinal as u32);
            self.append_pattern(
                &pattern.node,
                pattern.span,
                &subject,
                &mut questions,
                &mut bindings,
                resolver,
            )?;
        }
        let mut bound: HashMap<Var, SubjectId> = HashMap::default();
        for binding in &bindings {
            bound.insert(binding.name.clone(), binding.source);
        }
        let guard = match &row.guard {
            Some(guard) => self.admit_guard(guard, &bound, resolver)?,
            None => Alternatives::single(Conjunction::default()),
        };
        let ways = if row.preconditions.is_empty() {
            guard.after(&questions)
        } else {
            let alternatives = row
                .preconditions
                .iter()
                .map(|preconditions| {
                    let mut prefix = questions.clone();
                    for (subject_ref, ty) in preconditions {
                        let question = RegionQuestion::type_region(self.subject_id(subject_ref)?, ty.clone());
                        if !prefix.contains(&question) {
                            prefix.push(question);
                        }
                    }
                    Ok(prefix)
                })
                .collect::<Result<Vec<_>, SourcePatternError>>()?;
            guard.after_alternatives(&alternatives)
        };
        if self.clause_facts.is_some() {
            let body = body.ok_or(SourcePatternError::UnsupportedGuardExpr)?;
            let answer = self.admit_body(body, &bound, resolver)?;
            if let Some(facts) = self.clause_facts.as_mut() {
                facts.push(ClauseFacts {
                    matches: ways.clone(),
                    answer,
                });
            }
        }
        let RowTarget::Body(body_id) = row.target else {
            return self.add_miss_arms(ways);
        };
        self.add_arms(ways)?;
        self.outcomes.push(PatternDispatchOutcome {
            body_id,
            bindings,
            span: row
                .patterns
                .first()
                .map(|pattern| pattern.span)
                .or_else(|| row.guard.as_ref().map(|guard| guard.span))
                .unwrap_or(Span::DUMMY),
        });
        Ok(())
    }

    /// One arm for each way the clause can match, all to the clause's one
    /// outcome, in the order the ways are tried.
    fn add_arms(&mut self, ways: Alternatives<TypeHandle>) -> Result<(), SourcePatternError> {
        let multiplicity = match ways.ways() {
            [_] => OutcomeMultiplicity::Unique,
            _ => OutcomeMultiplicity::Shared,
        };
        let outcome = self.builder.add_outcome(multiplicity);
        for way in ways.ways().iter().cloned() {
            let questions = self.way_questions(way);
            self.builder
                .add_arm_questions(questions, EdgeEvidence::empty(), outcome)
                .map_err(|err| SourcePatternError::DispatchMatrix(format!("{err:?}")))?;
        }
        Ok(())
    }

    /// What an arm asks to match one way: the way's questions, then its
    /// guard when it has one.
    fn way_questions(&mut self, way: Conjunction<TypeHandle>) -> Vec<RegionQuestion<TypeHandle>> {
        let mut questions = way.questions.clone();
        if let Some(guard_expr) = way.guard_expr() {
            let guard_id = GuardId(self.guards.len() as u32);
            self.guards.push(guard_expr);
            questions.push(RegionQuestion::new(RegionPredicate::new(
                self.guard_subject,
                Region::Guard(guard_id),
            )));
        }
        questions
    }

    /// One arm for each way a row that leads to the miss can match, in the
    /// order the ways are tried.
    fn add_miss_arms(&mut self, ways: Alternatives<TypeHandle>) -> Result<(), SourcePatternError> {
        for way in ways.ways().iter().cloned() {
            let questions = self.way_questions(way);
            self.builder
                .add_miss_arm_questions(questions)
                .map_err(|err| SourcePatternError::DispatchMatrix(format!("{err:?}")))?;
        }
        Ok(())
    }

    fn finish(
        self,
        resolver: &impl PatternResolver<TypeHandle>,
    ) -> Result<(PatternDispatchPlan<TypeHandle>, Option<GuardFacts<TypeHandle>>), PatternDispatchError> {
        let undefined = self.prematch.undefined_pins(&self.pinned);
        if !undefined.is_empty() {
            return Err(PatternDispatchError::SourcePattern(SourcePatternError::UndefinedPins(
                undefined,
            )));
        }
        let matrix = self.builder.build().map_err(PatternDispatchError::MatrixBuild)?;
        assert_eq!(
            matrix.outcomes.len(),
            self.outcomes.len(),
            "source pattern production creates one payload per matrix outcome"
        );
        assert!(
            matrix
                .outcomes
                .iter()
                .enumerate()
                .all(|(index, outcome)| outcome.id.0 as usize == index),
            "the temporary matrix records outcomes in OutcomeId order"
        );
        let pinned_inputs = self.pinned.iter().map(|pin| pin.input).collect::<Vec<_>>();
        // A guard question rides a carrier subject, so only its leaves say
        // which inputs the guard demands.
        let guard_leaves = self.guards.iter().map(PatternGuardExpr::leaves).collect::<Vec<_>>();
        let inputs = PlanInputs {
            // The DECLARED input count, not the matrix's subject count: a plan
            // that declares no inputs still mints one subject to carry guards.
            count: self.input_count,
            pinned: &pinned_inputs,
            guard_leaves: &guard_leaves,
            literal_blind: &|ty| resolver.is_literal_blind(ty),
        };
        let facts = self.clause_facts.map(|clauses| GuardFacts {
            subjects: matrix.subjects.clone(),
            clauses,
        });
        #[cfg(test)]
        let source_matrix = matrix.clone();
        let mut graph = compile_dispatch_matrix(matrix, inputs)
            .map_err(PatternDispatchError::Compile)?
            .graph;
        // Raising the last resort reads the inputs it shows, whether or not
        // any test did. A plan with no outcome decides nothing, so no atom it
        // shows can change what the body does: it needs the value, not which
        // literal it is. Where outcomes exist, the shown subject is one the
        // outcomes also bind, and the key keeps it whole.
        let raised = self.last_resort.as_ref().map_or(0, LastResort::consumed_inputs);
        debug_assert!(
            raised <= self.input_count,
            "a last resort that consumes {raised} inputs was given a plan of {} inputs",
            self.input_count
        );
        let shown = if self.outcomes.is_empty() {
            DispatchDemand::Class
        } else {
            DispatchDemand::Whole
        };
        for demand in graph.input_demand.iter_mut().take(raised) {
            demand.join_assign(shown.clone());
        }
        let proven_tuple_arities = (0..self.input_count)
            .map(|ordinal| graph.proven_input_arity(ordinal as u32))
            .collect();
        let prefixes = inspected_list_prefixes(&graph, self.input_count);
        let plan = PatternDispatchPlan {
            graph,
            #[cfg(test)]
            source_matrix,
            input_count: self.input_count,
            outcomes: self.outcomes.into(),
            guards: self.guards.into(),
            guard_leaves: guard_leaves.into(),
            pinned: self.pinned.into(),
            prepared_keys: self.prepared_keys,
            last_resort: self.last_resort,
            proven_tuple_arities,
            inspected_list_prefixes: (!prefixes.is_empty()).then(|| prefixes.into()),
        };
        Ok((plan, facts.filter(GuardFacts::is_portable)))
    }

    fn append_pattern(
        &mut self,
        pattern: &Pattern,
        span: Span,
        subject: &PatternSubjectRef,
        questions: &mut Vec<RegionQuestion<TypeHandle>>,
        bindings: &mut Vec<PatternDispatchBinding>,
        resolver: &mut impl PatternResolver<TypeHandle>,
    ) -> Result<(), SourcePatternError> {
        match pattern {
            Pattern::Wildcard => {}
            Pattern::Var(name) => self.bind(name, span, subject, questions, bindings)?,
            Pattern::Both(left, right) => {
                self.append_pattern(&left.node, left.span, subject, questions, bindings, resolver)?;
                self.append_pattern(&right.node, right.span, subject, questions, bindings, resolver)?;
            }
            Pattern::Pinned(name) => {
                let pinned = *self
                    .pinned_by_name
                    .get(name)
                    .ok_or_else(|| SourcePatternError::UnknownPinned(name.to_string()))?;
                let subject = self.subject_id(subject)?;
                questions.push(RegionQuestion::equality(subject, ComparisonValue::Pinned(pinned)));
            }
            Pattern::Int(value) => self.const_question(subject, GroundValue::Int(*value), questions)?,
            Pattern::Float(value) => self.const_question(subject, GroundValue::Float(value.to_bits()), questions)?,
            Pattern::Binary(bytes) => {
                let fields = crate::ast::binary_literal_fields(bytes, span);
                self.append_bitstring_pattern(&fields, subject, questions, bindings, resolver)?
            }
            Pattern::Atom(name) => self.const_question(subject, GroundValue::Atom(name.clone()), questions)?,
            Pattern::Bool(value) => self.const_question(subject, GroundValue::Bool(*value), questions)?,
            Pattern::Nil => self.const_question(subject, GroundValue::Nil, questions)?,
            Pattern::AnyAtom => {
                let source = self.subject_id(subject)?;
                questions.push(RegionQuestion::type_region(source, resolver.atom_type()?));
            }
            Pattern::Tuple(fields) => {
                let subject_id = self.subject_id(subject)?;
                let mut field_subjects = Vec::with_capacity(fields.len());
                for (index, field) in fields.iter().enumerate() {
                    let field_subject = PatternSubjectRef::TupleField {
                        tuple: Box::new(subject.clone()),
                        index: index as u32,
                    };
                    let field_id = self.subject_id(&field_subject)?;
                    field_subjects.push((field_subject, field_id, field));
                }
                questions.push(RegionQuestion::tuple_arity(
                    subject_id,
                    fields.len() as u32,
                    field_subjects.iter().map(|(_, field_id, _)| *field_id),
                ));
                for (field_subject, _, field) in field_subjects {
                    self.append_pattern(&field.node, field.span, &field_subject, questions, bindings, resolver)?;
                }
            }
            Pattern::List(elems, tail) => {
                self.append_list_pattern(elems, tail.as_deref(), subject, questions, bindings, resolver)?;
            }
            Pattern::Map(entries) => {
                let subject_id = self.subject_id(subject)?;
                questions.push(RegionQuestion::new(RegionPredicate::new(subject_id, Region::MapKind)));
                for (key_pat, val_pat) in entries {
                    let key = self.map_key(&key_pat.node)?;
                    let value_subject = PatternSubjectRef::MapValue {
                        map: Box::new(subject.clone()),
                        key: key.clone(),
                    };
                    let value_id = self.subject_id(&value_subject)?;
                    questions.push(RegionQuestion::map_key_present(subject_id, key, value_id));
                    self.append_pattern(
                        &val_pat.node,
                        val_pat.span,
                        &value_subject,
                        questions,
                        bindings,
                        resolver,
                    )?;
                }
            }
            // `%S{f: p}` is `%{__struct__: S, f: p}`: the struct's module, then
            // each written field's presence, a map-key question like any other.
            Pattern::Struct { module, fields } => {
                let ty = resolver.struct_type(module)?;
                let source = self.subject_id(subject)?;
                questions.push(RegionQuestion::type_region(source, ty));
                for (field, value) in fields {
                    let projected = PatternSubjectRef::StructField {
                        record: Box::new(subject.clone()),
                        field: field.clone(),
                    };
                    let result = self.subject_id(&projected)?;
                    let key = ComparisonValue::Const(GroundValue::Atom(field.clone()));
                    questions.push(RegionQuestion::map_key_present(source, key, result));
                    self.append_pattern(&value.node, value.span, &projected, questions, bindings, resolver)?;
                }
            }
            Pattern::Bitstring(fields) => {
                self.append_bitstring_pattern(fields, subject, questions, bindings, resolver)?
            }
        }
        Ok(())
    }

    /// A bitstring pattern is one question per field, each starting where the
    /// one before it ended, so that two clauses whose leading fields are the
    /// same subjects ask the same leading questions and share them. Only the
    /// last asks that no bits remain. A pattern that is one whole rest reads no
    /// bits: it asks the subject's type, and its field is the subject.
    fn append_bitstring_pattern(
        &mut self,
        fields: &[crate::ast::PatternField],
        subject: &PatternSubjectRef,
        questions: &mut Vec<RegionQuestion<TypeHandle>>,
        bindings: &mut Vec<PatternDispatchBinding>,
        resolver: &mut impl PatternResolver<TypeHandle>,
    ) -> Result<(), SourcePatternError> {
        let fields = &self.literal_cuts.cut(subject, fields);
        let subject_id = self.subject_id(subject)?;
        if let Some((rest, field)) = WholeRest::of(fields) {
            questions.push(RegionQuestion::type_region(subject_id, resolver.whole_rest_type(rest)?));
            return self.append_pattern(
                &field.value.node,
                field.value.span,
                subject,
                questions,
                bindings,
                resolver,
            );
        }
        if fields.is_empty() {
            questions.push(bitstring_question(subject_id, None, None, true));
            return Ok(());
        }
        let mut binding_subjects: HashMap<Var, SubjectId> = HashMap::default();
        let mut previous = None;
        for (index, field) in fields.iter().enumerate() {
            let field_id = self.bitstring_field(
                subject_id,
                previous,
                index + 1 == fields.len(),
                field,
                &binding_subjects,
                resolver,
            )?;
            questions.push(bitstring_question(
                subject_id,
                previous,
                Some(field_id),
                index + 1 == fields.len(),
            ));
            for name in direct_bitfield_bindings(&field.value.node) {
                binding_subjects.insert(name, field_id);
            }
            self.append_pattern(
                &field.value.node,
                field.value.span,
                &PatternSubjectRef::Subject(field_id),
                questions,
                bindings,
                resolver,
            )?;
            previous = Some(field_id);
        }
        Ok(())
    }

    fn append_list_pattern(
        &mut self,
        elems: &[Spanned<Pattern>],
        tail: Option<&Spanned<Pattern>>,
        subject: &PatternSubjectRef,
        questions: &mut Vec<RegionQuestion<TypeHandle>>,
        bindings: &mut Vec<PatternDispatchBinding>,
        resolver: &mut impl PatternResolver<TypeHandle>,
    ) -> Result<(), SourcePatternError> {
        if elems.is_empty() {
            if let Some(tail) = tail {
                return self.append_pattern(&tail.node, tail.span, subject, questions, bindings, resolver);
            }
            let subject_id = self.subject_id(subject)?;
            questions.push(RegionQuestion::list_empty(subject_id));
            return Ok(());
        }
        let subject_id = self.subject_id(subject)?;
        let head_subject = PatternSubjectRef::ListHead(Box::new(subject.clone()));
        let tail_subject = PatternSubjectRef::ListTail(Box::new(subject.clone()));
        let head_id = self.subject_id(&head_subject)?;
        let tail_id = self.subject_id(&tail_subject)?;
        questions.push(RegionQuestion::list_cons(subject_id, head_id, tail_id));
        self.append_pattern(
            &elems[0].node,
            elems[0].span,
            &head_subject,
            questions,
            bindings,
            resolver,
        )?;
        if elems.len() == 1 {
            if let Some(tail) = tail {
                self.append_pattern(&tail.node, tail.span, &tail_subject, questions, bindings, resolver)
            } else {
                questions.push(RegionQuestion::list_empty(tail_id));
                Ok(())
            }
        } else {
            self.append_list_pattern(&elems[1..], tail, &tail_subject, questions, bindings, resolver)
        }
    }

    /// The subject of one field of the bitstring `subject`, which follows
    /// `previous`.
    fn bitstring_field(
        &mut self,
        subject: SubjectId,
        previous: Option<SubjectId>,
        is_last: bool,
        field: &crate::ast::PatternField,
        binding_subjects: &HashMap<Var, SubjectId>,
        resolver: &mut impl PatternResolver<TypeHandle>,
    ) -> Result<SubjectId, SourcePatternError> {
        let size = match &field.spec.size {
            None => None,
            Some(PatternBitSize::Literal(value)) => Some(BitstringFieldSize::Literal(*value)),
            Some(PatternBitSize::Var(name)) => Some(match binding_subjects.get(&name.node).copied() {
                Some(subject) => BitstringFieldSize::Binding(subject),
                // A size name no earlier field of this bitstring binds is a
                // pin: it names a binding that existed before the pattern
                // began.
                None => BitstringFieldSize::Pinned(self.pin_for_name(&name.node, field.value.span)),
            }),
            Some(PatternBitSize::Pinned(name)) => Some(BitstringFieldSize::Pinned(
                self.pin_for_name(&name.node, field.value.span),
            )),
            Some(PatternBitSize::ByteSizeOf(name)) => Some(BitstringFieldSize::PinnedByteSize(
                self.pin_for_name(name, field.value.span),
            )),
            Some(PatternBitSize::Expr { expr, pins }) => {
                Some(self.size_guard(expr, pins, binding_subjects, resolver)?)
            }
        };
        let extraction = super::BitstringExtraction {
            previous,
            spec: BitstringFieldShape {
                kind: field.spec.ty,
                size,
                endian: field.spec.endian,
                signed: field.spec.signed,
                unit: field.spec.unit,
                rest_proven_whole: false,
            },
            is_last,
        };
        self.project(subject, ProjectionKind::BitstringField(extraction))
    }

    fn const_question(
        &mut self,
        subject: &PatternSubjectRef,
        value: GroundValue,
        questions: &mut Vec<RegionQuestion<TypeHandle>>,
    ) -> Result<(), SourcePatternError> {
        let subject = self.subject_id(subject)?;
        questions.push(RegionQuestion::equality(subject, ComparisonValue::Const(value)));
        Ok(())
    }

    fn bind(
        &mut self,
        name: &Var,
        span: Span,
        subject: &PatternSubjectRef,
        questions: &mut Vec<RegionQuestion<TypeHandle>>,
        bindings: &mut Vec<PatternDispatchBinding>,
    ) -> Result<(), SourcePatternError> {
        let source = self.subject_id(subject)?;
        match bindings.iter().find(|binding| binding.name == *name) {
            Some(first) if first.source == source => {}
            Some(first) => questions.push(RegionQuestion::equality(source, ComparisonValue::Subject(first.source))),
            None => bindings.push(PatternDispatchBinding {
                name: name.clone(),
                source,
                span,
            }),
        }
        Ok(())
    }

    /// A size written as an expression is a guard expression whose value is the
    /// size. A name an earlier field of the bitstring binds is that field; every
    /// other name reads a binding from before the pattern began, which for a
    /// variable in `pins` is the binding of the name it pins.
    fn size_guard(
        &mut self,
        expr: &Spanned<Expr>,
        pins: &BTreeMap<Var, Var>,
        earlier_fields: &HashMap<Var, SubjectId>,
        resolver: &mut impl PatternResolver<TypeHandle>,
    ) -> Result<BitstringFieldSize, SourcePatternError> {
        let earlier_names = earlier_fields.keys().cloned().collect();
        let mut captured = Vec::new();
        source::collect_guard_capture_names(expr, &earlier_names, &mut captured);
        let pinned_by_name = captured
            .into_iter()
            .map(|read| {
                let pin = self.pin_for_name(pins.get(&read.name).unwrap_or(&read.name), read.span);
                (read.name, pin)
            })
            .collect();
        let guard = guard_expr_from_ast(
            &expr.node,
            earlier_fields,
            &pinned_by_name,
            &mut self.prepared_keys,
            resolver,
        )?;
        let id = GuardId(self.guards.len() as u32);
        self.guards.push(guard);
        Ok(BitstringFieldSize::Guard(id))
    }

    /// A pin for a name the pattern does not bind, created on first use and
    /// resolved against the rows' prematch like every other pin.
    fn pin_for_name(&mut self, name: &Var, span: Span) -> PinnedValueId {
        if let Some(id) = self.pinned_by_name.get(name) {
            return *id;
        }
        let id = PinnedValueId(self.pinned.len() as u32);
        self.pinned.push(PatternPinnedInput {
            name: name.clone(),
            input: self.prematch.input_for(name),
            span,
            kind: PinnedKind::Variable,
        });
        self.pinned_by_name.insert(name.clone(), id);
        id
    }

    fn subject_id(&mut self, subject: &PatternSubjectRef) -> Result<SubjectId, SourcePatternError> {
        if let Some(id) = self.subjects.get(subject).copied() {
            return Ok(id);
        }
        let id = match subject {
            PatternSubjectRef::Input(_) => return Err(SourcePatternError::UnknownSubject(subject.clone())),
            PatternSubjectRef::TupleField { tuple, index } => {
                let source = self.subject_id(tuple)?;
                self.project(source, ProjectionKind::TupleField(*index))?
            }
            PatternSubjectRef::StructField { record, field } => {
                let source = self.subject_id(record)?;
                self.project(source, ProjectionKind::StructField(field.clone()))?
            }
            PatternSubjectRef::ListHead(list) => {
                let source = self.subject_id(list)?;
                self.project(source, ProjectionKind::ListHead)?
            }
            PatternSubjectRef::ListTail(list) => {
                let source = self.subject_id(list)?;
                self.project(source, ProjectionKind::ListTail)?
            }
            PatternSubjectRef::MapValue { map, key } => {
                let source = self.subject_id(map)?;
                self.project(source, ProjectionKind::MapValue { key: key.clone() })?
            }
            PatternSubjectRef::Subject(id) => *id,
        };
        self.subjects.insert(subject.clone(), id);
        Ok(id)
    }

    fn project(&mut self, source: SubjectId, kind: ProjectionKind) -> Result<SubjectId, SourcePatternError> {
        let key = (source, kind);
        if let Some(id) = self.projections.get(&key) {
            return Ok(*id);
        }
        let id = self
            .builder
            .add_projected_subject(source, key.1.clone())
            .map_err(|err| SourcePatternError::DispatchMatrix(format!("{err:?}")))?;
        self.projections.insert(key, id);
        Ok(id)
    }

    /// The key a map pattern looks up: a literal, or the value a pinned
    /// variable holds.
    fn map_key(&mut self, pattern: &Pattern) -> Result<ComparisonValue, SourcePatternError> {
        let literal = match pattern {
            Pattern::Pinned(name) => {
                return self
                    .pinned_by_name
                    .get(name)
                    .map(|pinned| ComparisonValue::Pinned(*pinned))
                    .ok_or_else(|| SourcePatternError::UnknownPinned(name.to_string()));
            }
            Pattern::Int(value) => GroundValue::Int(*value),
            Pattern::Float(value) => GroundValue::Float(value.to_bits()),
            Pattern::Binary(bytes) => GroundValue::Utf8Binary(bytes.clone()),
            Pattern::Atom(name) => GroundValue::Atom(name.clone()),
            Pattern::Bool(value) => GroundValue::Bool(*value),
            Pattern::Nil => GroundValue::Nil,
            _ => return Err(SourcePatternError::UnsupportedMapKey),
        };
        self.prepare_heap_key(&literal);
        Ok(ComparisonValue::Const(literal))
    }

    fn prepare_heap_key(&mut self, key: &GroundValue) {
        if !matches!(
            key,
            GroundValue::Float(_) | GroundValue::Atom(_) | GroundValue::Utf8Binary(_)
        ) {
            return;
        }
        intern_prepared_key(&mut self.prepared_keys, key);
    }
}

/// The conjuncts of a guard, left to right. Only a top-level `and` splits;
/// an `or` is read as the sides it is made of when one is live, and a `not` as its complement.
pub(super) fn and_chain(guard: &Spanned<Expr>) -> Vec<&Spanned<Expr>> {
    match &guard.node {
        Expr::BinOp(crate::ast::BinOp::And, lhs, rhs) => {
            let mut chain = and_chain(lhs);
            chain.extend(and_chain(rhs));
            chain
        }
        _ => vec![guard],
    }
}

/// The sides of an `or`, left to right, however it nests.
pub(super) fn or_chain(expr: &Spanned<Expr>) -> Vec<&Spanned<Expr>> {
    match &expr.node {
        Expr::BinOp(crate::ast::BinOp::Or, lhs, rhs) => {
            let mut chain = or_chain(lhs);
            chain.extend(or_chain(rhs));
            chain
        }
        _ => vec![expr],
    }
}

pub(super) fn intern_prepared_key(keys: &mut Vec<GroundValue>, key: &GroundValue) -> PreparedKeyId {
    let index = keys.iter().position(|prepared| prepared == key).unwrap_or_else(|| {
        keys.push(key.clone());
        keys.len() - 1
    });
    PreparedKeyId(index as u32)
}

fn validate_source_rows<'a, TypeHandle: 'a>(
    input_count: usize,
    rows: impl Iterator<Item = &'a PatternRow<TypeHandle>> + Clone,
) -> Result<(), SourcePatternError> {
    for row in rows.clone() {
        let actual = row.patterns.len();
        if actual != input_count {
            return Err(SourcePatternError::RowPatternArity {
                expected: input_count,
                actual,
                target: row.target,
            });
        }
    }
    let bodies = rows.filter_map(PatternRow::body);
    for (previous, current) in bodies.clone().zip(bodies.skip(1)) {
        if previous >= current {
            return Err(SourcePatternError::NonMonotonicBodyId { previous, current });
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "pattern_test.rs"]
mod pattern_test;
