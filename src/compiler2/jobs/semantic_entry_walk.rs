//! The walk of an activation's entries, on [`walk_entries`]: a body's chain
//! of continuations and its nested branches cost heap, not the compiler's own
//! stack.

use super::*;
use crate::compiler2::body::{
    BodyTables, BuiltItem, ControlDispatch, ControlEntryId, LoweredReceive, OutcomeEdge, WaysIn,
};
use crate::compiler2::dispatch_reachability::project_subject;
use crate::compiler2::entry_walk::{EnterResult, Entered, EntryWalk, ResumeResult, Resumed};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;

/// One incoming edge can carry several rows. Only a unique starting
/// path followed by exclusive deliveries proves the entry is visited once.
pub(super) enum EntryScope {
    Linear(LinearScope),
    Projected(ProjectedScope),
}

impl EntryScope {
    pub(super) fn start(paths: usize, count: usize, row: Rc<[MapReach]>) -> Self {
        if paths == 1 {
            Self::Linear(Scope {
                held: ValueMap::for_values(count),
                int_constants: BTreeMap::new(),
                entered: BTreeMap::new(),
                row,
                facts: Vec::new(),
            })
        } else {
            Self::Projected(ProjectedScope {
                row,
                ..Default::default()
            })
        }
    }

    fn transfers(&self, ways: WaysIn) -> bool {
        matches!(self, Self::Linear(_)) && ways.deliveries == 1 && ways.branches == 0
    }
}

impl std::ops::Deref for EntryScope {
    type Target = SemanticValues;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Linear(scope) => scope,
            Self::Projected(scope) => scope,
        }
    }
}

impl std::ops::DerefMut for EntryScope {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Self::Linear(scope) => scope,
            Self::Projected(scope) => scope,
        }
    }
}

type Incoming = (ControlEntryId, EntryScope);

fn arg_values(args: &[CallArg]) -> Vec<ValueId> {
    args.iter().map(|arg| arg.value).collect()
}

/// The functions called directly from `from` on, each with the arguments it
/// is passed, that are passed one of `values` again.
fn later_calls<'e>(
    entries: &'e [LoweredEntry],
    from: ControlEntryId,
    values: &[ValueId],
) -> Vec<(FunctionId, &'e [CallArg])> {
    let mut seen = HashSet::default();
    let mut pending = vec![from];
    let mut calls = Vec::new();
    while let Some(entry) = pending.pop() {
        if !seen.insert(entry) {
            continue;
        }
        let tail = &entries[entry.as_u32() as usize].tail;
        match tail {
            LoweredTail::DirectCall { callee, args, dest, .. } => {
                if let DirectCallee::Function(function) = callee
                    && args.iter().any(|arg| values.contains(&arg.value))
                {
                    calls.push((*function, args.as_slice()));
                }
                pending.extend(delivered_to(dest));
            }
            LoweredTail::Value { dest, .. } | LoweredTail::ClosureCall { dest, .. } => pending.extend(delivered_to(dest)),
            _ => pending.extend((0..).map_while(|index| tail.branch(index))),
        }
    }
    calls
}

fn delivered_to(dest: &ControlDestination) -> Option<ControlEntryId> {
    match dest {
        ControlDestination::Deliver(entry) => Some(*entry),
        ControlDestination::Return => None,
    }
}

pub(super) struct EntryWalker<'a, 'u, T> {
    pub(super) world: &'a mut World,
    pub(super) tel: &'a T,
    pub(super) entries: &'a [LoweredEntry],
    pub(super) tables: &'a BodyTables,
    pub(super) walks: &'a mut EntryWalkTable,
    pub(super) value_types: &'a mut ValueTypes,
    pub(super) calls: &'a mut Vec<CallEmission>,
    pub(super) activation: &'a ActivationKey,
    pub(super) walk: &'a mut SemanticWalk<'u>,
}

/// An entry part-way through the walk: what the walk table records of it,
/// and what its tail waits on.
pub(super) struct EntryVisit<'a> {
    entry: ControlEntryId,
    /// Only another arrival can ask for the answer and replay its claims.
    memo: Option<(ProjectedScope, usize)>,
    stage: Stage<'a>,
}

enum Stage<'a> {
    /// Its steps are applied; its tail has not started. It holds the values
    /// they leave.
    Start(EntryScope),
    Waiting(Waiting<'a>),
}

/// What an entry's tail waits on.
enum Waiting<'a> {
    /// The entry a value or a call delivers to, whose answer is the entry's.
    Delivered,
    /// The last entry of a branching tail: its answer joins `with`, the
    /// answer of everything walked before it.
    Join {
        with: PathResult,
    },
    Arms(Arms<'a>),
    Try(TryArms<'a>),
    /// A call's continuation, walked once per outcome of its callee: `inner`
    /// is the branch under way, `rest` the branches still to walk, and `with`
    /// the join of the answers so far.
    Split {
        inner: Box<Waiting<'a>>,
        rest: Vec<Branch>,
        with: PathResult,
        dest: &'a ControlDestination,
        value: ValueId,
    },
}

/// One outcome of a call: the scope its continuation is walked in, what the
/// call answers there, and what it answers in all.
type Branch = (EntryScope, PathResult, MapReach);

/// What a tail does next: wait on an entry it enters with a scope, or answer.
type Next<'a> = Resumed<Waiting<'a>, Incoming, PathResult>;

impl<'a, T: crate::telemetry::Telemetry> EntryWalk for EntryWalker<'a, '_, T> {
    type Arg = Incoming;
    type Answer = PathResult;
    type Visit = EntryVisit<'a>;
    type Stop = WalkStop;

    fn enter(&mut self, (entry_id, scope): Incoming) -> EnterResult<Self> {
        let entry = &self.entries[entry_id.as_u32() as usize];
        let memo = match &scope {
            EntryScope::Linear(_) => None,
            EntryScope::Projected(scope) => {
                if let Some(answer) = self.walks.get(entry_id, scope) {
                    self.walk.claims.selected.extend_from_slice(&answer.claims);
                    return Ok(Entered::Answered(answer.ty));
                }
                self.walks.scope_bindings += scope.held.len() as u64;
                Some((scope.clone(), self.walk.claims.selected.len()))
            }
        };
        let mut local = scope;
        apply_steps(self.world, &entry.steps, &mut local, self.activation, self.walk)?;
        self.publish_entry_types(entry, &local);
        Ok(Entered::Walking(EntryVisit {
            entry: entry_id,
            memo,
            stage: Stage::Start(local),
        }))
    }

    fn resume(&mut self, mut visit: EntryVisit<'a>, answered: Option<PathResult>) -> ResumeResult<Self> {
        let next = match visit.stage {
            Stage::Start(local) => {
                let entries = self.entries;
                self.start_tail(visit.entry, &entries[visit.entry.as_u32() as usize].tail, local)?
            }
            Stage::Waiting(waiting) => self.go_on(
                waiting,
                answered.expect("a visit waiting on an entry is handed its answer"),
            ),
        };
        Ok(match next {
            Resumed::Enter(waiting, arg) => {
                visit.stage = Stage::Waiting(waiting);
                Resumed::Enter(visit, arg)
            }
            Resumed::Answered(answer) => {
                self.walks
                    .record(visit.entry, visit.memo, answer, &self.walk.claims.selected);
                Resumed::Answered(answer)
            }
        })
    }
}

impl<'a, T: crate::telemetry::Telemetry> EntryWalker<'a, '_, T> {
    fn publish_entry_types(&mut self, entry: &LoweredEntry, local: &EntryScope) {
        match local {
            EntryScope::Projected(scope) => {
                self.walks.scope_bindings += scope.held.len() as u64;
                merge_value_types(self.world, self.value_types, scope);
            }
            EntryScope::Linear(local) => {
                let definitions = entry.steps.iter().flat_map(crate::compiler2::body::step_defined_values);
                for value in entry.origin.input_value().into_iter().chain(definitions) {
                    self.walks.scope_bindings += 1;
                    if let Some(ty) = value_ty(local, value) {
                        merge_value_type(self.world, self.value_types, value, ty);
                    }
                }
            }
        }
    }

    /// What a tail waiting on an entry does once that entry has answered.
    fn go_on(&mut self, waiting: Waiting<'a>, answer: PathResult) -> Next<'a> {
        match waiting {
            Waiting::Delivered => Resumed::Answered(answer),
            Waiting::Join { with } => Resumed::Answered(join_path_results(self.world.types_mut(), with, answer)),
            Waiting::Arms(mut arms) => {
                arms.absorb(self.world, self.walk, answer);
                self.advance_arms(arms)
            }
            Waiting::Try(mut handlers) => {
                handlers.absorb(self.world, self.walk, self.activation, answer);
                self.advance_handlers(handlers)
            }
            Waiting::Split {
                inner,
                rest,
                with,
                dest,
                value,
            } => match self.go_on(*inner, answer) {
                Resumed::Enter(inner, arg) => Resumed::Enter(
                    Waiting::Split {
                        inner: Box::new(inner),
                        rest,
                        with,
                        dest,
                        value,
                    },
                    arg,
                ),
                Resumed::Answered(answer) => {
                    let with = join_path_results(self.world.types_mut(), with, answer);
                    self.deliver_branches(dest, value, rest, with)
                }
            },
        }
    }

    /// Walks the continuation of a call once per branch, joining what each
    /// answers with `with`.
    fn deliver_branches(
        &mut self,
        dest: &'a ControlDestination,
        value: ValueId,
        mut rest: Vec<Branch>,
        mut with: PathResult,
    ) -> Next<'a> {
        while let Some((scope, call_return, entered)) = rest.pop() {
            match self.deliver_call_return(dest, value, call_return, Some(entered), scope) {
                Resumed::Answered(answer) => with = join_path_results(self.world.types_mut(), with, answer),
                Resumed::Enter(inner, arg) => {
                    let waiting = Waiting::Split {
                        inner: Box::new(inner),
                        rest,
                        with,
                        dest,
                        value,
                    };
                    return Resumed::Enter(waiting, arg);
                }
            }
        }
        Resumed::Answered(with)
    }

    fn start_tail(
        &mut self,
        entry_id: ControlEntryId,
        tail: &'a LoweredTail,
        values: EntryScope,
    ) -> Result<Next<'a>, WalkStop> {
        match tail {
            LoweredTail::Value { value, dest } => Ok(self.deliver_value(dest, *value, values)),
            LoweredTail::DirectCall {
                value,
                callsite,
                callee,
                args,
                dest,
            } => {
                let result = self.direct_call(*callsite, callee, args, &values)?;
                if let Some(branches) = self.outcome_branches(callee, args, dest, &result, &values) {
                    return Ok(self.deliver_branches(dest, *value, branches, PathResult::NO_PATH));
                }
                Ok(self.deliver_call_return(dest, *value, result, None, values))
            }
            LoweredTail::ClosureCall {
                value,
                callsite,
                callee,
                args,
                dest,
            } => {
                let result = self.closure_call(*callsite, *callee, args, &values)?;
                Ok(self.deliver_call_return(dest, *value, result, None, values))
            }
            LoweredTail::Dispatch {
                inputs,
                dispatch,
                bindings,
                ..
            } => Ok(
                match self.start_dispatch(entry_id, inputs, dispatch, &bindings.pinned, values) {
                    Ok(arms) => self.advance_arms(arms),
                    Err(answer) => Resumed::Answered(answer),
                },
            ),
            LoweredTail::Receive(receive) => {
                let arms = self.start_receive(receive, values);
                Ok(self.advance_arms(arms))
            }
            LoweredTail::Try {
                body, handler, binds, ..
            } => {
                let scope = entry_scope(self.entries, *body, &values, None, &[]);
                let waiting = Waiting::Try(TryArms {
                    handler: *handler,
                    binds,
                    values,
                    raised: None,
                });
                Ok(Resumed::Enter(waiting, (*body, EntryScope::Projected(scope))))
            }
            // Control no execution reaches contributes no value: the join
            // identity, not a type.
            LoweredTail::Unreachable => Ok(Resumed::Answered(PathResult::NeverReturns(NoReturnWhy::Unreachable))),
        }
    }

    /// The branches a call's continuation is walked in, one per clause of the
    /// callee its arguments can reach, when the continuation asks one of those
    /// arguments again: each branch holds the arguments as that clause took
    /// them, what its guards answered, and the clause's own return. `None`
    /// when the call is walked once.
    fn outcome_branches(
        &mut self,
        callee: &DirectCallee,
        args: &[CallArg],
        dest: &ControlDestination,
        whole: &PathResult,
        values: &EntryScope,
    ) -> Option<Vec<Branch>> {
        let answered_in_all = MapReach::of(self.world.types(), &whole.value_so_far()?);
        let DirectCallee::Function(_) = callee else {
            return None;
        };
        let ControlDestination::Deliver(next) = dest else {
            return None;
        };
        let arguments = arg_values(args);
        let later = later_calls(self.entries, *next, &arguments);
        if later.is_empty() {
            return None;
        }
        let call = self.calls.last()?;
        let [sent] = call.activations.as_slice() else {
            return None;
        };
        let activation = sent.key.clone();
        let inputs = arguments
            .iter()
            .map(|value| value_ty(values, *value))
            .collect::<Option<Vec<_>>>()?;
        let plan = answered_dispatch(self.world, self.walk.uses, &activation)?;
        let known = argument_facts(values, &arguments);
        let reached = calculate_dispatch_reachability_knowing(self.world.types_mut(), &plan, &inputs, &[], &known);
        let answered = self.world.clause_returns(&activation);
        let mut clauses = Vec::<(u32, Vec<OutcomeId>, Vec<Vec<Ty>>)>::new();
        for (outcome, paths) in outcome_paths(reached.outcome_inputs) {
            let body = plan.outcome(outcome)?.body_id;
            if !answered.iter().any(|(answering, _)| *answering == body) {
                continue;
            }
            match clauses.iter_mut().find(|(clause, ..)| *clause == body) {
                Some((_, outcomes, taken)) => {
                    outcomes.push(outcome);
                    taken.extend(paths);
                }
                None => clauses.push((body, vec![outcome], paths)),
            }
        }
        if clauses.len() < 2 {
            return None;
        }
        let mut scopes = Vec::with_capacity(clauses.len());
        for (body, outcomes, taken) in clauses.into_iter().rev() {
            let mut scope = match values {
                EntryScope::Linear(scope) => scope.projected(),
                EntryScope::Projected(scope) => scope.clone(),
            };
            for (position, value) in arguments.iter().enumerate() {
                let mut took = taken.iter().filter_map(|path| path.get(position).copied());
                let Some(first) = took.next() else {
                    continue;
                };
                let ty = took.fold(first, |joined, ty| self.world.types_mut().union(joined, ty));
                scope.narrow_held(self.world.types(), *value, ty);
            }
            let name = |input: u32| arguments.get(input as usize).map(|value| value.as_u32());
            let answered = outcomes
                .iter()
                .map(|outcome| plan.outcome_guard_facts(*outcome))
                .reduce(|known, along| known.into_iter().filter(|fact| along.contains(fact)).collect())
                .unwrap_or_default();
            scope.learn(answered.iter().filter_map(|fact| fact.renamed(&name)));
            scopes.push((body, EntryScope::Projected(scope)));
        }
        let decides = self.decides_a_later_call(&later, &scopes);
        if decides && std::env::var_os("FZ_PROBE_SPLIT").is_some() {
            let callee = self.world.function_ref(activation.function);
            let caller = self.world.function_ref(self.activation.function);
            eprintln!("PROBE splitting {}/{} from {} into {}", callee.name(), callee.arity, caller.name(), scopes.len());
        }
        if !decides || std::env::var_os("FZ_PROBE_NOSPLIT").is_some() {
            return None;
        }
        let mut branches = Vec::with_capacity(scopes.len());
        for (body, scope) in scopes {
            let call_return = match self
                .walk
                .uses
                .answer(self.world, FactKey::ClauseReturn(activation.clone(), body))
            {
                AnswerUse::Wait(_) => return None,
                AnswerUse::Partner(_) => clause_return(self.world, &activation, body).map_or(UNANSWERED, partner_return),
                AnswerUse::Concluded(_) => {
                    clause_return(self.world, &activation, body).map_or(UNANSWERED, PathResult::as_call_return)
                }
            };
            branches.push((scope, call_return, answered_in_all));
        }
        Some(branches)
    }

    /// Whether some later call reaches other clauses of its callee in one
    /// branch than in another, from what each branch holds of the values it
    /// passes. A callee whose dispatch is not defined yet decides nothing on
    /// this walk, which waits for it.
    fn decides_a_later_call(&mut self, later: &[(FunctionId, &[CallArg])], branches: &[(u32, EntryScope)]) -> bool {
        let any = self.world.types_mut().any();
        let mut decides = false;
        for (function, args) in later {
            let values = arg_values(args);
            let held = |scope: &EntryScope| {
                let types = values.iter().map(|value| value_ty(scope, *value)).collect::<Vec<_>>();
                (types, argument_facts(scope, &values))
            };
            let first = held(&branches[0].1);
            if branches[1..].iter().all(|(_, scope)| held(scope) == first) {
                continue;
            }
            let shape = self.world.function_body_shape(*function);
            if let Some(gate) = shape.undefined_gate(*function) {
                self.walk.uses.wait(gate);
                continue;
            }
            if !matches!(shape, BodyShape::Clauses) {
                continue;
            }
            let dispatch = FactKey::EntryDispatch(*function);
            if !self.world.has_fact(&dispatch) {
                self.walk.uses.wait(dispatch);
                continue;
            }
            self.walk.uses.read(dispatch);
            let plan = self.world.entry_dispatch(*function);
            let mut reached = Vec::with_capacity(branches.len());
            for (_, scope) in branches {
                let inputs = values
                    .iter()
                    .map(|value| value_ty(scope, *value).unwrap_or(any))
                    .collect::<Vec<_>>();
                let facts = argument_facts(scope, &values);
                reached.push(clauses_reached_knowing(self.world, &plan, &inputs, &facts));
            }
            if std::env::var_os("FZ_PROBE_SPLIT").is_some() && reached.windows(2).any(|pair| pair[0] != pair[1]) {
                eprintln!("PROBE decides {}", self.world.function_ref(*function).name());
            }
            decides |= reached.windows(2).any(|pair| pair[0] != pair[1]);
        }
        decides
    }

    fn direct_call(
        &mut self,
        callsite: CallSiteId,
        callee: &DirectCallee,
        args: &[CallArg],
        values: &SemanticValues,
    ) -> Result<PathResult, WalkStop> {
        if call_inputs_unknown(values, callee.module_value(), args) {
            return Ok(self.call_awaits_an_input(callsite));
        }
        let Some(arg_types) = args
            .iter()
            .map(|arg| value_ty(values, arg.value))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(self.reached_without(callsite, UnknownWhy::DirectCallOperand));
        };
        let (emission, call_return) = match callee {
            DirectCallee::Function(callee) => resolve_direct_call(
                self.world,
                self.tel,
                self.activation,
                callsite,
                *callee,
                arg_types,
                &mut self.walk.call(callsite, values, &arg_values(args)),
            )?,
            DirectCallee::ModuleValue {
                module,
                function,
                struct_argument,
            } => {
                let Some(module_ty) = value_ty(values, *module) else {
                    return Ok(self.reached_without(callsite, UnknownWhy::ModuleValueOperand));
                };
                resolve_module_value_call(
                    self.world,
                    self.tel,
                    self.activation,
                    callsite,
                    module_ty,
                    function,
                    arg_types,
                    *struct_argument,
                    &mut self.walk.call(callsite, values, &arg_values(args)),
                )?
            }
        };
        let call_return = narrow_forwarded_read(
            self.world,
            self.tel,
            self.activation,
            callsite,
            emission.as_ref(),
            callee,
            args,
            values,
            call_return,
            self.walk,
        );
        if let Some(mut emission) = emission {
            let passed = args
                .iter()
                .map(|arg| values.entered(self.world.types(), arg.value))
                .collect::<Vec<_>>();
            emission.passed_as(&passed);
            self.calls.push(emission);
        }
        Ok(call_return)
    }

    fn closure_call(
        &mut self,
        callsite: CallSiteId,
        callee: ValueId,
        args: &[CallArg],
        values: &SemanticValues,
    ) -> Result<PathResult, WalkStop> {
        if call_inputs_unknown(values, Some(callee), args) {
            return Ok(self.call_awaits_an_input(callsite));
        }
        let (Some(callee_ty), Some(arg_types)) = (
            value_ty(values, callee),
            args.iter()
                .map(|arg| value_ty(values, arg.value))
                .collect::<Option<Vec<_>>>(),
        ) else {
            return Ok(self.reached_without(callsite, UnknownWhy::ClosureCallOperand));
        };
        let (emission, call_return) = resolve_closure_call(
            self.world,
            self.tel,
            self.activation,
            callsite,
            callee_ty,
            arg_types,
            &mut self.walk.call(callsite, values, &arg_values(args)),
        )?;
        if let Some(mut emission) = emission {
            let settled = matches!(emission.resolution, CallSiteAnswer::Resolved(_))
                || callee_is_a_dynamic_edge(self.world, callee_ty)
                || callee_takes_no_call_of_arity(self.world.types(), callee_ty, args.len());
            if settled {
                let check = callee_check(self.world.types(), callee_ty, args.len());
                self.walks.calls_a_value_that_can_fail |= check.can_fail();
            }
            let passed = args
                .iter()
                .map(|arg| values.entered(self.world.types(), arg.value))
                .collect::<Vec<_>>();
            emission.passed_as(&passed);
            self.calls.push(emission);
        }
        Ok(call_return)
    }

    /// A call one of whose inputs nobody knows yet cannot be resolved: it is
    /// reached and answers that it waits, and the walk goes on past it.
    fn call_awaits_an_input(&mut self, callsite: CallSiteId) -> PathResult {
        let call_return = awaited(self.walk.uses);
        self.calls
            .push(reached_but_unresolved(self.activation, callsite, call_return));
        call_return
    }

    /// What a call answers when one of its operands has no type in scope.
    fn reached_without(&mut self, callsite: CallSiteId, why: UnknownWhy) -> PathResult {
        let answer = PathResult::Unknown(why);
        self.calls
            .push(reached_but_unresolved(self.activation, callsite, answer));
        answer
    }

    /// Hands what a call answers to the walk that reached it. A value goes on
    /// to the rest of the path. Where the call may also answer something nobody
    /// knows, what the path answers from that value is open for the same reason.
    /// Where it still waits for something, for one of its targets or for all, it
    /// hands on no value: the wait ends with this run made again.
    /// Delivers what a call answered. `entered`, for one branch of a call
    /// walked per outcome, is what the call answers in all: the branch's
    /// answer narrows it, and a fault that narrowing alone proves is no fault
    /// of the program.
    fn deliver_call_return(
        &mut self,
        dest: &ControlDestination,
        value: ValueId,
        call_return: PathResult,
        entered: Option<MapReach>,
        mut values: EntryScope,
    ) -> Next<'a> {
        if call_return.open() == Some(UnknownWhy::Awaited) {
            values.insert_unknown(value);
            return self.deliver_value(dest, value, values);
        }
        let Some(ty) = call_return.value_so_far() else {
            return Resumed::Answered(call_return);
        };
        values.insert(value, ty);
        if let Some(entered) = entered {
            values.keep_entry(self.world.types(), value, ty, entered);
        }
        merge_value_type(self.world, self.value_types, value, ty);
        let next = self.deliver_value(dest, value, values);
        let Some(why) = call_return.open() else {
            return next;
        };
        let with = PathResult::Unknown(why);
        match next {
            Resumed::Answered(answer) => Resumed::Answered(join_path_results(self.world.types_mut(), with, answer)),
            Resumed::Enter(_, arg) => Resumed::Enter(Waiting::Join { with }, arg),
        }
    }

    fn deliver_value(&mut self, dest: &ControlDestination, value: ValueId, values: EntryScope) -> Next<'a> {
        // An unknown value goes on into the entry that continues the body, so
        // a later call that does not read it is still reached on this walk.
        // Returned, it is what the path answers: nobody knows it yet.
        if values.is_unknown(value) {
            self.walk.mark_unknown();
            return match dest {
                ControlDestination::Return => Resumed::Answered(PathResult::Unknown(UnknownWhy::Awaited)),
                ControlDestination::Deliver(entry_id) => self.enter_delivered(*entry_id, value, values),
            };
        }
        // No evidence for the delivered value means no evidence for the path.
        let Some(delivered) = value_ty(&values, value) else {
            return Resumed::Answered(PathResult::Unknown(UnknownWhy::DeliveredValue));
        };
        // A proven-empty value is evidence: nothing flows past this point, the
        // path is dead.
        if self.world.types().is_empty(&delivered) {
            return Resumed::Answered(PathResult::Value(delivered));
        }
        match dest {
            ControlDestination::Return => Resumed::Answered(PathResult::Value(delivered)),
            ControlDestination::Deliver(entry_id) => self.enter_delivered(*entry_id, value, values),
        }
    }

    /// Enters `entry_id` with `value` delivered to its input. An entry this is
    /// the only way into takes the walk's own scope with the input bound; an
    /// entry shared with other arrivals starts from a fresh scope keyed for
    /// its memo.
    fn enter_delivered(&mut self, entry_id: ControlEntryId, value: ValueId, mut values: EntryScope) -> Next<'a> {
        let target = &self.entries[entry_id.as_u32() as usize];
        if values.transfers(self.tables.ways_in(entry_id))
            && let Some(input) = target.origin.input_value()
            && let Some(held) = values.held.get(&value).copied()
        {
            let entered = values.entered.get(&value).copied();
            values.bind_delivery(input, held);
            if let Some(entered) = entered {
                values.entered.insert(input, entered);
            }
            return Resumed::Enter(Waiting::Delivered, (entry_id, values));
        }
        let scope = entry_scope(self.entries, entry_id, &values, Some(value), &[]);
        Resumed::Enter(Waiting::Delivered, (entry_id, EntryScope::Projected(scope)))
    }

    /// The arms of a dispatch, or the answer when the walk cannot choose
    /// among them.
    fn start_dispatch(
        &mut self,
        entry_id: ControlEntryId,
        inputs: &'a [ValueId],
        dispatch: &'a ControlDispatch,
        pinned: &[ValueId],
        values: EntryScope,
    ) -> Result<Arms<'a>, PathResult> {
        if values.any_unknown(inputs.iter().chain(pinned).copied()) {
            // A dispatch picks its path from the values themselves, its
            // subjects' and its pins'. One nobody knows yet cannot make that
            // choice, so the walk stops here rather than guess a branch.
            self.walk.mark_unknown();
            return Err(PathResult::Unknown(UnknownWhy::Awaited));
        }
        let Some(input_tys) = inputs
            .iter()
            .map(|input| value_ty(&values, *input))
            .collect::<Option<Rc<[Ty]>>>()
        else {
            return Err(PathResult::Unknown(UnknownWhy::DispatchOperand));
        };
        let pins = pinned_tys(&values, pinned);
        let reachability = calculate_dispatch_reachability(self.world.types_mut(), &dispatch.plan, &input_tys, &pins);
        if let Some(site) = &dispatch.map_base {
            let at_site = MapReach::of(self.world.types(), &input_tys[0]);
            let entered = values.entered(self.world.types(), inputs[0]);
            self.walks.observe_map_base(
                self.world,
                BaseObservation {
                    site: site.clone(),
                    row: values.row.clone(),
                    at_site,
                    shown: Some(input_tys[0]),
                    entered,
                },
            );
        }
        self.tel
            .raw_event3(DISPATCH_REACHED, &*dispatch.plan, &input_tys, &reachability);
        self.walks
            .cases
            .entry(entry_id)
            .or_insert_with(|| ReachedEdges::of(dispatch.plan.clone()))
            .absorb(&reachability);
        if reachability.fail_reachable() && dispatch.plan.last_resort == Some(LastResort::Raise) {
            self.walks.raised.push(input_tys[0]);
        }
        let miss = dispatch
            .miss_entry
            .filter(|_| reachability.fail_reachable())
            .map(|miss| (miss, reachability.fail_inputs));
        Ok(Arms::new(
            ArmSource::Dispatch { inputs, dispatch },
            values,
            pins,
            reachability.outcome_inputs,
            miss,
        ))
    }

    fn start_receive(&mut self, receive: &'a LoweredReceive, values: EntryScope) -> Arms<'a> {
        // Mailbox messages are a runtime boundary: `any` is earned here.
        let any = self.world.types_mut().any();
        let pins = pinned_tys(&values, &receive.bindings.pinned);
        let reachability = calculate_dispatch_reachability(self.world.types_mut(), &receive.dispatch, &[any], &pins);
        Arms::new(
            ArmSource::Receive(receive),
            values,
            pins,
            reachability.outcome_inputs,
            // No message reaches the `after`, so it is entered once and
            // narrows nothing.
            receive.after.as_ref().map(|after| (after.entry, vec![Vec::new()])),
        )
    }

    /// Enters the next path of the arms, or answers their join once every
    /// path of every arm has answered.
    fn advance_arms(&mut self, mut arms: Arms<'a>) -> Next<'a> {
        loop {
            let Some((arm, paths)) = arms.arm.as_mut() else {
                match arms.pending.next() {
                    Some((arm, paths)) => {
                        arms.arm = Some((arm, Paths::new(paths)));
                        continue;
                    }
                    None => return Resumed::Answered(arms.merged),
                }
            };
            let arm = *arm;
            match paths.next(self.walk) {
                Some(path) => {
                    let scope = arms.arm_scope(self.world, self.entries, arm, path);
                    return Resumed::Enter(Waiting::Arms(arms), (arm.target(), EntryScope::Projected(scope)));
                }
                None => {
                    let (_, paths) = arms.arm.take().expect("the arm being walked");
                    arms.merged = join_path_results(self.world.types_mut(), arms.merged, paths.finish(self.walk));
                }
            }
        }
    }

    /// Enters the handler for the next kind of raise the program can make, or
    /// answers the join of the body and every handler.
    fn advance_handlers(&mut self, mut handlers: TryArms<'a>) -> Next<'a> {
        let raised = handlers.raised.as_mut().expect("the body of the try has answered");
        while let Some(&kind) = RaiseKind::ALL.get(raised.next_kind) {
            raised.next_kind += 1;
            if !self.bound_declarations_defined(kind, handlers.binds) {
                raised.joined = join_path_results(self.world.types_mut(), raised.joined, awaited(self.walk.uses));
                continue;
            }
            let Some(raised_ty) = self.world.raisable_ty(self.activation.root, kind, handlers.binds) else {
                continue;
            };
            let kind_is_error = kind == RaiseKind::Error;
            let kind = self.world.types_mut().atom_lit(kind.name());
            let any = raised.any;
            let params = self.entries[handlers.handler.as_u32() as usize]
                .params
                .iter()
                .enumerate()
                .map(|(index, param)| {
                    (
                        *param,
                        match index {
                            0 => kind,
                            1 => raised_ty,
                            2 if kind_is_error => any,
                            2 => raised_ty,
                            _ => any,
                        },
                    )
                })
                .collect::<Vec<_>>();
            let handler = handlers.handler;
            let scope = entry_scope(self.entries, handler, &handlers.values, None, &params);
            return Resumed::Enter(Waiting::Try(handlers), (handler, EntryScope::Projected(scope)));
        }
        Resumed::Answered(raised.joined)
    }

    /// Whether every exception module whose declared exception a raise of
    /// `kind` can hand the handler, and a clause of the handler binds, has
    /// published its `defexception`: the clause is handed the exception as
    /// declared, so the handler waits for each one that has not. An exception
    /// no clause binds passes through unread, and needs no definition.
    fn bound_declarations_defined(&mut self, kind: RaiseKind, binds: &HandlerBinds) -> bool {
        let mut defined = true;
        for module in self.world.raisable_declarations(self.activation.root, kind, binds) {
            let fact = FactKey::StructDefined(module);
            if self.world.has_fact(&fact) {
                self.walk.uses.read(fact);
            } else {
                self.walk.uses.wait(fact);
                defined = false;
            }
        }
        defined
    }
}

/// Where a set of arms comes from: a dispatch's outcomes, or a receive's.
enum ArmSource<'a> {
    Dispatch {
        inputs: &'a [ValueId],
        dispatch: &'a ControlDispatch,
    },
    Receive(&'a LoweredReceive),
}

impl<'a> ArmSource<'a> {
    fn edge(&self, outcome: OutcomeId) -> &'a OutcomeEdge {
        match self {
            Self::Dispatch { dispatch, .. } => dispatch.outcome(outcome),
            Self::Receive(receive) => receive.outcomes.get(outcome.0 as usize).expect("winning receive edge"),
        }
    }

    fn plan(&self) -> &'a PatternDispatchPlan<Ty> {
        match self {
            Self::Dispatch { dispatch, .. } => &dispatch.plan,
            Self::Receive(receive) => &receive.dispatch,
        }
    }
}

/// Where one arm of a dispatch or a receive goes: an outcome's edge, or the
/// entry after the outcomes, which a dispatch's value that matches none of
/// them reaches, and a receive's `after`.
#[derive(Clone, Copy)]
enum Arm<'a> {
    Outcome(&'a OutcomeEdge),
    Miss(ControlEntryId),
}

impl Arm<'_> {
    fn target(self) -> ControlEntryId {
        match self {
            Self::Outcome(edge) => edge.target,
            Self::Miss(entry) => entry,
        }
    }
}

/// The arms of a dispatch or a receive, each walked one path at a time: every
/// outcome some value reaches, then the miss. A dispatch's miss is reached
/// on the rows that match no outcome. Their answers join.
struct Arms<'a> {
    source: ArmSource<'a>,
    values: EntryScope,
    pins: Vec<Option<Ty>>,
    pending: std::vec::IntoIter<(Arm<'a>, Vec<Vec<Ty>>)>,
    /// The arm being walked, with the paths into it still to walk.
    arm: Option<(Arm<'a>, Paths)>,
    merged: PathResult,
}

impl<'a> Arms<'a> {
    fn new(
        source: ArmSource<'a>,
        values: EntryScope,
        pins: Vec<Option<Ty>>,
        outcome_inputs: Vec<(OutcomeId, Vec<Ty>)>,
        miss: Option<(ControlEntryId, Vec<Vec<Ty>>)>,
    ) -> Self {
        let mut pending: Vec<_> = outcome_paths(outcome_inputs)
            .into_iter()
            .map(|(outcome, paths)| (Arm::Outcome(source.edge(outcome)), paths))
            .collect();
        pending.extend(miss.map(|(entry, paths)| (Arm::Miss(entry), paths)));
        Self {
            pending: pending.into_iter(),
            source,
            values,
            pins,
            arm: None,
            merged: PathResult::NO_PATH,
        }
    }

    fn absorb(&mut self, world: &mut World, walk: &mut SemanticWalk, answer: PathResult) {
        let (_, paths) = self.arm.as_mut().expect("the arm being walked");
        paths.absorb(world, walk, answer);
    }

    /// The scope `arm`'s entry is entered with on the path `refined_inputs`:
    /// an outcome's parameters are the subjects projected on that path, and a
    /// dispatch's inputs, with the values the body built them from, are
    /// narrowed to it.
    fn arm_scope(
        &self,
        world: &mut World,
        entries: &[LoweredEntry],
        arm: Arm<'_>,
        refined_inputs: Vec<Ty>,
    ) -> ProjectedScope {
        let arguments = match arm {
            Arm::Outcome(edge) => &edge.arguments[..],
            Arm::Miss(_) => &[],
        };
        let params = arguments
            .iter()
            .map(|argument| {
                (
                    argument.parameter,
                    project_subject(
                        world.types_mut(),
                        self.source.plan(),
                        &refined_inputs,
                        &self.pins,
                        argument.subject,
                    ),
                )
            })
            .collect::<Vec<_>>();
        let mut scope = entry_scope(entries, arm.target(), &self.values, None, &params);
        if let ArmSource::Dispatch { inputs, dispatch } = self.source {
            for (index, (input, ty)) in inputs.iter().copied().zip(refined_inputs).enumerate() {
                narrow_built(world.types_mut(), &mut scope, input, ty, dispatch.input_items(index));
            }
        }
        scope
    }
}

/// Narrows `value` to `ty`, and each value the body built it from as a tuple
/// literal to its field of `ty`: a value held in a tuple is whatever that
/// field of the tuple is.
fn narrow_built(types: &mut Types, values: &mut ProjectedScope, value: ValueId, ty: Ty, items: &[BuiltItem]) {
    for (field, item) in items.iter().enumerate() {
        let field_ty = types.tuple_field_type(&ty, field);
        narrow_built(types, values, item.value, field_ty, &item.items);
    }
    values.narrow(types, value, ty);
}

/// A `try`: its body, then a handler for each kind of raise its program can
/// make, on what that kind hands over.
struct TryArms<'a> {
    handler: ControlEntryId,
    /// The exceptions whose value a clause of the handler binds.
    binds: &'a HandlerBinds,
    values: EntryScope,
    /// Present once the body has answered.
    raised: Option<Handlers>,
}

struct Handlers {
    /// The reason of an error and the exception name beside it are `any`;
    /// the reason of a throw or an exit is its value.
    any: Ty,
    next_kind: usize,
    joined: PathResult,
}

impl TryArms<'_> {
    fn absorb(&mut self, world: &mut World, walk: &mut SemanticWalk, activation: &ActivationKey, answer: PathResult) {
        match &mut self.raised {
            None => {
                let any = world.types_mut().any();
                walk.uses.read(FactKey::Raisable(activation.root));
                self.raised = Some(Handlers {
                    any,
                    next_kind: 0,
                    joined: answer,
                });
            }
            Some(raised) => raised.joined = join_path_results(world.types_mut(), raised.joined, answer),
        }
    }
}

/// The paths into one outcome's arm, walked one at a time. One path answers
/// as the arm. Several are judged together: a spec violation is refused only
/// when every path refuses it, because the arm's body sees all of its paths
/// at once. A surviving path supplies the return evidence; when every path
/// faults, the call keeps its real targets.
pub(super) struct Paths {
    remaining: std::vec::IntoIter<Vec<Ty>>,
    judged: bool,
    /// Where the path being walked began its claims.
    mark: usize,
    joined: PathResult,
    refused_joined: PathResult,
    survivors: usize,
    refusals: Vec<usize>,
}

impl Paths {
    pub(super) fn new(paths: Vec<Vec<Ty>>) -> Self {
        Self {
            judged: paths.len() != 1,
            remaining: paths.into_iter(),
            mark: 0,
            joined: PathResult::NO_PATH,
            refused_joined: PathResult::NO_PATH,
            survivors: 0,
            refusals: Vec::new(),
        }
    }

    pub(super) fn next(&mut self, walk: &SemanticWalk) -> Option<Vec<Ty>> {
        let path = self.remaining.next()?;
        self.mark = walk.claims.selected.len();
        Some(path)
    }

    pub(super) fn absorb(&mut self, world: &mut World, walk: &mut SemanticWalk, answer: PathResult) {
        if !self.judged {
            self.joined = answer;
            return;
        }
        let claims = walk.claims.selected.split_off(self.mark);
        if claims.is_empty() {
            self.survivors += 1;
            self.joined = join_path_results(world.types_mut(), self.joined, answer);
        } else {
            self.refusals.extend(claims);
            self.refused_joined = join_path_results(world.types_mut(), self.refused_joined, answer);
        }
    }

    pub(super) fn finish(self, walk: &mut SemanticWalk) -> PathResult {
        if self.judged && self.survivors == 0 {
            walk.claims.selected.extend(self.refusals);
            return self.refused_joined;
        }
        self.joined
    }
}

#[cfg(test)]
#[path = "semantic_entry_walk_test.rs"]
mod semantic_entry_walk_test;
