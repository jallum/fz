//! Gather the scopes that reach each entry before choosing its call targets.
//! Exclusive deliveries carry one scope until the path branches or joins.

use super::*;
use crate::compiler2::body::{
    BodyTables, BuiltItem, ControlDispatch, ControlEntryId, LoweredReceive, OutcomeEdge, WaysIn,
};
use crate::compiler2::dispatch_reachability::project_subject;
use crate::compiler2::entry_walk::Resumed;
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::fast_hash::IndexMap;
use smallvec::SmallVec;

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

pub(super) struct EntryWalker<'a, 'u, T> {
    pub(super) world: &'a mut World,
    pub(super) tel: &'a T,
    pub(super) entries: &'a [LoweredEntry],
    pub(super) tables: &'a BodyTables,
    pub(super) walks: &'a mut WalkEvidence,
    pub(super) value_types: &'a mut ValueTypes,
    pub(super) calls: &'a mut Vec<CallEmission>,
    pub(super) activation: &'a ActivationKey,
    pub(super) walk: &'a mut SemanticWalk<'u>,
}

#[derive(Default)]
struct Node {
    own: Vec<usize>,
    calls: std::ops::Range<usize>,
    children: Children,
    result: Option<EntryAnswer>,
    emitted: bool,
}

struct Visit {
    id: usize,
    scope: EntryScope,
    first_call: Option<usize>,
}
type Visits = SmallVec<[Visit; 1]>;
#[derive(Clone, Copy)]
enum Target<'a> {
    Direct(&'a DirectCallee),
    Closure(ValueId),
}

#[derive(Default)]
pub(super) struct Arrivals {
    linear: Option<(ControlEntryId, Visit)>,
    pending: BTreeMap<ControlEntryId, IndexMap<ProjectedScope, usize>>,
    nodes: Vec<Node>,
    order: Vec<usize>,
    pub(super) visits: u64,
}
impl Arrivals {
    pub(super) fn send(&mut self, (entry, scope): Incoming) -> usize {
        let id = self.nodes.len();
        match scope {
            EntryScope::Linear(_) => {
                debug_assert!(self.linear.is_none());
                self.linear = Some((
                    entry,
                    Visit {
                        id,
                        scope,
                        first_call: None,
                    },
                ));
            }
            EntryScope::Projected(values) => match self.pending.entry(entry).or_default().entry(values) {
                indexmap::map::Entry::Occupied(e) => return *e.get(),
                indexmap::map::Entry::Vacant(e) => {
                    e.insert(id);
                }
            },
        }
        self.nodes.push(Node::default());
        id
    }

    fn next(&mut self) -> Option<(ControlEntryId, Visits)> {
        if let Some((entry, visit)) = self.linear.take() {
            return Some((entry, smallvec::smallvec![visit]));
        }
        // Lowering creates every successor before the entry pointing to it.
        let (entry, scopes) = self.pending.pop_last()?;
        Some((
            entry,
            scopes
                .into_iter()
                .map(|(s, id)| Visit {
                    id,
                    scope: EntryScope::Projected(s),
                    first_call: None,
                })
                .collect(),
        ))
    }
    // Children are evaluated after their parents. Judge them first so each
    // parent can select the claims supported by its returning paths.
    fn finish(&mut self, world: &mut World, walk: &mut SemanticWalk) {
        for &id in self.order.iter().rev() {
            walk.claims.selected = std::mem::take(&mut self.nodes[id].own);
            let mut ty = self.nodes[id].result.take().expect("entered").ty;
            for group in &self.nodes[id].children {
                let next = self.group(world, group.iter().copied().map(Some), walk);
                ty = join_path_results(world.types_mut(), ty, next);
            }
            let mut claims = std::mem::take(&mut walk.claims.selected);
            claims.sort_unstable();
            claims.dedup();
            self.nodes[id].result = Some(EntryAnswer {
                ty,
                claims: claims.into_boxed_slice(),
            });
        }
    }
    fn group(
        &self,
        world: &mut World,
        ids: impl ExactSizeIterator<Item = Option<usize>>,
        walk: &mut SemanticWalk,
    ) -> PathResult {
        let mut paths = Paths::judging(ids.len());
        for id in ids {
            paths.mark = walk.claims.selected.len();
            let ty = if let Some(id) = id {
                let a = self.nodes[id].result.as_ref().expect("child");
                walk.claims.selected.extend_from_slice(&a.claims);
                a.ty
            } else {
                PathResult::Unknown(UnknownWhy::ClauseInputShort)
            };
            paths.absorb(world, walk, ty);
        }
        paths.finish(walk)
    }
    // Publish calls in source traversal order even when two arms shared a
    // continuation. The first path to reach it owns its emissions.
    pub(super) fn clause(
        &mut self,
        world: &mut World,
        walk: &mut SemanticWalk,
        roots: Vec<Option<usize>>,
        calls: &mut [Option<CallEmission>],
        ordered: &mut Vec<CallEmission>,
    ) -> PathResult {
        let mut todo = roots.iter().rev().flatten().copied().collect::<Vec<_>>();
        while let Some(id) = todo.pop() {
            let node = &mut self.nodes[id];
            if node.emitted {
                continue;
            }
            node.emitted = true;
            for i in node.calls.clone() {
                ordered.push(calls[i].take().expect("one owner"))
            }
            todo.extend(node.children.iter().rev().flat_map(|g| g.iter().rev().copied()));
        }
        self.group(world, roots.into_iter(), walk)
    }
}

type Children = SmallVec<[SmallVec<[usize; 1]>; 1]>;
type Next = Resumed<Option<PathResult>, Incoming, PathResult>;

impl<'a, T: crate::telemetry::Telemetry> EntryWalker<'a, '_, T> {
    pub(super) fn evaluate(&mut self, graph: &mut Arrivals) -> Result<bool, WalkStop> {
        let mut ready = true;
        while let Some((entry_id, mut visits)) = graph.next() {
            let entry = &self.entries[entry_id.as_u32() as usize];
            self.walks.entries.push(entry_id);
            graph.visits += visits.len() as u64;
            for Visit { id, scope, .. } in &mut visits {
                self.walk.claims.selected = std::mem::take(&mut graph.nodes[*id].own);
                apply_steps(self.world, &entry.steps, scope, self.activation, self.walk)?;
                self.publish_entry_types(entry, scope);
                graph.nodes[*id].own = std::mem::take(&mut self.walk.claims.selected);
            }
            match &entry.tail {
                LoweredTail::DirectCall {
                    value,
                    callsite,
                    callee,
                    args,
                    dest,
                } => {
                    ready &= self.calls_at(graph, visits, Target::Direct(callee), *callsite, args, *value, dest)?;
                }
                LoweredTail::ClosureCall {
                    value,
                    callsite,
                    callee,
                    args,
                    dest,
                } => {
                    ready &= self.calls_at(graph, visits, Target::Closure(*callee), *callsite, args, *value, dest)?;
                }

                LoweredTail::Value { value, dest } => {
                    for visit in visits {
                        self.resume(graph, visit, |this, scope, _, _| {
                            this.deliver_value(dest, *value, scope)
                        });
                    }
                }
                LoweredTail::Dispatch {
                    inputs,
                    dispatch,
                    bindings,
                    ..
                } => self.branch(graph, visits, |this, values, graph, children| {
                    match this.start_dispatch(entry_id, inputs, dispatch, &bindings.pinned, values) {
                        Ok(arms) => this.send_arms(graph, children, arms),
                        Err(answer) => answer,
                    }
                }),
                LoweredTail::Receive(receive) => self.branch(graph, visits, |this, values, graph, children| {
                    let arms = this.start_receive(receive, values);
                    this.send_arms(graph, children, arms)
                }),
                LoweredTail::Try {
                    body, handler, binds, ..
                } => self.branch(graph, visits, |this, values, graph, children| {
                    let scope = entry_scope(this.entries, *body, &values, None, &[]);
                    children.push(smallvec::smallvec![graph.send((*body, EntryScope::Projected(scope)))]);
                    this.send_handlers(graph, children, *handler, binds, &values)
                }),
                LoweredTail::Unreachable => self.branch(graph, visits, |_, _, _, _| {
                    PathResult::NeverReturns(NoReturnWhy::Unreachable)
                }),
            }
        }
        if ready {
            graph.finish(self.world, self.walk);
        }
        Ok(ready)
    }
    fn branch(
        &mut self,
        graph: &mut Arrivals,
        visits: Visits,
        mut send: impl FnMut(&mut Self, EntryScope, &mut Arrivals, &mut Children) -> PathResult,
    ) {
        for visit in visits {
            self.resume(graph, visit, |this, scope, graph, children| {
                Resumed::Answered(send(this, scope, graph, children))
            });
        }
    }
    fn resume(
        &mut self,
        graph: &mut Arrivals,
        visit: Visit,
        advance: impl FnOnce(&mut Self, EntryScope, &mut Arrivals, &mut Children) -> Next,
    ) {
        let Visit { id, scope, first_call } = visit;
        self.walk.claims.selected = std::mem::take(&mut graph.nodes[id].own);
        let start = first_call.unwrap_or(self.calls.len());
        let mut children = Children::new();
        let ty = match advance(self, scope, graph, &mut children) {
            Resumed::Answered(ty) => ty,
            Resumed::Enter(None, (entry, scope @ EntryScope::Linear(_))) => {
                graph.nodes[id].own = std::mem::take(&mut self.walk.claims.selected);
                graph.linear = Some((
                    entry,
                    Visit {
                        id,
                        scope,
                        first_call: Some(start),
                    },
                ));
                return;
            }
            Resumed::Enter(with, arg) => {
                children.push(smallvec::smallvec![graph.send(arg)]);
                with.unwrap_or(PathResult::NO_PATH)
            }
        };
        graph.order.push(id);
        graph.nodes[id] = Node {
            own: std::mem::take(&mut self.walk.claims.selected),
            calls: start..self.calls.len(),
            children,
            result: Some(EntryAnswer {
                ty,
                claims: Box::default(),
            }),
            emitted: false,
        };
    }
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

    #[allow(clippy::too_many_arguments)]
    fn calls_at(
        &mut self,
        graph: &mut Arrivals,
        visits: Visits,
        target: Target,
        site: CallSiteId,
        args: &[CallArg],
        value: ValueId,
        dest: &ControlDestination,
    ) -> Result<bool, WalkStop> {
        let mut planned = SmallVec::<[(Visit, CallPlan); 1]>::with_capacity(visits.len());
        for visit in visits {
            let plan = self.plan_call(target, site, args, &visit.scope)?;
            planned.push((visit, plan));
        }
        let Some(inputs) = SiteInputs::join(
            self.world,
            self.activation,
            planned.iter().map(|(_, plan)| plan),
            self.walk.uses,
        ) else {
            return Ok(false);
        };
        for (visit, plan) in planned {
            self.resume(graph, visit, |this, scope, _, _| {
                let answer = this.read_call(target, site, args, &scope, plan, &inputs);
                this.deliver_call_return(dest, value, answer, scope)
            });
        }
        Ok(true)
    }

    fn plan_call(
        &mut self,
        target: Target,
        site: CallSiteId,
        args: &[CallArg],
        values: &SemanticValues,
    ) -> Result<CallPlan, WalkStop> {
        let (receiver, missing) = match target {
            Target::Direct(callee) => (callee.module_value(), UnknownWhy::DirectCallOperand),
            Target::Closure(callee) => (Some(callee), UnknownWhy::ClosureCallOperand),
        };
        if call_inputs_unknown(values, receiver, args) {
            return Ok(CallPlan::Missing(UnknownWhy::Awaited));
        }
        let Some(inputs) = args
            .iter()
            .map(|a| value_ty(values, a.value))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(CallPlan::Missing(missing));
        };
        let empty = SiteInputs::default();
        let call = &mut self.walk.call(site, values, &empty);
        match target {
            Target::Direct(DirectCallee::Function(f)) => {
                if self.world.types().has_empty_argument(&inputs) {
                    return Ok(CallPlan::Empty(PathResult::Value(none_ty(self.world))));
                }
                plan_function_call(self.world, self.tel, self.activation, *f, inputs, site.span(), call)
                    .map(CallPlan::Direct)
            }
            Target::Direct(DirectCallee::ModuleValue {
                module,
                function,
                struct_argument,
            }) => {
                let Some(ty) = value_ty(values, *module) else {
                    return Ok(CallPlan::Missing(UnknownWhy::ModuleValueOperand));
                };
                resolve_module_value_call(
                    self.world,
                    self.tel,
                    self.activation,
                    site,
                    ty,
                    function,
                    inputs,
                    *struct_argument,
                    call,
                )
            }
            Target::Closure(callee) => {
                let Some(ty) = value_ty(values, callee) else {
                    return Ok(CallPlan::Missing(missing));
                };
                resolve_closure_call(self.world, self.tel, self.activation, site, ty, inputs, call)
            }
        }
    }

    fn read_call(
        &mut self,
        target: Target,
        site: CallSiteId,
        args: &[CallArg],
        values: &SemanticValues,
        plan: CallPlan,
        inputs: &SiteInputs,
    ) -> PathResult {
        let missing = matches!(plan, CallPlan::Missing(_));
        let (emission, mut answer) = plan.read(self.world, self.activation, &mut self.walk.call(site, values, inputs));
        if !missing {
            match target {
                Target::Direct(callee) => {
                    answer = narrow_forwarded_read(
                        self.world,
                        self.tel,
                        self.activation,
                        site,
                        emission.as_ref(),
                        callee,
                        args,
                        values,
                        answer,
                        self.walk,
                    )
                }
                Target::Closure(callee) => {
                    if let Some(sent) = &emission {
                        let ty = value_ty(values, callee).expect("planned closure");
                        if matches!(sent.resolution, CallSiteAnswer::Resolved(_))
                            || callee_is_a_dynamic_edge(self.world, ty)
                            || callee_takes_no_call_of_arity(self.world.types(), ty, args.len())
                        {
                            self.walks.calls_a_value_that_can_fail |=
                                callee_check(self.world.types(), ty, args.len()).can_fail();
                        }
                    }
                }
            }
        }
        if let Some(mut sent) = emission {
            if !missing {
                let passed = args
                    .iter()
                    .map(|arg| values.entered(self.world.types(), arg.value))
                    .collect::<Vec<_>>();
                sent.passed_as(&passed);
            }
            self.calls.push(sent);
        }
        answer
    }
    /// Hands what a call answers to the walk that reached it. A value goes on
    /// to the rest of the path. Where the call may also answer something nobody
    /// knows, what the path answers from that value is open for the same reason.
    /// Where it still waits for something, for one of its targets or for all, it
    /// hands on no value: the wait ends with this run made again.
    fn deliver_call_return(
        &mut self,
        dest: &ControlDestination,
        value: ValueId,
        call_return: PathResult,
        mut values: EntryScope,
    ) -> Next {
        if call_return.open() == Some(UnknownWhy::Awaited) {
            values.insert_unknown(value);
            return self.deliver_value(dest, value, values);
        }
        let Some(ty) = call_return.value_so_far() else {
            return Resumed::Answered(call_return);
        };
        values.insert(value, ty);
        merge_value_type(self.world, self.value_types, value, ty);
        let next = self.deliver_value(dest, value, values);
        let Some(why) = call_return.open() else {
            return next;
        };
        let with = PathResult::Unknown(why);
        match next {
            Resumed::Answered(answer) => Resumed::Answered(join_path_results(self.world.types_mut(), with, answer)),
            Resumed::Enter(_, arg) => Resumed::Enter(Some(with), arg),
        }
    }

    fn deliver_value(&mut self, dest: &ControlDestination, value: ValueId, values: EntryScope) -> Next {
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
    /// shared entry receives just the bindings that enter it.
    fn enter_delivered(&mut self, entry_id: ControlEntryId, value: ValueId, mut values: EntryScope) -> Next {
        let target = &self.entries[entry_id.as_u32() as usize];
        if values.transfers(self.tables.ways_in(entry_id))
            && let Some(input) = target.origin.input_value()
            && let Some(held) = values.held.get(&value).copied()
        {
            values.bind_delivery(input, held);
            return Resumed::Enter(None, (entry_id, values));
        }
        let scope = entry_scope(self.entries, entry_id, &values, Some(value), &[]);
        Resumed::Enter(None, (entry_id, EntryScope::Projected(scope)))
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

    fn send_arms(&mut self, graph: &mut Arrivals, children: &mut Children, mut arms: Arms) -> PathResult {
        while let Some((arm, paths)) = arms.pending.next() {
            let group = paths
                .into_iter()
                .map(|path| {
                    let values = arms.arm_scope(self.world, self.entries, arm, path);
                    graph.send((arm.target(), EntryScope::Projected(values)))
                })
                .collect();
            children.push(group);
        }
        PathResult::NO_PATH
    }
    fn send_handlers(
        &mut self,
        graph: &mut Arrivals,
        children: &mut Children,
        handler: ControlEntryId,
        binds: &HandlerBinds,
        values: &EntryScope,
    ) -> PathResult {
        let any = self.world.types_mut().any();
        self.walk.uses.read(FactKey::Raisable(self.activation.root));
        let mut joined = PathResult::NO_PATH;
        for &kind in RaiseKind::ALL.iter() {
            if !self.bound_declarations_defined(kind, binds) {
                joined = join_path_results(self.world.types_mut(), joined, awaited(self.walk.uses));
                continue;
            }
            let Some(raised_ty) = self.world.raisable_ty(self.activation.root, kind, binds) else {
                continue;
            };
            let kind_is_error = kind == RaiseKind::Error;
            let kind = self.world.types_mut().atom_lit(kind.name());

            let params = self.entries[handler.as_u32() as usize]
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

            let scope = entry_scope(self.entries, handler, values, None, &params);

            children.push(smallvec::smallvec![graph.send((handler, EntryScope::Projected(scope)))]);
        }
        joined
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
        }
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

/// The paths into one outcome's arm. One path answers
/// as the arm. Several are judged together: a spec violation is refused only
/// when every path refuses it, because the arm's body sees all of its paths
/// at once. A surviving path supplies the return evidence; when every path
/// faults, the call keeps its real targets.
pub(super) struct Paths {
    judged: bool,
    /// Where the path being walked began its claims.
    pub(super) mark: usize,
    joined: PathResult,
    refused_joined: PathResult,
    survivors: usize,
    refusals: Vec<usize>,
}

impl Paths {
    pub(super) fn judging(n: usize) -> Self {
        Self {
            judged: n != 1,
            mark: 0,
            joined: PathResult::NO_PATH,
            refused_joined: PathResult::NO_PATH,
            survivors: 0,
            refusals: Vec::new(),
        }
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
