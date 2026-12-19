//! The walk of an activation's entries. It runs as one loop over a stack of
//! frames, so a body's chain of continuations and its nested branches cost
//! heap, not the compiler's own stack: a body of ten thousand calls in a row
//! walks at the depth of one.

use super::*;
use crate::compiler2::body::{ControlDispatch, ControlEntryId, LoweredReceive, OutcomeEdge};
use crate::compiler2::dispatch_reachability::project_subject;
use crate::dispatch_matrix::pattern::PatternDispatchPlan;

/// Everything one walk of an activation's entries reads and writes.
pub(super) struct EntryWalker<'a, 'u, T> {
    pub(super) world: &'a mut World,
    pub(super) tel: &'a T,
    pub(super) entries: &'a [LoweredEntry],
    pub(super) walks: &'a mut EntryWalkTable,
    pub(super) value_types: &'a mut ValueTypes,
    pub(super) calls: &'a mut Vec<CallEmission>,
    pub(super) activation: &'a ActivationKey,
    pub(super) walk: &'a mut SemanticWalk<'u>,
}

/// What the walk does next: enter an entry with a scope, or hand an answer
/// to the frame waiting for it.
enum Step {
    Enter(ControlEntryId, SemanticValues),
    Done(PathResult),
}

/// Something the walk returns to once the entry it entered has answered.
enum Frame<'a> {
    /// An entry whose answer the walk table records: what an entry answers
    /// depends only on the entry and the scope flowing in.
    Record {
        entry: ControlEntryId,
        scope: SemanticValues,
        /// Where this entry's claims begin.
        mark: usize,
    },
    /// An `if` whose then-arm is being walked.
    Then {
        else_entry: ControlEntryId,
        values: SemanticValues,
    },
    /// The last entry of a branching tail: its answer joins `with`, the
    /// answer of everything walked before it.
    Join {
        with: PathResult,
    },
    Arms(ArmsFrame<'a>),
    Try(TryFrame),
}

impl<'a, T: crate::telemetry::Telemetry> EntryWalker<'a, '_, T> {
    /// What `entry`, entered with `scope`, answers, walking everything it
    /// reaches.
    pub(super) fn walk_entry(&mut self, entry: ControlEntryId, scope: SemanticValues) -> Result<PathResult, WalkStop> {
        let mut frames = Vec::new();
        let mut step = Step::Enter(entry, scope);
        loop {
            step = match step {
                Step::Enter(entry, scope) => self.enter(entry, scope, &mut frames)?,
                Step::Done(answer) => match frames.pop() {
                    None => return Ok(answer),
                    Some(frame) => self.resume(frame, answer, &mut frames)?,
                },
            };
        }
    }

    fn enter(
        &mut self,
        entry_id: ControlEntryId,
        scope: SemanticValues,
        frames: &mut Vec<Frame<'a>>,
    ) -> Result<Step, WalkStop> {
        // A join reached again with the same scope answers with the evidence
        // it already recorded -- walking it again would record nothing new
        // (`merge_value_types` and every call-emission join are idempotent on
        // equal input), so the second arrival just takes the stored answer.
        if let Some(answer) = self.walks.get(entry_id, &scope) {
            self.walk.claims.selected.extend_from_slice(&answer.claims);
            return Ok(Step::Done(answer.ty));
        }
        let mark = self.walk.claims.selected.len();
        let entries = self.entries;
        let entry = &entries[entry_id.as_u32() as usize];
        let mut local = scope.clone();
        apply_steps(
            self.world,
            &entry.steps,
            &mut local,
            self.calls,
            self.activation,
            self.walk,
        )?;
        merge_value_types(self.world, self.value_types, &local);
        frames.push(Frame::Record {
            entry: entry_id,
            scope,
            mark,
        });
        self.start_tail(entry_id, &entry.tail, local, frames)
    }

    fn resume(&mut self, frame: Frame<'a>, answer: PathResult, frames: &mut Vec<Frame<'a>>) -> Result<Step, WalkStop> {
        match frame {
            Frame::Record { entry, scope, mark } => {
                let mut claims = self.walk.claims.selected[mark..].to_vec();
                claims.sort_unstable();
                claims.dedup();
                self.walks.record(
                    entry,
                    scope,
                    EntryAnswer {
                        ty: answer,
                        claims: claims.into_boxed_slice(),
                    },
                );
                Ok(Step::Done(answer))
            }
            Frame::Then { else_entry, values } => {
                let scope = entry_scope(self.entries, else_entry, &values, None, &[]);
                frames.push(Frame::Join { with: answer });
                Ok(Step::Enter(else_entry, scope))
            }
            Frame::Join { with } => Ok(Step::Done(join_path_results(self.world, with, answer))),
            Frame::Arms(mut arms) => {
                arms.absorb(self.world, self.walk, answer);
                Ok(self.advance_arms(arms, frames))
            }
            Frame::Try(mut handlers) => {
                handlers.absorb(self.world, self.walk, self.activation, answer);
                Ok(self.advance_handlers(handlers, frames))
            }
        }
    }

    fn start_tail(
        &mut self,
        entry_id: ControlEntryId,
        tail: &'a LoweredTail,
        values: SemanticValues,
        frames: &mut Vec<Frame<'a>>,
    ) -> Result<Step, WalkStop> {
        match tail {
            LoweredTail::Value { value, dest } => Ok(self.deliver_value(dest, *value, &values)),
            LoweredTail::DirectCall {
                value,
                callsite,
                callee,
                args,
                dest,
            } => self.direct_call(*value, *callsite, callee, args, dest, &values),
            LoweredTail::ClosureCall {
                value,
                callsite,
                callee,
                args,
                dest,
            } => self.closure_call(*value, *callsite, *callee, args, dest, &values),
            LoweredTail::If {
                then_entry, else_entry, ..
            } => {
                let scope = entry_scope(self.entries, *then_entry, &values, None, &[]);
                frames.push(Frame::Then {
                    else_entry: *else_entry,
                    values,
                });
                Ok(Step::Enter(*then_entry, scope))
            }
            LoweredTail::Dispatch {
                inputs,
                dispatch,
                bindings,
                ..
            } => Ok(
                match self.start_dispatch(entry_id, inputs, dispatch, &bindings.pinned, values) {
                    Ok(arms) => self.advance_arms(arms, frames),
                    Err(answer) => Step::Done(answer),
                },
            ),
            LoweredTail::Receive(receive) => {
                let arms = self.start_receive(receive, values);
                Ok(self.advance_arms(arms, frames))
            }
            LoweredTail::Try { body, handler, .. } => {
                let scope = entry_scope(self.entries, *body, &values, None, &[]);
                frames.push(Frame::Try(TryFrame {
                    handler: *handler,
                    values,
                    raised: None,
                }));
                Ok(Step::Enter(*body, scope))
            }
            // Control no execution reaches contributes no value: the join
            // identity, not a type.
            LoweredTail::Unreachable => Ok(Step::Done(PathResult::NeverReturns(NoReturnWhy::Unreachable))),
        }
    }

    fn direct_call(
        &mut self,
        value: ValueId,
        callsite: CallSiteId,
        callee: &DirectCallee,
        args: &[CallArg],
        dest: &ControlDestination,
        values: &SemanticValues,
    ) -> Result<Step, WalkStop> {
        let Some(arg_types) = args
            .iter()
            .map(|arg| value_ty(values, arg.value))
            .collect::<Option<Vec<_>>>()
        else {
            self.calls.push(reached_but_unresolved(self.activation, callsite));
            return Ok(Step::Done(PathResult::Unknown(UnknownWhy::DirectCallOperand)));
        };
        let (emission, call_return) = if call_inputs_unknown(values, callee.module_value(), args) {
            self.calls.push(reached_but_unresolved(self.activation, callsite));
            (None, CallReturn::awaited(self.walk.uses))
        } else {
            match callee {
                DirectCallee::Function(callee) => resolve_direct_call(
                    self.world,
                    self.tel,
                    self.activation,
                    callsite,
                    *callee,
                    arg_types,
                    &mut self.walk.call(callsite, values),
                )?,
                DirectCallee::ModuleValue { module, function } => {
                    let Some(module_ty) = value_ty(values, *module) else {
                        self.calls.push(reached_but_unresolved(self.activation, callsite));
                        return Ok(Step::Done(PathResult::Unknown(UnknownWhy::ModuleValueOperand)));
                    };
                    resolve_module_value_call(
                        self.world,
                        self.tel,
                        self.activation,
                        callsite,
                        module_ty,
                        function,
                        arg_types,
                        &mut self.walk.call(callsite, values),
                    )?
                }
            }
        };
        let call_return = narrow_forwarded_read(
            self.world,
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
        Ok(self.deliver_call_return(dest, value, call_return, values))
    }

    fn closure_call(
        &mut self,
        value: ValueId,
        callsite: CallSiteId,
        callee: ValueId,
        args: &[CallArg],
        dest: &ControlDestination,
        values: &SemanticValues,
    ) -> Result<Step, WalkStop> {
        let (Some(callee_ty), Some(arg_types)) = (
            value_ty(values, callee),
            args.iter()
                .map(|arg| value_ty(values, arg.value))
                .collect::<Option<Vec<_>>>(),
        ) else {
            self.calls.push(reached_but_unresolved(self.activation, callsite));
            return Ok(Step::Done(PathResult::Unknown(UnknownWhy::ClosureCallOperand)));
        };
        let (emission, call_return) = if call_inputs_unknown(values, Some(callee), args) {
            self.calls.push(reached_but_unresolved(self.activation, callsite));
            (None, CallReturn::awaited(self.walk.uses))
        } else {
            resolve_closure_call(
                self.world,
                self.tel,
                self.activation,
                callsite,
                callee_ty,
                arg_types,
                &mut self.walk.call(callsite, values),
            )?
        };
        if let Some(mut emission) = emission {
            let settled = matches!(emission.resolution, CallSiteResolution::Resolved(_))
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
        Ok(self.deliver_call_return(dest, value, call_return, values))
    }

    /// Delivers a resolved call's [`CallReturn`] into the walk that reached it.
    fn deliver_call_return(
        &mut self,
        dest: &ControlDestination,
        value: ValueId,
        call_return: CallReturn,
        values: &SemanticValues,
    ) -> Step {
        let delivered_ty = match call_return {
            CallReturn::Known(ty) => ty,
            CallReturn::Awaited => {
                self.walk.mark_unknown();
                any_ty(self.world)
            }
            CallReturn::Unknown(why) => return Step::Done(PathResult::Unknown(why)),
            CallReturn::NeverReturns(why) => return Step::Done(PathResult::NeverReturns(why)),
        };
        let mut delivered = values.clone();
        delivered.insert(value, delivered_ty);
        if matches!(call_return, CallReturn::Awaited) {
            delivered.mark_unknown(value);
        }
        merge_value_types(self.world, self.value_types, &delivered);
        self.deliver_value(dest, value, &delivered)
    }

    fn deliver_value(&mut self, dest: &ControlDestination, value: ValueId, values: &SemanticValues) -> Step {
        // The value may have picked up its unknown mark anywhere upstream in
        // this entry's steps, not only at a call tail, so a plain `Value` tail
        // delivering it flags the run too.
        if values.is_unknown(value) {
            self.walk.mark_unknown();
        }
        // No evidence for the delivered value means no evidence for the path.
        let Some(delivered) = value_ty(values, value) else {
            return Step::Done(PathResult::Unknown(UnknownWhy::DeliveredValue));
        };
        // A proven-empty value is evidence: nothing flows past this point, the
        // path is dead.
        if self.world.types().is_empty(&delivered) {
            return Step::Done(PathResult::Value(delivered));
        }
        match dest {
            ControlDestination::Return => Step::Done(PathResult::Value(delivered)),
            ControlDestination::Deliver(entry_id) => {
                let scope = entry_scope(self.entries, *entry_id, values, Some((value, delivered)), &[]);
                Step::Enter(*entry_id, scope)
            }
        }
    }

    /// The arms of a dispatch, or the answer when the walk cannot choose
    /// among them.
    fn start_dispatch(
        &mut self,
        entry_id: ControlEntryId,
        inputs: &'a [ValueId],
        dispatch: &'a ControlDispatch,
        pinned: &[ValueId],
        values: SemanticValues,
    ) -> Result<ArmsFrame<'a>, PathResult> {
        let Some(input_tys) = inputs
            .iter()
            .map(|input| value_ty(&values, *input))
            .collect::<Option<Vec<_>>>()
        else {
            return Err(PathResult::Unknown(UnknownWhy::DispatchOperand));
        };
        if values.any_unknown(inputs.iter().copied()) {
            // A dispatch picks its path from the value itself; an awaited
            // call's placeholder cannot stand in for that choice, so the walk
            // stops here rather than guessing a branch the real value might
            // not take.
            self.walk.mark_unknown();
            return Err(PathResult::Awaited);
        }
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
        self.walks
            .cases
            .entry(entry_id)
            .or_insert_with(|| ReachedEdges::of(dispatch.plan.clone()))
            .absorb(&reachability);
        let fail_reachable = reachability.fail_reachable;
        if fail_reachable && dispatch.plan.last_resort == Some(LastResort::Raise) {
            self.walks.raised.push(input_tys[0]);
        }
        Ok(ArmsFrame::new(
            ArmSource::Dispatch { inputs, dispatch },
            values,
            pins,
            reachability.outcome_inputs,
            dispatch.miss_entry.filter(|_| fail_reachable),
        ))
    }

    fn start_receive(&mut self, receive: &'a LoweredReceive, values: SemanticValues) -> ArmsFrame<'a> {
        // Mailbox messages are a runtime boundary: `any` is earned here.
        let any = self.world.types_mut().any();
        let pins = pinned_tys(&values, &receive.bindings.pinned);
        let reachability = calculate_dispatch_reachability(self.world.types_mut(), &receive.dispatch, &[any], &pins);
        ArmsFrame::new(
            ArmSource::Receive(receive),
            values,
            pins,
            reachability.outcome_inputs,
            receive.after.as_ref().map(|after| after.entry),
        )
    }

    /// Enters the next path of the arms, or answers their join once every
    /// path and the entry after them have answered.
    fn advance_arms(&mut self, mut arms: ArmsFrame<'a>, frames: &mut Vec<Frame<'a>>) -> Step {
        loop {
            let Some((edge, paths)) = arms.arm.as_mut() else {
                match arms.outcomes.next() {
                    Some((outcome, paths)) => {
                        arms.arm = Some((arms.source.edge(outcome), Paths::new(paths)));
                        continue;
                    }
                    None => break,
                }
            };
            let edge = *edge;
            match paths.next(self.walk) {
                Some(path) => {
                    let scope = arms.arm_scope(self.world, self.entries, edge, path);
                    frames.push(Frame::Arms(arms));
                    return Step::Enter(edge.target, scope);
                }
                None => {
                    let (_, paths) = arms.arm.take().expect("the arm being walked");
                    arms.merged = join_path_results(self.world, arms.merged, paths.finish(self.walk));
                }
            }
        }
        match arms.last {
            Some(last) => {
                let scope = entry_scope(self.entries, last, &arms.values, None, &[]);
                frames.push(Frame::Join { with: arms.merged });
                Step::Enter(last, scope)
            }
            None => Step::Done(arms.merged),
        }
    }

    /// Enters the handler for the next kind of raise the program can make, or
    /// answers the join of the body and every handler.
    fn advance_handlers(&mut self, mut handlers: TryFrame, frames: &mut Vec<Frame<'a>>) -> Step {
        let raised = handlers.raised.as_mut().expect("the body of the try has answered");
        while let Some(&kind) = RaiseKind::ALL.get(raised.next_kind) {
            raised.next_kind += 1;
            let Some(raised_ty) = self.world.raisable_ty(self.activation.root, kind) else {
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
            frames.push(Frame::Try(handlers));
            return Step::Enter(handler, scope);
        }
        Step::Done(raised.joined)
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

/// The arms of a dispatch or a receive, walked one path at a time, then the
/// entry after them: a dispatch's miss when a subject can miss, a receive's
/// `after`. Their answers join.
struct ArmsFrame<'a> {
    source: ArmSource<'a>,
    values: SemanticValues,
    pins: Vec<Option<Ty>>,
    outcomes: std::vec::IntoIter<(OutcomeId, Vec<Vec<Ty>>)>,
    /// The arm being walked, with the paths into it still to walk.
    arm: Option<(&'a OutcomeEdge, Paths)>,
    merged: PathResult,
    last: Option<ControlEntryId>,
}

impl<'a> ArmsFrame<'a> {
    fn new(
        source: ArmSource<'a>,
        values: SemanticValues,
        pins: Vec<Option<Ty>>,
        outcome_inputs: Vec<(OutcomeId, Vec<Ty>)>,
        last: Option<ControlEntryId>,
    ) -> Self {
        Self {
            source,
            values,
            pins,
            outcomes: outcome_paths(outcome_inputs).into_iter(),
            arm: None,
            merged: PathResult::NO_PATH,
            last,
        }
    }

    fn absorb(&mut self, world: &mut World, walk: &mut SemanticWalk, answer: PathResult) {
        let (_, paths) = self.arm.as_mut().expect("the arm being walked");
        paths.absorb(world, walk, answer);
    }

    /// The scope `edge`'s entry is entered with on the path `refined_inputs`:
    /// its parameters are the subjects projected on that path, and a
    /// dispatch's inputs are narrowed to it.
    fn arm_scope(
        &self,
        world: &mut World,
        entries: &[LoweredEntry],
        edge: &OutcomeEdge,
        refined_inputs: Vec<Ty>,
    ) -> SemanticValues {
        let params = edge
            .arguments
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
        match self.source {
            ArmSource::Dispatch { inputs, .. } => {
                let mut refined_values = self.values.clone();
                for (input, ty) in inputs.iter().copied().zip(refined_inputs) {
                    refined_values.narrow(world.types(), input, ty);
                }
                entry_scope(entries, edge.target, &refined_values, None, &params)
            }
            ArmSource::Receive(_) => entry_scope(entries, edge.target, &self.values, None, &params),
        }
    }
}

/// A `try`: its body, then a handler for each kind of raise its program can
/// make, on what that kind hands over.
struct TryFrame {
    handler: ControlEntryId,
    values: SemanticValues,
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

impl TryFrame {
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
            Some(raised) => raised.joined = join_path_results(world, raised.joined, answer),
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
            self.joined = join_path_results(world, self.joined, answer);
        } else {
            self.refusals.extend(claims);
            self.refused_joined = join_path_results(world, self.refused_joined, answer);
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
