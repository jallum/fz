//! Where one body takes each of its values.
//!
//! A value built here can end up inside another value, in a call's argument, in
//! the body's return, or with code the compiler never sees. This is that map
//! for one body; `jobs::unseen_caller` follows it from body to body.

use super::ValueMap;
use super::body::{
    CallArg, CallSiteId, ControlDestination, LoweredBody, LoweredEntry, LoweredStep, LoweredTail, SubjectOriginRoot,
    SubjectOwner, ValueId, step_defined_values, step_used_values,
};
use super::executable_facts::ExecutableFacts;
use super::identity::ExecutableNeed;
use super::incoming_inputs::InputSlot;
use super::semantic::{SelectedCallee, callee_check};
use super::types::Types;
use crate::fz_ir::CalleeCheck;

/// One place a value goes from where it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Onward {
    /// Another value of this body, which is it or holds it.
    Value(ValueId),
    /// An input of an executable this body calls.
    Input(InputSlot),
    /// Capture `index` of the callable `callable`.
    Capture { callable: ValueId, index: usize },
    /// What this body gives its caller: its return, or what it writes into the
    /// caller's cell.
    Return,
    /// Code the compiler does not see, or a call here that cannot tell which
    /// function it enters.
    Unseen,
    /// The callee of this call.
    Called(CallSiteId),
}

#[derive(Debug)]
pub(crate) struct ValueFlow {
    onward: ValueMap<Vec<Onward>>,
    /// The values each input is bound to, by input.
    inputs: Vec<Vec<ValueId>>,
}

impl ValueFlow {
    pub(super) fn of(facts: &ExecutableFacts, need: ExecutableNeed, types: &Types) -> Self {
        let LoweredBody::Clauses { clauses, entries, .. } = &facts.body;
        let mut flow = Self {
            onward: ValueMap::for_values(facts.body.value_count()),
            inputs: Vec::new(),
        };
        for (index, clause) in clauses.iter().enumerate() {
            flow.inputs
                .resize(flow.inputs.len().max(clause.params.len()), Vec::new());
            for (input, parameter) in clause.params.iter().enumerate() {
                flow.inputs[input].push(*parameter);
            }
            if let (ExecutableNeed::Into(_), Some(cell)) = (need, clause.params.last()) {
                flow.go(*cell, Onward::Return);
            }
            let owner = SubjectOwner::Clause(index as u32);
            for argument in &clause.arguments {
                flow.hand_subject(facts, owner, argument.subject, argument.parameter);
            }
        }
        for id in facts.reached_entries() {
            let entry = &entries[id.as_u32() as usize];
            entry.steps.iter().for_each(|step| flow.follow_step(step));
            match &entry.tail {
                LoweredTail::Value { value, dest } => flow.deliver(entries, *value, dest),
                LoweredTail::DirectCall {
                    value,
                    callsite,
                    args,
                    dest,
                    ..
                } => {
                    flow.deliver(entries, *value, dest);
                    flow.follow_call(facts, types, *callsite, *value, args);
                }
                LoweredTail::ClosureCall {
                    value,
                    callsite,
                    callee,
                    args,
                    dest,
                } => {
                    flow.deliver(entries, *value, dest);
                    let check = facts
                        .analysis
                        .value_types
                        .get(callee)
                        .map_or(CalleeCheck::KindAndArity, |ty| callee_check(types, *ty, args.len()));
                    if check.can_fail() {
                        flow.go(*callee, Onward::Unseen);
                        flow.hand_over(args);
                    } else {
                        flow.go(*callee, Onward::Called(*callsite));
                    }
                    flow.follow_call(facts, types, *callsite, *value, args);
                }
                LoweredTail::Dispatch { inputs, dispatch, .. } => {
                    for argument in dispatch.edges().flat_map(|edge| edge.arguments.iter()) {
                        flow.hand_subject(facts, SubjectOwner::Entry(*id), argument.subject, argument.parameter);
                    }
                    if let Some(last_resort) = &dispatch.plan.last_resort
                        && dispatch.plan.can_fail()
                        && dispatch.miss_entry.is_none()
                    {
                        for shown in &inputs[..last_resort.consumed_inputs()] {
                            flow.go(*shown, Onward::Unseen);
                        }
                    }
                }
                LoweredTail::If { .. }
                | LoweredTail::Receive(_)
                | LoweredTail::Try { .. }
                | LoweredTail::Unreachable => {}
            }
        }
        flow
    }

    pub(crate) fn onward_from(&self, value: ValueId) -> &[Onward] {
        self.onward.get(&value).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn bound_to(&self, input: usize) -> &[ValueId] {
        self.inputs.get(input).map_or(&[], Vec::as_slice)
    }

    fn go(&mut self, from: ValueId, to: Onward) {
        self.onward.entry(from).or_default().push(to);
    }

    fn hand_over(&mut self, args: &[CallArg]) {
        for arg in args {
            self.go(arg.value, Onward::Unseen);
        }
    }

    fn hand_subject(
        &mut self,
        facts: &ExecutableFacts,
        owner: SubjectOwner,
        subject: crate::dispatch_matrix::SubjectId,
        parameter: ValueId,
    ) {
        if let (SubjectOriginRoot::Value(root), _) = facts.body.dispatch_subject_origin(owner, subject) {
            self.go(root, Onward::Value(parameter));
        }
    }

    fn deliver(&mut self, entries: &[LoweredEntry], value: ValueId, dest: &ControlDestination) {
        match dest {
            ControlDestination::Return => self.go(value, Onward::Return),
            ControlDestination::Deliver(next) => {
                if let Some(input) = entries[next.as_u32() as usize].origin.input_value() {
                    self.go(value, Onward::Value(input));
                }
            }
        }
    }

    fn follow_step(&mut self, step: &LoweredStep) {
        match step {
            LoweredStep::Lambda { value, captures, .. } => {
                for (index, capture) in captures.iter().enumerate() {
                    self.go(
                        *capture,
                        Onward::Capture {
                            callable: *value,
                            index,
                        },
                    );
                }
                return;
            }
            LoweredStep::Fill { dest, value, .. } => return self.go(*value, Onward::Value(*dest)),
            // Whatever later fills the field is inside the constructor.
            LoweredStep::Open { value, dest, .. } => self.go(*dest, Onward::Value(*value)),
            _ => {}
        }
        step_used_values(step, |used| {
            for defined in step_defined_values(step) {
                self.go(used, Onward::Value(defined));
            }
        });
    }

    fn follow_call(
        &mut self,
        facts: &ExecutableFacts,
        types: &Types,
        callsite: CallSiteId,
        result: ValueId,
        args: &[CallArg],
    ) {
        let mode = facts.body.call_input_mode(callsite).expect("the tail is a call");
        let need = facts
            .callsite_needs
            .get(&callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        if let (ExecutableNeed::Into(_), Some(destination)) = (need, args.last()) {
            self.go(result, Onward::Value(destination.value));
        }
        for target in facts
            .callsites
            .get(&callsite)
            .into_iter()
            .flat_map(|site| &site.targets)
        {
            if matches!(target.callee, SelectedCallee::ProviderBoundary(_)) {
                self.hand_over(args);
            }
            let Some(executable) = target.runtime_executable(need) else {
                continue;
            };
            let input_len = executable.input_len(types);
            for (index, arg) in args.iter().enumerate() {
                if let Some(semantic_index) = mode.semantic_index(input_len, args.len(), index) {
                    self.go(
                        arg.value,
                        Onward::Input(InputSlot {
                            executable: executable.clone(),
                            semantic_index,
                        }),
                    );
                }
            }
        }
    }
}
