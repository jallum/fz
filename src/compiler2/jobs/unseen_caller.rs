//! Who may enter a callable: a caller the compiler cannot see, or only the
//! calls in view, and then with what.
//!
//! The walk starts where the callable is built and goes wherever the value
//! goes: into other values, into the functions it is passed to, and back to
//! whoever receives a return. On the way it takes down what each call of the
//! callable passes. It ends at code the compiler does not see, or where there
//! is nowhere further to go.

use super::super::drive::{FactKey, Job, JobEffects, UseCollector};
use super::super::identity::{ExecutableKey, FunctionId};
use super::super::incoming_inputs::InputSlot;
use super::super::semantic::{CallableConstructionKey, CallableSurface, SelectedCallee, SettledTarget, UnseenCaller};
use super::super::types::{Ty, Types};
use super::super::value_flow::Onward;
use super::super::world::World;
use super::super::{ValueId, executable_facts::ExecutableFacts};
use super::runtime_demand::takes_captures;
use crate::fast_hash::HashSet;
use crate::telemetry::RawSpanTelemetry;
use fz_engine::{FactUse, FatalError};
use std::collections::BTreeSet;

/// Somewhere a callable, or a value holding it, can be.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Place {
    Value { executable: ExecutableKey, value: ValueId },
    Input { slot: InputSlot },
    Return { executable: ExecutableKey },
}

pub(super) fn derive(
    world: &mut World,
    tel: &impl RawSpanTelemetry,
    key: &CallableConstructionKey,
) -> Result<JobEffects, FatalError> {
    let callable = world
        .executable_facts(&key.owner)
        .and_then(|facts| Callable::built_at(facts, key.value));
    let mut walk = Walk {
        world,
        uses: UseCollector::new(Job::DeriveUnseenCaller(key.clone())),
        seen: HashSet::default(),
        work: Vec::new(),
        callable,
        calls: BTreeSet::new(),
    };
    walk.visit(Place::Value {
        executable: key.owner.clone(),
        value: key.value,
    });
    let answer = walk.run();
    let places = walk.seen.len() as u64;
    let (reads, waits) = walk.uses.into_reads_waits(world);
    if answer != UnseenCaller::MayEnter && !waits.is_empty() {
        return Ok(JobEffects {
            reads,
            waits: waits.into_iter().collect(),
            ..JobEffects::default()
        });
    }
    tel.dispatch(
        &["fz", "compiler2", "unseen_caller", "walk"],
        &crate::measurements! {
            places: places,
            may_enter: u64::from(answer == UnseenCaller::MayEnter),
        },
        &crate::metadata! { function_id: u64::from(key.owner.activation.function.as_u32()) },
    );
    let fact = FactKey::UnseenCaller(key.clone());
    let changed = world.define_unseen_caller(key.clone(), answer);
    Ok(JobEffects {
        reads,
        outputs: vec![fact.clone()],
        changed: changed.then_some(fact).into_iter().collect(),
        ..JobEffects::default()
    })
}

/// The callable being followed. Closures written at one place share their
/// function and are told apart by what they hold.
struct Callable<'a> {
    function: FunctionId,
    captures: &'a [Ty],
}

impl<'a> Callable<'a> {
    fn built_at(facts: &'a ExecutableFacts, value: ValueId) -> Option<Self> {
        Some(Self {
            function: facts.callable_origin(value)?.function,
            captures: facts.folded_capture_types.get(&value)?,
        })
    }

    /// What a call passes, if this is the callable it enters.
    fn passed_by(&self, types: &Types, target: &SettledTarget) -> Option<CallableSurface> {
        let enters = target.callee == SelectedCallee::Function(self.function)
            && takes_captures(
                types,
                self.captures,
                target.activation_inputs.as_ref()?,
                target.surface_inputs.len(),
            );
        enters.then(|| CallableSurface {
            inputs: target.surface_inputs.clone(),
        })
    }
}

struct Walk<'a> {
    world: &'a World,
    uses: UseCollector,
    seen: HashSet<Place>,
    work: Vec<Place>,
    /// Absent where a capture has no type, so that no call was analyzed.
    callable: Option<Callable<'a>>,
    calls: BTreeSet<CallableSurface>,
}

impl<'a> Walk<'a> {
    fn run(&mut self) -> UnseenCaller {
        while let Some(place) = self.work.pop() {
            let leaves = match place {
                Place::Value { executable, value } => self.leaves_from_value(&executable, value),
                Place::Input { slot } => self.leaves_from_input(&slot),
                Place::Return { executable } => {
                    self.follow_return(&executable);
                    false
                }
            };
            if leaves {
                return UnseenCaller::MayEnter;
            }
        }
        UnseenCaller::OnlyInView(widest(self.world.types(), &self.calls))
    }

    fn visit(&mut self, place: Place) {
        if self.seen.insert(place.clone()) {
            self.work.push(place);
        }
    }

    /// An executable's facts, or a wait for them.
    fn facts(&mut self, executable: &ExecutableKey) -> Option<&'a ExecutableFacts> {
        let fact = FactKey::ExecutableFacts(executable.clone());
        if !self.world.fact_is_settled(&fact) {
            self.uses.record_wait(FactUse::settled(fact));
            return None;
        }
        self.uses.read(fact);
        self.world.executable_facts(executable).map(|facts| facts.as_ref())
    }

    fn leaves_from_value(&mut self, executable: &ExecutableKey, value: ValueId) -> bool {
        let Some(facts) = self.facts(executable) else {
            return false;
        };
        for onward in facts.value_flow(executable.need, self.world.types()).onward_from(value) {
            match onward {
                Onward::Unseen => return true,
                Onward::Called(callsite) => self.calls.extend(
                    facts
                        .callsites()
                        .get(callsite)
                        .into_iter()
                        .flat_map(|summary| &summary.targets)
                        .filter_map(|target| self.callable.as_ref()?.passed_by(self.world.types(), target)),
                ),
                Onward::Value(value) => self.visit(Place::Value {
                    executable: executable.clone(),
                    value: *value,
                }),
                Onward::Input(slot) => self.visit(Place::Input { slot: slot.clone() }),
                Onward::Return => self.visit(Place::Return {
                    executable: executable.clone(),
                }),
                Onward::Capture { callable, index } => self.follow_capture(executable, *callable, *index),
            }
        }
        false
    }

    fn leaves_from_input(&mut self, slot: &InputSlot) -> bool {
        let Some(facts) = self.facts(&slot.executable) else {
            return false;
        };
        if let Some(wire) = &facts.extern_wire {
            // A number or the bytes of a binary hold no function. A variadic
            // argument has no declared class, so it may be anything.
            if wire
                .params
                .get(slot.semantic_index)
                .is_some_and(|param| !param.takes_a_whole_value())
            {
                return false;
            }
            if wire.borrows {
                // What it was lent comes back in its answer or not at all.
                self.visit(Place::Return {
                    executable: slot.executable.clone(),
                });
            }
            return !wire.borrows;
        }
        for value in facts
            .value_flow(slot.executable.need, self.world.types())
            .bound_to(slot.semantic_index)
        {
            self.visit(Place::Value {
                executable: slot.executable.clone(),
                value: *value,
            });
        }
        false
    }

    /// A capture is an input of every executable its callable enters.
    fn follow_capture(&mut self, executable: &ExecutableKey, callable: ValueId, index: usize) {
        self.uses.read(FactKey::RuntimeDemand(executable.clone()));
        let entries = self
            .world
            .runtime_demand(executable)
            .and_then(|demand| demand.callable_flows.get(&callable))
            .into_iter()
            .flat_map(|flow| flow.direct_edges.iter().chain(&flow.first_class_edges));
        for edge in entries {
            self.visit(Place::Input {
                slot: InputSlot {
                    executable: edge.resolution.clone(),
                    semantic_index: edge.capture_semantic_inputs[index],
                },
            });
        }
    }

    /// Whoever may call a callable gets what it returns, so a return through a
    /// callable goes everywhere that callable goes.
    fn follow_return(&mut self, executable: &ExecutableKey) {
        self.uses.read(FactKey::ReturnReceivers(executable.clone()));
        let Some(receivers) = self.world.return_receivers(executable) else {
            return;
        };
        for receiver in receivers.iter() {
            self.visit(Place::Value {
                executable: receiver.executable.clone(),
                value: receiver.value,
            });
        }
    }
}

/// The calls no wider call covers. An entry built for a call takes every call
/// whose arguments are all narrower. Two calls that cover each other both stay.
fn widest(types: &Types, calls: &BTreeSet<CallableSurface>) -> BTreeSet<CallableSurface> {
    let covers = |wide: &CallableSurface, call: &CallableSurface| {
        wide.inputs.len() == call.inputs.len()
            && call
                .inputs
                .iter()
                .zip(&wide.inputs)
                .all(|(input, wide)| types.is_subtype(input, wide))
    };
    calls
        .iter()
        .filter(|call| !calls.iter().any(|wide| covers(wide, call) && !covers(call, wide)))
        .cloned()
        .collect()
}

#[cfg(test)]
#[path = "unseen_caller_test.rs"]
mod unseen_caller_test;
