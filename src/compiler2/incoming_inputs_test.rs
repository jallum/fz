use super::super::drive::{FactKey, Job, JobEffects};
use super::super::identity::{ActivationKey, ExecutableNeed, RootId};
use super::super::world::World;
use super::*;
use crate::fast_hash::HashMap;
use fz_engine::FactUse;

fn executable(world: &mut World, id: u32) -> ExecutableKey {
    let function = crate::compiler2::identity::test_function(world.types_mut(), id);
    ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(1), function, &[], world.types_mut()),
        need: ExecutableNeed::Value,
    }
}

fn contribution(world: &World, slot: &InputSlot, source: IncomingInputSource) -> JobEffects {
    JobEffects {
        incoming_input_contributions: HashMap::from_iter([(
            slot.clone(),
            IncomingInputSources::new(HashSet::from_iter([source]), world.types()),
        )]),
        ..Default::default()
    }
}

#[test]
fn slot_ownership_extends_while_waiting_and_withdraws_only_the_concluding_publisher() {
    let mut world = World::new();
    let first = executable(&mut world, 1);
    let second = executable(&mut world, 2);
    let callee = executable(&mut world, 3);
    let slot = InputSlot {
        executable: callee.clone(),
        semantic_index: 0,
    };
    let fact = FactKey::IncomingInputSlot(slot.clone());
    let empty_owner = Job::DeriveRuntimeDemand(callee);
    world.complete_job(
        empty_owner,
        JobEffects {
            incoming_input_contributions: HashMap::from_iter([(slot.clone(), IncomingInputSources::default())]),
            ..Default::default()
        },
    );
    assert!(world.fact_is_settled(&fact), "an authoritative empty slot is readable");
    assert!(world.incoming_input_sources(&slot).unwrap().is_empty());
    let first_source = IncomingInputSource {
        producer: first.clone(),
        value: ValueId::from_u32(1),
        role: IncomingInputRole::CallArgument,
    };
    let second_source = IncomingInputSource {
        producer: second.clone(),
        value: ValueId::from_u32(2),
        role: IncomingInputRole::CallArgument,
    };
    let first_job = Job::DeriveRuntimeDemand(first);
    let second_job = Job::DeriveRuntimeDemand(second);
    world.complete_job(first_job.clone(), contribution(&world, &slot, first_source.clone()));
    world.complete_job(second_job.clone(), contribution(&world, &slot, second_source.clone()));
    let both = Rc::clone(world.incoming_input_sources(&slot).unwrap());
    assert_eq!(both.len(), 2);
    let revision = world.fact_revision(&fact);
    world.complete_job(first_job.clone(), contribution(&world, &slot, first_source));
    assert_eq!(world.fact_revision(&fact), revision);
    assert!(
        Rc::ptr_eq(world.incoming_input_sources(&slot).unwrap(), &both),
        "equal publication preserves the allocation"
    );

    world.complete_job(
        first_job.clone(),
        JobEffects {
            waits: vec![FactUse::current(FactKey::CodeScoped(
                super::super::SourceOwner::for_test(0),
            ))],
            ..Default::default()
        },
    );
    assert!(!world.fact_is_settled(&fact));
    assert!(
        Rc::ptr_eq(world.incoming_input_sources(&slot).unwrap(), &both),
        "a waiting publisher does not recant sources it has not reached"
    );
    world.complete_job(first_job.clone(), contribution(&world, &slot, second_source.clone()));
    assert_eq!(
        world.incoming_input_sources(&slot).unwrap().as_ref(),
        std::slice::from_ref(&second_source),
        "an exact replacement drops the first publisher's old source and shares the second publisher's source"
    );
    world.complete_job(first_job, JobEffects::default());
    assert!(world.fact_is_settled(&fact));
    assert_eq!(world.incoming_input_sources(&slot).unwrap().as_ref(), &[second_source]);
    world.complete_job(second_job, JobEffects::default());
    assert!(world.fact_is_settled(&fact));
    assert!(
        world.incoming_input_sources(&slot).unwrap().is_empty(),
        "withdrawing the last edge preserves the target's empty answer"
    );
}

#[test]
fn a_new_transport_publisher_adds_its_sources_without_rebuilding_the_other_publishers() {
    use crate::compiler2::semantic::ContributionMap;
    let mut world = World::new();
    let target = executable(&mut world, 1);
    let slot = InputSlot {
        executable: target,
        semantic_index: 0,
    };
    let mut contributions = ContributionMap::new();
    for id in 2..=10 {
        let producer = executable(&mut world, id);
        let source = IncomingInputSource {
            producer: producer.clone(),
            value: ValueId::from_u32(id),
            role: IncomingInputRole::CallArgument,
        };
        let publication = IncomingInputSources::new(HashSet::from_iter([source]), world.types());
        let result = contributions.conclude_exact(
            world.types_mut(),
            Job::DeriveRuntimeDemand(producer),
            HashSet::default(),
            HashMap::from_iter([(slot.clone(), publication)]),
        );
        assert_eq!(result.refolds, 0, "a first publication can only add sources");
        assert_eq!(contributions.get(&slot).unwrap().0.len(), (id - 1) as usize);
    }
}

/// The demand on a return moves only when a caller asks for something new, so
/// it cannot tell a reader that another caller arrived. This record can.
#[test]
fn every_caller_that_arrives_or_leaves_moves_who_receives_a_return() {
    let mut world = World::new();
    let callee = executable(&mut world, 1);
    let fact = FactKey::ReturnReceivers(callee.clone());
    let receives = |world: &World, caller: &ExecutableKey| JobEffects {
        return_receiver_contributions: HashMap::from_iter([(
            callee.clone(),
            ReturnReceivers::new(
                HashSet::from_iter([ReturnReceiver {
                    executable: caller.clone(),
                    value: ValueId::from_u32(1),
                }]),
                world.types(),
            ),
        )]),
        ..Default::default()
    };
    let mut revisions = vec![world.fact_revision(&fact)];
    let callers = [2, 3, 4].map(|id| executable(&mut world, id));
    for caller in &callers {
        let effects = receives(&world, caller);
        world.complete_job(Job::DeriveRuntimeDemand(caller.clone()), effects);
        revisions.push(world.fact_revision(&fact));
    }
    world.complete_job(Job::DeriveRuntimeDemand(callers[0].clone()), JobEffects::default());
    revisions.push(world.fact_revision(&fact));
    assert_eq!(
        revisions.iter().collect::<HashSet<_>>().len(),
        revisions.len(),
        "{revisions:?}"
    );
    assert_eq!(
        world
            .return_receivers(&callee)
            .unwrap()
            .iter()
            .map(|receiver| receiver.executable.clone())
            .collect::<HashSet<_>>(),
        HashSet::from_iter(callers[1..].iter().cloned()),
    );
}

/// `pick` returns a function to two callers, and `held` is handed to a process
/// that calls it later. A walk that follows a returned value must find each of
/// them, and must be told that nobody receives a return nobody asks for.
#[test]
fn a_compiled_program_records_each_call_result_and_each_callable_that_receives_a_return() {
    use crate::compiler2::drive_harness::Drive;
    use crate::compiler2::dump::DumpStage;
    let settled = Drive::source(
        "return_receivers.fz",
        "def pick(n), do: fn (x) -> x + n end\n\
         def left(), do: pick(1).(2)\n\
         def right(), do: pick(3).(4)\n\
         def main() do\n  held = fn () -> left() end\n  spawn(held)\n  right()\nend\n",
    )
    .dump_stage(DumpStage::Backend);
    let world = settled.world();
    let receivers_of = |name: &str| {
        let function = settled.function(name, u64::from(name == "pick"));
        let mut found = Vec::new();
        for (executable, _) in world.runtime_demand_facts() {
            if executable.activation.function == function {
                found.extend(
                    world
                        .return_receivers(executable)
                        .expect("a settled record")
                        .iter()
                        .cloned(),
                );
            }
        }
        found
    };
    let named = |receivers: &[ReturnReceiver]| {
        receivers
            .iter()
            .map(|receiver| receiver.executable.activation.function)
            .collect::<HashSet<_>>()
    };
    let pick = receivers_of("pick");
    let is_a_callable = |receiver: &ReturnReceiver| {
        world
            .executable_facts(&receiver.executable)
            .is_some_and(|facts| facts.callable_origin(receiver.value).is_some())
    };
    assert!(!pick.iter().any(is_a_callable), "{pick:?}");
    assert_eq!(
        named(&pick).len(),
        2,
        "both callers receive the function: {:?}",
        named(&pick)
    );
    assert_eq!(receivers_of("main"), [], "the program's own return has no receiver");
    let through_a_callable = world
        .runtime_demand_facts()
        .flat_map(|(executable, _)| world.return_receivers(executable).unwrap().iter())
        .any(is_a_callable);
    assert!(through_a_callable, "`held` is entered through the callable main builds");
}
