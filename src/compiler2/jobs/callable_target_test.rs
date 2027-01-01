use crate::fast_hash::HashSet;
use std::cell::RefCell;
use std::rc::Rc;

use super::super::super::ExecutableNeed;
use super::super::super::JobCompletion;
use super::super::super::drive::ExecutionContext;
use crate::compiler2::types::MapKey;
use crate::telemetry::ConfiguredTelemetry;
use fz_engine::DriveOutcome;
use fz_engine::FactUse;

use super::super::super::drive_harness::Drive;
use super::super::super::dump::DumpStage;

use super::*;

/// A lambda that returns its capture, so the capture is part of its key.
const PAIR_SOURCE: &str = "def main() do\n  tag = [1]\n  pair = fn (x) -> {tag, x} end\n  {pair.(1), pair}\nend\n";

fn sole_surface(key: &CallableConstructionTargetsKey) -> &CallableSurface {
    let [surface] = &*key.surfaces else {
        panic!("expected a callable entered at one surface: {key:?}");
    };
    surface
}

fn sole_target(world: &World, key: &CallableConstructionTargetsKey) -> ExecutableKey {
    let Some([target]) = world.callable_construction_targets(key) else {
        panic!("expected one published construction target: {key:?}");
    };
    target.resolution.clone()
}

#[test]
fn construction_target_is_exact_memoized_and_read_without_formula_minting() {
    let tel = ConfiguredTelemetry::new();
    let observed = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&observed);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveCallableConstructionTargets(key) = &completion.job {
                sink.borrow_mut().push(key.clone());
            }
        },
    );
    let mut world = World::new();
    world.submit_code(
        Some("construction_target_exact.fz".to_string()),
        PAIR_SOURCE.to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("construction target fixture should settle its backend product");

    let keys = observed.borrow().iter().cloned().collect::<HashSet<_>>();
    let key = keys
        .iter()
        .find(|key| sole_surface(key).inputs.len() == 1 && world.types().is_integer(&sole_surface(key).inputs[0]))
        .expect("the grounded integer surface should request one exact construction target")
        .clone();
    let fact = FactKey::CallableConstructionTargets(key.clone());
    let job = Job::DeriveCallableConstructionTargets(key.clone());
    let target = sole_target(&world, &key);
    let target_inputs = target
        .activation
        .type_inputs(world.types())
        .expect("a key no cycle seats states every type");
    assert_eq!(target_inputs.len(), sole_surface(&key).inputs.len() + 1);
    assert_eq!(
        &target_inputs[1..],
        sole_surface(&key).inputs.as_slice(),
        "the exact key surface must remain the target frame suffix after its complete capture vector",
    );
    assert_eq!(
        world.job_reads(&job),
        HashSet::from_iter([
            FactUse::current(FactKey::ExecutableFacts(key.owner.clone())),
            FactUse::current(FactKey::Recursive(target.activation.function)),
            FactUse::current(FactKey::InputDemand(target.activation.function)),
        ]),
    );
    assert!(
        world
            .job_reads(&Job::DeriveRuntimeDemand(key.owner.clone()))
            .contains(&FactUse::current(fact.clone())),
        "RuntimeDemand should subscribe to the exact target fact it demanded",
    );

    let revision = world.fact_revision(&fact);
    let identities = world.types().identity_inventory();
    let effects = derive(&mut world, &key).expect("equal target derivation");
    assert_eq!(world.types().identity_inventory(), identities);
    let completion = world.complete_job(job, effects);
    assert!(completion.changed.is_empty());
    assert!(completion.wakes.is_empty());
    assert_eq!(world.fact_revision(&fact), revision);

    let owner_facts = Rc::clone(
        world
            .executable_facts(&key.owner)
            .expect("the original owner facts should still be published"),
    );
    world.submit_code(
        Some("construction_target_removal.fz".to_string()),
        "def main(), do: 0\n".to_string(),
    );
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("construction target fixture should settle its backend product");
    assert!(world.callable_construction_targets(&key).is_none());
    assert!(world.fact_revision(&fact).is_none());
    assert!(
        world
            .job_outputs(&Job::DeriveCallableConstructionTargets(key.clone()))
            .is_empty()
    );

    // The owner reappears with the code it was derived from, so the lambda's
    // input demand, and with it the target's key, is what it was.
    world.submit_code(Some("construction_target_removal.fz".to_string()), String::new());
    world.submit_code(
        Some("construction_target_exact.fz".to_string()),
        PAIR_SOURCE.to_string(),
    );
    assert!(world.define_executable_facts(key.owner.clone(), owner_facts));
    let owner_fact = FactKey::ExecutableFacts(key.owner.clone());
    world.complete_job(
        Job::DeriveExecutableFacts(key.owner.clone()),
        JobEffects {
            outputs: vec![owner_fact.clone()],
            changed: vec![owner_fact],
            ..JobEffects::default()
        },
    );
    world.demand(Job::DeriveRuntimeDemand(key.owner.clone()));
    assert!(matches!(
        ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));
    assert_eq!(sole_target(&world, &key), target);
    assert!(world.fact_revision(&fact).is_some());
    assert!(
        world
            .job_outputs(&Job::DeriveCallableConstructionTargets(key.clone()))
            .contains(&fact),
        "the reappeared owner demand must republish the exact construction target",
    );
}

#[test]
fn owner_fact_redefinition_replaces_the_target_through_its_producer() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("construction_target_replacement.fz".to_string()),
        "def main() do\n  tag = 1\n  pair = fn (x) -> {tag, x} end\n  {pair.(1), pair}\nend\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("construction target fixture should settle its backend product");

    let keys = world
        .runtime_demand_facts()
        .flat_map(|(owner, demand)| {
            let types = world.types();
            demand.callable_flows.iter().map(move |(value, flow)| {
                CallableConstructionTargetsKey::new(
                    types,
                    owner.clone(),
                    value,
                    flow.first_class_surfaces.iter().cloned(),
                )
            })
        })
        .filter(|key| key.surfaces.len() == 1)
        .collect::<Vec<_>>();
    let key = keys
        .into_iter()
        .find(|key| sole_surface(key).inputs.len() == 1 && world.types().is_integer(&sole_surface(key).inputs[0]))
        .expect("the grounded first-class surface should have an exact target");
    let original = sole_target(&world, &key);
    let target_fact = FactKey::CallableConstructionTargets(key.clone());
    let revision = world.fact_revision(&target_fact);
    let owner_facts = world
        .executable_facts(&key.owner)
        .expect("target owner facts")
        .as_ref()
        .clone();
    let producer = owner_facts
        .callable_origin(key.value)
        .expect("target owner callable producer")
        .clone();
    let callsites = owner_facts.callsites().clone();
    let concluded_return = owner_facts.concluded_return();
    let mut replacement_analysis = owner_facts.analysis;
    let atom = world.types_mut().atom();
    replacement_analysis.value_types.insert(producer.captures[0], atom);
    let replacement_facts = crate::compiler2::executable_facts::project_executable_facts(
        &mut world,
        &tel,
        &key.owner,
        replacement_analysis,
        concluded_return,
        callsites,
    );
    assert!(world.define_executable_facts(key.owner.clone(), replacement_facts));
    let owner_fact = FactKey::ExecutableFacts(key.owner.clone());
    world.complete_job(
        Job::DeriveExecutableFacts(key.owner.clone()),
        JobEffects {
            outputs: vec![owner_fact.clone()],
            changed: vec![owner_fact],
            ..JobEffects::default()
        },
    );
    assert!(matches!(
        ExecutionContext::with_product_sessions(&mut world, &tel, &mut sessions).drive(),
        DriveOutcome::Resolved
    ));

    let replacement = sole_target(&world, &key);
    assert_ne!(replacement, original);
    assert!(world.fact_revision(&target_fact) > revision);
    assert_eq!(
        &replacement
            .activation
            .type_inputs(world.types())
            .expect("a key no cycle seats states every type")[1..],
        sole_surface(&key).inputs.as_slice(),
    );
}

#[test]
fn late_independent_surface_waits_for_only_its_exact_construction_prerequisites() {
    let mut missing = World::new();
    let missing_root = missing.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let missing_function = missing.root_function(missing_root);
    let missing_owner = ExecutableKey {
        activation: super::super::super::ActivationKey::from_inputs(
            missing_root,
            missing_function,
            &[],
            missing.types_mut(),
        ),
        need: ExecutableNeed::Value,
    };
    let int = missing.types_mut().int();
    let missing_key = CallableConstructionTargetsKey {
        owner: missing_owner.clone(),
        value: super::super::super::ValueId::from_u32(0),
        surfaces: Box::new([CallableSurface::new(vec![int], missing.types_mut())]),
    };
    let blocked = derive(&mut missing, &missing_key).expect("an absent owner should block the exact target");
    assert!(blocked.reads.is_empty());
    assert_eq!(
        blocked.waits,
        vec![FactUse::settled(FactKey::ExecutableFacts(missing_owner))],
    );
    assert!(blocked.outputs.is_empty());

    let tel = ConfiguredTelemetry::new();
    let observed = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&observed);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveCallableConstructionTargets(key) = &completion.job {
                sink.borrow_mut().push(key.clone());
            }
        },
    );
    let mut world = World::new();
    world.submit_code(
        Some("construction_target_late_surface.fz".to_string()),
        PAIR_SOURCE.to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("construction target fixture should settle its backend product");

    let existing = observed
        .borrow()
        .iter()
        .find(|key| sole_surface(key).inputs.len() == 1)
        .expect("the first-class pair should demand its grounded integer surface")
        .clone();
    let function = world
        .executable_facts(&existing.owner)
        .and_then(|facts| facts.callable_origin(existing.value))
        .expect("the exact owner value should retain its callable producer")
        .function;
    let atom = world.types_mut().atom();
    let late_surface = CallableSurface::new(vec![atom], world.types_mut());
    let late = CallableConstructionTargetsKey {
        owner: existing.owner.clone(),
        value: existing.value,
        surfaces: Box::new([late_surface.clone()]),
    };
    assert!(world.callable_construction_targets(&late).is_none());

    assert!(world.fact_is_settled(&FactKey::Recursive(function)));
    assert!(world.fact_is_settled(&FactKey::InputDemand(function)));
    let owner_fact = FactKey::ExecutableFacts(late.owner.clone());
    let recursive_fact = FactKey::Recursive(function);
    let input_fact = FactKey::InputDemand(function);

    world.complete_job(Job::DeriveRecursive(function), JobEffects::default());
    if !world.fact_is_settled(&input_fact) {
        world.complete_job(
            Job::DeriveInputDemand(function),
            JobEffects {
                outputs: vec![input_fact.clone()],
                ..JobEffects::default()
            },
        );
    }
    world.complete_job(
        Job::DeriveExecutableFacts(late.owner.clone()),
        JobEffects {
            outputs: vec![owner_fact.clone()],
            ..JobEffects::default()
        },
    );
    assert!(world.fact_is_settled(&owner_fact));
    let missing_recursive = derive(&mut world, &late).expect("missing Recursive wait");
    assert_eq!(
        missing_recursive.reads,
        current_uses([owner_fact.clone(), input_fact.clone()])
    );
    assert_eq!(missing_recursive.waits, settled_uses([recursive_fact.clone()]));
    assert!(missing_recursive.outputs.is_empty());

    world.complete_job(
        Job::DeriveRecursive(function),
        JobEffects {
            outputs: vec![recursive_fact.clone()],
            ..JobEffects::default()
        },
    );
    world.complete_job(Job::DeriveInputDemand(function), JobEffects::default());
    world.complete_job(
        Job::DeriveExecutableFacts(late.owner.clone()),
        JobEffects {
            outputs: vec![owner_fact.clone()],
            ..JobEffects::default()
        },
    );
    assert!(world.fact_is_settled(&owner_fact));
    let missing_input = derive(&mut world, &late).expect("missing InputDemand wait");
    assert_eq!(missing_input.reads, current_uses([owner_fact, recursive_fact]));
    assert_eq!(missing_input.waits, settled_uses([input_fact.clone()]));
    assert!(missing_input.outputs.is_empty());

    world.complete_job(
        Job::DeriveInputDemand(function),
        JobEffects {
            outputs: vec![input_fact],
            ..JobEffects::default()
        },
    );
    let job = Job::DeriveCallableConstructionTargets(late.clone());
    let effects = derive(&mut world, &late).expect("restored prerequisites should publish the late target");
    assert_eq!(
        effects.outputs,
        vec![FactKey::CallableConstructionTargets(late.clone())]
    );
    world.complete_job(job, effects);
    let target = sole_target(&world, &late);
    let inputs = target
        .activation
        .type_inputs(world.types())
        .expect("a key no cycle seats states every type");
    assert_eq!(&inputs[inputs.len() - late_surface.inputs.len()..], late_surface.inputs);
    assert!(
        world.callable_construction_targets(&existing).is_some(),
        "adding an independent surface must not retract the existing target",
    );
}

#[test]
fn a_closure_call_with_an_uninhabited_argument_mints_no_activation() {
    // Map.update!/3 on an atom feeds its callback `fetch!(map, key)`, which has
    // type `none`: the call cannot happen, so it asks no callee for a surface.
    let drive = Drive::fixture(1123);
    let requested = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&requested);
    drive.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveCallableConstructionTargets(key) = &completion.job {
                sink.borrow_mut().push(key.clone());
            }
        },
    );
    let settled = drive.dump_stage(DumpStage::Backend);
    let types = settled.world().types();
    let uninhabited = requested
        .borrow()
        .iter()
        .filter(|key| {
            key.surfaces
                .iter()
                .flat_map(|surface| &surface.inputs)
                .any(|ty| types.is_empty(ty))
        })
        .count();
    assert_eq!(
        uninhabited, 0,
        "a callback that cannot be called has no construction target"
    );
}

/// A call of n arguments can only run a callable that takes n, so a surface of
/// another arity is no flow to that callable's construction: nothing requests
/// a target for it, and the drive settles instead of waiting on one. The
/// closures are held in a list, so they are constructed first-class and the
/// calls do request targets.
#[test]
fn a_surface_of_another_arity_requests_no_construction_target() {
    let drive = Drive::fixture(2005).program_entry();
    let observed = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&observed);
    drive.telemetry().attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveCallableConstructionTargets(key) = &completion.job {
                sink.borrow_mut().push(key.clone());
            }
        },
    );
    let settled = drive.dump_stage(DumpStage::Backend);

    let keys = observed.borrow();
    assert!(
        !keys.is_empty(),
        "the calls of a closure held in a list request its construction target"
    );
    for key in keys.iter() {
        let producer = settled
            .world()
            .executable_facts(&key.owner)
            .and_then(|facts| facts.callable_origin(key.value))
            .expect("a requested target names a callable producer of its owner");
        let arity = settled.world().function_arity(producer.function);
        assert!(
            key.surfaces.iter().all(|surface| surface.inputs.len() == arity),
            "a requested construction target has the arity of the lambda it constructs"
        );
    }
}

/// A callable entered at surfaces no test keeps apart has one body, built for
/// them all. Surfaces a test does keep apart each keep their own.
#[test]
fn surfaces_no_test_keeps_apart_enter_one_body() {
    let tel = ConfiguredTelemetry::new();
    let observed = Rc::new(RefCell::new(Vec::new()));
    let sink = Rc::clone(&observed);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveCallableConstructionTargets(key) = &completion.job {
                sink.borrow_mut().push(key.clone());
            }
        },
    );
    let mut world = World::new();
    world.submit_code(Some("construction_surfaces.fz".to_string()), PAIR_SOURCE.to_string());
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = crate::compiler2::pull::ProductSessions::default();
    crate::compiler2::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
        .expect("the fixture should settle its backend product");
    let asked = observed.borrow().first().expect("the pair is handed over").clone();

    let types = world.types_mut();
    let (int, atom) = (types.int(), types.atom());
    let [ints, atoms] = [int, atom].map(|value| types.map(&[(MapKey::Atom("a".into()), value)]));
    let targets_at = |world: &mut World, inputs: [Ty; 2]| {
        let surfaces = inputs.map(|input| CallableSurface::new(vec![input], world.types_mut()));
        let key = CallableConstructionTargetsKey::new(world.types(), asked.owner.clone(), asked.value, surfaces);
        let effects = derive(world, &key).expect("settled surfaces should have targets");
        assert_eq!(effects.waits, [], "the drive settled what keys the lambda");
        world.complete_job(Job::DeriveCallableConstructionTargets(key.clone()), effects);
        world
            .callable_construction_targets(&key)
            .expect("the targets are published")
            .iter()
            .map(|target| target.surface.inputs[0])
            .collect::<Vec<_>>()
    };

    let joined = targets_at(&mut world, [ints, atoms]);
    let [joined] = joined[..] else {
        panic!("a test sees a map and not its values, so the two maps are one body: {joined:?}");
    };
    assert!(
        world.types().is_subtype(&ints, &joined) && world.types().is_subtype(&atoms, &joined),
        "the one body is built for every value sent to it"
    );
    assert_eq!(
        targets_at(&mut world, [int, atom]).len(),
        2,
        "a test tells an integer from an atom, so each keeps a body of its own"
    );
}
