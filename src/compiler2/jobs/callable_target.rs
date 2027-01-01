use super::super::call_arms::{CalleeBody, callee_bodies};
use super::super::drive::{FactKey, Job, JobEffects, current_uses, settled_uses};
use super::super::identity::{ExecutableKey, ExecutableNeed, FunctionId, RootId};
use super::super::semantic::{CallableConstructionTarget, CallableConstructionTargetsKey, CallableSurface};
use super::super::types::Ty;
use super::super::world::World;
use fz_engine::FatalError;

pub(super) fn derive(world: &mut World, key: &CallableConstructionTargetsKey) -> Result<JobEffects, FatalError> {
    let owner_fact = FactKey::ExecutableFacts(key.owner.clone());
    if !world.fact_is_settled(&owner_fact) {
        let job = Job::DeriveCallableConstructionTargets(key.clone());
        if world.work_graph.has_run(&job) && !world.has_fact(&owner_fact) {
            return Ok(JobEffects::default());
        }
        return Ok(JobEffects {
            waits: settled_uses([owner_fact]),
            ..JobEffects::default()
        });
    }

    let facts = world
        .executable_facts(&key.owner)
        .expect("settled executable facts should have a value");
    let Some(producer) = facts.callable_origin(key.value).cloned() else {
        return Ok(JobEffects {
            reads: current_uses([owner_fact]),
            ..JobEffects::default()
        });
    };
    let facts = world
        .executable_facts(&key.owner)
        .expect("settled executable facts should have a value");
    let Some(capture_types) = producer
        .captures
        .iter()
        .map(|capture| facts.analysis().value_types.get(capture).copied())
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(JobEffects {
            reads: current_uses([owner_fact]),
            ..JobEffects::default()
        });
    };
    let root = key.owner.activation.root;
    let function = producer.function;
    let arity = world.function_arity(function);
    let rows = key
        .surfaces
        .iter()
        .map(|surface| {
            assert_eq!(
                surface.inputs.len(),
                arity,
                "a construction target is requested only for a surface of the lambda's own arity: {key:?}"
            );
            [&capture_types[..], &surface.inputs].concat()
        })
        .collect::<Vec<_>>();
    let mut prerequisites = vec![owner_fact];
    require_keying_facts(world, root, function, &rows, &mut prerequisites);
    if let Some(waiting) = wait_for_unsettled(world, &prerequisites) {
        return Ok(waiting);
    }
    let rows = rows.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let bodies = callee_bodies(world, &rows, |world, row| world.activation_key(root, function, row));
    let joined = bodies
        .iter()
        .filter(|body| body.key.is_none())
        .map(|body| body.arm.inputs.clone())
        .collect::<Vec<_>>();
    require_keying_facts(world, root, function, &joined, &mut prerequisites);
    if let Some(waiting) = wait_for_unsettled(world, &prerequisites) {
        return Ok(waiting);
    }
    let targets = bodies
        .into_iter()
        .map(|CalleeBody { arm, key }| CallableConstructionTarget {
            resolution: ExecutableKey {
                activation: key.unwrap_or_else(|| world.activation_key(root, function, &arm.inputs)),
                need: ExecutableNeed::Value,
            },
            surface: CallableSurface::new(arm.inputs[capture_types.len()..].to_vec(), world.types_mut()),
        })
        .collect();
    let fact = FactKey::CallableConstructionTargets(key.clone());
    let changed = world.define_callable_construction_targets(key.clone(), targets);
    Ok(JobEffects {
        reads: current_uses(prerequisites),
        outputs: vec![fact.clone()],
        changed: changed.then_some(fact).into_iter().collect(),
        ..JobEffects::default()
    })
}

/// Adds the facts that key `function` at each of `rows` and are not yet named.
fn require_keying_facts(
    world: &mut World,
    root: RootId,
    function: FunctionId,
    rows: &[Vec<Ty>],
    facts: &mut Vec<FactKey>,
) {
    for row in rows {
        for fact in world
            .activation_key_prerequisites(root, function, row)
            .into_iter()
            .flatten()
        {
            if !facts.contains(&fact) {
                facts.push(fact);
            }
        }
    }
}

fn wait_for_unsettled(world: &World, facts: &[FactKey]) -> Option<JobEffects> {
    let (settled, waits): (Vec<_>, Vec<_>) = facts.iter().cloned().partition(|fact| world.fact_is_settled(fact));
    (!waits.is_empty()).then(|| JobEffects {
        reads: current_uses(settled),
        waits: settled_uses(waits),
        ..JobEffects::default()
    })
}

#[cfg(test)]
#[path = "callable_target_test.rs"]
mod callable_target_test;
