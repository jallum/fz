//! Scheduler producer for the World-owned `ExecutableFacts(E)` direct fact.

use super::super::drive::{FactKey, JobEffects, settled_uses};
use super::super::executable_facts::{
    field_filling_reaches, out_of_cycle_callee_facts, project_executable_facts, settled_callsites, settled_return,
};
use super::super::identity::ExecutableKey;
use super::super::world::World;
use fz_engine::FatalError;

pub(super) fn derive_executable_facts_gates(world: &World, executable: &ExecutableKey) -> Vec<FactKey> {
    let analyzed = FactKey::ActivationAnalyzed(executable.activation.clone());
    if world.fact_is_settled(&analyzed) {
        Vec::new()
    } else {
        vec![analyzed]
    }
}

pub(super) fn derive_executable_facts(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    executable: &ExecutableKey,
) -> Result<JobEffects, FatalError> {
    let activation = &executable.activation;
    let gates = derive_executable_facts_gates(world, executable);
    if let Some(gate) = gates.into_iter().next() {
        return Ok(JobEffects {
            waits: settled_uses([gate]),
            ..JobEffects::default()
        });
    }

    let analysis = world
        .activation_analysis(activation)
        .expect("settled activation analysis fact should have analysis")
        .clone();
    let analyzed = FactKey::ActivationAnalyzed(activation.clone());
    let mut prerequisites = vec![
        analyzed,
        FactKey::ReturnType(activation.clone()),
        FactKey::EntryDispatch(activation.function),
    ];
    if !world.function_body_shape(activation.function).is_extern() {
        // An extern has no lowered body; its wire ABI comes from its
        // contract, which the activation analysis this job already waited
        // on has settled.
        prerequisites.push(FactKey::LoweredBody(activation.function));
    }
    let waits = prerequisites
        .iter()
        .filter(|fact| !world.fact_is_settled(fact))
        .cloned()
        .collect::<Vec<_>>();
    if !waits.is_empty() {
        return Ok(JobEffects {
            reads: settled_uses([prerequisites[0].clone()]),
            waits: settled_uses(waits),
            ..JobEffects::default()
        });
    }

    let concluded_return = settled_return(world, tel, activation)?;
    let callsites = settled_callsites(world, tel, activation, &analysis)?;
    let reaches = field_filling_reaches(world, executable, &callsites);
    let unsettled: Vec<_> = reaches
        .iter()
        .filter(|fact| !world.fact_is_settled(fact))
        .cloned()
        .collect();
    if !unsettled.is_empty() {
        return Ok(JobEffects {
            reads: settled_uses(prerequisites),
            waits: settled_uses(unsettled),
            ..JobEffects::default()
        });
    }
    prerequisites.extend(reaches);
    let callee_facts = out_of_cycle_callee_facts(world, executable, &callsites);
    let unsettled: Vec<_> = callee_facts
        .iter()
        .filter(|fact| !world.fact_is_settled(fact))
        .cloned()
        .collect();
    if !unsettled.is_empty() {
        return Ok(JobEffects {
            reads: settled_uses(prerequisites),
            waits: settled_uses(unsettled),
            ..JobEffects::default()
        });
    }
    prerequisites.extend(callee_facts);

    let facts = project_executable_facts(world, tel, executable, analysis, concluded_return, callsites);
    let fact = FactKey::ExecutableFacts(executable.clone());
    let changed = world.define_executable_facts(executable.clone(), facts);
    Ok(JobEffects {
        reads: settled_uses(prerequisites),
        outputs: vec![fact.clone()],
        changed: changed.then_some(fact).into_iter().collect(),
        ..JobEffects::default()
    })
}
