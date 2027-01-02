//! Scheduler producer for the World-owned `ExecutableFacts(E)` direct fact.

use super::super::body::{DirectCallee, LoweredTail};
use super::super::callsite_dispatch::{CallRoute, call_route};
use super::super::drive::emit_job_diagnostic;
use super::super::drive::{FactKey, JobEffects, settled_uses};
use super::super::executable_facts::ExecutableFacts;
use super::super::executable_facts::{
    field_filling_inputs, project_executable_facts, settled_callsites, settled_return,
};
use super::super::identity::ExecutableKey;
use super::super::world::World;
use super::artifact::incomplete_semantic_plan;
use crate::diag::{Diagnostic, codes};
use crate::source::Span;
use fz_engine::FatalError;

pub(super) fn derive_executable_facts_gates(world: &World, executable: &ExecutableKey) -> Vec<FactKey> {
    let activation = &executable.activation;
    // An analysis nothing claims has let go of its callees, so it names
    // activations that are gone. The claim comes first and brings them back.
    let claim = world
        .awaits_its_seed(activation)
        .then(|| FactKey::Activation(activation.clone()));
    let analyzed = FactKey::ActivationAnalyzed(activation.clone());
    let analyzed = (!world.fact_is_settled(&analyzed)).then_some(analyzed);
    claim.into_iter().chain(analyzed).collect()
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
    let field_inputs = field_filling_inputs(world, activation, &analysis.callsites, &callsites);
    let unsettled: Vec<_> = field_inputs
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
    prerequisites.extend(field_inputs);

    let facts = project_executable_facts(world, tel, executable, analysis, concluded_return, callsites);
    refuse_calls_reaching_nothing(world, tel, executable, &facts)?;
    let fact = FactKey::ExecutableFacts(executable.clone());
    let changed = world.define_executable_facts(executable.clone(), facts);
    Ok(JobEffects {
        reads: settled_uses(prerequisites),
        outputs: vec![fact.clone()],
        changed: changed.then_some(fact).into_iter().collect(),
        ..JobEffects::default()
    })
}

/// Refuses a program that reaches a direct call with nowhere to go. The call
/// is reached, so control arrives there and has no function to enter: a fault
/// proven here, before any layout is derived for the executable.
pub(super) fn refuse_calls_reaching_nothing(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
) -> Result<(), FatalError> {
    for entry in facts.pruned_body().entries.values() {
        let LoweredTail::DirectCall { callsite, callee, .. } = &entry.tail else {
            continue;
        };
        let routes_nowhere = match facts.callsites().get(callsite) {
            None => true,
            Some(summary) => matches!(call_route(world.types_mut(), summary), Ok(CallRoute::None)),
        };
        if !routes_nowhere {
            continue;
        }
        return Err(match callee {
            DirectCallee::Function(callee) => call_reaches_no_target(world, tel, *callee),
            DirectCallee::ModuleValue { .. } => incomplete_semantic_plan(
                tel,
                executable.activation.root,
                "a call on a module value settled no function to call",
            ),
        });
    }
    Ok(())
}

/// A direct call whose callsite settled on no reachable target.
///
/// A protocol call whose receiver no implementation takes is not this: it is a
/// callsite that raises `Protocol.UndefinedError`. What reaches here is a call
/// whose receiver an implementation takes but that implementation does not
/// define the callback.
fn call_reaches_no_target(
    world: &World,
    tel: &impl crate::telemetry::Telemetry,
    callee: super::super::identity::FunctionId,
) -> FatalError {
    // The callee's REFERENCE, not its definition: a protocol function is
    // declared without a body, so it never reaches `Defined` and asking for its
    // definition panics -- which is how the first attempt at this diagnostic
    // traded one crash for another.
    let callee = world.function_ref(callee);
    let qualified = world.module_name(callee.module).map_or_else(
        || callee.display_name(),
        |module| format!("{module}.{}", callee.display_name()),
    );
    let diagnostic = Diagnostic::error(
        codes::ARTIFACT_INCOMPLETE_SEMANTIC_PLAN,
        format!(
            "`{qualified}/{}` has no implementation for the value it is called with; \
             the implementations that take its receiver do not define it",
            callee.arity
        ),
        Span::DUMMY,
    );
    emit_job_diagnostic(tel, diagnostic)
}
