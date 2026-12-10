use super::*;
use crate::compiler2::ModuleId;

fn publish_edges(world: &mut World, function: FunctionId, callees: Vec<FunctionId>) {
    let fact = FactKey::StaticCallees(function);
    assert!(world.define_static_callees(function, callees));
    world.complete_job(
        Job::DeriveStaticCallees(function),
        JobEffects {
            outputs: vec![fact.clone()],
            changed: vec![fact],
            ..JobEffects::default()
        },
    );
}

#[test]
fn a_settled_callee_closure_owns_the_edges_below_it_until_a_back_edge_appears() {
    let mut world = World::new();
    let outer = world.reference_function(ModuleId::GLOBAL, "outer", 0);
    let inner = world.reference_function(ModuleId::GLOBAL, "inner", 0);
    let leaf = world.reference_function(ModuleId::GLOBAL, "leaf", 0);
    publish_edges(&mut world, outer, vec![inner]);
    publish_edges(&mut world, inner, vec![leaf]);
    publish_edges(&mut world, leaf, vec![]);

    let inner_facts = derive_static_reach(&mut world, &crate::telemetry::ConfiguredTelemetry::new(), inner).unwrap();
    world.complete_job(Job::DeriveStaticReach(inner), inner_facts);
    assert!(world.fact_is_settled(&FactKey::StaticReach(inner)));

    let outer_facts = derive_static_reach(&mut world, &crate::telemetry::ConfiguredTelemetry::new(), outer).unwrap();
    assert_eq!(
        world.static_reach(outer).unwrap().as_ref(),
        &BTreeSet::from([inner, leaf])
    );
    assert_eq!(
        outer_facts.reads,
        [
            FactUse::concluded(FactKey::StaticCallees(outer)),
            FactUse::settled(FactKey::StaticReach(inner)),
        ],
        "the parent depends on the closure, whose own reads already cover both descendant edges"
    );
    world.complete_job(Job::DeriveStaticReach(outer), outer_facts);

    publish_edges(&mut world, leaf, vec![outer]);
    let effects = derive_static_reach(&mut world, &crate::telemetry::ConfiguredTelemetry::new(), inner).unwrap();
    world.complete_job(Job::DeriveStaticReach(inner), effects);
    let effects = derive_static_reach(&mut world, &crate::telemetry::ConfiguredTelemetry::new(), outer).unwrap();
    assert_eq!(
        world.static_reach(outer).unwrap().as_ref(),
        &BTreeSet::from([outer, inner, leaf])
    );
    assert!(
        effects
            .reads
            .iter()
            .any(|fact| fact.fact() == &FactKey::StaticCallees(leaf)),
        "when the closure can return to the parent, derive the parent's own cycle from actual edges"
    );
}
