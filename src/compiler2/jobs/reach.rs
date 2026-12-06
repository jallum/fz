//! Scheduler producers for the reach facts: `StaticReach(f)` and
//! `ExecutableReach(seed)`.
//!
//! A static reach collects the callees of one function. Typed reach indexes a
//! seed’s whole graph so every transport query within it shares those reads.
//! Both producers wait on missing edges and reopen when a read changes.

use crate::fast_hash::{HashSet, IndexSet};
use std::collections::BTreeSet;
use std::rc::Rc;

use super::super::drive::{AnswerUse, FactKey, Job, JobEffects, UseCollector};
use super::super::identity::FunctionId;
use super::super::reach::{CallEdges, ExecutableGraph, ReachSeed, executable_calls};
use super::super::world::World;
use fz_engine::{FactUse, FatalError, SemanticOrd};

/// A walk that met facts not yet answered stops with what it read and what it
/// waits on; it runs again when one of them arrives.
fn waiting_on(uses: UseCollector) -> JobEffects {
    let (reads, waits) = uses.into_reads_waits();
    JobEffects {
        reads,
        waits: waits.into_iter().collect(),
        ..JobEffects::default()
    }
}

/// The facts `derive_static_reach` cannot start without: the function's own
/// edges. Every other edge list it needs is a read or wait the walk finds.
pub(super) fn derive_static_reach_gates(world: &World, function: FunctionId) -> Vec<FactKey> {
    let edges = FactKey::StaticCallees(function);
    if world.has_fact(&edges) {
        Vec::new()
    } else {
        vec![edges]
    }
}

/// Derives every function reachable from `function` over one or more static
/// call edges, by walking the `StaticCallees` fact of each function met.
pub(super) fn derive_static_reach(world: &mut World, function: FunctionId) -> Result<JobEffects, FatalError> {
    let mut uses = UseCollector::new(Job::DeriveStaticReach(function));
    let mut reach = BTreeSet::new();
    let mut walked = HashSet::from_iter([function]);
    let mut frontier = vec![function];
    while let Some(node) = frontier.pop() {
        if node != function {
            let summary = FactKey::StaticReach(node);
            if world.fact_is_settled(&summary)
                && let Some(callees) = world.static_reach(node)
                && !callees.contains(&function)
            {
                // A settled closure that cannot return here contains no
                // member of this function's cycle. Its producer owns the
                // subscriptions below it.
                uses.record_read(FactUse::settled(summary));
                reach.extend(callees.iter().copied());
                continue;
            }
        }
        if matches!(uses.answer(world, FactKey::StaticCallees(node)), AnswerUse::Wait(_)) {
            continue;
        }
        for &callee in world.static_callees(node) {
            reach.insert(callee);
            if walked.insert(callee) {
                frontier.push(callee);
            }
        }
    }
    if uses.has_waits() {
        return Ok(waiting_on(uses));
    }
    let fact = FactKey::StaticReach(function);
    let family = FactKey::StackFamily(function);
    let reach = Rc::new(reach);
    let changed = world.define_static_reach(function, Rc::clone(&reach));
    let family_changed = super::super::source_equations::define_stack_family(world, function, &reach, &mut uses);
    let (reads, _) = uses.into_reads_waits();
    Ok(JobEffects {
        reads,
        outputs: vec![fact.clone(), family.clone()],
        changed: changed
            .then_some(fact)
            .into_iter()
            .chain(family_changed.then_some(family))
            .collect(),
        ..JobEffects::default()
    })
}

/// The facts `derive_executable_reach` cannot start without: the executable's
/// own facts, which hold its call-site targets.
pub(super) fn derive_executable_reach_gates(world: &mut World, seed: &ReachSeed) -> Vec<FactKey> {
    let missing = seed
        .keying_facts(world)
        .into_iter()
        .flatten()
        .filter(|fact| !world.fact_is_settled(fact))
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        return missing;
    }
    let facts = FactKey::ExecutableFacts(seed.executable(world));
    if world.fact_is_settled(&facts) {
        Vec::new()
    } else {
        vec![facts]
    }
}

/// Indexes typed call edges and callable members from settled facts.
/// A constructed executable joins the inventory without creating a call.
pub(super) fn derive_executable_reach(world: &mut World, seed: &ReachSeed) -> Result<JobEffects, FatalError> {
    let mut uses = UseCollector::new(Job::DeriveExecutableReach(seed.clone()));
    for fact in seed.keying_facts(world).into_iter().flatten() {
        read_settled(world, &mut uses, fact);
    }
    if uses.has_waits() {
        return Ok(waiting_on(uses));
    }
    let executable = seed.executable(world);
    let mut nodes = IndexSet::from_iter([executable]);
    let mut edges = Vec::new();
    let mut index = 0;
    while let Some(node) = nodes.get_index(index) {
        index += 1;
        if !read_settled(world, &mut uses, FactKey::ExecutableFacts(node.clone())) {
            continue;
        }
        let calls = executable_calls(world, node);
        let facts = world.executable_facts(node).expect("settled executable facts");
        if !facts.callable_origins.is_empty() {
            if !read_settled(world, &mut uses, FactKey::RuntimeDemand(node.clone())) {
                continue;
            }
            let runtime = world.runtime_demand(node).expect("settled callable resolutions");
            let mut members = runtime
                .callable_flows
                .values()
                .flat_map(|flow| &flow.resolutions)
                .collect::<Vec<_>>();
            members.sort_by(|a, b| a.semantic_cmp(b, world.types()));
            nodes.extend(members.into_iter().cloned());
        }
        let direct = calls.partition_point(|(_, direct)| *direct);
        let targets = calls
            .into_iter()
            .map(|(callee, _)| nodes.insert_full(callee).0)
            .collect();
        edges.push(CallEdges { targets, direct });
    }
    if uses.has_waits() {
        return Ok(waiting_on(uses));
    }
    let (reads, _) = uses.into_reads_waits();
    let fact = FactKey::ExecutableReach(seed.clone());
    let changed = world.define_executable_reach(seed.clone(), Rc::new(ExecutableGraph::new(nodes, edges)));
    Ok(JobEffects {
        reads,
        outputs: vec![fact.clone()],
        changed: changed.then_some(fact).into_iter().collect(),
        ..JobEffects::default()
    })
}

fn read_settled(world: &World, uses: &mut UseCollector, fact: FactKey) -> bool {
    let settled = world.fact_is_settled(&fact);
    if settled {
        uses.record_read(FactUse::settled(fact));
    } else {
        uses.record_wait(FactUse::settled(fact));
    }
    settled
}

#[cfg(test)]
mod tests {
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

        let inner_facts = derive_static_reach(&mut world, inner).unwrap();
        world.complete_job(Job::DeriveStaticReach(inner), inner_facts);
        assert!(world.fact_is_settled(&FactKey::StaticReach(inner)));

        let outer_facts = derive_static_reach(&mut world, outer).unwrap();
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
        let effects = derive_static_reach(&mut world, inner).unwrap();
        world.complete_job(Job::DeriveStaticReach(inner), effects);
        let effects = derive_static_reach(&mut world, outer).unwrap();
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
}
