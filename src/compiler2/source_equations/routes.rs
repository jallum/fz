use super::{Cycle, ReceiverRows, Route, adapter::Adapted};
use crate::compiler2::body::{ControlDestination, DirectCallee};
use crate::compiler2::drive::UseCollector;
use crate::compiler2::{ActivationKey, CallSiteKey, ControlEntryId, FactKey, LoweredBody, LoweredTail, World};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

#[derive(Default)]
pub(super) struct Routes(RefCell<BTreeMap<ActivationKey, Reachable>>);

#[derive(Default)]
struct Reachable {
    reads: Vec<(FactKey, Option<u64>)>,
    links: BTreeSet<Route>,
    rows: Rc<ReceiverRows>,
}

impl Routes {
    pub(super) fn rows(
        &self,
        world: &mut World,
        uses: &mut UseCollector,
        root: &ActivationKey,
        native: &Adapted,
        cycle: &Cycle,
    ) -> Rc<ReceiverRows> {
        let mut roots = self.0.borrow_mut();
        let reach = roots.entry(root.clone()).or_default();
        if reach.reads.is_empty() || reach.reads.iter().any(|(fact, rev)| world.fact_revision(fact) != *rev) {
            let (reads, links) = reachable(world, root, cycle);
            if links != reach.links {
                reach.rows = Rc::new(native.solve_activated(world, root, &links).unwrap_or_default());
                reach.links = links;
            }
            reach.reads = reads;
        }
        for (fact, _) in &reach.reads {
            uses.read(fact.clone());
        }
        reach.rows.clone()
    }
}

fn reachable(world: &World, root: &ActivationKey, cycle: &Cycle) -> (Vec<(FactKey, Option<u64>)>, BTreeSet<Route>) {
    let mut reads = Vec::new();
    let mut links = BTreeSet::new();
    let mut seen = BTreeSet::from([root.clone()]);
    let mut todo = vec![root.clone()];
    while let Some(source) = todo.pop() {
        let body = world.lowered_body(source.function);
        let LoweredBody::Clauses { entries, .. } = body.as_ref();
        for (index, entry) in entries.iter().enumerate() {
            let LoweredTail::DirectCall {
                callsite,
                callee: DirectCallee::Function(f),
                dest: ControlDestination::Return,
                ..
            } = &entry.tail
            else {
                continue;
            };
            if !cycle.positions.contains_key(f) {
                continue;
            }
            let site = CallSiteKey {
                activation: source.clone(),
                callsite: *callsite,
            };
            let fact = FactKey::CallSiteTargets(site.clone());
            reads.push((fact.clone(), world.fact_revision(&fact)));
            let Some(targets) = world.callsite_targets(&site) else {
                continue;
            };
            let mut named = targets.targets.iter().filter_map(|t| t.activation.as_ref());
            let Some(to) = named.next() else { continue };
            if named.any(|other| other != to) {
                continue;
            }
            links.insert((source.clone(), ControlEntryId::from_u32(index as u32), to.clone()));
            if seen.insert(to.clone()) {
                todo.push(to.clone());
            }
        }
    }
    (reads, links)
}

#[cfg(test)]
#[path = "routes_test.rs"]
mod routes_test;
