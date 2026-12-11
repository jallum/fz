use super::{Cycle, ReceiverRows, Route, StackProofFailure, adapter::Adapted, reads::RecordedReads};
use crate::compiler2::drive::UseCollector;
use crate::compiler2::{ActivationKey, CallSiteKey, ControlEntryId, FactKey, LoweredBody, LoweredTail, World};
use crate::telemetry::{Telemetry, TelemetryExt as _};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

#[derive(Default)]
pub(super) struct Routes(RefCell<BTreeMap<ActivationKey, Reachable>>);

#[derive(Default)]
pub(crate) struct Reachable {
    reads: RecordedReads,
    links: BTreeSet<Route>,
    rows: Rc<ReceiverRows>,
    refusal: Option<StackProofFailure>,
}

impl Reachable {
    /// The direct calls followed from the route's root to each receiver.
    pub(crate) fn links(&self) -> &BTreeSet<Route> {
        &self.links
    }

    /// The solved stack rows each receiver takes along these links.
    pub(crate) fn rows(&self) -> &ReceiverRows {
        &self.rows
    }

    /// Why the solver declined these links, when it did. A declined route
    /// hands every receiver no rows.
    pub(crate) fn refusal(&self) -> Option<&StackProofFailure> {
        self.refusal.as_ref()
    }
}

impl Routes {
    pub(super) fn rows(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        uses: &mut UseCollector,
        root: &ActivationKey,
        native: &Adapted,
        cycle: &Cycle,
    ) -> Rc<ReceiverRows> {
        let mut roots = self.0.borrow_mut();
        let reach = roots.entry(root.clone()).or_default();
        if reach.reads.is_empty() || !reach.reads.unchanged(world) {
            let (reads, links) = reachable(world, root, cycle);
            if links != reach.links {
                (reach.rows, reach.refusal) = match native.solve_activated(world, tel, root, &links) {
                    Ok(rows) => (Rc::new(rows), None),
                    Err(failure) => (Rc::default(), Some(failure)),
                };
                reach.links = links;
                tel.raw_event3(&["fz", "compiler2", "stack_routes", "solved"], &*world, root, &*reach);
            }
            reach.reads = reads;
        }
        for fact in reach.reads.facts() {
            uses.read(fact.clone());
        }
        reach.rows.clone()
    }
}

fn reachable(world: &World, root: &ActivationKey, cycle: &Cycle) -> (RecordedReads, BTreeSet<Route>) {
    let mut reads = RecordedReads::default();
    let mut links = BTreeSet::new();
    let mut seen = BTreeSet::from([root.clone()]);
    let mut todo = vec![root.clone()];
    while let Some(source) = todo.pop() {
        let body = world.lowered_body(source.function);
        let LoweredBody::Clauses { entries, .. } = body.as_ref();
        for (index, entry) in entries.iter().enumerate() {
            if !cycle.follows(&entry.tail) {
                continue;
            }
            let LoweredTail::DirectCall { callsite, .. } = &entry.tail else {
                continue;
            };
            let site = CallSiteKey {
                activation: source.clone(),
                callsite: *callsite,
            };
            reads.record(world, FactKey::CallSiteTargets(site.clone()), ());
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
