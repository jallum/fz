//! Which entry owns each capture's transport layout.
//!
//! A body with N non-tail calls is cut into N resume entries, and each holds
//! every value still live after its call. An entry reached from exactly one
//! other entry receives those values from it, at the same type and layout, so
//! the entry where a value first appears is the one place that decides how the
//! value travels.

use super::super::body::{BodyTables, ControlEntryId, EntryCapture, LoweredEntry, LoweredTail, ValueId};
use super::body::child_entries;
use crate::compiler2::ValueSet;
use crate::fast_hash::HashMap;

#[derive(Default)]
struct Plan {
    reach: Reach,
    values: Vec<ValueId>,
    retained: Vec<ValueId>,
    finished: bool,
}

#[derive(Clone, Copy, Default)]
enum Reach {
    #[default]
    Nowhere,
    FromEntry(usize),
    FromSeveral,
}

impl Reach {
    fn note(&mut self, index: usize) {
        match *self {
            Self::Nowhere => *self = Self::FromEntry(index),
            Self::FromEntry(parent) if parent == index => {}
            _ => *self = Self::FromSeveral,
        }
    }
}

struct Liveness<'a> {
    entries: &'a [LoweredEntry],
    tables: &'a BodyTables,
    bounds: &'a HashMap<ControlEntryId, ValueSet>,
    count: usize,
    plans: Vec<Plan>,
    order: Vec<usize>,
}

impl Liveness<'_> {
    fn visit(&mut self, index: usize) {
        if self.plans[index].finished {
            return;
        }
        let entry = &self.entries[index];
        let id = ControlEntryId::from_u32(index as u32);
        let mut values = ValueSet::for_values(self.count);
        let mut retained = ValueSet::for_values(self.count);
        values.extend(self.tables.entry_uses_from(id, 0));
        retained.extend(self.tables.entry_retentions_from(id, 0));
        for child in child_entries(&entry.tail) {
            let child = child.as_u32() as usize;
            self.plans[child].reach.note(index);
            self.visit(child);
            values.extend(self.plans[child].values.iter().copied());
            retained.extend(self.plans[child].retained.iter().copied());
        }
        let plan = &mut self.plans[index];
        if let Some(bound) = self.bounds.get(&id) {
            plan.reach = Reach::FromSeveral;
            values.subtract(bound);
            retained.subtract(bound);
        }
        for value in entry
            .params
            .iter()
            .copied()
            .chain(entry.origin.input_value())
            .chain(self.tables.entry_defines(id))
        {
            values.unmark(value);
            retained.unmark(value);
        }
        values.extend(plan.values.iter().copied());
        retained.extend(plan.values.iter().copied());
        plan.values = values.iter().collect();
        plan.retained = retained.iter().collect();
        plan.finished = true;
        self.order.push(index);
    }
}

pub(super) fn install(
    entries: &mut [LoweredEntry],
    tables: &BodyTables,
    bounds: &HashMap<ControlEntryId, ValueSet>,
    count: usize,
    seeds: impl IntoIterator<Item = (ControlEntryId, Vec<ValueId>)>,
) {
    let mut walk = Liveness {
        entries,
        tables,
        bounds,
        count,
        plans: (0..entries.len()).map(|_| Plan::default()).collect(),
        order: Vec::with_capacity(entries.len()),
    };
    for (id, values) in seeds {
        walk.plans[id.as_u32() as usize].values = values;
    }
    for index in 0..entries.len() {
        walk.visit(index);
    }
    let Liveness { mut plans, order, .. } = walk;
    share_receive_retentions(entries, &mut plans);
    // A successor finishes liveness before every predecessor, even when a
    // newly appended continuation has a higher index than its parent.
    for index in order.into_iter().rev() {
        let plan = std::mem::take(&mut plans[index]);
        let inherited = match plan.reach {
            Reach::FromEntry(parent) => entries[parent].captures.as_slice(),
            _ => &[],
        };
        let id = ControlEntryId::from_u32(index as u32);
        entries[index].captures = EntryCapture::resolve(id, &plan.values, inherited);
        entries[index].physical_captures = plan
            .retained
            .iter()
            .copied()
            .filter(|v| !plan.values.contains(v))
            .collect();
    }
}

fn share_receive_retentions(entries: &[LoweredEntry], plans: &mut [Plan]) {
    for entry in entries.iter() {
        let LoweredTail::Receive(receive) = &entry.tail else {
            continue;
        };
        let targets = receive
            .outcomes
            .iter()
            .map(|edge| edge.target)
            .chain(receive.after.iter().map(|after| after.entry));
        let mut shared = targets
            .clone()
            .flat_map(|target| plans[target.as_u32() as usize].retained.iter().copied())
            .collect::<Vec<_>>();
        shared.sort_unstable_by_key(|value| value.as_u32());
        shared.dedup();
        for target in targets {
            plans[target.as_u32() as usize].retained = shared.clone();
        }
    }
}

#[cfg(test)]
#[path = "capture_owners_test.rs"]
mod capture_owners_test;
