use crate::compiler2::{FactKey, World};

/// The facts a conclusion was drawn from, each with the revision it had when read.
#[derive(Default)]
pub(super) struct RecordedReads(Vec<(FactKey, Option<u64>)>);

impl RecordedReads {
    pub(super) fn record(&mut self, world: &World, fact: FactKey) {
        let revision = world.fact_revision(&fact);
        self.0.push((fact, revision));
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Every fact still has the revision it had when read.
    pub(super) fn unchanged(&self, world: &World) -> bool {
        self.0
            .iter()
            .all(|(fact, revision)| world.fact_revision(fact) == *revision)
    }

    pub(super) fn facts(&self) -> impl Iterator<Item = &FactKey> {
        self.0.iter().map(|(fact, _)| fact)
    }
}
