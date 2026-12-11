use crate::compiler2::{FactKey, World};

/// The facts a conclusion was drawn from, each with the revision it had when read
/// and whatever `With` the reader noted about it at that moment.
pub(super) struct RecordedReads<With = ()>(Vec<(FactKey, Option<u64>, With)>);

impl<With> Default for RecordedReads<With> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<With> RecordedReads<With> {
    pub(super) fn record(&mut self, world: &World, fact: FactKey, with: With) {
        let revision = world.fact_revision(&fact);
        self.0.push((fact, revision, with));
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Every fact still has the revision it had when read.
    pub(super) fn unchanged(&self, world: &World) -> bool {
        self.0
            .iter()
            .all(|(fact, revision, _)| world.fact_revision(fact) == *revision)
    }

    pub(super) fn facts(&self) -> impl Iterator<Item = &FactKey> {
        self.0.iter().map(|(fact, _, _)| fact)
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = (&FactKey, &With)> {
        self.0.iter().map(|(fact, _, with)| (fact, with))
    }

    /// The facts that did not exist yet when they were read.
    pub(super) fn absent(&self) -> impl Iterator<Item = &FactKey> {
        self.0
            .iter()
            .filter(|(_, revision, _)| revision.is_none())
            .map(|(fact, _, _)| fact)
    }
}
