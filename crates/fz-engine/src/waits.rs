use std::hash::Hash;

use crate::facts::FactUse;
use crate::fast_hash::HashMap;

/// Who will answer a wait.
///
/// The client names the answerer when it records the wait, so whether a wait
/// can ever be answered is stored with it and never re-derived from a fact.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Answerer<J> {
    /// One job produces the fact; the wait is an edge of the wait graph.
    Job(J),
    /// An owner outside the jobs publishes the fact, and may still do so.
    External,
    /// Nothing will publish the fact: it has no single answering job and no
    /// external owner.
    Nobody,
}

impl<J> Answerer<J> {
    pub fn as_ref(&self) -> Answerer<&J> {
        match self {
            Self::Job(job) => Answerer::Job(job),
            Self::External => Answerer::External,
            Self::Nobody => Answerer::Nobody,
        }
    }

    /// The answering job, when the wait is an edge of the wait graph.
    pub fn job(&self) -> Option<&J> {
        match self {
            Self::Job(job) => Some(job),
            Self::External | Self::Nobody => None,
        }
    }
}

/// The waits that stopped one run, each with who will answer it.
///
/// A wait names its answerer, so the wait graph (which job waits on which) is
/// stored with the waits and never re-derived from a fact. A wait with no
/// answering job blocks the run like any other and has no edge.
#[derive(Debug, Clone)]
pub struct StandingWaits<F, J> {
    answerers: HashMap<FactUse<F>, Answerer<J>>,
}

impl<F, J> Default for StandingWaits<F, J> {
    fn default() -> Self {
        Self {
            answerers: HashMap::default(),
        }
    }
}

impl<F: Eq + Hash, J> StandingWaits<F, J> {
    pub fn is_empty(&self) -> bool {
        self.answerers.is_empty()
    }

    pub fn uses(&self) -> impl Iterator<Item = &FactUse<F>> {
        self.answerers.keys()
    }

    /// Each wait with who answers it.
    pub fn iter(&self) -> impl Iterator<Item = (&FactUse<F>, Answerer<&J>)> {
        self.answerers
            .iter()
            .map(|(usage, answerer)| (usage, answerer.as_ref()))
    }

    /// The jobs these waits stand on: the out-edges of the waiting job.
    pub fn producers(&self) -> impl Iterator<Item = &J> {
        self.answerers.values().filter_map(Answerer::job)
    }
}

impl<F: Eq + Hash, J> FromIterator<(FactUse<F>, Answerer<J>)> for StandingWaits<F, J> {
    fn from_iter<I: IntoIterator<Item = (FactUse<F>, Answerer<J>)>>(pairs: I) -> Self {
        Self {
            answerers: pairs.into_iter().collect(),
        }
    }
}
