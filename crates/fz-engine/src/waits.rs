use crate::facts::FactUse;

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

impl<J: Clone> Answerer<&J> {
    pub fn cloned(self) -> Answerer<J> {
        match self {
            Self::Job(job) => Answerer::Job(job.clone()),
            Self::External => Answerer::External,
            Self::Nobody => Answerer::Nobody,
        }
    }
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

/// The waits that stopped one run, each with who will answer it, in the order
/// the run recorded them.
///
/// A wait names its answerer, so the wait graph (which job waits on which) is
/// stored with the waits and never re-derived from a fact. A wait with no
/// answering job blocks the run like any other and has no edge. Waits are only
/// ever walked, never looked up by fact, so the store is the order they were
/// recorded in and nothing indexes it.
#[derive(Debug, Clone)]
pub struct StandingWaits<F, J> {
    waits: Vec<(FactUse<F>, Answerer<J>)>,
    pub(crate) last_unmet: Option<usize>,
}

impl<F, J> Default for StandingWaits<F, J> {
    fn default() -> Self {
        Self {
            waits: Vec::new(),
            last_unmet: Some(0),
        }
    }
}

impl<F, J> StandingWaits<F, J> {
    pub fn is_empty(&self) -> bool {
        self.waits.is_empty()
    }

    pub fn uses(&self) -> impl Iterator<Item = &FactUse<F>> {
        self.waits.iter().map(|(usage, _)| usage)
    }

    /// Start with the last obstacle. Wrap around before declaring readiness:
    /// previously satisfied waits can have been withdrawn in the meantime.
    pub(crate) fn find_unmet(&self, satisfied: impl Fn(&FactUse<F>, Answerer<&J>) -> bool) -> Option<usize> {
        let start = self.last_unmet.unwrap_or(0);
        let (prefix, suffix) = self.waits.split_at(start);
        suffix
            .iter()
            .position(|(wait, answerer)| !satisfied(wait, answerer.as_ref()))
            .map(|at| start + at)
            .or_else(|| {
                prefix
                    .iter()
                    .position(|(wait, answerer)| !satisfied(wait, answerer.as_ref()))
            })
    }

    /// Each wait with who answers it.
    pub fn iter(&self) -> impl Iterator<Item = (&FactUse<F>, Answerer<&J>)> {
        self.waits.iter().map(|(usage, answerer)| (usage, answerer.as_ref()))
    }

    /// The jobs these waits stand on: the out-edges of the waiting job.
    pub fn producers(&self) -> impl Iterator<Item = &J> {
        self.waits.iter().filter_map(|(_, answerer)| answerer.job())
    }
}

/// The recorder names each fact once: a repeated wait would be a second edge
/// to the same producer for the same fact.
impl<F: Eq, J> FromIterator<(FactUse<F>, Answerer<J>)> for StandingWaits<F, J> {
    fn from_iter<I: IntoIterator<Item = (FactUse<F>, Answerer<J>)>>(pairs: I) -> Self {
        let waits: Vec<_> = pairs.into_iter().collect();
        debug_assert!(
            waits
                .iter()
                .enumerate()
                .all(|(at, (usage, _))| waits[..at].iter().all(|(earlier, _)| earlier != usage)),
            "a wait is recorded once"
        );
        Self {
            waits,
            last_unmet: Some(0),
        }
    }
}

#[cfg(test)]
#[path = "waits_test.rs"]
mod waits_test;
