use super::DependencyIndex;
use crate::facts::FactUse;
use crate::waits::{Answerer, StandingWaits};

type Index = DependencyIndex<u32, &'static str>;

fn waits(pairs: &[(&'static str, Answerer<u32>)]) -> StandingWaits<&'static str, u32> {
    pairs
        .iter()
        .map(|(fact, producer)| (FactUse::current(*fact), *producer))
        .collect()
}

/// Every job that names `producer` in its standing waits, read off `waits_for`.
fn dependents_by_scan(index: &Index, jobs: &[u32], producer: u32) -> Vec<u32> {
    jobs.iter()
        .copied()
        .filter(|job| index.waits_for(job).producers().any(|p| *p == producer))
        .collect()
}

/// The reverse map is the inverse of the standing waits after every
/// replacement, narrowing, widening and clearing of a job's waits.
#[test]
fn dependents_always_mirror_the_producers_of_the_standing_waits() {
    let jobs = [1_u32, 2, 3, 4];
    let mut index = Index::new();
    let steps: Vec<(u32, StandingWaits<&'static str, u32>)> = vec![
        (1, waits(&[("a", Answerer::Job(3)), ("b", Answerer::Job(4))])),
        (2, waits(&[("a", Answerer::Job(3))])),
        (
            1,
            waits(&[
                ("b", Answerer::Job(4)),
                ("c", Answerer::Nobody),
                ("x", Answerer::External),
            ]),
        ),
        (2, waits(&[])),
        (3, waits(&[("d", Answerer::Job(4)), ("e", Answerer::Job(1))])),
        (1, waits(&[("a", Answerer::Job(3)), ("a2", Answerer::Job(3))])),
        (3, waits(&[])),
    ];
    for (job, next) in steps {
        index.replace_waits(job, next);
        for producer in jobs {
            let mut stored = index.dependents_of(&producer).copied().collect::<Vec<_>>();
            stored.sort();
            assert_eq!(
                stored,
                dependents_by_scan(&index, &jobs, producer),
                "dependents of {producer} after job {job} replaced its waits"
            );
        }
    }
}
