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

/// The blocked set follows each job's latest completion: waits standing put a
/// job in it, an empty wait set takes it out.
#[test]
fn the_blocked_set_follows_the_standing_waits() {
    let mut deps = Index::new();
    deps.replace_waits(3, waits(&[("foo", Answerer::External)]));
    deps.replace_waits(4, StandingWaits::default());
    assert_eq!(deps.blocked_jobs().copied().collect::<Vec<_>>(), vec![3]);
    assert!(deps.is_waited(&3));
    deps.replace_waits(3, StandingWaits::default());
    assert_eq!(deps.blocked_jobs().count(), 0);
    assert!(!deps.is_waited(&3));
}
