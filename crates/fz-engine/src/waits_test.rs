use super::{Answerer, StandingWaits};
use crate::facts::FactUse;

/// Waits are walked in the order the run recorded them, so a wait set built
/// from a sequence answers every reader in that sequence, not in hash order.
#[test]
fn waits_keep_the_order_they_were_recorded_in() {
    let recorded = [
        ("zebra", Answerer::Job(7_u32)),
        ("apple", Answerer::External),
        ("mango", Answerer::Job(3)),
        ("kiwi", Answerer::Nobody),
        ("banana", Answerer::Job(5)),
    ];
    let waits: StandingWaits<&str, u32> = recorded
        .iter()
        .map(|(fact, answerer)| (FactUse::current(*fact), *answerer))
        .collect();

    let facts: Vec<_> = recorded.iter().map(|(fact, _)| FactUse::current(*fact)).collect();
    assert_eq!(
        waits.uses().cloned().collect::<Vec<_>>(),
        facts,
        "uses follow the recorded order"
    );
    assert_eq!(
        waits.iter().map(|(usage, _)| usage.clone()).collect::<Vec<_>>(),
        facts,
        "iter follows the recorded order"
    );
    assert_eq!(
        waits.iter().map(|(_, answerer)| answerer).collect::<Vec<_>>(),
        vec![
            Answerer::Job(&7),
            Answerer::External,
            Answerer::Job(&3),
            Answerer::Nobody,
            Answerer::Job(&5)
        ],
        "each wait keeps its own answerer"
    );
    assert_eq!(
        waits.producers().copied().collect::<Vec<_>>(),
        vec![7, 3, 5],
        "producers are the answering jobs, in recorded order"
    );
}

/// A wait recorded twice would be two edges for one fact: building such a set
/// is loud in debug builds.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a wait is recorded once")]
fn a_wait_recorded_twice_fails_loudly() {
    let _: StandingWaits<&str, u32> = [
        (FactUse::current("a"), Answerer::External),
        (FactUse::current("a"), Answerer::External),
    ]
    .into_iter()
    .collect();
}
