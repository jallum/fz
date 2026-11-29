use super::*;

fn signal(kind: fn(MonitorRef) -> SignalKind, reference: MonitorRef, from: PidId) -> Signal {
    Signal {
        kind: kind(reference),
        from,
    }
}

/// Intent: a monitor signal makes its sender a watcher, and watchers come out
/// in the order their signals arrived.
#[test]
fn monitor_signals_make_watchers_in_arrival_order() {
    let mut relations = Relations::default();
    relations.apply(signal(SignalKind::Monitor, 7, 3));
    relations.apply(signal(SignalKind::Monitor, 8, 2));

    assert_eq!(relations.drain_watchers().collect::<Vec<_>>(), [(7, 3), (8, 2)]);
    assert_eq!(relations.drain_watchers().count(), 0, "draining forgets the watchers");
}

/// Intent: a demonitor signal removes only the monitor it names; one for a
/// reference nothing watches under changes nothing.
#[test]
fn a_demonitor_signal_removes_only_the_monitor_it_names() {
    let mut relations = Relations::default();
    relations.apply(signal(SignalKind::Monitor, 7, 3));
    relations.apply(signal(SignalKind::Monitor, 8, 3));

    relations.apply(signal(SignalKind::Demonitor, 7, 3));
    relations.apply(signal(SignalKind::Demonitor, 99, 3));

    assert_eq!(relations.drain_watchers().collect::<Vec<_>>(), [(8, 3)]);
}

/// Intent: a monitor this process holds is released once, and answers the
/// process it watched; a down signal from that process releases it too.
#[test]
fn a_held_monitor_is_released_once_by_demonitor_or_by_the_down_that_ends_it() {
    let mut relations = Relations::default();
    relations.hold(1, 10);
    relations.hold(2, 20);
    relations.hold(3, 30);

    assert_eq!(relations.release(2), Some(20));
    assert_eq!(relations.release(2), None, "a monitor is released once");
    relations.apply(signal(SignalKind::Down, 1, 10));
    assert_eq!(relations.release(1), None, "the down signal released it");

    assert_eq!(relations.drain_holds().collect::<Vec<_>>(), [(3, 30)]);
}

/// Intent: a link is recorded once, by a link signal or by its owner, and
/// forgotten by an unlink signal or by its owner; the links come out in the
/// order they were made.
#[test]
fn a_link_is_recorded_once_and_forgotten_by_an_unlink() {
    let mut relations = Relations::default();
    let link = |from| Signal {
        kind: SignalKind::Link,
        from,
    };
    relations.apply(link(3));
    relations.apply(link(3));
    assert!(relations.link(5));
    assert!(!relations.link(5), "linking again changes nothing");
    assert!(relations.is_linked(3));

    relations.apply(Signal {
        kind: SignalKind::Unlink,
        from: 3,
    });
    assert!(!relations.unlink(3), "there is nothing left to forget");
    assert!(relations.link(9));

    assert_eq!(relations.drain_links().collect::<Vec<_>>(), [5, 9]);
}
