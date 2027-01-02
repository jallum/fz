use super::*;
use std::cell::Cell;

const LIMIT: Duration = Duration::from_secs(15);

/// A runner that was busy or slow makes the wall clock run; it does not make
/// the compile's work grow. Only the time the thread ran counts toward the limit.
#[test]
fn waiting_is_not_spending_the_limit() {
    assert!(!reached(LIMIT, Duration::from_secs(20), || Duration::from_secs(3)));
    assert!(reached(LIMIT, Duration::from_secs(20), || LIMIT));
}

/// A thread cannot run for longer than the wall clock did, so a drive younger
/// than the limit is under it and its thread clock is not read.
#[test]
fn a_drive_younger_than_the_limit_does_not_read_its_thread_clock() {
    let reads = Cell::new(0);
    let young = reached(LIMIT, Duration::from_secs(14), || {
        reads.set(reads.get() + 1);
        Duration::MAX
    });
    assert!(!young);
    assert_eq!(reads.get(), 0);
}

/// The thread clock is the real one: it moves while this thread computes, and
/// a drive that has spent that much has reached a limit of that size.
#[test]
fn the_thread_clock_counts_the_work_the_thread_does() {
    let spend = DriveSpend::begin();
    assert!(!spend.reached(Duration::from_secs(3600)));
    while spend.cpu() < Duration::from_millis(2) {}
    assert!(spend.reached(Duration::from_millis(1)));
}
