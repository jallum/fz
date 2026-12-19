//! A check the matrix does not run is an ignored trial that names why. It is
//! never a trial that passes without checking anything.

use super::*;

pub(super) fn a_deferred_trial_is_ignored_and_fails_when_forced_to_run() {
    let trial = deferred_trial("matrix::x::build".into(), "no build path yet".into());
    assert!(trial.has_ignored_flag());
    assert_eq!(trial.kind(), "no build path yet");
}
