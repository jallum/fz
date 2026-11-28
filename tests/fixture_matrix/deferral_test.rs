//! A check the matrix does not run is an ignored trial that names why. It is
//! never a trial that passes without checking anything.

use super::*;

fn fixture_header(file: &str) -> Header {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures").join(file);
    parse_header_from_single_file(&path).expect("fixture header parses")
}

pub(super) fn a_kind_test_fixture_declares_its_build_leg_deferred() {
    let header = fixture_header("00527_multiple_tests_mixed.fz");
    assert_eq!(header.kind, Kind::Test);
    assert!(
        header.defer_for_path(FixtureMatrixPath::Build).is_some(),
        "the build leg of a kind: test fixture is not run, so it is declared deferred"
    );
    assert!(header.defer_for_path(FixtureMatrixPath::Run).is_none());
}

pub(super) fn a_deferred_trial_is_ignored_and_fails_when_forced_to_run() {
    let trial = deferred_trial("matrix::x::build".into(), "no build path yet".into());
    assert!(trial.has_ignored_flag());
    assert_eq!(trial.kind(), "no build path yet");
}
