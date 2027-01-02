//! A guard that is an `or` of `===` tests of one value against integers is
//! one dispatch question, whether the value is one of those integers, however
//! the guard is written. Fixture 02015 writes it out in full, through a
//! `defguardp` and as `in` a list; these tests read the entry plans it makes.

use super::Ty;
use super::drive_harness::{Drive, EntryDispatchCapture, latest_entry_dispatch};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{DispatchNode, Region};

const FIXTURE: u32 = 2015;

fn plans() -> impl Fn(&str) -> std::rc::Rc<PatternDispatchPlan<Ty>> {
    let drive = Drive::fixture(FIXTURE);
    let plans = EntryDispatchCapture::new();
    plans.install(drive.telemetry());
    let settled = drive.settle();
    move |name| latest_entry_dispatch(&plans, settled.function(name, 1))
}

/// The integer sets the plan's questions ask of a value.
fn integer_sets(plan: &PatternDispatchPlan<Ty>) -> Vec<Vec<i64>> {
    plan.graph
        .nodes
        .iter()
        .filter_map(|node| match node {
            DispatchNode::Test { predicate, .. } => match &predicate.region {
                Region::IntegerIn(values) => Some(values.values().to_vec()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn json_plain_bytes() -> Vec<i64> {
    (32..=126).filter(|byte| *byte != 34 && *byte != 92).collect()
}

#[test]
fn an_or_of_integer_equalities_is_one_question_however_it_is_written() {
    let plan = plans();
    for name in ["by_or", "by_defguard", "by_in"] {
        let plan = plan(name);
        assert!(
            plan.guards.is_empty(),
            "{name}/1 keeps no guard to run after its questions"
        );
        assert_eq!(
            integer_sets(&plan),
            [json_plain_bytes()],
            "{name}/1 asks its byte once, whether it is one of the 93"
        );
    }
}

#[test]
fn the_integers_of_one_question_may_lie_far_apart() {
    let plan = plans()("wide");
    assert_eq!(
        integer_sets(&plan),
        [vec![-5, 0, 63, 64, 127, 128, 1000, 1 << 40]],
        "wide/1 asks its value once"
    );
}

#[test]
fn an_or_that_also_compares_with_an_atom_is_no_integer_question() {
    let plan = plans()("mixed");
    assert!(
        integer_sets(&plan).is_empty(),
        "`x === 1 or x === :a or x === 2` admits an atom, which no integer question does"
    );
}
