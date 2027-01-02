//! A map-key question passes exactly the maps that hold its key, so the types
//! decide it where they prove the key held or absent, and leave it to the run
//! time otherwise. Each test reads the decisions from the
//! `fz.compiler2.semantic.dispatch_reached` event: for every key question asked
//! of an input, the input's type and which edges that type can take.

use std::cell::RefCell;
use std::rc::Rc;

use super::dispatch_reachability::DispatchReachability;
use super::drive_harness::{Drive, Settled};
use super::types::{MapKey, Ty};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{ComparisonValue, DispatchNode, Region, SubjectSource};

#[derive(Clone)]
struct KeyDecision {
    subject: Ty,
    pinned: bool,
    on_match: bool,
    on_miss: bool,
}

fn key_decisions_of(fixture: u32) -> (Settled, Vec<KeyDecision>) {
    let drive = Drive::fixture(fixture);
    let decisions = Rc::new(RefCell::new(Vec::new()));
    let seen = Rc::clone(&decisions);
    drive
        .telemetry()
        .attach_raw_event3::<PatternDispatchPlan<Ty>, Rc<[Ty]>, DispatchReachability, _>(
            &["fz", "compiler2", "semantic", "dispatch_reached"],
            move |_, _, _, plan, inputs, reached| {
                for (node, edges) in &reached.tests {
                    let Some(DispatchNode::Test { predicate, .. }) = plan.graph.node(*node) else {
                        continue;
                    };
                    let Region::MapKeyPresent { key } = &predicate.region else {
                        continue;
                    };
                    let SubjectSource::Input { ordinal } = plan.subject(predicate.subject) else {
                        continue;
                    };
                    seen.borrow_mut().push(KeyDecision {
                        subject: inputs[*ordinal as usize],
                        pinned: matches!(key, ComparisonValue::Pinned(_)),
                        on_match: edges.on_match,
                        on_miss: edges.on_miss,
                    });
                }
            },
        );
    let settled = drive.settle();
    let decisions = decisions.borrow().clone();
    (settled, decisions)
}

/// The decisions asked of a subject that holds `a`, and of one that may or
/// may not.
fn split_by_holding_a(settled: &mut Settled, decisions: &[KeyDecision]) -> (Vec<KeyDecision>, Vec<KeyDecision>) {
    let types = settled.compiler_mut().world_mut().types_mut();
    let any = types.any();
    let holders = types.map(&[(MapKey::Atom("a".to_string()), any)]);
    decisions
        .iter()
        .cloned()
        .partition(|decision| types.is_subtype(&decision.subject, &holders))
}

#[test]
fn a_struct_built_with_its_fields_holds_them_through_a_struct_head_so_its_key_question_has_no_miss_edge() {
    let (mut settled, decisions) = key_decisions_of(2513);
    let (held, _) = split_by_holding_a(&mut settled, &decisions);
    for pinned in [false, true] {
        assert!(
            held.iter().any(|decision| decision.pinned == pinned),
            "lit/1 and pinned/2 each ask %S{{}} about a, so a {} key is asked of the built struct",
            if pinned { "pinned" } else { "literal" },
        );
    }
    for decision in &held {
        assert!(
            decision.on_match && !decision.on_miss,
            "%S{{}} built with a and passed through a %S{{}} head holds a, so finding a is decided at compile \
             time (pinned key: {})",
            decision.pinned,
        );
    }
}

#[test]
fn a_struct_that_lost_a_field_leaves_its_key_question_to_the_run_time() {
    let (mut settled, decisions) = key_decisions_of(2513);
    let (_, unproven) = split_by_holding_a(&mut settled, &decisions);
    let types = settled.world().types();
    for pinned in [false, true] {
        let asked = unproven
            .iter()
            .filter(|decision| decision.pinned == pinned)
            .collect::<Vec<_>>();
        assert!(
            !asked.is_empty(),
            "Map.delete(%S{{}}, :a) reaches a {} key question",
            if pinned { "pinned" } else { "literal" },
        );
        for decision in asked {
            assert!(
                decision.on_match && decision.on_miss,
                "a struct that lost a passes the %S{{}} head, which proves only __struct__, so the key question \
                 asked of {} takes either edge",
                types.display(&decision.subject),
            );
        }
    }
}
