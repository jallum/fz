use crate::ordered_set::OrderedSet;

use crate::FactTable;
use crate::facts::ContentMovement;

type TestFacts = FactTable<u32, &'static str>;

// The table owns the revision counter. First publication sets it to 1.
// Re-publication with changed=true increments it. Re-publication with
// changed=false leaves it untouched. Propagation (a FactChange) fires
// exactly when the stored revision moves.
#[test]
fn compiler2_fact_table_propagates_only_when_content_changes() {
    let mut facts = TestFacts::new();
    let fact = "module-defined";

    let first = facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact], vec![fact], false);
    assert_eq!(
        first.changed[0].new_revision,
        Some(1),
        "first publication should set revision to 1"
    );
    assert!(first.changed[0].new_settled, "new publications start settled");
    assert_eq!(facts.revision(&fact), Some(1));
    assert!(facts.is_settled(&fact));

    let stable = facts.replace_outputs(&1_u32, &OrderedSet::from_iter([fact]), vec![fact], Vec::new(), false);
    assert!(
        stable.changed.is_empty(),
        "republishing with changed=false should not propagate"
    );
    assert_eq!(facts.revision(&fact), Some(1));

    let moved = facts.replace_outputs(&1_u32, &OrderedSet::from_iter([fact]), vec![fact], vec![fact], false);
    assert_eq!(moved.changed[0].old_revision, Some(1));
    assert_eq!(
        moved.changed[0].new_revision,
        Some(2),
        "republishing with changed=true should increment the table counter"
    );
    assert_eq!(facts.revision(&fact), Some(2));
}

#[test]
fn compiler2_fact_table_can_dirty_and_resettle_without_moving_the_revision() {
    let mut facts = TestFacts::new();
    let fact = "return";
    let outputs = OrderedSet::from_iter([fact]);

    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact], vec![fact], false);
    let dirtied = facts.mark_dirty(&1_u32, &outputs);
    assert_eq!(dirtied.len(), 1);
    assert_eq!(dirtied[0].old_revision, Some(1));
    assert_eq!(dirtied[0].new_revision, Some(1));
    assert!(dirtied[0].old_settled);
    assert!(!dirtied[0].new_settled);
    assert!(!facts.is_settled(&fact));

    let resettled = facts.replace_outputs(&1_u32, &outputs, vec![fact], Vec::new(), false);
    assert_eq!(
        resettled.changed.len(),
        1,
        "stable republication should still publish a readiness transition",
    );
    assert_eq!(resettled.changed[0].old_revision, Some(1));
    assert_eq!(resettled.changed[0].new_revision, Some(1));
    assert!(!resettled.changed[0].old_settled);
    assert!(resettled.changed[0].new_settled);
}

// The drain check asks for every claim whose publisher is deriving it again.
// The answer follows each way a claim becomes dirty (a publisher marked dirty,
// a job extended without concluding) and each way it stops being dirty (a
// republication, a withdrawal that retracts the fact).
#[cfg(debug_assertions)]
#[test]
fn the_dirty_claims_are_the_claims_a_publisher_is_deriving_again() {
    let mut facts = TestFacts::new();
    let dirty_claims = |facts: &TestFacts| {
        let mut claims = facts
            .dirty_claims()
            .map(|(key, publisher)| (*key, *publisher))
            .collect::<Vec<_>>();
        claims.sort();
        claims
    };
    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec!["a", "b"], vec!["a", "b"], false);
    facts.replace_outputs(&2_u32, &OrderedSet::default(), vec!["c"], vec!["c"], false);
    assert_eq!(dirty_claims(&facts), [], "published claims are clean");

    facts.mark_dirty(&1_u32, &OrderedSet::from_iter(["a", "b"]));
    facts.extend_outputs(&2_u32, vec!["d"], vec!["d"], false);
    assert_eq!(
        dirty_claims(&facts),
        [("a", 1), ("b", 1), ("d", 2)],
        "a publisher marked dirty, and a job that has not concluded, are deriving their claims again"
    );

    facts.replace_outputs(&1_u32, &OrderedSet::from_iter(["a", "b"]), vec!["a"], Vec::new(), false);
    assert_eq!(
        dirty_claims(&facts),
        [("d", 2)],
        "republishing a cleans it, and withdrawing b retracts it"
    );

    facts.replace_outputs(
        &2_u32,
        &OrderedSet::from_iter(["c", "d"]),
        vec!["c", "d"],
        Vec::new(),
        false,
    );
    assert_eq!(dirty_claims(&facts), [], "a concluded job's claims are clean");
}

// A job that stops publishing a key retracts it when it was the last publisher.
// A revision names one content of the fact: a reader that recorded the revision
// it read decides whether that content is still current by comparing revisions.
// So a fact published again after its retraction comes back at a revision it
// never held, or its new content would pass for the old.
#[test]
fn compiler2_fact_table_retracts_facts_when_their_last_publisher_stops() {
    let mut facts = TestFacts::new();
    let fact = "function-defined";

    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact], vec![fact], false);
    assert_eq!(facts.revision(&fact), Some(1));

    let retracted = facts.replace_outputs(&1_u32, &OrderedSet::from_iter([fact]), Vec::new(), Vec::new(), false);
    assert_eq!(retracted.changed[0].old_revision, Some(1));
    assert_eq!(
        retracted.changed[0].new_revision, None,
        "a fact whose last publisher stops publishing it should be retracted"
    );
    assert_eq!(facts.revision(&fact), None);

    let reasserted = facts.replace_outputs(&2_u32, &OrderedSet::default(), vec![fact], Vec::new(), false);
    assert_ne!(
        reasserted.changed[0].new_revision,
        Some(1),
        "a re-published fact's revision differs from every revision it held before"
    );
    assert!(reasserted.changed[0].new_revision.is_some());
}

// Demand facts (Activation, Executable) carry changed=false because their
// content is fully determined by the key itself. The fact stays present while
// any publisher remains. One publisher leaving does not disturb subscribers as
// long as another still holds the claim.
#[test]
fn compiler2_fact_table_keeps_demand_facts_alive_until_the_last_demander_leaves() {
    let mut facts = TestFacts::new();
    let fact = "activation";

    let first = facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact], Vec::new(), false);
    assert_eq!(
        first.changed[0].new_revision,
        Some(1),
        "first demander's appearance should propagate at revision 1"
    );

    let second = facts.replace_outputs(&2_u32, &OrderedSet::default(), vec![fact], Vec::new(), false);
    assert!(
        second.changed.is_empty(),
        "a second demander with changed=false should not propagate"
    );
    assert_eq!(facts.revision(&fact), Some(1));

    let first_leaves = facts.replace_outputs(&1_u32, &OrderedSet::from_iter([fact]), Vec::new(), Vec::new(), false);
    assert!(
        first_leaves.changed.is_empty(),
        "one demander leaving should not disturb the fact while another remains"
    );
    assert_eq!(facts.revision(&fact), Some(1));

    let last_leaves = facts.replace_outputs(&2_u32, &OrderedSet::from_iter([fact]), Vec::new(), Vec::new(), false);
    assert_eq!(
        last_leaves.changed[0].new_revision, None,
        "the last demander leaving should retract the fact"
    );
    assert_eq!(facts.revision(&fact), None);
}

#[test]
fn compiler2_fact_table_allows_retraction_to_bump_a_still_present_joined_fact() {
    let mut facts = TestFacts::new();
    let fact = "cum_activation-inputs";

    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact], vec![fact], false);
    facts.replace_outputs(&2_u32, &OrderedSet::default(), vec![fact], Vec::new(), false);

    let changed = facts.replace_outputs(&1_u32, &OrderedSet::from_iter([fact]), Vec::new(), vec![fact], false);
    assert_eq!(
        changed.changed.len(),
        1,
        "retracting one publisher should still propagate when the joined payload changes"
    );
    assert_eq!(changed.changed[0].old_revision, Some(1));
    assert_eq!(
        changed.changed[0].new_revision,
        Some(2),
        "the surviving fact should receive a fresh revision when one publisher's removal changes it"
    );
    assert_eq!(
        changed.changed[0].content_movement(),
        Some(ContentMovement::Shift),
        "a changed contribution withdrawal narrows the joined value",
    );
    assert_eq!(facts.revision(&fact), Some(2));
}

#[test]
#[should_panic(expected = "duplicate fact output")]
fn compiler2_fact_table_rejects_duplicate_outputs_in_one_publication() {
    let mut facts = TestFacts::new();
    let fact = "activation";
    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec![fact, fact], Vec::new(), false);
}

#[test]
#[should_panic(expected = "job marked a fact changed that it neither publishes nor previously owned")]
fn compiler2_fact_table_rejects_changed_facts_without_ownership() {
    let mut facts = TestFacts::new();
    facts.replace_outputs(&1_u32, &OrderedSet::default(), vec!["activation"], vec!["other"], false);
}

#[test]
fn shifting_a_replacing_fact_moves_its_value_and_keeps_the_claims() {
    let mut facts = TestFacts::new();
    facts.replace_outputs(&1, &OrderedSet::default(), vec!["shared"], vec!["shared"], false);
    facts.replace_outputs(&2, &OrderedSet::default(), vec!["shared"], Vec::new(), false);
    let before = facts.revision(&"shared").unwrap();
    let movement = facts.shift_value(&"shared");
    assert_eq!(movement.content_movement(), Some(ContentMovement::Shift));
    assert_eq!(facts.revision(&"shared"), Some(before + 1));
    assert_eq!(facts.publishers(&"shared").count(), 2);
}
