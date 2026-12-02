//! A one-element list built from the head of the cell its function matched is
//! a reuse candidate whether the list is written `[h]` or `[h | []]`. Fixture
//! 2322 builds each shape and counts the cells it allocates; these tests read
//! back the retention the lowering records for each.

use super::LoweredBody;
use super::LoweredStep;
use super::drive_harness::Drive;
use super::drive_harness::Settled;
use crate::fz_ir::RewritePermission;

const FIXTURE: u32 = 2322;

/// The permission of every list construction in `name/arity` that names a
/// cell to rewrite.
fn retained(settled: &Settled, name: &str, arity: u64) -> Vec<RewritePermission> {
    let LoweredBody::Clauses { entries, .. } = settled.lowered_body(settled.function(name, arity));
    entries
        .iter()
        .flat_map(|entry| &entry.steps)
        .filter_map(|step| match step {
            LoweredStep::List {
                retention: Some(retention),
                ..
            } => Some(retention.permission),
            _ => None,
        })
        .collect()
}

#[test]
fn a_one_element_list_with_no_tail_rewrites_the_cell_its_head_came_from() {
    let settled = Drive::fixture(FIXTURE).settle();

    let without_tail = retained(&settled, "only", 1);
    let with_empty_tail = retained(&settled, "only_empty_tail", 1);

    assert_eq!(
        without_tail,
        vec![RewritePermission::Rewrite],
        "`[h]` is `[h | []]`, so it rewrites the cell `h` was matched from"
    );
    assert_eq!(
        without_tail, with_empty_tail,
        "naming the empty tail changes nothing about the list"
    );
}

#[test]
fn a_one_element_list_with_no_tail_rewrites_the_cell_when_it_is_a_call_argument() {
    let settled = Drive::fixture(FIXTURE).settle();

    assert_eq!(
        retained(&settled, "forward", 1),
        vec![RewritePermission::Rewrite],
        "the list is built before the call and the matched cell is dead after it"
    );
}

#[test]
fn a_one_element_list_keeps_the_matched_cell_while_the_source_is_still_wanted() {
    let settled = Drive::fixture(FIXTURE).settle();

    assert_eq!(
        retained(&settled, "keep", 1),
        vec![RewritePermission::RetainOnly],
        "the source is returned beside the list, so the cell is not rewritten"
    );
}

#[test]
fn a_one_element_list_of_another_value_names_no_cell_to_rewrite() {
    let settled = Drive::fixture(FIXTURE).settle();

    assert_eq!(
        retained(&settled, "bump", 1),
        Vec::<RewritePermission>::new(),
        "`h + 1` is not the head the cell held"
    );
}
