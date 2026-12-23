//! Matching a bitstring pattern or a binary literal proves what the subject
//! is: a binary when the pattern ends on a byte boundary, a bitstring when it
//! reads bits and does not. Fixtures 2470 and 2471 pass a caller's
//! `int | binary` through such a clause into a helper `g(x)`; these tests read
//! the rows the helper is keyed at, which is where the proof shows.

use std::collections::BTreeSet;

use super::drive_harness::{Drive, Settled, function_id_in_module};

fn rows_keyed_at(settled: &Settled, name: &str) -> BTreeSet<String> {
    let function = function_id_in_module(settled.functions(), settled.modules(), "Main", name, 1);
    let world = settled.world();
    settled
        .return_types()
        .records_for_function(settled.root(), function)
        .into_iter()
        .filter(|record| world.activation_analysis(&record.activation).is_some())
        .filter_map(|record| {
            let inputs = world.activation_input_types(&record.activation)?;
            Some(
                inputs
                    .iter()
                    .map(|ty| settled.compiler().display_ty_for_test(*ty))
                    .collect::<Vec<_>>()
                    .join(", "),
            )
        })
        .collect()
}

fn assert_keyed_only_at(settled: &Settled, helpers: &[&str], expected: &str, intent: &str) {
    let wrong: Vec<String> = helpers
        .iter()
        .filter_map(|helper| {
            let rows = rows_keyed_at(settled, helper);
            (rows != BTreeSet::from([expected.to_string()])).then(|| format!("{helper}/1 is keyed at {rows:?}"))
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "{intent}: each helper is keyed at exactly ({expected}), but {wrong:?}"
    );
}

#[test]
fn a_clause_that_matches_a_binary_pattern_or_literal_passes_a_binary_on() {
    let settled = Drive::fixture(2470).settle();
    assert_keyed_only_at(
        &settled,
        &["gr", "gl", "gc", "gi", "gx"],
        "binary",
        "the caller passes int | binary, and only a binary matches the pattern",
    );
}

#[test]
fn a_clause_that_matches_bits_of_unknown_alignment_passes_a_bitstring_on() {
    let settled = Drive::fixture(2471).settle();
    assert_keyed_only_at(
        &settled,
        &["g"],
        "bitstring",
        "the pattern reads bits and need not end on a byte boundary, so the subject is a bitstring and not known to be a binary",
    );
}

#[test]
fn a_clause_that_matches_three_bits_passes_a_bitstring_that_is_not_a_binary_on() {
    let settled = Drive::fixture(2471).settle();
    assert_keyed_only_at(
        &settled,
        &["gs"],
        "bitstring and not binary",
        "three bits are not whole bytes, so the subject is a bitstring that is not a binary",
    );
}
