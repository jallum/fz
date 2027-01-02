//! Matching a bitstring pattern or a binary literal proves what the subject
//! is: a binary when the pattern ends on a byte boundary, a bitstring when it
//! reads bits and does not. Fixtures 2470 and 2471 pass a caller's
//! `int | binary` through such a clause into a helper `g(x)`; these tests read
//! the rows the helper is keyed at, which is where the proof shows.

use super::drive_harness::Drive;

#[test]
fn a_clause_that_matches_a_binary_pattern_or_literal_passes_a_binary_on() {
    let settled = Drive::fixture(2470).settle();
    settled.assert_keyed_only_at(
        &["gr", "gl", "gc", "gi", "gx"],
        "binary",
        "the caller passes int | binary, and only a binary matches the pattern",
    );
}

#[test]
fn a_clause_that_matches_bits_of_unknown_alignment_passes_a_bitstring_on() {
    let settled = Drive::fixture(2471).settle();
    settled.assert_keyed_only_at(
        &["g"],
        "bitstring",
        "the pattern reads bits and need not end on a byte boundary, so the subject is a bitstring and not known to be a binary",
    );
}

#[test]
fn a_clause_that_matches_three_bits_passes_a_bitstring_that_is_not_a_binary_on() {
    let settled = Drive::fixture(2471).settle();
    settled.assert_keyed_only_at(
        &["gs"],
        "bitstring and not binary",
        "three bits are not whole bytes, so the subject is a bitstring that is not a binary",
    );
}

#[test]
fn a_bound_bitstring_field_is_typed_by_the_bits_its_size_and_unit_span() {
    let settled = Drive::fixture(2481).settle();
    for (helper, expected, intent) in [
        (
            "g3",
            "bitstring and not binary",
            "binary-size(3)-unit(1) spans three bits, which is not whole bytes",
        ),
        ("g16", "binary", "bits-size(16) spans two whole bytes"),
        ("g2", "binary", "binary-size(2) spans two whole bytes"),
        (
            "gr",
            "bitstring",
            "an unsized bits rest of a subject that may not be a binary has no known alignment",
        ),
    ] {
        settled.assert_keyed_only_at(&[helper], expected, intent);
    }
}

/// `<<_::binary>>` holds of exactly the binaries, so the clause after it sees
/// the subject without them; `<<_::bits>>` holds of every bitstring, so the
/// clause after it sees no bitstring at all. Fixture 02522 passes
/// `binary | bitstring and not binary | int` through both.
#[test]
fn a_clause_after_a_whole_binary_or_bits_pattern_sees_the_subject_without_what_it_matched() {
    let settled = Drive::fixture(2522).settle();
    settled.assert_keyed_only_at(
        &["rest"],
        "int | bitstring and not binary",
        "every binary matches <<_::binary>>, so a value that does not is a bitstring of partial bytes or an int",
    );
    settled.assert_keyed_only_at(
        &["after_bits"],
        "int",
        "every bitstring matches <<_::bits>>, so a value that does not is an int",
    );
}
