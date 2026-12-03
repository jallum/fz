use super::*;

/// Intent: a program compiled for another layout is refused, and the refusal
/// names both layouts so the reader can tell which side is stale.
#[test]
fn a_program_compiled_for_another_layout_is_refused_naming_both_layouts() {
    let other = RUNTIME_LAYOUT_FINGERPRINT ^ 1;

    let message = layout_mismatch(other).expect("a different fingerprint is a mismatch");

    assert!(message.contains(&format!("{other:016x}")), "{message}");
    assert!(
        message.contains(&format!("{RUNTIME_LAYOUT_FINGERPRINT:016x}")),
        "{message}"
    );
}

/// Intent: a program compiled for this runtime's own layout runs.
#[test]
fn a_program_compiled_for_this_layout_is_accepted() {
    assert_eq!(layout_mismatch(RUNTIME_LAYOUT_FINGERPRINT), None);
}

/// Intent: moving any one baked offset changes the fingerprint, whichever
/// offset it is, so no field can move unnoticed.
#[test]
fn moving_any_one_baked_offset_changes_the_fingerprint() {
    for index in 0..BAKED_LAYOUT.len() {
        let mut moved = BAKED_LAYOUT.to_vec();
        moved[index] += 8;
        assert_ne!(
            fingerprint(&[&moved, STRUCT_HEADER_LAYOUT]),
            RUNTIME_LAYOUT_FINGERPRINT,
            "moving baked value {index} left the fingerprint unchanged"
        );
    }
}

/// Intent: compiled code reads a struct's schema id, field count and named bit
/// straight from its header word, so moving any of them changes the
/// fingerprint: a program built for another header refuses to start instead
/// of misreading every struct it touches.
#[test]
fn moving_any_part_of_the_struct_header_changes_the_fingerprint() {
    for index in 0..STRUCT_HEADER_LAYOUT.len() {
        let mut moved = STRUCT_HEADER_LAYOUT.to_vec();
        moved[index] += 1;
        assert_ne!(
            fingerprint(&[BAKED_LAYOUT, &moved]),
            RUNTIME_LAYOUT_FINGERPRINT,
            "moving struct header value {index} left the fingerprint unchanged"
        );
    }
}
