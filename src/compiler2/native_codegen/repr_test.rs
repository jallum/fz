use super::*;

/// A cursor is the binary's reference word and its bit position, so a C
/// signature gives it two integer lanes: the count a runtime function such as
/// `fz_bitstring_byte_extent(u64, u64)` is declared with.
#[test]
fn a_binary_cursor_occupies_two_integer_lanes_of_a_c_signature() {
    let lanes: Vec<_> = ExternTy::BinaryCursor.param_lanes().collect();
    assert_eq!(lanes, [types::I64, types::I64]);
}

/// The lane count of a parameter is the word count its wire classes name, so
/// the signature and the argument list a call marshals cannot disagree.
#[test]
fn a_parameter_has_a_lane_for_each_word_it_is_passed_in() {
    for ty in [
        ExternTy::I64,
        ExternTy::I32,
        ExternTy::F64,
        ExternTy::Bool,
        ExternTy::Any,
        ExternTy::Binary,
        ExternTy::CString,
        ExternTy::BinaryCursor,
    ] {
        assert_eq!(ty.param_lanes().count(), ty.wire().count(), "{ty:?}");
    }
    assert_eq!(ExternTy::StoredValue.param_lanes().count(), 2);
}
