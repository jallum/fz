use super::ParamSet;
use fz_types::MAX_ARITY;

#[test]
fn every_position_a_function_can_have_is_held_apart() {
    let last = MAX_ARITY - 1;
    let set = ParamSet::from_positions([0, 63, 64, last]);
    assert_eq!(set.positions().collect::<Vec<_>>(), vec![0, 63, 64, last]);
    assert!(
        !set.contains(62) && !set.contains(65),
        "only the positions put in are held"
    );
    assert!(ParamSet::ALL.contains(last));
    assert!(ParamSet::default().is_empty() && !set.is_empty());
}

#[test]
#[should_panic(expected = "past the 255 a function takes")]
fn a_position_past_the_widest_function_is_a_fault() {
    let _ = ParamSet::default().with(MAX_ARITY);
}
