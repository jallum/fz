//! Which unions of tagged tuples travel in lanes.

use super::*;

/// The evaluator's tree, `t = {:num, int} | {:add, t, t}`, written without
/// recursion: one level, whose children are plain integers.
fn one_level(t: &mut Types) -> Ty {
    let (num, add, int) = (t.atom_lit("num"), t.atom_lit("add"), t.int());
    let leaf = t.tuple(&[num, int]);
    let node = t.tuple(&[add, int, int]);
    t.union(leaf, node)
}

/// A union whose members hold the union itself would nest a copy of its lanes
/// in every field that holds it, so a call would pass a whole subtree as
/// loose words. Such a union travels as one reference to the tuple already
/// built; the same members without recursion still travel in lanes.
#[test]
fn a_union_that_holds_itself_has_no_lane_form() {
    let mut t = Types::new();
    let flat = one_level(&mut t);
    assert!(
        t.lane_union(&flat).is_some(),
        "a union of two tagged shapes travels in lanes"
    );

    let tree = t.recursive(1, |t, me| {
        let (num, add, int) = (t.atom_lit("num"), t.atom_lit("add"), t.int());
        let leaf = t.tuple(&[num, int]);
        let node = t.tuple(&[add, me[0], me[0]]);
        vec![t.union(leaf, node)]
    })[0];
    assert!(
        t.lane_union(&tree).is_none(),
        "the tree travels as one reference:\n{}",
        t.display(&tree)
    );
}

/// A union is laid out in lanes by what it is, not by what its fields hold: a
/// result that carries a recursive value in one field still travels in lanes,
/// with that field as one reference.
#[test]
fn a_union_that_carries_a_recursive_value_keeps_its_lanes() {
    let mut t = Types::new();
    let tree = t.recursive(1, |t, me| {
        let leaf = t.atom_lit("leaf");
        let node = t.tuple(&[me[0], me[0]]);
        vec![t.union(leaf, node)]
    })[0];
    let (ok, error, rest) = (t.atom_lit("ok"), t.atom_lit("error"), t.int());
    let found = t.tuple(&[ok, tree, rest]);
    let result = t.union(found, error);
    let lanes = t.lane_union(&result).expect("the result travels in lanes");
    assert_eq!(lanes.fields[1], tree, "its second lane is the tree, as one value");
}

/// A pid or a reference is a runtime kind of its own, not an atom and not a
/// tuple: a union that holds one beside tagged tuples or atoms has no lane to
/// put it in, so it has no lane form and travels as one value.
#[test]
fn a_pid_or_a_reference_beside_tagged_shapes_has_no_lane_form() {
    let mut t = Types::new();
    let flat = one_level(&mut t);
    let none = t.atom_lit("none");
    let with_atom = t.union(flat, none);
    assert!(
        t.lane_union(&with_atom).is_some(),
        "tagged tuples and a bare atom travel in lanes"
    );
    for opaque in [t.pid(), t.reference()] {
        let with_opaque = t.union(with_atom, opaque);
        assert!(
            t.lane_union(&with_opaque).is_none(),
            "{} has a member no lane holds",
            t.display(&with_opaque)
        );
    }
}
