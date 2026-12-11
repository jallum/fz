use super::*;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

fn hash_of(value: &GroundValue) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// An atom's name decides its ground value in one place: `true`, `false` and
/// `nil` are the booleans and nil, never `Atom`; every other name is an `Atom`.
#[test]
fn atom_name_decides_between_bool_nil_and_atom() {
    assert_eq!(GroundValue::from_atom_name("true"), GroundValue::Bool(true));
    assert_eq!(GroundValue::from_atom_name("false"), GroundValue::Bool(false));
    assert_eq!(GroundValue::from_atom_name("nil"), GroundValue::Nil);
    assert_eq!(GroundValue::from_atom_name("ok"), GroundValue::Atom("ok".to_string()));
}

/// Float round-trips through `from_f64`/`as_f64` bit-exact, and the
/// bit representation (not any derived float comparison) is what backs
/// Hash/Ord -- this is why the variant stores u64 bits rather than f64.
#[test]
fn float_round_trips_bit_exact_and_supports_hash_and_ord() {
    let value = GroundValue::from_f64(3.5);
    assert_eq!(value.as_f64(), Some(3.5));
    assert_eq!(value, GroundValue::Float(3.5_f64.to_bits()));

    let nan = GroundValue::from_f64(f64::NAN);
    assert_eq!(nan.as_f64().unwrap().to_bits(), f64::NAN.to_bits());
    // f64::NAN != f64::NAN under IEEE-754, but GroundValue equality is
    // bit-exact, so the same NaN bit pattern compares equal to itself
    // and hashes consistently -- this is only true because Float holds
    // bits, not a raw f64.
    assert_eq!(nan, nan.clone());
    assert_eq!(hash_of(&nan), hash_of(&nan.clone()));

    let low = GroundValue::from_f64(1.0);
    let high = GroundValue::from_f64(2.0);
    assert!(low < high);
}

/// `Binary` (raw pre-brand bytes) and `Utf8Binary` (UTF-8-asserted
/// bytes) carry the same bytes but different brand guarantees, so
/// they must remain separate variants even when the byte content
/// matches.
#[test]
fn binary_and_utf8_binary_are_distinct_despite_same_bytes() {
    let bytes = vec![104, 105];
    assert_ne!(GroundValue::Binary(bytes.clone()), GroundValue::Utf8Binary(bytes));
}

/// `Bool` is its own variant, not sugar over `Atom("true")`/
/// `Atom("false")`.
#[test]
fn bool_is_not_an_atom() {
    assert_ne!(GroundValue::Bool(true), GroundValue::Atom("true".to_string()));
    assert_ne!(GroundValue::Bool(false), GroundValue::Atom("false".to_string()));
}

/// Every non-atom/int ground value is dropped from map-key position
/// rather than coerced -- the map lattice only ever reasons about the
/// atom/int subset, so `Nil`, `Bool`, `Binary`, `Utf8Binary`, and
/// `Float` must all narrow to `None` here, exactly as `literal_map_key`
/// (compiler2/jobs/semantic.rs) drops the equivalent non-atom/int
/// literals during lowering.
#[test]
fn as_map_key_projects_atom_and_int_only() {
    assert_eq!(
        GroundValue::Atom("ok".to_string()).as_map_key(),
        Some(MapKey::Atom("ok".to_string()))
    );
    assert_eq!(GroundValue::Int(7).as_map_key(), Some(MapKey::Int(7)));
    assert_eq!(GroundValue::Nil.as_map_key(), None);
    assert_eq!(GroundValue::Bool(true).as_map_key(), None);
    assert_eq!(GroundValue::Binary(vec![1]).as_map_key(), None);
    assert_eq!(GroundValue::Utf8Binary(vec![1]).as_map_key(), None);
    assert_eq!(GroundValue::Float(0).as_map_key(), None);
}

/// The six in-subset variants all narrow to their `BodyLiteral`
/// counterpart; `Utf8Binary` is the only variant a lowered body never
/// produces, so it -- and only it -- narrows to `None`.
#[test]
fn as_body_literal_projects_the_six_lowering_variants() {
    assert_eq!(GroundValue::Int(7).as_body_literal(), Some(BodyLiteral::Int(7)));
    assert_eq!(GroundValue::Float(0).as_body_literal(), Some(BodyLiteral::Float(0)));
    assert_eq!(
        GroundValue::Atom("ok".to_string()).as_body_literal(),
        Some(BodyLiteral::Atom("ok"))
    );
    assert_eq!(GroundValue::Bool(true).as_body_literal(), Some(BodyLiteral::Bool(true)));
    assert_eq!(GroundValue::Nil.as_body_literal(), Some(BodyLiteral::Nil));
    assert_eq!(
        GroundValue::Binary(vec![1, 2]).as_body_literal(),
        Some(BodyLiteral::Binary(&[1, 2]))
    );
    assert_eq!(GroundValue::Utf8Binary(vec![1]).as_body_literal(), None);
}

/// The six in-subset variants all narrow to their `DispatchShape`
/// counterpart; raw `Binary` is the only variant the dispatch matrix
/// never constructs, so it -- and only it -- narrows to `None`.
#[test]
fn as_dispatch_shape_projects_the_six_dispatch_matrix_variants() {
    assert_eq!(GroundValue::Int(7).as_dispatch_shape(), Some(DispatchShape::Int(7)));
    assert_eq!(GroundValue::Float(0).as_dispatch_shape(), Some(DispatchShape::Float(0)));
    assert_eq!(
        GroundValue::Atom("ok".to_string()).as_dispatch_shape(),
        Some(DispatchShape::Atom("ok"))
    );
    assert_eq!(
        GroundValue::Bool(true).as_dispatch_shape(),
        Some(DispatchShape::Bool(true))
    );
    assert_eq!(GroundValue::Nil.as_dispatch_shape(), Some(DispatchShape::Nil));
    assert_eq!(
        GroundValue::Utf8Binary(vec![1, 2]).as_dispatch_shape(),
        Some(DispatchShape::Utf8Binary(&[1, 2]))
    );
    assert_eq!(GroundValue::Binary(vec![1]).as_dispatch_shape(), None);
}

fn atom(name: &str) -> GroundValue {
    GroundValue::Atom(name.to_string())
}

/// Literal atom keys come out in name order, whatever order they are written
/// in, and of a key written twice the later entry is the one kept: the map the
/// runtime builds from the same entries holds them that way.
#[test]
fn atom_keys_are_ordered_by_name_and_the_last_of_a_repeated_key_wins() {
    let keys = [atom("c"), atom("a"), atom("b"), atom("a")];
    let ordered = entries_in_key_order(
        keys.iter()
            .zip(["c", "a1", "b", "a2"])
            .map(|(key, tag)| (Some(key), tag)),
    );
    assert_eq!(ordered, Some(vec!["a2", "b", "c"]));
}

/// A name that sorts first sorts first however many names come before it in
/// the source: the order reads names, never the numbers a build gives atoms.
#[test]
fn atom_order_is_by_name_not_by_first_appearance() {
    let names = ["zebra", "mango", "apple"];
    let keys = names.map(atom);
    let ordered = entries_in_key_order(keys.iter().zip(names).map(|(key, name)| (Some(key), name)));
    assert_eq!(ordered, Some(vec!["apple", "mango", "zebra"]));
}

/// One entry has no order to keep, so its key need not be known.
#[test]
fn a_single_entry_is_in_order_whatever_its_key() {
    let binary = GroundValue::Binary(b"a".to_vec());
    assert_eq!(entries_in_key_order([(Some(&binary), 1)]), Some(vec![1]));
    assert_eq!(entries_in_key_order([(Some(&GroundValue::Int(7)), 2)]), Some(vec![2]));
    assert_eq!(entries_in_key_order([(None, 3)]), Some(vec![3]));
}

/// Among several entries the order needs every key: one that is not a ground
/// literal is a key the runtime orders as it puts the entries.
#[test]
fn several_entries_with_a_key_that_is_not_a_literal_are_left_to_the_runtime() {
    let a = atom("a");
    assert_eq!(entries_in_key_order([(Some(&a), 1), (None, 2)]), None);
    assert_eq!(entries_in_key_order([(None, 1), (Some(&a), 2)]), None);
}

fn keys_in_order(keys: &[GroundValue]) -> Vec<usize> {
    entries_in_key_order(keys.iter().zip(0..).map(|(key, index)| (Some(key), index))).expect("literal keys are ordered")
}

/// Whatever kinds the keys are, they come out in the runtime's strict key
/// order: integers by value, then floats by total order, then atoms by name
/// (`true`, `false` and `nil` among them), then binaries by their bytes. Every
/// permutation of the writes gives the one sequence.
#[test]
fn keys_of_every_literal_kind_come_out_in_the_runtimes_strict_order() {
    let in_order = [
        GroundValue::Int(i64::MIN),
        GroundValue::Int(-1),
        GroundValue::Int(0),
        GroundValue::Int(1),
        GroundValue::Int(i64::MAX),
        GroundValue::from_f64(-1.5),
        GroundValue::from_f64(-0.0),
        GroundValue::from_f64(0.0),
        GroundValue::from_f64(1.0),
        GroundValue::from_f64(2.5),
        atom("a"),
        GroundValue::Bool(false),
        GroundValue::Nil,
        atom("ok"),
        GroundValue::Bool(true),
        GroundValue::Binary(vec![]),
        GroundValue::Binary(b"a".to_vec()),
        GroundValue::Binary(b"ab".to_vec()),
        GroundValue::Binary(b"b".to_vec()),
        GroundValue::Binary(vec![0xff]),
    ];
    for rotation in 0..in_order.len() {
        for reversed in [false, true] {
            let mut written: Vec<usize> = (0..in_order.len()).map(|i| (i + rotation) % in_order.len()).collect();
            if reversed {
                written.reverse();
            }
            let keys: Vec<_> = written.iter().map(|&i| in_order[i].clone()).collect();
            let got: Vec<usize> = keys_in_order(&keys).into_iter().map(|at| written[at]).collect();
            assert_eq!(got, (0..in_order.len()).collect::<Vec<_>>(), "written from {rotation}");
        }
    }
}

/// `1` and `1.0` are two keys, as are `-0.0` and `0.0`: a number's kind is part
/// of its key, so none of them replaces another.
#[test]
fn an_integer_and_the_float_of_its_value_are_two_keys() {
    let keys = [
        GroundValue::from_f64(1.0),
        GroundValue::Int(1),
        GroundValue::from_f64(0.0),
        GroundValue::from_f64(-0.0),
    ];
    assert_eq!(keys_in_order(&keys), vec![1, 3, 2, 0]);
}

/// A boolean or nil key is the atom of that name: it is the same key as the
/// atom written out, and orders among the atoms by that name.
#[test]
fn true_false_and_nil_are_atoms_named_so() {
    let keys = [
        GroundValue::Bool(true),
        atom("true"),
        GroundValue::Nil,
        atom("nil"),
        atom("m"),
    ];
    assert_eq!(
        keys_in_order(&keys),
        vec![4, 3, 1],
        "the later of a key written twice wins"
    );
}

/// A binary key is its bytes whichever way the source spelled them, and a
/// prefix orders before what it begins.
#[test]
fn a_binary_and_a_utf8_binary_of_one_text_are_one_key() {
    let keys = [
        GroundValue::Utf8Binary(b"ab".to_vec()),
        GroundValue::Binary(b"a".to_vec()),
        GroundValue::Binary(b"ab".to_vec()),
    ];
    assert_eq!(keys_in_order(&keys), vec![1, 2]);
}

/// A float the runtime refuses as a key is not given an order the runtime
/// would never produce: the entries are left to it, which raises.
#[test]
fn a_float_that_is_not_finite_is_left_to_the_runtime() {
    let keys = [GroundValue::from_f64(f64::INFINITY), GroundValue::Int(1)];
    assert_eq!(entries_in_key_order(keys.iter().map(|key| (Some(key), ()))), None);
}
