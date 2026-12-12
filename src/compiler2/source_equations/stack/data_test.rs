use super::LabelId;
use super::{
    DataError, DataLabel, DataLabel as Label, Node, NodeId, Primitive, SiteOperand, SiteRecord,
    materialize_with_optional,
};
use crate::telemetry::ConfiguredTelemetry;
use fz_types::{MapDomain, MapKey, MapTypeEntry, MapTypeKey, Ty, Types};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Materialize requested labels. Every type uses the whole operand rows of
/// its reached constructor sites.
pub fn materialize(
    types: &mut Types,
    labels: &[DataLabel],
    records: &[SiteRecord],
    requested: &[LabelId],
) -> Result<BTreeMap<LabelId, Ty>, DataError> {
    let answers = materialize_with_optional(&crate::NullTelemetry, types, labels, records, requested, &[])?;
    Ok(answers
        .into_iter()
        .map(|(label, answer)| {
            (
                label,
                answer.expect("a required label is typed or fails the whole solve"),
            )
        })
        .collect())
}

fn id(index: usize) -> LabelId {
    LabelId(index)
}

fn record(witness: usize, output: usize, operands: &[usize]) -> SiteRecord {
    SiteRecord {
        witness,
        label: id(output),
        operands: operands.iter().map(|&index| SiteOperand::Label(id(index))).collect(),
    }
}

fn binary_map(types: &mut Types, values: Ty) -> Ty {
    types.map_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Binary),
        optional: true,
        value: values,
    }])
}

/// The tuple equations of the system a solve of `requested` hands the kernel,
/// counted from the `stack_data.solving` event, and the type it answers.
fn tuple_equations(types: &mut Types, labels: &[DataLabel], records: &[SiteRecord], requested: LabelId) -> (usize, Ty) {
    let tel = ConfiguredTelemetry::new();
    let tuples = Rc::new(Cell::new(0));
    let sink = tuples.clone();
    tel.attach_raw_event3::<Types, BTreeSet<NodeId>, Vec<Node>, _>(
        &["fz", "compiler2", "stack_data", "solving"],
        move |_, _, _, _, live, nodes| {
            let tuples = live
                .iter()
                .filter(|node| matches!(nodes[node.index()], Node::Tuple { .. }));
            sink.set(tuples.count());
        },
    );
    let answers = materialize_with_optional(&tel, types, labels, records, &[requested], &[]).unwrap();
    (tuples.get(), answers[&requested].expect("the label is typed"))
}

/// A constructor reached on several paths writes each row once. Rows that
/// differ in one position are one row holding both values there, which says
/// the same thing: `{:a, :x} | {:a, :y}` is `{:a, :x | :y}`. Rows that differ
/// in two positions stay apart, because joining them would admit a pair
/// nobody built: `{:a, :x | :y} | {:b, :y}` does not hold `{:b, :x}`.
#[test]
fn rows_that_differ_in_one_position_are_written_as_one_row() {
    let types = &mut Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let labels = [
        Label::Ground(a),
        Label::Ground(b),
        Label::Ground(x),
        Label::Ground(y),
        Label::Tuple,
    ];
    let records = [
        record(0, 4, &[0, 2]),
        record(1, 4, &[0, 3]),
        record(2, 4, &[1, 3]),
        record(3, 4, &[0, 2]),
    ];
    let (tuples, result) = tuple_equations(types, &labels, &records, id(4));
    assert_eq!(tuples, 2, "`{{:a, :x | :y}}` and `{{:b, :y}}`");
    let built = [(a, x), (a, y), (b, y)].map(|(tag, value)| types.tuple(&[tag, value]));
    let expected = built.into_iter().fold(types.none(), |all, row| types.union(all, row));
    assert!(types.is_equivalent(&result, &expected), "{}", types.display(&result));
    let never_built = types.tuple(&[b, x]);
    assert!(types.is_disjoint(&result, &never_built));
}

#[test]
fn tuple_rows_stay_correlated() {
    let types = &mut Types::new();
    let left = types.atom_lit("left");
    let right = types.atom_lit("right");
    let binary = types.str_t();
    let literal_key = types.atom_lit("literal_key");
    let labels = [
        Label::Ground(left),
        Label::Ground(right),
        Label::WholeKind(binary),
        Label::Ground(literal_key),
        Label::Tuple,
    ];
    let records = [record(0, 4, &[2, 0]), record(1, 4, &[3, 1])];
    let result = materialize(types, &labels, &records, &[id(4)]).unwrap()[&id(4)];
    let legal_left = types.tuple(&[binary, left]);
    let legal_right = types.tuple(&[literal_key, right]);
    let expected = types.union(legal_left, legal_right);
    assert!(types.is_equivalent(&result, &expected));
    let foreign = types.tuple(&[literal_key, left]);
    assert!(types.is_disjoint(&result, &foreign));
}

/// A reversed list holds the elements of its operand, and is empty only if
/// the operand can be. The solver does not follow which element ends up
/// where: reversing `[:a, :b]` gives a non-empty list of `:a | :b`, which
/// admits the list in either order and at any length.
#[test]
fn a_reversed_list_is_a_list_of_the_same_elements() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let labels = [
        Label::Empty,
        Label::Ground(a),
        Label::Ground(b),
        Label::Cons,
        Label::Cons,
        Label::Primitive(Primitive::Reverse),
    ];
    let records = [record(0, 3, &[2, 0]), record(0, 4, &[1, 3]), record(0, 5, &[4])];
    let result = materialize(types, &labels, &records, &[id(5)]).unwrap()[&id(5)];
    let either = types.union(a, b);
    let expected = types.non_empty_list(either);
    assert!(types.is_equivalent(&result, &expected), "{}", types.display(&result));
}

#[test]
fn from_list_keeps_actual_binary_keys_genuine_values_and_precise_empty_map() {
    let types = &mut Types::new();
    let binary = types.str_t();
    let yes = types.atom_lit("yes");
    let no = types.atom_lit("no");
    let labels = [
        Label::Empty,
        Label::EmptyMap,
        Label::WholeKind(binary),
        Label::Ground(yes),
        Label::Ground(no),
        Label::Tuple,
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
        Label::Primitive(Primitive::FromList),
    ];
    let records = [
        record(0, 5, &[2, 3]),
        record(1, 5, &[2, 4]),
        record(2, 6, &[2, 3]),
        record(3, 6, &[2, 4]),
        record(4, 7, &[5, 0]),
        record(5, 7, &[6, 7]),
        record(6, 8, &[7]),
        record(7, 9, &[7]),
        record(8, 9, &[0]),
    ];
    let result = materialize(types, &labels, &records, &[id(1), id(8), id(9)]).unwrap();
    let none = types.none();
    let empty = binary_map(types, none);
    assert!(types.is_equivalent(&result[&id(1)], &empty));
    let both = types.union(yes, no);
    let nullable = binary_map(types, both);
    assert!(types.is_equivalent(&result[&id(9)], &nullable));
    let nonempty = types.difference(nullable, empty);
    assert!(types.is_equivalent(&result[&id(8)], &nonempty));
    assert!(types.is_disjoint(&result[&id(8)], &empty));
}

#[test]
fn from_list_declines_when_a_local_pair_payload_depends_on_its_tail() {
    let types = &mut Types::new();
    let binary = types.str_t();
    let stop = types.atom_lit("stop");
    let go = types.atom_lit("go");
    let labels = [
        Label::Empty,
        Label::WholeKind(binary),
        Label::Ground(stop),
        Label::Ground(go),
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let local = |witness, tail| SiteRecord {
        operands: vec![SiteOperand::Local(id(4)), SiteOperand::Label(id(tail))],
        ..record(witness, 5, &[])
    };
    let records = [
        record(0, 4, &[1, 2]),
        local(0, 0),
        record(1, 4, &[1, 3]),
        local(1, 5),
        record(2, 6, &[5]),
    ];
    assert_eq!(
        materialize(types, &labels, &records, &[id(6)]),
        Err(DataError::Unsupported(id(6)))
    );
}

/// Pairs that share a named key build a map that holds the key with either
/// value. Two constructors write `{:k, int}` and `{:k, binary}` into one
/// list, so `:maps.from_list` gives `:k` an int or a binary, not only the
/// value of whichever pair was read last.
#[test]
fn pairs_that_share_a_named_key_build_a_map_holding_either_value() {
    let types = &mut Types::new();
    let key = types.atom_lit("k");
    let (int, binary) = (types.int(), types.str_t());
    let labels = [
        Label::Empty,
        Label::Ground(key),
        Label::Ground(int),
        Label::WholeKind(binary),
        Label::Tuple,
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let records = [
        record(0, 4, &[1, 2]),
        record(0, 5, &[1, 3]),
        record(0, 6, &[4, 0]),
        record(1, 6, &[5, 0]),
        record(2, 6, &[4, 6]),
        record(3, 6, &[5, 6]),
        record(0, 7, &[6]),
    ];
    let map = materialize(types, &labels, &records, &[id(7)]).unwrap()[&id(7)];
    let holding = |types: &mut Types, value| {
        types.map_of_entries(&[MapTypeEntry {
            key: MapTypeKey::Literal(MapKey::Atom("k".into())),
            optional: false,
            value,
        }])
    };
    let an_int = holding(types, int);
    let a_binary = holding(types, binary);
    assert!(!types.is_disjoint(&an_int, &map), "{}", types.display(&map));
    assert!(!types.is_disjoint(&a_binary, &map), "{}", types.display(&map));
}

/// A list of pairs whose keys are of two kinds builds a map holding both:
/// the named atom as an optional field and the binaries as their domain,
/// each with the values paired with it.
#[test]
fn pairs_whose_keys_are_of_two_kinds_build_a_map_holding_both() {
    let types = &mut Types::new();
    let binary = types.str_t();
    let atom_key = types.atom_lit("key");
    let value = types.int();
    let labels = [
        Label::Empty,
        Label::WholeKind(binary),
        Label::Ground(atom_key),
        Label::Ground(value),
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let records = [
        record(0, 4, &[1, 3]),
        record(1, 4, &[2, 3]),
        record(2, 5, &[4, 0]),
        record(3, 5, &[4, 5]),
        record(4, 6, &[5]),
    ];
    let pair = materialize(types, &labels, &records, &[id(4)]).unwrap()[&id(4)];
    let genuine = types.tuple(&[atom_key, value]);
    assert!(types.is_subtype(&genuine, &pair));
    let map = materialize(types, &labels, &records, &[id(6)]).unwrap()[&id(6)];
    let none = types.none();
    let only_the_named_key = types.map_of_entries(&[
        MapTypeEntry {
            key: MapTypeKey::Literal(MapKey::Atom("key".into())),
            optional: false,
            value,
        },
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Binary),
            optional: true,
            value: none,
        },
    ]);
    let binary_keyed = binary_map(types, value);
    assert!(types.is_subtype(&only_the_named_key, &map), "{}", types.display(&map));
    let non_empty_binary_keyed = {
        let empty = types.map_literal(&[]);
        types.difference(binary_keyed, empty)
    };
    assert!(
        types.is_subtype(&non_empty_binary_keyed, &map),
        "{}",
        types.display(&map)
    );
    let other_atom = types.map_literal(&[(MapKey::Atom("other".into()), value)]);
    assert!(
        types.is_disjoint(&other_atom, &map),
        "no other atom is a key: {}",
        types.display(&map)
    );
}

/// A reversed list can be empty exactly when its operand can: reversing a
/// list of one or more `:a` gives a list of one or more `:a`, and reversing
/// `[]` gives `[]`.
#[test]
fn a_reversed_list_is_empty_only_if_its_operand_can_be() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let labels = [
        Label::Empty,
        Label::Ground(a),
        Label::Cons,
        Label::Primitive(Primitive::Reverse),
        Label::Primitive(Primitive::Reverse),
    ];
    let records = [
        record(0, 2, &[1, 0]),
        record(1, 2, &[1, 2]),
        record(2, 3, &[2]),
        record(3, 4, &[0]),
    ];
    let answers = materialize(types, &labels, &records, &[id(3), id(4)]).unwrap();
    let never_empty = types.non_empty_list(a);
    let nil = types.empty_list();
    assert!(types.is_equivalent(&answers[&id(3)], &never_empty));
    assert!(types.is_equivalent(&answers[&id(4)], &nil));
}

#[test]
fn from_list_joins_all_reached_local_inputs_before_proving_the_language() {
    let types = &mut Types::new();
    let binary = types.str_t();
    let tail = types.atom_lit("one");
    let stop = types.atom_lit("two");
    let labels = [
        Label::Empty,
        Label::WholeKind(binary),
        Label::Ground(tail),
        Label::Ground(stop),
        Label::Tuple,
        Label::Cons,
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let mut records = vec![
        record(0, 4, &[1, 2]),
        record(1, 4, &[1, 3]),
        record(2, 5, &[4, 0]),
        record(3, 5, &[4, 5]),
    ];
    for (number, (payload, tail)) in [(2, 0), (2, 5), (3, 0), (3, 5)].into_iter().enumerate() {
        let witness = number + 4;
        records.push(record(witness, 6, &[1, payload]));
        records.push(SiteRecord {
            operands: vec![SiteOperand::Local(id(6)), SiteOperand::Label(id(tail))],
            ..record(witness, 7, &[])
        });
        records.push(SiteRecord {
            operands: vec![SiteOperand::Local(id(7))],
            ..record(witness, 8, &[])
        });
    }
    let actual = materialize(types, &labels, &records, &[id(8)]).unwrap()[&id(8)];
    let values = types.union(tail, stop);
    let map = binary_map(types, values);
    let none = types.none();
    let empty = binary_map(types, none);
    let expected = types.difference(map, empty);
    assert!(types.is_equivalent(&actual, &expected));
}

#[test]
fn reverse_declines_an_improper_tail() {
    let types = &mut Types::new();
    let element = types.atom_lit("head");
    let tail = types.atom_lit("terminator");
    let labels = [
        Label::Ground(element),
        Label::Ground(tail),
        Label::Cons,
        Label::Primitive(Primitive::Reverse),
    ];
    let records = [record(0, 2, &[0, 1]), record(1, 3, &[2])];
    assert_eq!(
        materialize(types, &labels, &records, &[id(3)]),
        Err(DataError::UnexpectedLeaf {
            site: id(3),
            leaf: "ground"
        })
    );
}

/// An optional label without a type leaves the others standing, and its
/// answer says why it has none.
#[test]
fn an_unrepresentable_optional_operand_does_not_drop_the_control() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let labels = [
        Label::Ground(a),
        Label::Ground(b),
        Label::Cons,
        Label::Tuple,
        Label::Tuple,
        Label::Primitive(Primitive::Reverse),
    ];
    let records = [record(0, 3, &[0, 2]), record(1, 4, &[0, 1]), record(2, 5, &[0])];
    let actual = materialize_with_optional(
        &crate::NullTelemetry,
        types,
        &labels,
        &records,
        &[id(0)],
        &[id(2), id(3), id(4), id(5)],
    )
    .unwrap();
    assert_eq!(actual[&id(0)], Ok(a));
    let pair = types.tuple(&[a, b]);
    assert!(types.is_equivalent(actual[&id(4)].as_ref().unwrap(), &pair));
    assert_eq!(
        [id(2), id(3), id(5)].map(|label| actual[&label]),
        [
            Err(DataError::MissingSite(id(2))),
            Err(DataError::MissingSite(id(2))),
            Err(DataError::UnexpectedLeaf {
                site: id(5),
                leaf: "ground"
            }),
        ],
        "each omitted label carries the decline that omits it: the tuple holding the siteless operand names that operand"
    );
    assert_eq!(
        materialize(types, &labels, &records, &[id(3)]),
        Err(DataError::MissingSite(id(2)))
    );
}

/// A literal binary key is typed as every binary, so the pairs build the map
/// whose binary keys hold the value: a bound on the one key written, as the
/// evidence types a key known only by its type.
#[test]
fn a_literal_binary_key_types_the_binary_key_domain() {
    let types = &mut Types::new();
    let literal_projection = types.str_t();
    let value = types.atom_lit("value");
    let labels = [
        Label::Empty,
        Label::Ground(literal_projection),
        Label::Ground(value),
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let records = [
        record(0, 3, &[1, 2]),
        record(1, 4, &[3, 0]),
        record(2, 4, &[3, 4]),
        record(3, 5, &[4]),
    ];
    let map = materialize(types, &labels, &records, &[id(5)]).unwrap()[&id(5)];
    let binary_keyed = binary_map(types, value);
    let empty = types.map_literal(&[]);
    let non_empty = types.difference(binary_keyed, empty);
    assert!(types.is_equivalent(&map, &non_empty), "{}", types.display(&map));
}

#[test]
fn a_repeated_operand_retains_value_equality_in_a_tuple() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let both = types.union(a, b);
    let labels = [Label::WholeKind(both), Label::Tuple];
    let records = [SiteRecord {
        operands: vec![SiteOperand::Label(id(0)), SiteOperand::SameValue(0)],
        ..record(0, 1, &[])
    }];
    let actual = materialize(types, &labels, &records, &[id(1)]).unwrap()[&id(1)];
    let same_a = types.tuple(&[a, a]);
    let same_b = types.tuple(&[b, b]);
    let expected = types.union(same_a, same_b);
    let crossed = types.tuple(&[a, b]);
    assert!(types.is_equivalent(&actual, &expected));
    assert!(types.is_disjoint(&actual, &crossed));
}

#[test]
fn a_binary_key_copied_into_the_payload_does_not_prove_an_independent_domain() {
    let types = &mut Types::new();
    let binary = types.str_t();
    let labels = [
        Label::Empty,
        Label::WholeKind(binary),
        Label::Tuple,
        Label::Cons,
        Label::Primitive(Primitive::FromList),
    ];
    let records = [
        SiteRecord {
            operands: vec![SiteOperand::Label(id(1)), SiteOperand::SameValue(0)],
            ..record(0, 2, &[])
        },
        record(1, 3, &[2, 0]),
        record(2, 3, &[2, 3]),
        record(3, 4, &[3]),
    ];
    assert_eq!(
        materialize(types, &labels, &records, &[id(4)]),
        Err(DataError::Unsupported(id(4)))
    );
}
