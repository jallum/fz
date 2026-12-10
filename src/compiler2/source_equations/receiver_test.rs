use super::super::adapter::RoutedStackRow;
use super::super::receiver_rows;
use super::super::stack::ArgumentSlot;
use super::{TypedStackRow, Types, publication};

#[test]
fn an_opaque_operand_does_not_enlarge_a_precise_incoming_stack() {
    let types = &mut Types::new();
    let head = types.atom_lit("frame");
    let short = types.atom_lit("short");
    let empty = types.empty_list();
    let one = types.cons_cell(head, empty);
    let two = types.cons_cell(head, one);
    let tail = types.union(empty, one);
    let overlapping = types.cons_cell(head, tail);
    let certificate = TypedStackRow {
        operands: vec![(ArgumentSlot(0), None)],
        stack: Some(overlapping),
    };
    let row = publication(types, &[short, one], ArgumentSlot(1), &certificate).unwrap();
    assert_eq!(row, [short, one]);
    assert!(types.is_disjoint(&row[1], &two));
}

#[test]
fn a_precise_stack_can_be_the_only_distinction_between_incoming_calls() {
    let types = &mut Types::new();
    let head = types.atom_lit("frame");
    let empty = types.empty_list();
    let one = types.cons_cell(head, empty);
    let two = types.cons_cell(head, one);
    let both = types.union(one, two);
    let certificate = TypedStackRow {
        operands: Vec::new(),
        stack: Some(both),
    };
    for input in [one, two] {
        assert_eq!(
            publication(types, &[input], ArgumentSlot(0), &certificate),
            Some(vec![input])
        );
    }
}

#[test]
fn a_wide_incoming_row_is_split_by_the_joint_control_products() {
    let types = &mut Types::new();
    let short = types.atom_lit("short");
    let long = types.atom_lit("long");
    let head = types.atom_lit("frame");
    let empty = types.empty_list();
    let one = types.cons_cell(head, empty);
    let two = types.cons_cell(head, one);
    let flags = types.union(short, long);
    let stack = types.list(head);
    let first = TypedStackRow {
        operands: vec![(ArgumentSlot(0), Some(short))],
        stack: Some(one),
    };
    let second = TypedStackRow {
        operands: vec![(ArgumentSlot(0), Some(long))],
        stack: Some(two),
    };
    assert_eq!(
        publication(types, &[flags, stack], ArgumentSlot(1), &first),
        Some(vec![short, one])
    );
    assert_eq!(
        publication(types, &[flags, stack], ArgumentSlot(1), &second),
        Some(vec![long, two])
    );
    assert_eq!(publication(types, &[long, stack], ArgumentSlot(1), &first), None);
    assert_eq!(
        publication(types, &[long, stack], ArgumentSlot(1), &second),
        Some(vec![long, two])
    );
}

#[test]
fn a_publisher_keeps_the_written_cells_of_each_prefix_together() {
    let types = &mut Types::new();
    let [a, b, m, n] = ["a", "b", "m", "n"].map(|symbol| types.atom_lit(symbol));
    let empty = types.empty_list();
    let m_tail = types.cons_cell(m, empty);
    let n_tail = types.cons_cell(n, empty);
    let a_m = types.cons_cell(a, m_tail);
    let b_n = types.cons_cell(b, n_tail);
    let forbidden = types.cons_cell(a, n_tail);
    let actual = types.union(a_m, b_n);
    let stack = types.union(a_m, forbidden);
    let certificate = TypedStackRow {
        operands: Vec::new(),
        stack: Some(stack),
    };

    let out = publication(types, &[actual], ArgumentSlot(0), &certificate).unwrap();
    assert!(types.is_subtype(&a_m, &out[0]));
    assert!(types.is_disjoint(&out[0], &forbidden));
}

#[test]
fn a_recursive_stack_can_still_carry_an_exact_caller_constraint() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let marker = types.atom_lit("marker");
    let empty = types.empty_list();
    let only_a = types.recursive(1, |types, recursive| {
        let tail = types.cons_cell(marker, recursive[0]);
        let more = types.cons_cell(a, tail);
        vec![types.union(empty, more)]
    })[0];
    let either = types.recursive(1, |types, recursive| {
        let tail = types.cons_cell(marker, recursive[0]);
        let a_frame = types.cons_cell(a, tail);
        let b_frame = types.cons_cell(b, tail);
        let heads = types.union(a_frame, b_frame);
        vec![types.union(empty, heads)]
    })[0];
    let certificate = TypedStackRow {
        operands: Vec::new(),
        stack: Some(either),
    };
    let out = publication(types, &[only_a], ArgumentSlot(0), &certificate).unwrap();
    let tail = types.cons_cell(marker, empty);
    let genuine = types.cons_cell(a, tail);
    let forbidden = types.cons_cell(b, tail);
    assert!(types.is_subtype(&genuine, &out[0]));
    assert!(types.is_disjoint(&out[0], &forbidden));
}

#[test]
fn a_supplied_stack_keeps_a_callers_suffix_even_without_a_scalar_discriminator() {
    use crate::compiler2::source_equations::adapter::{PublishedStackRow, PublishingSite, StackRelation};
    use crate::compiler2::source_equations::{Cycle, FamilyInputs};
    use crate::compiler2::{ActivationKey, ControlEntryId, FunctionId, RootId};
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;

    let types = &mut Types::new();
    let tag = types.atom_lit("frame");
    let saved = types.atom_lit("saved");
    let empty = types.empty_list();
    let first = types.cons_cell(saved, empty);
    let one = types.cons_cell(tag, first);
    let second = types.cons_cell(saved, one);
    let two = types.cons_cell(tag, second);
    let both = types.union(one, two);
    let function = FunctionId::from_coordinate(0);
    let site = PublishingSite {
        source: function,
        entry: ControlEntryId::from_u32(0),
        destination: function,
    };
    let family = FamilyInputs {
        cycle: Rc::new(Cycle {
            positions: BTreeMap::from([(function, ArgumentSlot(0))]),
            consumers: BTreeSet::from([function]),
            preserved: BTreeSet::new(),
        }),
        seeds: vec![(
            ActivationKey::from_inputs(RootId::for_test(0), function, &[empty], types),
            vec![empty],
            Some(Rc::new(StackRelation {
                routes: Default::default(),
                native: None,
                scalars: Default::default(),
                sites: BTreeMap::from([(
                    site,
                    vec![PublishedStackRow {
                        source_operands: vec![],
                        destination: TypedStackRow {
                            operands: vec![],
                            stack: Some(both),
                        },
                        written: 0,
                        popped: 0,
                    }],
                )]),
            })),
        )],
    };
    for (actual, excluded) in [(one, two), (two, one)] {
        let rows = family.publish(types, site, |_| Some(both), &[actual]).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(types.is_subtype(&actual, &rows[0][0]));
        assert!(types.is_disjoint(&rows[0][0], &excluded));
    }
}

#[test]
fn receiver_growth_requires_evidence_for_the_callers_other_arguments() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let both = types.union(a, b);
    let empty = types.empty_list();
    let frame = types.cons_cell(a, empty);
    let stacks = types.union(empty, frame);
    for domain in [None, Some(both)] {
        let product = RoutedStackRow {
            operands: vec![(ArgumentSlot(0), domain)],
            stack: stacks,
            partitions: vec![stacks],
        };
        assert_eq!(
            receiver_rows(types, &[a, empty], &[(ArgumentSlot(1), product)]),
            [vec![a, empty]]
        );
    }
    let supported = RoutedStackRow {
        operands: vec![(ArgumentSlot(0), Some(a))],
        stack: stacks,
        partitions: vec![stacks],
    };
    let new = receiver_rows(types, &[a, empty], &[(ArgumentSlot(1), supported)]);
    assert!(new.iter().any(|r| r == &[a, stacks]));
}

#[test]
fn one_covered_receiver_product_needs_only_one_walk() {
    let types = &mut Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let both = types.union(a, b);
    let empty = types.empty_list();
    let frame = types.cons_cell(a, empty);
    let stacks = types.union(empty, frame);
    let product = RoutedStackRow {
        operands: vec![(ArgumentSlot(0), Some(a))],
        stack: stacks,
        partitions: vec![stacks],
    };
    let bounds = [(ArgumentSlot(1), product)];
    assert_eq!(receiver_rows(types, &[a, empty], &bounds), [vec![a, stacks]]);
    let split = receiver_rows(types, &[both, empty], &bounds);
    assert!(
        split.contains(&vec![both, empty]),
        "the other input still needs its own walk"
    );
    assert!(split.contains(&vec![a, stacks]));
}
