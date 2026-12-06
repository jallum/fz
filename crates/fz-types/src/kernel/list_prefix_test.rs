use super::*;

fn prefix(types: &mut Types, fields: &[Ty], suffix: Ty) -> Ty {
    fields
        .iter()
        .rev()
        .fold(suffix, |tail, &head| types.cons_cell(head, tail))
}

#[test]
fn prefix_keeps_cells_from_the_same_alternative() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let nil = types.empty_list();
    let any = types.any();
    let aa = prefix(&mut types, &[a, a], nil);
    let bb = prefix(&mut types, &[b, b], nil);
    let input = types.union(aa, bb);

    let observed = types.list_prefix(input, 2);
    let aa = prefix(&mut types, &[a, a], any);
    let bb = prefix(&mut types, &[b, b], any);
    let expected = types.union(aa, bb);
    let crossed = prefix(&mut types, &[a, b], nil);

    assert!(
        types.is_disjoint(&observed, &crossed),
        "the two heads came from different lists"
    );
    assert!(
        types.is_equivalent(&observed, &expected),
        "both legal prefixes admit arbitrary suffixes"
    );
}

#[test]
fn prefix_applies_exclusions_before_discarding_the_suffix() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let ab = types.union(a, b);
    let any = types.any();
    let nil = types.empty_list();
    let all = prefix(&mut types, &[ab, ab], any);
    let remove_all_b = prefix(&mut types, &[a, b], any);
    let remove_only_short_b = prefix(&mut types, &[a, b], nil);

    let excluded = types.difference(all, remove_all_b);
    assert!(types.descr(&excluded).lists.iter().any(|clause| !clause.neg.is_empty()));
    let observed = types.list_prefix(excluded, 2);
    let aa = prefix(&mut types, &[a, a], any);
    let any_b_head = prefix(&mut types, &[b, ab], any);
    let expected = types.union(aa, any_b_head);
    assert!(types.is_equivalent(&observed, &expected));

    let partly_excluded = types.difference(all, remove_only_short_b);
    let observed = types.list_prefix(partly_excluded, 2);
    assert!(
        types.is_equivalent(&observed, &all),
        "a longer suffix witnesses the prefix"
    );
}

#[test]
fn prefix_requires_enough_cells_but_does_not_require_a_proper_list() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let atom_tail = types.atom_lit("improper_tail");
    let nil = types.empty_list();
    let any = types.any();
    let short = prefix(&mut types, &[a], nil);
    let improper = prefix(&mut types, &[a, b], atom_tail);
    let input = types.union(short, improper);
    let two = types.list_prefix(input, 2);
    let expected = prefix(&mut types, &[a, b], any);
    assert!(types.is_equivalent(&two, &expected));
    for value in [short, atom_tail, nil] {
        assert_no_prefix(&mut types, value, 2);
    }
    assert_no_prefix(&mut types, improper, 3);
    assert_eq!(types.list_prefix(atom_tail, 0), any);
    let none = types.none();
    assert_eq!(types.list_prefix(none, 0), none);
}

fn assert_no_prefix(types: &mut Types, input: Ty, cells: usize) {
    let projected = types.list_prefix(input, cells);
    assert!(types.is_empty(&projected));
}

#[test]
fn prefix_of_recursive_pairs_is_depth_limited_and_shares_suffix_work() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let nil = types.empty_list();
    let any = types.any();
    let repeated = types.recursive(1, |types, binders| {
        let aa = prefix(types, &[a, a], binders[0]);
        let bb = prefix(types, &[b, b], binders[0]);
        let nonempty = types.union(aa, bb);
        vec![types.union(nil, nonempty)]
    })[0];

    let projected = types.list_prefix(repeated, 3);
    let good = prefix(&mut types, &[a, a, b], any);
    let bad = prefix(&mut types, &[a, b, a], nil);
    assert!(types.is_subtype(&good, &projected));
    assert!(types.is_disjoint(&bad, &projected));

    let before = types.descr_reads();
    let long = types.list_prefix(repeated, 18);
    let reads = types.descr_reads() - before;
    assert!(!types.is_empty(&long));
    assert!(
        reads < 2_000,
        "recursive alternatives must share suffix work, read {reads}"
    );
}

#[test]
fn a_shared_head_keeps_the_alternative_suffix_prefixes() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let nil = types.empty_list();
    let any = types.any();
    let first = prefix(&mut types, &[a, a, a], nil);
    let second = prefix(&mut types, &[a, b, b], nil);
    let input = types.union(first, second);
    let projected = types.list_prefix(input, 3);
    let legal = prefix(&mut types, &[a, b, b], any);
    let crossed = prefix(&mut types, &[a, a, b], nil);

    assert!(types.is_subtype(&legal, &projected));
    assert!(types.is_disjoint(&crossed, &projected));
}
