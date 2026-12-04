use super::{Ty, Types};

#[derive(Clone, Copy, Debug)]
struct Pair {
    fields: [usize; 2],
    equal: bool,
}

impl Pair {
    fn contains(self, a: usize, b: usize) -> bool {
        self.fields[0] & (1 << a) != 0 && self.fields[1] & (1 << b) != 0 && (!self.equal || a == b)
    }

    fn intern(self, t: &mut Types, atoms: &[Ty]) -> Ty {
        let fields = self.fields.map(|mask| atoms[mask]);
        t.tuple_with_equal_fields(&fields, if self.equal { &[(0, 1)] } else { &[] })
    }
}

#[test]
fn pair_difference_and_projections_agree_with_three_atom_enumeration() {
    let mut t = Types::new();
    let atoms = [t.atom_lit("a"), t.atom_lit("b"), t.atom_lit("c")];
    let domains: [Ty; 8] = std::array::from_fn(|mask| {
        atoms
            .iter()
            .enumerate()
            .filter(|(index, _)| mask & (1 << index) != 0)
            .fold(t.none(), |domain, (_, atom)| t.union(domain, *atom))
    });
    let signatures = (1..domains.len())
        .flat_map(|left| (1..domains.len()).map(move |right| [left, right]))
        .flat_map(|fields| [false, true].map(|equal| Pair { fields, equal }))
        .map(|pair| (pair, pair.intern(&mut t, &domains)))
        .collect::<Vec<_>>();
    for &(positive, tuple) in &signatures {
        for &(negative, excluded) in &signatures {
            let mut expected = [0; 2];
            for a in 0..atoms.len() {
                for b in 0..atoms.len() {
                    if positive.contains(a, b) && !negative.contains(a, b) {
                        expected[0] |= 1 << a;
                        expected[1] |= 1 << b;
                    }
                }
            }
            let remaining = t.difference(tuple, excluded);
            assert_eq!(
                t.is_empty(&remaining),
                expected == [0, 0],
                "{positive:?} ∖ {negative:?}"
            );
            for (index, expected) in expected.into_iter().enumerate() {
                assert_eq!(
                    t.tuple_field_type(&remaining, index),
                    domains[expected],
                    "field {index} of {positive:?} ∖ {negative:?}",
                );
            }
        }
    }
}

#[test]
fn three_pairwise_disequalities_need_three_distinct_atoms() {
    let mut t = Types::new();
    let (a, b, c) = (t.atom_lit("a"), t.atom_lit("b"), t.atom_lit("c"));
    let ab = t.union(a, b);
    let abc = t.union(ab, c);

    for domain in [ab, abc] {
        let fields = [domain, ab, ab];
        let tuple = t.tuple(&fields);
        let equal01 = t.tuple_with_equal_fields(&fields, &[(0, 1)]);
        let equal02 = t.tuple_with_equal_fields(&fields, &[(0, 2)]);
        let equal12 = t.tuple_with_equal_fields(&fields, &[(1, 2)]);
        let equal = t.union(equal01, equal02);
        let equal = t.union(equal, equal12);
        let distinct = t.difference(tuple, equal);

        if domain == ab {
            assert!(t.is_empty(&distinct));
        } else {
            assert_eq!(t.tuple_projections(&distinct, 3), [c, ab, ab]);
        }
    }
}

#[test]
fn recursive_diagonal_excludes_trees_with_different_children() {
    let mut t = Types::new();
    let leaf = t.atom_lit("leaf");
    let trees = t.recursive(1, |t, names| {
        let node = t.tuple_with_equal_fields(&[names[0]; 2], &[(0, 1)]);
        vec![t.union(leaf, node)]
    })[0];
    let branch = t.tuple(&[leaf, leaf]);
    let duplicate = t.tuple(&[branch, branch]);
    let mixed = t.tuple(&[leaf, branch]);

    assert!(t.is_subtype(&duplicate, &trees));
    assert!(t.is_disjoint(&mixed, &trees));
}

#[test]
fn runtime_tuple_shape_retains_arities_that_allow_distinct_fields() {
    use crate::finite_set::FiniteSet;

    let mut t = Types::new();
    let any = t.any();
    let any_pair = t.tuple(&[any, any]);
    let diagonal = t.tuple_with_equal_fields(&[any, any], &[(0, 1)]);
    let off_diagonal = t.difference(any_pair, diagonal);
    let all_tuples = t.tuple_top();
    let outside_diagonal = t.difference(all_tuples, diagonal);
    let nested = t.tuple(&[diagonal]);
    let every_unary_tuple = t.tuple(&[any]);
    let excluded = t.union(every_unary_tuple, diagonal);
    let outside_both = t.difference(all_tuples, excluded);

    let diagonal_shapes = t.runtime_type_predicate(&diagonal).tuples;
    assert_eq!(*diagonal_shapes.arities(), FiniteSet::lit(2));
    assert!(!diagonal_shapes.is_exact());
    assert_eq!(t.exact_tuple_arity(&off_diagonal), Some(2));
    assert_eq!(
        *t.runtime_type_predicate(&off_diagonal).tuples.arities(),
        FiniteSet::lit(2)
    );
    assert!(t.runtime_type_predicate(&outside_diagonal).tuples.arities().is_any());
    assert_eq!(
        *t.runtime_type_predicate(&outside_both).tuples.arities(),
        FiniteSet::cofinite([1]),
    );
    assert_eq!(t.runtime_complement(diagonal), None);
    assert_eq!(t.runtime_complement(nested), None);
}

#[test]
fn a_wide_diagonal_subtracts_only_matching_singleton_tuples() {
    const ARITY: usize = 20;
    let mut t = Types::new();
    let (a, b, any) = (t.atom_lit("a"), t.atom_lit("b"), t.any());
    let links = (1..ARITY).map(|index| (0, index)).collect::<Vec<_>>();
    let diagonal = t.tuple_with_equal_fields(&[any; ARITY], &links);
    let duplicates = t.tuple(&[a; ARITY]);
    let mut fields = [a; ARITY];
    fields[ARITY - 1] = b;
    let one_distinct_field = t.tuple(&fields);

    let matching = t.difference(duplicates, diagonal);
    assert!(t.is_empty(&matching));

    let surviving = t.difference(one_distinct_field, diagonal);
    assert!(t.is_subtype(&one_distinct_field, &surviving));
    assert_eq!(t.tuple_projections(&surviving, ARITY), fields);
}

#[test]
fn tuple_widening_retains_shared_equality_and_widens_its_field_domain() {
    let mut t = Types::new();
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let ab = t.union(a, b);
    let left = t.tuple_with_equal_fields(&[a, a], &[(0, 1)]);
    let right = t.tuple_with_equal_fields(&[b, b], &[(0, 1)]);
    let mixed = t.tuple(&[a, b]);
    let widened = t.refine_widen(&left, &right);

    assert!(t.is_disjoint(&widened, &mixed));
    assert_eq!(t.tuple_projections(&widened, 2), [ab, ab]);

    let literal_blind = t.widen_literals(&widened);
    assert!(t.is_disjoint(&literal_blind, &mixed));
    assert_eq!(t.tuple_projections(&literal_blind, 2), [t.atom(); 2]);
}
