use super::*;

fn assert_recursive_union(z_can_repeat: bool) {
    let mut t = Types::new();
    let (int, b, c) = (t.int(), t.atom_lit("b"), t.atom_lit("c"));
    let members = t.recursive(3, |t, nodes| {
        let ix = t.cons_cell(int, nodes[0]);
        let iy = t.cons_cell(int, nodes[1]);
        let iz = t.cons_cell(int, nodes[2]);
        let x = t.union(ix, iy);
        let y = t.union(c, iz);
        let z = t.union(b, ix);
        let z = if z_can_repeat { t.union(z, iz) } else { z };
        vec![x, y, z]
    });

    // X is one or more int cells before Y. Their union admits :c and every
    // int prefix of :c or :b. :b itself needs a cell from Y before it.
    let result = t.union(members[0], members[1]);
    let endings = t.union(b, c);
    let nonempty = t.cons(int, endings);
    let expected = t.union(c, nonempty);
    let one_b = t.cons_cell(int, b);
    let two_b = t.cons_cell(int, one_b);
    let one_c = t.cons_cell(int, c);
    let non_int_head = t.cons_cell(c, b);
    assert!(t.is_equivalent(&result, &expected));
    for member in [c, one_b, two_b, one_c] {
        assert!(t.is_subtype(&member, &result), "the union lost {}", t.display(&member));
    }
    for excluded in [b, non_int_head] {
        assert!(
            t.is_disjoint(&excluded, &result),
            "the union gained {}",
            t.display(&excluded)
        );
    }
}

#[test]
fn a_union_of_mutually_recursive_tails_accepts_all_int_prefixes() {
    assert_recursive_union(true);
}

#[test]
fn a_recursive_tail_union_can_close_when_one_operand_has_no_self_edge() {
    assert_recursive_union(false);
}

#[test]
fn a_recursive_equation_can_reuse_the_finished_tree_family_it_names() {
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let tree = t.recursive(1, |t, nodes| {
        let fork = t.tuple(&[nodes[0], nodes[0]]);
        vec![t.union(int, fork)]
    })[0];
    let spelled_again = t.recursive(1, |t, nodes| {
        let fork = t.tuple(&[tree, nodes[0]]);
        vec![t.union(int, fork)]
    })[0];
    let fork = t.tuple(&[int, int]);
    let wrong_fork = t.tuple(&[int, atom]);
    for family in [tree, spelled_again] {
        assert!(t.is_subtype(&fork, &family));
        assert!(t.is_disjoint(&wrong_fork, &family));
    }
    assert!(t.is_equivalent(&spelled_again, &tree));
    assert_eq!(spelled_again, tree, "the same tree language has a single ID");
}

#[test]
fn equations_that_name_members_of_a_finished_cycle_keep_both_ids() {
    let mut t = Types::new();
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let finished = t.recursive(2, |t, nodes| {
        let pair = t.tuple(&[nodes[0], nodes[1]]);
        vec![t.union(a, pair), t.union(b, pair)]
    });
    for (left_published, right_published) in [(true, false), (false, true), (true, true)] {
        let rewritten = t.recursive(2, |t, nodes| {
            let left = if left_published { finished[0] } else { nodes[0] };
            let right = if right_published { finished[1] } else { nodes[1] };
            let x = t.tuple(&[left, nodes[1]]);
            let y = t.tuple(&[nodes[0], right]);
            vec![t.union(a, x), t.union(b, y)]
        });
        let pair = t.tuple(&[a, b]);
        for member in &rewritten {
            assert!(t.is_subtype(&pair, member));
        }
        assert!(t.is_disjoint(&a, &rewritten[1]));
        assert!(t.is_disjoint(&b, &rewritten[0]));
        assert_eq!(rewritten, finished);
    }
}

#[test]
fn a_fold_join_keeps_its_endings_through_repeated_tail_projection() {
    let mut t = Types::new();
    let (int, b, other) = (t.int(), t.atom_lit("b"), t.atom_lit("other"));
    let recursive = t.recursive(1, |t, nodes| {
        let cell = t.cons_cell(int, nodes[0]);
        vec![t.union(b, cell)]
    })[0];
    let one = t.cons_cell(int, int);
    let two = t.cons_cell(int, one);
    let three = t.cons_cell(int, two);
    let joined = t
        .clash_fold_join(recursive, three)
        .expect("the list shapes fold together");
    let first = t.list_tail_type(&joined);
    let second = t.list_tail_type(&first);
    let third = t.list_tail_type(&second);
    let fourth = t.list_tail_type(&third);
    let endings = t.union(int, b);
    let more = t.cons(int, endings);
    let expected = t.union(endings, more);
    for result in [third, fourth] {
        assert!(t.is_subtype(&int, &result));
        assert!(t.is_subtype(&b, &result));
        assert!(t.is_subtype(&one, &result));
        assert!(t.is_disjoint(&other, &result));
        assert!(t.is_equivalent(&result, &expected));
    }
}

#[test]
fn recursive_unions_accept_the_finite_paths_of_either_operand() {
    // Each bit is an int edge. Only the second and third states have an
    // ending. The membership oracle follows the edges of the written grammar.
    let endings = [None, Some(1), Some(2)];
    let edge_sets = [1u8, 3, 4, 5];
    for x in edge_sets {
        for y in edge_sets {
            for z in edge_sets {
                let edges = [x, y, z];
                let mut t = Types::new();
                let int = t.int();
                let atoms = [t.atom_lit("a"), t.atom_lit("b"), t.atom_lit("c")];
                let members = t.recursive(3, |t, names| {
                    (0..3)
                        .map(|state| {
                            let mut body = endings[state].map_or(t.none(), |end| atoms[end]);
                            for (next, name) in names.iter().enumerate() {
                                if edges[state] & (1 << next) != 0 {
                                    let cell = t.cons_cell(int, *name);
                                    body = t.union(body, cell);
                                }
                            }
                            body
                        })
                        .collect()
                });
                for (left, right) in [(0, 1), (0, 2), (1, 2)] {
                    let joined = t.union(members[left], members[right]);
                    let mut states = (1 << left) | (1 << right);
                    let mut values = atoms;
                    for depth in 0..6 {
                        for (end, value) in values.iter_mut().enumerate() {
                            let expected =
                                (0..3).any(|state| states & (1 << state) != 0 && endings[state] == Some(end));
                            assert_eq!(
                                t.is_subtype(value, &joined),
                                expected,
                                "edges {edges:?}, roots {left}/{right}, ending {end}, depth {depth}"
                            );
                            *value = t.cons_cell(int, *value);
                        }
                        states = (0..3)
                            .filter(|state| states & (1 << state) != 0)
                            .fold(0, |next, state| next | edges[state]);
                    }
                }
            }
        }
    }
}
