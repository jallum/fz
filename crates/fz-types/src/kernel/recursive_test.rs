use super::*;
use crate::kernel::addressed::AddrStep;
use crate::kernel::{ClassReach, KeyCollapse, Sigma, Types};
use crate::{MapKey, MapTypeEntry, MapTypeKey};

#[test]
fn settling_a_node_only_copies_its_payload_for_the_semantic_snapshot() {
    use crate::allocation_probe::allocations_during;
    let mut t = Types::new();
    let mut node = Descr::unbranded();
    let literals = 128;
    node.atoms.values.extend((0..literals).map(|i| format!("atom_{i}")));
    let graph = vec![node];
    let (settled, allocations) = allocations_during(|| t.settle(graph));
    assert_eq!(settled[0].atoms.values.len(), literals);
    // One snapshot copies each string and the tree holding them. A second
    // full payload copy would already cost two allocations per literal.
    assert!(
        allocations < 2 * literals,
        "{allocations} allocations to settle {literals} literals"
    );
}

/// `T = nil | {int, T, T}`: a binary tree of ints.
fn tree(t: &mut Types) -> Ty {
    t.recursive(1, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let node = t.tuple(&[int, me[0], me[0]]);
        vec![t.union(nil, node)]
    })[0]
}

/// `R = :start | {int, R}`: what `build(n) = {n, build(n - 1)}` returns.
fn chain(t: &mut Types) -> Ty {
    t.recursive(1, |t, me| {
        let (start, int) = (t.atom_lit("start"), t.int());
        let link = t.tuple(&[int, me[0]]);
        vec![t.union(start, link)]
    })[0]
}

/// Two equations written the same are one type. Each heads a cell of the
/// other's, and the two cells go on differently, so once the equations are
/// one type it heads two of its own cells:
/// `T = int | [T | [binary]] | [T | [atom]]`. That is the type the one
/// equation writes, though the two writings need not share an id.
#[test]
fn equations_written_the_same_that_head_each_others_cells_have_a_solution() {
    let mut t = Types::new();
    let solved = t.recursive(2, |t, unknowns| {
        let (int, binary, atom, empty) = (t.int(), t.str_t(), t.atom(), t.empty_list());
        let binaries = t.cons_cell(binary, empty);
        let atoms = t.cons_cell(atom, empty);
        let first = t.cons_cell(unknowns[0], binaries);
        let second = t.cons_cell(unknowns[1], atoms);
        let cells = t.union(first, second);
        let body = t.union(int, cells);
        vec![body, body]
    });
    assert_eq!(solved[0], solved[1], "two equations written the same have one solution");
    let nested = {
        let (int, binary, atom, empty) = (t.int(), t.str_t(), t.atom(), t.empty_list());
        let binaries = t.cons_cell(binary, empty);
        let atoms = t.cons_cell(atom, empty);
        let inner = t.cons_cell(int, binaries);
        t.cons_cell(inner, atoms)
    };
    assert!(
        t.is_subtype(&nested, &solved[0]),
        "`{}` does not hold `{}`",
        t.display(&solved[0]),
        t.display(&nested)
    );
    let written_once = t.recursive(1, |t, me| {
        let (int, binary, atom, empty) = (t.int(), t.str_t(), t.atom(), t.empty_list());
        let binaries = t.cons_cell(binary, empty);
        let atoms = t.cons_cell(atom, empty);
        let first = t.cons_cell(me[0], binaries);
        let second = t.cons_cell(me[0], atoms);
        let cells = t.union(first, second);
        vec![t.union(int, cells)]
    })[0];
    assert!(
        t.is_equivalent(&written_once, &solved[0]),
        "`{}` written as two equations is not `{}` written as one",
        t.display(&solved[0]),
        t.display(&written_once)
    );
}

/// Three equations that hold one another as the heads of cells, two of them
/// written the same and the third lacking one member, are one system with a
/// solution: nested character data whose pieces are lists of the same data.
#[test]
fn equations_that_hold_one_another_as_heads_have_a_solution() {
    let mut t = Types::new();
    let solved = t.recursive(3, |t, unknowns| {
        let (int, binary, empty) = (t.int(), t.str_t(), t.empty_list());
        let no = t.atom_lit("no");
        let binary_or_no = t.union(binary, no);
        let pair = t.cons_cell(binary, binary_or_no);
        let rest = t.union(binary_or_no, pair);
        let ints = t.cons_cell(int, empty);
        let three = {
            let two = t.cons_cell(int, ints);
            t.cons_cell(int, two)
        };
        let after_three = {
            let inner = t.cons_cell(three, binary);
            let middle = t.cons_cell(binary, inner);
            t.cons_cell(three, middle)
        };
        let up_to_four = {
            let one_or_none = t.union(empty, ints);
            let two = t.cons_cell(int, one_or_none);
            let two_or_none = t.union(empty, two);
            let three = t.cons_cell(int, two_or_none);
            t.cons_cell(int, three)
        };
        let after_four = t.cons_cell(up_to_four, binary);
        let other_rest = t.union(after_four, after_three);
        let first = t.cons_cell(unknowns[0], rest);
        let second = t.cons_cell(unknowns[1], rest);
        let third = t.cons_cell(unknowns[2], other_rest);
        let shared = {
            let two = t.union(first, second);
            t.union(two, third)
        };
        let with_ints = t.union(shared, ints);
        vec![with_ints, shared, with_ints]
    });
    assert_eq!(solved[0], solved[2], "two equations written the same have one solution");
    assert!(t.is_subtype(&solved[1], &solved[0]));
}

#[test]
fn a_recursive_type_names_itself_where_it_repeats() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let (int, any) = (t.int(), t.any());
    let node_shape = t.tuple(&[any, any, any]);
    let node = t.tuple(&[int, tree, tree]);
    assert_eq!(
        t.intersect(tree, node_shape),
        node,
        "a tree that is a tuple is a node whose children are trees"
    );
    assert!(!t.is_empty(&tree));
}

#[test]
fn an_equation_with_no_way_out_denotes_nothing() {
    let mut t = Types::new();
    let endless = t.recursive(1, |t, me| {
        let int = t.int();
        vec![t.tuple(&[int, me[0]])]
    })[0];
    assert_eq!(
        endless,
        t.none(),
        "a value is finite, so {{int, X}} with nothing else in X has no value"
    );
}

#[test]
fn one_meaning_has_one_id_however_it_is_written() {
    let mut t = Types::new();
    let first = tree(&mut t);
    let second = tree(&mut t);
    assert_eq!(first, second, "the same equation built twice");
    let spelled_out = t.recursive(1, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let node = t.tuple(&[int, me[0], me[0]]);
        let leaf = t.tuple(&[int, nil, nil]);
        let some = t.union(nil, leaf);
        vec![t.union(some, node)]
    })[0];
    assert_eq!(
        first, spelled_out,
        "a leaf node is already a node whose children are trees"
    );
    let twins = t.recursive(2, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let a = t.tuple(&[int, me[1], me[1]]);
        let b = t.tuple(&[int, me[0], me[0]]);
        vec![t.union(nil, a), t.union(nil, b)]
    });
    assert_eq!(twins, vec![first, first], "two names for one tree are one tree");
}

#[test]
fn a_union_that_adds_nothing_returns_the_recursive_type() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let (nil, int) = (t.nil(), t.int());
    assert_eq!(t.union(tree, nil), tree);
    let node = t.tuple(&[int, tree, tree]);
    assert_eq!(t.union(tree, node), tree, "one unfolding is already inside");
    let leaf = t.tuple(&[int, nil, nil]);
    assert_eq!(t.union(tree, leaf), tree);
    let unfolded = t.union(nil, node);
    assert_eq!(unfolded, tree, "nil | {{int, T, T}} is T");
}

#[test]
fn subtyping_follows_the_equation() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let (nil, int, any) = (t.nil(), t.int(), t.any());
    let node = t.tuple(&[int, tree, tree]);
    assert!(t.is_subtype(&node, &tree));
    let shallow = t.tuple(&[int, any, any]);
    let shallow = t.union(nil, shallow);
    assert!(
        t.is_subtype(&tree, &shallow),
        "every tree is nil or a 3-tuple led by an int"
    );
    assert!(!t.is_subtype(&shallow, &tree), "{{1, :x, :x}} is not a tree");
    let tuples = t.tuple_top();
    assert!(!t.is_subtype(&tree, &tuples), "nil is a tree");
}

#[test]
fn subtyping_between_two_recursive_types_terminates() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    // Trees whose leaves all sit at an even depth.
    let even = t.recursive(2, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let even = t.tuple(&[int, me[1], me[1]]);
        let odd = t.tuple(&[int, me[0], me[0]]);
        vec![t.union(nil, even), odd]
    })[0];
    assert!(t.is_subtype(&even, &tree));
    assert!(
        !t.is_subtype(&tree, &even),
        "{{1, nil, nil}} has its leaves at depth one"
    );
    assert_eq!(t.intersect(tree, even), even);
    assert_eq!(t.union(tree, even), tree);
}

#[test]
fn a_list_can_hold_itself() {
    let mut t = Types::new();
    let nested = t.recursive(1, |t, me| {
        let int = t.int();
        let list = t.list(me[0]);
        vec![t.union(int, list)]
    })[0];
    let int = t.int();
    let one = t.list(int);
    let deeper = t.list(one);
    assert!(t.is_subtype(&deeper, &nested), "[[1]] is an int or a list of them");
    let atom = t.atom_lit("x");
    let wrong = t.list(atom);
    assert!(!t.is_subtype(&wrong, &nested));
}

#[test]
fn a_cycle_through_two_shapes_is_one_cluster() {
    let mut t = Types::new();
    let chain = chain(&mut t);
    let pair = t.recursive(2, |t, me| {
        let (start, int) = (t.atom_lit("start"), t.int());
        let a = t.tuple(&[int, me[1]]);
        let b = t.tuple(&[int, me[0]]);
        vec![t.union(start, a), t.union(start, b)]
    });
    assert_eq!(pair, vec![chain, chain]);
    let alternating = t.recursive(2, |t, me| {
        let (start, int, x) = (t.atom_lit("start"), t.int(), t.atom_lit("x"));
        let a = t.tuple(&[int, me[1]]);
        let b = t.tuple(&[x, me[0]]);
        vec![t.union(start, a), b]
    });
    assert_ne!(alternating[0], alternating[1]);
    assert!(
        !t.is_subtype(&alternating[0], &chain),
        "{{:x, ...}} is not a chain link"
    );
}

#[test]
fn a_recursive_type_is_displayed_with_its_binder() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    assert_eq!(t.display(&tree), "μt. :nil | {int, t, t}");
    let int = t.int();
    let held = t.tuple(&[int, tree]);
    assert_eq!(t.display(&held), "{int, μt. :nil | {int, t, t}}");
}

#[test]
fn recursive_types_have_a_total_storage_order() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let chain = chain(&mut t);
    let forward = t.cmp_ty(tree, chain);
    assert_ne!(forward, std::cmp::Ordering::Equal);
    assert_eq!(t.cmp_ty(chain, tree), forward.reverse());
    assert_eq!(t.cmp_ty(tree, tree), std::cmp::Ordering::Equal);
}

#[test]
fn an_operation_that_meets_itself_builds_a_recursive_type() {
    let mut t = Types::new();
    let labelled = |t: &mut Types, label: &str| {
        let label = t.atom_lit(label);
        t.recursive(1, |t, me| {
            let (nil, int) = (t.nil(), t.int());
            let key = t.union(int, label);
            let node = t.tuple(&[key, me[0], me[0]]);
            vec![t.union(nil, node)]
        })[0]
    };
    let a = labelled(&mut t, "a");
    let b = labelled(&mut t, "b");
    assert!(!t.is_subtype(&a, &b) && !t.is_subtype(&b, &a));
    let both = t.intersect(a, b);
    let tree = tree(&mut t);
    assert_eq!(
        both, tree,
        "a tree keyed by ints or :a, that is also keyed by ints or :b, is keyed by ints"
    );
}

/// `T = nil | {label, T, T}`.
fn labelled_tree(t: &mut Types, label: Ty) -> Ty {
    t.recursive(1, |t, me| {
        let nil = t.nil();
        let node = t.tuple(&[label, me[0], me[0]]);
        vec![t.union(nil, node)]
    })[0]
}

#[test]
fn widening_literals_maps_every_unfolding() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let tree = labelled_tree(&mut t, a);
    let atom = t.atom();
    let widened = t.recursive(1, |t, me| {
        let node = t.tuple(&[atom, me[0], me[0]]);
        vec![t.union(atom, node)]
    })[0];
    assert_eq!(t.widen_literals(&tree), widened, "every :a and every nil reads as atom");
}

#[test]
fn readings_that_change_nothing_return_the_recursive_type() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    assert_eq!(t.runtime_reading(&tree), tree);
    assert_eq!(t.value_lane_repr(tree), tree);
    assert_eq!(t.structural_surface(tree), tree);
    assert_eq!(t.erase_closure_identity(&tree), tree);
    assert_eq!(t.fold_self_nested_closures(&tree), tree);
}

#[test]
fn closure_folding_leaves_closure_free_recursion_unopened() {
    let mut types = Types::new();
    let tree = tree(&mut types);
    let before = types.descr_reads();
    assert_eq!(types.fold_self_nested_closures(&tree), tree);
    assert_eq!(
        types.descr_reads(),
        before,
        "a recursive type without closures needs no equation walk"
    );
}

#[test]
fn runtime_value_overlap_reads_labels_through_recursive_unfoldings() {
    let mut t = Types::new();
    let nil = t.nil();
    let int = t.int();
    let text = t.str_t();
    let first_mint = t.mint_brand(int, "first");
    let second_mint = t.mint_brand(int, "second");
    let text_mint = t.mint_brand(text, "text");
    let mut branches = |node| {
        let tree = labelled_tree(&mut t, node);
        t.difference(tree, nil)
    };
    let first_tree = branches(first_mint);
    let second_tree = branches(second_mint);
    let text_tree = branches(text_mint);
    assert!(
        !t.is_value_disjoint(&first_tree, &second_tree),
        "both recursive types contain {{7, nil, nil}}"
    );
    assert!(
        t.is_value_disjoint(&first_tree, &text_tree),
        "each non-leaf has a numeric or string label, respectively"
    );
}

#[test]
fn instantiating_a_recursive_type_substitutes_every_unfolding() {
    let mut t = Types::new();
    let alpha = t.type_var(TypeVarId(7));
    let generic = labelled_tree(&mut t, alpha);
    let int = t.int();
    let mut sigma = Sigma::default();
    sigma.insert(TypeVarId(7), int);
    let tree = tree(&mut t);
    assert_eq!(t.instantiate(&generic, &sigma), tree);
}

#[test]
fn the_runtime_envelope_of_a_recursive_type_is_recursive() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    assert_eq!(
        t.runtime_type_test_envelope(tree),
        tree,
        "a tree of ints is testable as it stands"
    );
    let before = t.interner.recursion.refinements;
    assert_eq!(t.runtime_envelope(tree), tree);
    assert_eq!(
        t.interner.recursion.refinements, before,
        "a closed tree already has its semantic projection"
    );
    let alpha = t.type_var(TypeVarId(7));
    let generic = labelled_tree(&mut t, alpha);
    let envelope = t.runtime_envelope(generic);
    assert!(!t.has_vars(&envelope), "the envelope reads every variable away");
    assert!(
        t.is_subtype(&tree, &envelope),
        "and still holds every tree a variable could stand for"
    );
}

#[test]
fn refining_a_recursive_type_by_itself_is_itself() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let int = t.int();
    let node = t.tuple(&[int, tree, tree]);
    assert_eq!(t.refine_widen(&tree, &tree), tree);
    let refined = t.refine_widen(&node, &tree);
    assert!(t.is_subtype(&node, &refined) && t.is_subtype(&tree, &refined));
}

#[test]
fn a_variable_inside_a_recursive_type_is_addressed_at_its_first_occurrence() {
    let mut t = Types::new();
    let alpha = t.type_var(TypeVarId(7));
    let generic = labelled_tree(&mut t, alpha);
    let mut inputs = [generic, alpha];
    t.address_inputs(&mut inputs);
    let [tree, repeat] = inputs;
    let named = t.free_var_ids(&tree);
    assert_eq!(named.len(), 1, "one variable, however many unfoldings hold it");
    assert_eq!(t.free_var_ids(&repeat), named, "a repeat reuses the first address");
    assert!(t.ctx().attrs(&tree).recursive());
}

/// `V = {int, [V]}`: a node with a list of children, every one a node.
fn rose(t: &mut Types) -> Ty {
    t.recursive(1, |t, me| {
        let int = t.int();
        let children = t.list(me[0]);
        vec![t.tuple(&[int, children])]
    })[0]
}

#[test]
fn a_path_stops_at_a_recursive_type() {
    let mut t = Types::new();
    let rose = rose(&mut t);
    let int = t.int();
    let held = t.tuple(&[int, rose]);
    let path = [AddrStep::Param(0)];
    for reach in [ClassReach::Freight, ClassReach::Demanded, ClassReach::Returned] {
        let class = t.convergence_class_at(&held, &path, reach, KeyCollapse::Recursive);
        assert_eq!(class, held, "the recursive type stands whole where the path entered it");
    }
    assert_eq!(t.convergence_class(&held), held);
}

#[test]
fn a_runtime_test_reads_a_recursive_type_to_its_first_back_edge() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let is_tree = t.runtime_type_predicate(&tree);
    let (nil, int, atom, any) = (t.nil(), t.int(), t.atom(), t.any());
    let cut = t.tuple(&[int, any, any]);
    let cut = t.union(nil, cut);
    assert!(
        is_tree.contained_in(&t.runtime_type_predicate(&cut)),
        "never coarser than the type a depth cut leaves behind"
    );
    let wrong_label = t.tuple(&[atom, tree, tree]);
    let is_wrong = t.runtime_type_predicate(&wrong_label);
    assert!(
        !is_wrong.overlaps(&is_tree),
        "the root is read in full: {{:x, _, _}} is no tree"
    );
    let node = t.tuple(&[int, tree, tree]);
    assert!(t.runtime_type_predicate(&node).contained_in(&is_tree));
}

#[test]
fn the_canonical_form_of_a_recursive_type_is_the_same_in_every_world() {
    let labels = |_| String::new();
    let render = |build: fn(&mut Types) -> Ty| {
        let mut t = Types::new();
        let _unrelated = chain(&mut t);
        let ty = build(&mut t);
        crate::kernel::canon::TyCanon::new(&labels).render(&t, ty)
    };
    let tree_text = render(tree);
    assert_eq!(
        tree_text,
        render(|t| {
            let tree = tree(t);
            let (nil, int) = (t.nil(), t.int());
            let leaf = t.tuple(&[int, nil, nil]);
            t.union(leaf, tree)
        })
    );
    assert_ne!(tree_text, render(chain));
    assert!(tree_text.contains('μ'), "{tree_text}");
}

#[test]
fn the_canonical_form_names_a_list_that_holds_itself() {
    let labels = |_| String::new();
    let mut t = Types::new();
    let nested = t.recursive(1, |t, me| {
        let int = t.int();
        let list = t.list(me[0]);
        vec![t.union(int, list)]
    })[0];
    let text = crate::kernel::canon::TyCanon::new(&labels).render(&t, nested);
    assert!(text.ends_with("μt. int | list(t)"), "{text}");
}

/// Every type reachable from `member` without passing through it, in the
/// order found: the types a walk that stops at members would still visit.
fn reachable_outside(t: &Types, member: Ty) -> Vec<Ty> {
    let mut seen: Vec<Ty> = Vec::new();
    let mut stack: Vec<Ty> = t.descr(&member).children().map(|(child, _)| child).collect();
    while let Some(ty) = stack.pop() {
        if ty == member || seen.contains(&ty) {
            continue;
        }
        seen.push(ty);
        stack.extend(t.descr(&ty).children().map(|(child, _)| child));
    }
    seen
}

/// A type that is `member` or names it, counting the member itself.
fn names(t: &Types, ty: Ty, member: Ty) -> bool {
    ty == member || t.descr(&ty).children().any(|(child, _)| child == member)
}

/// `M = :x | {M, :g} | {:x | {:x, :f}, :f}`: the `{M, :g}` rectangle and the
/// `{_, :f}` rectangle share a shape, and `:x | {:x, :f}` lies inside `M`, so
/// carving them builds a coordinate that names `M` while `M` is committing.
fn a_member_beside_a_rectangle_it_contains(t: &mut Types) -> Ty {
    t.recursive(1, |t, me| {
        let (x, f, g) = (t.atom_lit("x"), t.atom_lit("f"), t.atom_lit("g"));
        let inner = t.tuple(&[x, f]);
        let held = t.union(x, inner);
        let beside = t.tuple(&[held, f]);
        let wrapped = t.tuple(&[me[0], g]);
        let leaf = t.union(x, beside);
        vec![t.union(leaf, wrapped)]
    })[0]
}

#[test]
fn a_member_carved_against_a_rectangle_it_contains_is_one_type() {
    let mut t = Types::new();
    let member = a_member_beside_a_rectangle_it_contains(&mut t);
    let (x, f, g) = (t.atom_lit("x"), t.atom_lit("f"), t.atom_lit("g"));
    let xf = t.tuple(&[x, f]);
    let unfolded = {
        let held = t.union(x, xf);
        let beside = t.tuple(&[held, f]);
        let wrapped = t.tuple(&[member, g]);
        let leaf = t.union(x, beside);
        t.union(leaf, wrapped)
    };
    assert!(
        t.is_subtype(&unfolded, &member) && t.is_subtype(&member, &unfolded),
        "a recursive type is its own one-step unfolding"
    );
    let deep = {
        let once = t.tuple(&[xf, f]);
        let twice = t.tuple(&[once, g]);
        t.tuple(&[twice, g])
    };
    assert!(
        t.is_subtype(&deep, &member),
        "{{{{{{{{:x, :f}}, :f}}, :g}}, :g}} is built by the equation"
    );
    let stranger = t.atom_lit("y");
    let wrong = t.tuple(&[stranger, g]);
    assert!(
        !t.is_subtype(&wrong, &member),
        "{{:y, :g}} is not built by the equation"
    );
}

#[test]
fn no_type_built_beside_a_committed_member_reaches_back_to_it() {
    let mut t = Types::new();
    let member = a_member_beside_a_rectangle_it_contains(&mut t);
    let outside = reachable_outside(&t, member);
    let offenders: Vec<Ty> = outside
        .into_iter()
        .filter(|ty| !t.interner.recursion.is_member(*ty) && names(&t, *ty, member))
        .collect();
    assert!(
        offenders.is_empty(),
        "a cycle through the member runs through members only: {:?}",
        offenders.iter().map(|ty| t.display(ty)).collect::<Vec<_>>()
    );
}

/// `F = (label, F) -> result`: a callable that is handed itself.
fn self_applying(t: &mut Types, label: Ty, result: Ty) -> Ty {
    t.recursive(1, |t, me| vec![t.arrow(&[label, me[0]], result)])[0]
}

#[test]
fn a_substitution_walk_over_a_type_that_names_itself_ends_and_binds_what_one_unfolding_binds() {
    let mut t = Types::new();
    let (alpha, beta) = (t.type_var(TypeVarId(1)), t.type_var(TypeVarId(2)));
    let pattern = self_applying(&mut t, alpha, beta);
    let (int, bool_t) = (t.int(), t.bool());
    let witness = self_applying(&mut t, int, bool_t);
    let mut sigma = Sigma::default();
    t.collect_instantiation_subst(&pattern, &witness, &mut sigma);
    assert_eq!(sigma.len(), 2);
    assert_eq!(sigma[&TypeVarId(1)], int);
    assert_eq!(sigma[&TypeVarId(2)], bool_t);
}

#[test]
fn the_runtime_envelope_of_a_callable_that_is_handed_itself_ends() {
    let mut t = Types::new();
    let (alpha, beta) = (t.type_var(TypeVarId(1)), t.type_var(TypeVarId(2)));
    let generic = self_applying(&mut t, alpha, beta);
    let envelope = t.runtime_envelope(generic);
    assert!(
        t.is_subtype(&generic, &envelope),
        "the envelope holds what it was read from"
    );
    let (int, bool_t) = (t.int(), t.bool());
    let ground = self_applying(&mut t, int, bool_t);
    let test = t.runtime_type_test_envelope(ground);
    assert!(t.is_subtype(&ground, &test), "and so does the type test's reading");
}

#[test]
fn erasing_closure_identity_of_a_closure_that_captures_its_own_type_ends() {
    let mut t = Types::new();
    let chain = t.recursive(1, |t, me| {
        let nil = t.nil();
        let link = t.closure_lit(crate::kernel::ClosureTarget(1), vec![me[0]], 1);
        vec![t.union(nil, link)]
    })[0];
    let erased = t.erase_closure_identity(&chain);
    assert_eq!(
        t.erase_closure_identity(&erased),
        erased,
        "erasing is idempotent on the recursive result"
    );
}

/// `[] | cons(int, X)` spelled every way production code reaches it.
fn proper_int_list_spellings(t: &mut Types) -> Vec<(&'static str, Ty)> {
    let (int, empty) = (t.int(), t.empty_list());
    vec![
        (
            "[] | cons(int, X)",
            t.recursive(1, |t, me| {
                let cell = t.cons(int, me[0]);
                vec![t.union(empty, cell)]
            })[0],
        ),
        (
            "possibly_empty_cons(int, X)",
            t.recursive(1, |t, me| vec![t.possibly_empty_cons(int, me[0])])[0],
        ),
        (
            "possibly_empty_cons(int, X | [])",
            t.recursive(1, |t, me| {
                let tail = t.union(me[0], empty);
                vec![t.possibly_empty_cons(int, tail)]
            })[0],
        ),
        (
            "[int] | cons(int, X)",
            t.recursive(1, |t, me| {
                let proper = t.list(int);
                let cell = t.cons(int, me[0]);
                vec![t.union(proper, cell)]
            })[0],
        ),
        (
            "[] | cons(int, X | [])",
            t.recursive(1, |t, me| {
                let tail = t.union(me[0], empty);
                let cell = t.cons(int, tail);
                vec![t.union(empty, cell)]
            })[0],
        ),
    ]
}

#[test]
fn a_list_whose_only_recursion_is_its_own_tail_is_the_plain_list_type() {
    let mut t = Types::new();
    let int = t.int();
    let plain = t.list(int);
    for (spelling, ty) in proper_int_list_spellings(&mut t) {
        assert_eq!(ty, plain, "{spelling} is the proper lists of int");
        assert!(t.is_subtype(&ty, &plain), "{spelling} <: [int]");
        assert!(t.is_subtype(&plain, &ty), "[int] <: {spelling}");
    }
}

#[test]
fn clauses_that_all_return_to_the_binder_are_the_plain_list_type_they_spell() {
    let mut t = Types::new();
    let (int, binary, empty) = (t.int(), t.str_t(), t.empty_list());
    let ends = t.union(binary, empty);
    let ints = t.list(int);
    let element = {
        let nested = t.union(binary, ints);
        t.union(nested, int)
    };
    let plain = {
        let cell = t.possibly_empty_cons(element, ends);
        t.union(binary, cell)
    };
    let mixed = t.recursive(1, |t, me| {
        let bins_and_ints = t.union(binary, ints);
        let first = t.possibly_empty_cons(bins_and_ints, me[0]);
        let second = t.possibly_empty_cons(int, me[0]);
        let cells = t.union(first, second);
        vec![t.union(binary, cells)]
    })[0];
    assert_eq!(
        mixed, plain,
        "every clause returns to X, so any cell may follow any cell"
    );
    assert!(t.is_subtype(&mixed, &plain) && t.is_subtype(&plain, &mixed));

    let one_clause = t.recursive(1, |t, me| {
        let cell = t.possibly_empty_cons(int, me[0]);
        vec![t.union(binary, cell)]
    })[0];
    let one_clause_plain = {
        let cell = t.possibly_empty_cons(int, ends);
        t.union(binary, cell)
    };
    assert_eq!(one_clause, one_clause_plain);

    let non_empty = {
        let proper = t.non_empty_list(binary);
        let element = t.union(binary, proper);
        t.recursive(1, |t, me| {
            let cell = t.cons(element, me[0]);
            vec![t.union(binary, cell)]
        })[0]
    };
    let non_empty_plain = {
        let proper = t.non_empty_list(binary);
        let element = t.union(binary, proper);
        let cell = t.cons(element, binary);
        t.union(binary, cell)
    };
    assert_eq!(non_empty, non_empty_plain, "a non-empty chain ending in a binary");
}

#[test]
fn chardata_whose_terminator_is_itself_reads_as_chardata_ending_in_an_int_binary_or_nothing() {
    let mut t = Types::new();
    let (int, binary, empty) = (t.int(), t.str_t(), t.empty_list());
    let atoms = t.union(int, binary);
    let self_ended = t.recursive(1, |t, me| {
        let cell = t.possibly_empty_cons(me[0], me[0]);
        vec![t.union(atoms, cell)]
    })[0];
    let folded_end = t.recursive(1, |t, me| {
        let ends = t.union(atoms, empty);
        let cell = t.possibly_empty_cons(me[0], ends);
        vec![t.union(atoms, cell)]
    })[0];
    assert_eq!(self_ended, folded_end);
}

#[test]
fn a_list_whose_elements_recurse_stays_apart_from_the_plain_list() {
    let mut t = Types::new();
    let nested = t.recursive(1, |t, me| {
        let int = t.int();
        let held = t.list(me[0]);
        vec![t.union(int, held)]
    })[0];
    let int = t.int();
    let plain = t.list(int);
    assert_ne!(nested, plain);
    assert!(!t.is_subtype(&nested, &plain), "[[1]] is not a list of ints");
    assert!(t.is_subtype(&plain, &nested), "[1] is a list of ints or lists");
}

#[test]
fn a_list_with_no_base_denotes_nothing_whatever_its_tail() {
    let mut t = Types::new();
    let int = t.int();
    let endless = t.recursive(1, |t, me| vec![t.cons(int, me[0])])[0];
    assert_eq!(endless, t.none());
}

#[test]
fn a_solved_list_type_is_what_the_constructors_build_from_it() {
    let mut t = Types::new();
    let (int, binary, empty) = (t.int(), t.str_t(), t.empty_list());
    let ints = t.list(int);
    let nested = t.recursive(1, |t, me| {
        let cell = t.possibly_empty_cons(me[0], me[0]);
        let leaf = t.union(binary, ints);
        vec![t.union(leaf, cell)]
    })[0];
    let rebuilt = {
        let cell = t.possibly_empty_cons(nested, nested);
        let leaf = t.union(binary, ints);
        t.union(leaf, cell)
    };
    assert_eq!(
        rebuilt,
        nested,
        "a tail with two clauses is folded the way a ground tail is: {} vs {}",
        t.display(&rebuilt),
        t.display(&nested)
    );
    let x_then_ints = t.cons(nested, ints);
    assert!(
        t.is_subtype(&x_then_ints, &nested),
        "[x, 1] is in it: its first cell and its tail are each in it"
    );
    let int_then_list = {
        let inner = t.cons(nested, empty);
        t.cons(int, inner)
    };
    assert!(
        !t.is_subtype(&int_then_list, &nested),
        "[1, x] is not in it: its first cell is neither a binary, a list nor a cell"
    );
    let non_empty_ints = t.non_empty_list(int);
    let leaf = t.union(binary, non_empty_ints);
    let non_empty = t.recursive(1, |t, me| {
        let cell = t.cons(me[0], me[0]);
        vec![t.union(leaf, cell)]
    })[0];
    let non_empty_rebuilt = {
        let cell = t.cons(non_empty, non_empty);
        t.union(leaf, cell)
    };
    assert_eq!(non_empty_rebuilt, non_empty);
}

/// A question whose answer is kept no longer than its own root proof.
fn unfinished() -> AnswerLifetime {
    AnswerLifetime::Root
}

fn question(t: &Types, ty: Ty) -> Question<&Descr> {
    Question::Empty(t.descr(&ty))
}

/// Each equation takes two operands from the three variables, false and true.
/// Short-circuiting makes operand order observable to the proof table.
#[derive(Clone, Copy, Debug)]
struct Equation {
    left: usize,
    right: usize,
    conjunction: bool,
}

impl Equation {
    fn evaluate(self, mut operand: impl FnMut(usize) -> bool) -> bool {
        if self.conjunction {
            operand(self.left) && operand(self.right)
        } else {
            operand(self.left) || operand(self.right)
        }
    }
}

#[test]
fn cached_and_fresh_recursive_proofs_agree_with_the_greatest_fixed_point() {
    fn prove(index: usize, graph: &[Equation; 3], keys: &[Question<&Descr>; 3], recursion: &Recursion) -> bool {
        match index {
            3 => false,
            4 => true,
            _ => recursion.assume(keys[index], unfinished, || {
                graph[index].evaluate(|child| prove(child, graph, keys, recursion))
            }),
        }
    }

    let mut types = Types::new();
    let keys = [types.int(), types.nil(), types.empty_list()].map(|ty| question(&types, ty));
    let cached = Recursion::default();
    let fresh = Recursion::default();
    fresh.questions.borrow_mut().forgetful = true;

    let equations: [Equation; 50] = std::array::from_fn(|i| Equation {
        left: i % 5,
        right: (i / 5) % 5,
        conjunction: i >= 25,
    });
    for a in equations {
        for b in equations {
            for c in equations {
                let graph = [a, b, c];
                let mut fixed = [true; 3];
                loop {
                    let operands = [fixed[0], fixed[1], fixed[2], false, true];
                    let next = graph.map(|equation| equation.evaluate(|i| operands[i]));
                    if next == fixed {
                        break;
                    }
                    fixed = next;
                }
                for (root, expected) in fixed.into_iter().enumerate() {
                    for table in [&cached, &fresh] {
                        assert_eq!(prove(root, &graph, &keys, table), expected, "root {root} in {graph:?}");
                    }
                }
            }
        }
    }
}

/// Ask a deciding closure's question and count how often it was really decided.
fn decided<'a>(
    recursion: &'a Recursion,
    question: &'a Question<&Descr>,
    decisions: &'a std::cell::Cell<u32>,
    walk: impl FnOnce() -> bool + 'a,
) -> bool {
    recursion.assume(*question, unfinished, || {
        decisions.set(decisions.get() + 1);
        walk()
    })
}

#[test]
fn a_question_that_leaned_on_no_open_question_is_decided_once_per_root() {
    let mut t = Types::new();
    let (int, str_t) = (t.int(), t.str_t());
    let (outer, inner) = (question(&t, int), question(&t, str_t));
    let recursion = Recursion::default();
    let decisions = std::cell::Cell::new(0);
    recursion.assume(outer, unfinished, || {
        let first = decided(&recursion, &inner, &decisions, || false);
        let again = decided(&recursion, &inner, &decisions, || unreachable!("answered already"));
        assert_eq!((first, again), (false, false), "the kept answer is the decided one");
        true
    });
    assert_eq!(decisions.get(), 1);
    decided(&recursion, &inner, &decisions, || true);
    assert_eq!(decisions.get(), 2, "nothing outlives the root question");
}

#[test]
fn a_repeated_question_uses_the_same_open_assumption() {
    let mut t = Types::new();
    let (int, str_t) = (t.int(), t.str_t());
    let (outer, inner) = (question(&t, int), question(&t, str_t));
    let recursion = Recursion::default();
    let decisions = std::cell::Cell::new(0);
    recursion.assume(outer, unfinished, || {
        let leaning = decided(&recursion, &inner, &decisions, || {
            recursion.assume(outer, unfinished, || unreachable!())
        });
        assert!(leaning, "arriving back at an open question assumes it holds");
        assert_eq!(
            recursion.questions.borrow().keys.len(),
            2,
            "each distinct question has one slot"
        );
        let standing = decided(&recursion, &inner, &decisions, || false);
        assert!(standing, "the outer assumption still holds here");
        false
    });
    assert_eq!(
        recursion.questions.borrow().owned_keys,
        2,
        "only the two distinct keys needed an owned copy"
    );
    assert_eq!(decisions.get(), 1);
}

#[test]
fn a_question_inherits_the_open_assumption_used_by_its_child() {
    let mut t = Types::new();
    let (int, str_t, nil) = (t.int(), t.str_t(), t.nil());
    let (root, middle, deep) = (question(&t, int), question(&t, str_t), question(&t, nil));
    let recursion = Recursion::default();
    let decisions = std::cell::Cell::new(0);
    recursion.assume(root, unfinished, || {
        decided(&recursion, &middle, &decisions, || {
            decided(&recursion, &deep, &decisions, || {
                recursion.assume(root, unfinished, || unreachable!())
            })
        });
        let again = decided(&recursion, &middle, &decisions, || false);
        assert!(again, "the root is still open");
        true
    });
    assert_eq!(decisions.get(), 2);
}

#[test]
fn disproving_an_assumption_expires_answers_that_borrowed_it_through_a_cache_hit() {
    let mut t = Types::new();
    let (a, b, c, d) = (t.int(), t.str_t(), t.nil(), t.empty_list());
    let [root, outer, inner, sibling] = [a, b, c, d].map(|ty| question(&t, ty));
    let r = Recursion::default();
    r.assume(root, unfinished, || {
        r.assume(outer, unfinished, || {
            assert!(r.assume(inner, unfinished, || r.assume(outer, unfinished, || unreachable!())));
            assert!(!r.assume(sibling, unfinished, || !r.assume(inner, unfinished, || unreachable!())));
            false
        });
        assert!(!r.assume(inner, unfinished, || r.assume(outer, unfinished, || unreachable!())));
        assert!(r.assume(sibling, unfinished, || !r.assume(inner, unfinished, || unreachable!())));
        true
    });
}

#[test]
fn settling_the_deepest_assumption_transfers_its_own_dependencies() {
    let mut t = Types::new();
    let (a, b, c, d) = (t.int(), t.str_t(), t.nil(), t.empty_list());
    let [root, outer, middle, inner] = [a, b, c, d].map(|ty| question(&t, ty));
    let r = Recursion::default();
    r.assume(root, unfinished, || {
        r.assume(outer, unfinished, || {
            r.assume(middle, unfinished, || {
                assert!(r.assume(inner, unfinished, || r.assume(middle, unfinished, || unreachable!())));
                r.assume(outer, unfinished, || unreachable!())
            });
            assert!(r.assume(inner, unfinished, || unreachable!("still valid through outer")));
            false
        });
        assert!(
            !r.assume(inner, unfinished, || r.assume(middle, unfinished, || r.assume(
                outer,
                unfinished,
                || unreachable!()
            )))
        );
        true
    });
}

#[test]
fn discharging_one_of_two_assumptions_leaves_the_other_in_force() {
    let mut t = Types::new();
    let (a, b, c, d) = (t.int(), t.str_t(), t.nil(), t.empty_list());
    let [root, outer, middle, inner] = [a, b, c, d].map(|ty| question(&t, ty));
    let r = Recursion::default();
    r.assume(root, unfinished, || {
        r.assume(outer, unfinished, || {
            r.assume(middle, unfinished, || {
                r.assume(inner, unfinished, || {
                    r.assume(outer, unfinished, || unreachable!()) && r.assume(middle, unfinished, || unreachable!())
                })
            });
            assert!(r.assume(inner, unfinished, || unreachable!("only middle has closed")));
            false
        });
        assert!(!r.assume(inner, unfinished, || r.assume(outer, unfinished, || unreachable!())));
        true
    });
}

#[test]
fn a_branching_recursive_proof_decides_each_distinct_question_once() {
    fn walk(r: &Recursion, keys: &[Question<&Descr>], depth: usize, decisions: &std::cell::Cell<u32>) -> bool {
        decided(r, &keys[depth], decisions, || {
            if depth + 1 == keys.len() {
                return r.assume(keys[0], unfinished, || unreachable!());
            }
            walk(r, keys, depth + 1, decisions) && walk(r, keys, depth + 1, decisions)
        })
    }
    let mut t = Types::new();
    let atoms: Vec<_> = (0..140).map(|n| t.atom_lit(&n.to_string())).collect();
    let keys: Vec<_> = atoms.iter().map(|ty| question(&t, *ty)).collect();
    for count in [10, 140] {
        let r = Recursion::default();
        let decisions = std::cell::Cell::new(0);
        assert!(walk(&r, &keys[..count], 0, &decisions));
        assert_eq!(decisions.get() as usize, count);
        assert_eq!(r.questions_asked(), 2 * count as u64);
    }
}

/// Every pair drawn from `tys`, asked as emptiness of the difference, of the
/// meet, and as containment, with every kept answer decided again from nothing.
/// Returns how many answers were checked and how many differed.
fn kept_answers_checked_over(t: &mut Types, tys: &[Ty]) -> (u64, u64) {
    t.interner.recursion.check_kept_answers();
    for &a in tys {
        for &b in tys {
            let (minus, meet) = (t.difference(a, b), t.intersect(a, b));
            let answers = || {
                let cx = t.ctx();
                (
                    t.descr(&minus).is_empty(cx),
                    t.descr(&meet).is_empty(cx),
                    t.descr(&a).is_subtype(cx, t.descr(&b)),
                    t.descr(&a).is_disjoint(cx, t.descr(&b)),
                )
            };
            let kept = answers();
            t.interner.recursion.questions.borrow_mut().forgetful = true;
            let fresh = answers();
            t.interner.recursion.questions.borrow_mut().forgetful = false;
            assert_eq!(kept, fresh, "root verdicts must agree with a walk that keeps nothing");
        }
    }
    t.interner.recursion.kept_answers_checked()
}

/// A question about finished types has one answer for as long as the types
/// exist, so the second asking is answered from the first. Deciding it walks
/// both types and asks a question at every recursive step on the way.
#[test]
fn a_question_about_finished_types_is_decided_once() {
    let mut t = Types::new();
    let (int, str_t, nil) = (t.int(), t.str_t(), t.nil());
    let ints = t.recursive(1, |t, me| {
        let nested = t.non_empty_list(me[0]);
        vec![[int, nil, nested].into_iter().fold(t.none(), |acc, x| t.union(acc, x))]
    })[0];
    let ints_and_strs = t.recursive(1, |t, me| {
        let nested = t.non_empty_list(me[0]);
        vec![
            [int, str_t, nil, nested]
                .into_iter()
                .fold(t.none(), |acc, x| t.union(acc, x)),
        ]
    })[0];
    let asked_by = |t: &Types| {
        let before = t.interner.recursion.questions_asked();
        assert!(t.descr(&ints).is_subtype(t.ctx(), t.descr(&ints_and_strs)));
        t.interner.recursion.questions_asked() - before
    };

    let first = asked_by(&t);
    assert!(first > 1, "deciding it asks more than the question itself, {first}");
    assert_eq!(asked_by(&t), 1, "asked again, only the question itself is asked");
}

#[test]
fn a_kept_answer_about_a_recursive_pair_is_the_answer_decided_from_nothing() {
    let mut t = Types::new();
    let pair = t.recursive(2, |t, me| {
        let (int, str_t, nil) = (t.int(), t.str_t(), t.nil());
        let (over_b, over_a, over_b_again) = (
            t.non_empty_list(me[1]),
            t.non_empty_list(me[0]),
            t.non_empty_list(me[1]),
        );
        let a = [int, nil, over_b].into_iter().fold(t.none(), |acc, x| t.union(acc, x));
        let b = [str_t, nil, over_a, over_b_again]
            .into_iter()
            .fold(t.none(), |acc, x| t.union(acc, x));
        vec![a, b]
    });
    let ints_and_strs = t.recursive(1, |t, me| {
        let (int, str_t, nil) = (t.int(), t.str_t(), t.nil());
        let nested = t.non_empty_list(me[0]);
        vec![
            [int, str_t, nil, nested]
                .into_iter()
                .fold(t.none(), |acc, x| t.union(acc, x)),
        ]
    })[0];
    let (checked, differing) = kept_answers_checked_over(&mut t, &[pair[0], pair[1], ints_and_strs]);
    assert!(checked > 0, "no answer was kept to check");
    assert_eq!(differing, 0);
}

#[test]
fn a_kept_answer_about_two_spellings_of_one_tree_is_the_answer_decided_from_nothing() {
    let mut t = Types::new();
    let tree = t.recursive(1, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let node = t.tuple(&[int, me[0], me[0]]);
        let nodes = t.non_empty_list(node);
        vec![[nil, nodes].into_iter().fold(t.none(), |acc, x| t.union(acc, x))]
    })[0];
    let unfolded = t.recursive(1, |t, me| {
        let (nil, int) = (t.nil(), t.int());
        let leaf = t.tuple(&[int, me[0], me[0]]);
        let child = t.union(nil, leaf);
        let node = t.tuple(&[int, child, me[0]]);
        let nodes = t.non_empty_list(node);
        let inner = t.non_empty_list(nodes);
        vec![[nil, nodes, inner].into_iter().fold(t.none(), |acc, x| t.union(acc, x))]
    })[0];
    let chain = chain(&mut t);
    let (checked, differing) = kept_answers_checked_over(&mut t, &[tree, unfolded, chain]);
    assert!(checked > 0, "no answer was kept to check");
    assert_eq!(differing, 0);
}

#[test]
fn a_kept_answer_that_could_lean_on_an_outer_assumption_is_the_answer_decided_from_nothing() {
    let mut t = Types::new();
    let int = t.int();
    let ints = t.recursive(1, |t, me| {
        let nil = t.nil();
        let link = t.tuple(&[int, me[0]]);
        vec![t.union(nil, link)]
    })[0];
    let pairs = t.recursive(1, |t, me| {
        let nil = t.nil();
        let two = t.tuple(&[int, me[0]]);
        let two = t.tuple(&[int, two]);
        vec![t.union(nil, two)]
    })[0];
    let triples = t.recursive(1, |t, me| {
        let nil = t.nil();
        let three = t.tuple(&[int, me[0]]);
        let three = t.tuple(&[int, three]);
        let three = t.tuple(&[int, three]);
        vec![t.union(nil, three)]
    })[0];
    let (checked, differing) = kept_answers_checked_over(&mut t, &[ints, pairs, triples]);
    assert!(checked > 0, "no answer was kept to check");
    assert_eq!(differing, 0);
}

#[test]
fn a_whole_recursive_group_reuses_its_equation_partition() {
    let mut t = Types::new();
    let stop = t.atom_lit("stop");
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let mut solve = |tags: [Ty; 2], extra: bool| {
        t.recursive(2 + usize::from(extra), |t, vars| {
            let mut bodies: Vec<_> = tags
                .iter()
                .enumerate()
                .map(|(i, tag)| {
                    let pair = t.tuple(&[*tag, vars[1 - i]]);
                    t.union(stop, pair)
                })
                .collect();
            if extra {
                bodies.push(stop);
            }
            bodies
        })
    };
    let whole = solve([a, b], false);
    let embedded = solve([b, a], true);
    assert_eq!(embedded, [whole[1], whole[0], stop]);
    assert_eq!(
        t.interner.recursion.refinements, 3,
        "one partition for the whole group, two for the embedded group"
    );
}

#[test]
fn a_recursive_intersection_that_returns_its_operand_interns_nothing() {
    let mut t = Types::new();
    let tree = tree(&mut t);
    let any = t.any();
    let before = t.interning_work_stats();
    assert_eq!(t.intersect(tree, any), tree);
    let after = t.interning_work_stats();
    assert_eq!(after.inserted - before.inserted, 0);
    assert_eq!(after.normalizations - before.normalizations, 0);
}

#[test]
fn nested_operations_solve_the_inner_body_that_refers_back_to_the_outer_one() {
    let mut t = Types::new();
    let nil = t.nil();
    let outer = Open::Map(Mapper::ValueLane, nil);
    let inner = Open::Map(Mapper::RuntimeReading, nil);
    let (root, settled) = t.recursive_operation(outer.clone(), |t| {
        let (link, settled) = t.recursive_operation(inner, |t| {
            let (back, settled) = t.recursive_operation(outer, |_| unreachable!());
            assert!(!settled);
            t.non_empty_list(back)
        });
        assert!(!settled);
        t.union(nil, link)
    });
    assert!(settled);
    let expected = t.recursive(1, |t, me| {
        let link = t.non_empty_list(me[0]);
        vec![t.union(nil, link)]
    })[0];
    assert!(t.is_equivalent(&root, &expected));
}

/// `inner` finishes while the operation it names is open, so its result cannot
/// be remembered past that operation. Until then its binder is its answer.
#[test]
fn an_operation_inside_an_open_one_is_computed_once() {
    let mut t = Types::new();
    let nil = t.nil();
    let outer = Open::Map(Mapper::ValueLane, nil);
    let inner = Open::Map(Mapper::RuntimeReading, nil);
    let mut computed = 0;
    let (root, settled) = t.recursive_operation(outer.clone(), |t| {
        let mut link = |t: &mut Types| {
            let (link, settled) = t.recursive_operation(inner.clone(), |t| {
                computed += 1;
                let (back, _) = t.recursive_operation(outer.clone(), |_| unreachable!());
                t.non_empty_list(back)
            });
            assert!(!settled, "it names the open operation");
            link
        };
        let links = [link(t), link(t)];
        let pair = t.tuple(&links);
        t.union(nil, pair)
    });
    assert!(settled);
    assert_eq!(computed, 1, "the finished operation is answered by its binder");
    let expected = t.recursive(1, |t, me| {
        let link = t.non_empty_list(me[0]);
        let pair = t.tuple(&[link, link]);
        vec![t.union(nil, pair)]
    })[0];
    assert!(t.is_equivalent(&root, &expected));
}

/// The two types put lists at the head of lists in different ways, so taking
/// one from the other reaches the same constructions along many paths. The
/// work follows the constructions, and the difference is solved.
#[test]
fn a_difference_that_reaches_its_constructions_along_many_paths_is_solved() {
    let mut t = Types::new();
    let lists_of_conses = t.recursive(1, |t, me| {
        let (int, cons) = (t.int(), t.cons(me[0], me[0]));
        let lists = t.list(cons);
        vec![t.union(int, lists)]
    })[0];
    let lists_headed_by_lists = t.recursive(1, |t, me| {
        let (int, list) = (t.int(), t.list(me[0]));
        let cons = t.cons(list, list);
        vec![t.union(int, cons)]
    })[0];
    let left = t.difference(lists_of_conses, lists_headed_by_lists);
    let nil = t.empty_list();
    assert!(t.is_subtype(&nil, &left), "only the first type holds the empty list");
    assert!(t.is_subtype(&left, &lists_of_conses));
    assert!(t.is_disjoint(&left, &lists_headed_by_lists));
}

/// The solver writes another node at the id of a node it is done with, so one
/// spelling of an operation over nodes can name two operations.
#[test]
fn an_operation_over_a_node_still_being_solved_is_computed_each_time() {
    let mut t = Types::new();
    let (int, nil) = (t.int(), t.nil());
    let unsettled = attrs::TyAttrs::default().with_recursion(true);
    let node = t.interner.push_unindexed(t.descr(&int).clone(), unsettled);
    let outer = Open::Map(Mapper::ValueLane, nil);
    let over_node = Open::Map(Mapper::RuntimeReading, node);
    let mut computed = 0;
    t.recursive_operation(outer.clone(), |t| {
        for _ in 0..2 {
            t.recursive_operation(over_node.clone(), |t| {
                computed += 1;
                let (back, _) = t.recursive_operation(outer.clone(), |_| unreachable!());
                t.non_empty_list(back)
            });
        }
        nil
    });
    assert_eq!(computed, 2);
}

#[test]
fn reopening_an_already_solved_list_family_needs_no_new_partition() {
    let mut t = Types::new();
    let int = t.int();
    let binary = t.str_t();
    let either = t.union(int, binary);
    let mut wrapped_family = |leaf| {
        let family = t.recursive(1, |t, vars| {
            let nested = t.list(vars[0]);
            vec![t.union(leaf, nested)]
        })[0];
        t.tuple(&[family])
    };
    let old = wrapped_family(int);
    let wider = wrapped_family(either);
    assert!(t.is_subtype(&old, &wider) && !t.is_subtype(&wider, &old));
    t.forget_list_heads(&old);
    t.forget_list_heads(&wider);
    let partitions = t.interner.recursion.refinements;
    assert_eq!(t.clash_fold(old, wider), None);
    assert_eq!(
        t.interner.recursion.refinements, partitions,
        "the wider family already solves the reopened equation"
    );
}

#[test]
fn nested_tuple_carving_cannot_publish_a_coordinate_through_a_committing_family() {
    let mut t = Types::new();
    let link = t.atom_lit("link");
    let left_leaf = t.atom_lit("left");
    let right_leaf = t.atom_lit("right");
    let chain = |t: &mut Types, leaf| {
        t.recursive(1, |t, me| {
            let pair = t.tuple(&[link, me[0]]);
            vec![t.union(leaf, pair)]
        })[0]
    };
    let left = chain(&mut t, left_leaf);
    let right = chain(&mut t, right_leaf);
    let leaves = t.union(left_leaf, right_leaf);
    let family = chain(&mut t, leaves);
    let tag = t.atom_lit("tag");
    let tagged_left = t.tuple(&[left, tag]);
    let tagged_right = t.tuple(&[right, tag]);
    let left_descr = Descr::tuple_of(vec![tagged_left]);
    let right_descr = Descr::tuple_of(vec![tagged_right]);
    let offered = left_descr.union(t.ctx(), &right_descr);
    let start = t.interner.arena.len();
    t.interner.recursion.committing = vec![family];
    let result = t.normal_form(offered.clone());
    t.interner.recursion.committing.clear();
    let offending = t.interner.arena[start..]
        .iter()
        .any(|d| d.children().any(|(child, _)| child == family));
    assert!(
        !offending,
        "the nested union introduced a new coordinate naming the committing family"
    );
    assert!(result.is_subtype(t.ctx(), &offered) && offered.is_subtype(t.ctx(), &result));
    let joined = t.tuple(&[family, tag]);
    let expected = t.tuple(&[joined]);
    assert_eq!(
        t.intern(offered),
        expected,
        "once the family is indexed the coordinate can be materialized"
    );
}

// A = [A] | {C, int | :label}, B = [A] | {D, int} | {C, label},
// C = [B], D = C. Resolving D lets the two products of B share their first field.
fn recursive_members_with_aliased_tuple_coordinate(t: &mut Types, label: Ty, extra: Option<Ty>) -> Vec<Ty> {
    t.recursive(4, |t, var| {
        let [a, b, c, d] = <[Ty; 4]>::try_from(var).unwrap();
        let (int, tag) = (t.int(), t.atom_lit("label"));
        let choice = t.union(int, tag);
        let list = t.list(a);
        let tuple = t.tuple(&[c, choice]);
        let int_tuple = t.tuple(&[d, int]);
        let label_tuple = t.tuple(&[c, label]);
        let parts = t.union(int_tuple, label_tuple);
        let left = t.union(list, tuple);
        let right = t.union(list, parts);
        let inner = t.list(b);
        let other_inner = extra.map_or(c, |leaf| t.union(c, leaf));
        vec![left, right, inner, other_inner]
    })
}

#[test]
fn equivalent_recursive_members_coalesce_after_tuple_factoring() {
    let mut t = Types::new();
    let tag = t.atom_lit("label");
    let solved = recursive_members_with_aliased_tuple_coordinate(&mut t, tag, None);
    assert_eq!(solved[0], solved[1], "two spellings of the same member use the same id");
    let factored = t.recursive(2, |t, var| {
        let [outer, inner] = <[Ty; 2]>::try_from(var).unwrap();
        let int = t.int();
        let choice = t.union(int, tag);
        let list = t.list(outer);
        let tuple = t.tuple(&[inner, choice]);
        let outer = t.union(list, tuple);
        let inner = t.list(var[0]);
        vec![outer, inner]
    });
    assert_eq!(solved, [factored[0], factored[0], factored[1], factored[1]]);
}

#[test]
fn recursive_members_keep_distinct_tuple_products_after_alias_resolution() {
    let mut t = Types::new();
    let tag = t.atom_lit("label");
    let other = t.atom_lit("other");
    let solved = recursive_members_with_aliased_tuple_coordinate(&mut t, other, None);
    assert_ne!(solved[0], solved[1]);
    let empty_list = t.empty_list();
    let first_only = t.tuple(&[empty_list, tag]);
    let second_only = t.tuple(&[empty_list, other]);
    assert!(t.is_subtype(&first_only, &solved[0]));
    assert!(t.is_disjoint(&first_only, &solved[1]));
    assert!(t.is_subtype(&second_only, &solved[1]));
    assert!(t.is_disjoint(&second_only, &solved[0]));
}

#[test]
fn recursive_members_keep_the_label_tied_to_a_distinct_recursive_coordinate() {
    let mut t = Types::new();
    let tag = t.atom_lit("label");
    let extra = t.atom_lit("outside");
    let solved = recursive_members_with_aliased_tuple_coordinate(&mut t, tag, Some(extra));
    assert_ne!(solved[0], solved[1]);
    let int = t.int();
    let admitted = t.tuple(&[extra, int]);
    let crossed = t.tuple(&[extra, tag]);
    assert!(t.is_subtype(&admitted, &solved[1]));
    assert!(t.is_disjoint(&admitted, &solved[0]));
    assert!(t.is_disjoint(&crossed, &solved[1]));
}

#[test]
fn forgetting_already_summarized_heads_does_not_reopen_recursive_values() {
    let mut t = Types::new();
    let nested = t.recursive(1, |t, me| {
        let (int, tag) = (t.int(), t.atom_lit("tag"));
        let list = t.list(me[0]);
        let tagged = t.tuple(&[tag, me[0]]);
        let branches = t.union(list, tagged);
        vec![t.union(int, branches)]
    })[0];
    let before = t.interner.recursion.refinements;
    assert_eq!(t.forget_list_heads(&nested), nested);
    assert_eq!(
        t.interner.recursion.refinements, before,
        "lists whose heads already range over their elements need no new recursive partition"
    );
}

#[test]
fn forgetting_recursive_list_heads_still_widens_positive_head_constraints() {
    let mut t = Types::new();
    let int = t.int();
    let tag = t.atom_lit("tag");
    let recursive = t.recursive(1, |t, me| {
        let tail = t.list(me[0]);
        let headed = t.cons(tag, tail);
        let leaf = t.union(int, tag);
        vec![t.union(leaf, headed)]
    })[0];
    let widened = t.forget_list_heads(&recursive);
    let nil = t.empty_list();
    let other_head = t.cons_cell(int, nil);
    assert!(t.is_subtype(&recursive, &widened));
    assert!(t.is_disjoint(&other_head, &recursive));
    assert!(t.is_subtype(&other_head, &widened));
}

#[test]
fn recursive_members_share_an_id_when_an_unfolded_empty_list_moves_into_their_clause() {
    let mut t = Types::new();
    let solved = t.recursive(4, |t, vars| {
        let [left, right, nonempty, pair] = <[Ty; 4]>::try_from(vars).unwrap();
        let nullable = t.list(pair);
        let empty = t.empty_list();
        let separately_nullable = t.union(nonempty, empty);
        let nonempty_pairs = t.non_empty_list(pair);
        let both = t.tuple(&[left, right]);
        vec![nullable, separately_nullable, nonempty_pairs, both]
    });
    assert_eq!(
        solved[0], solved[1],
        "both sides admit empty and the same nonempty lists"
    );
    assert_ne!(solved[0], solved[2], "the nonempty equation retains its exclusion");
    let empty = t.empty_list();
    assert!(t.is_subtype(&empty, &solved[0]));
    assert!(t.is_disjoint(&empty, &solved[2]));
    assert!(t.is_subtype(&solved[2], &solved[0]));
    let pair = t.tuple(&[empty, empty]);
    let one_pair = t.cons_cell(pair, empty);
    assert!(
        t.is_subtype(&one_pair, &solved[2]),
        "the nonempty member still contains lists"
    );
}

/// `T = [] | [int | T]` is every list of ints, which the kernel spells
/// without a binder: the equation commits as `list(int)` itself.
#[test]
fn the_list_equation_is_the_list_type() {
    let mut t = Types::new();
    let int = t.int();
    let solved = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let cell = t.cons_cell(int, me[0]);
        vec![t.union(empty, cell)]
    })[0];
    let list = t.list(int);
    assert!(
        t.is_equivalent(&solved, &list),
        "the equation denotes the lists of ints"
    );
    assert_eq!(solved, list, "one meaning has one id");
}

/// A list written as its first cell over nothing or over more of itself:
/// `Y = [int] | [int | Y]` is every non-empty list of ints, and
/// `X = [] | [int] | [int | Y]` is every list of ints.
#[test]
fn a_list_written_cell_by_cell_is_the_list_type() {
    let mut t = Types::new();
    let int = t.int();
    let solved = t.recursive(2, |t, me| {
        let empty = t.empty_list();
        let one = t.cons_cell(int, empty);
        let more = t.cons_cell(int, me[1]);
        let non_empty = t.union(one, more);
        vec![t.union(empty, non_empty), non_empty]
    });
    assert_eq!(solved[1], t.non_empty_list(int), "one or more ints");
    assert_eq!(solved[0], t.list(int), "any number of ints");
}

/// A value that is an int or the one-element list of itself, beside the
/// list of such values: reading the one-element list while the two are
/// being committed builds nothing that names either of them.
#[test]
fn a_singleton_of_a_member_beside_the_list_of_that_member_commits() {
    let mut t = Types::new();
    let int = t.int();
    let solved = t.recursive(2, |t, me| {
        let empty = t.empty_list();
        let singleton = t.cons_cell(me[1], empty);
        let wrapped = t.tuple(&[me[0]]);
        let value = t.union(int, singleton);
        vec![t.list(me[1]), t.union(value, wrapped)]
    });
    assert_eq!(solved[0], t.list(solved[1]), "the list of the values");
}

/// A value that heads two cells with different closed tails is the value
/// that heads one cell over either tail: the two spellings commit as one
/// type.
#[test]
fn cells_headed_by_a_member_merge_their_closed_tails() {
    let mut t = Types::new();
    let int = t.int();
    let two_cells = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let ints = t.list(int);
        let alone = t.cons_cell(me[0], empty);
        let before_ints = t.cons_cell(me[0], ints);
        let cells = t.union(alone, before_ints);
        vec![t.union(int, cells)]
    })[0];
    let one_cell = t.recursive(1, |t, me| {
        let ints = t.list(int);
        let cell = t.cons_cell(me[0], ints);
        vec![t.union(int, cell)]
    })[0];
    assert_eq!(two_cells, one_cell, "one meaning has one id");
}

/// Asserts the type holds `value`, and that its element type is exactly
/// `cells`, the cells its lists can hold: it leaves none of them out and adds
/// nothing beyond them. What a type holds and what it says its lists hold are
/// one answer.
fn assert_element_type_is(t: &mut Types, ty: Ty, value: Ty, cells: &[Ty]) {
    assert!(
        t.is_subtype(&value, &ty),
        "{} holds {}",
        t.display(&ty),
        t.display(&value)
    );
    let elements = t.list_element_type(&ty);
    let none = t.none();
    let expected = cells.iter().fold(none, |joined, &cell| t.union(joined, cell));
    for cell in cells {
        assert!(
            t.is_subtype(cell, &elements),
            "{} holds {} but its element type {} leaves out {}",
            t.display(&ty),
            t.display(&value),
            t.display(&elements),
            t.display(cell)
        );
    }
    assert!(
        t.is_subtype(&elements, &expected),
        "the lists of {} hold only {}, but its element type is {}",
        t.display(&ty),
        t.display(&expected),
        t.display(&elements)
    );
}

/// `X = E | [:a | Y]`, `Y = E | (([:b | X]) - S)`: a cell over a member is
/// subtracted from. Returns `Y`.
fn subtracted_partner(t: &mut Types, end: Ty, subtracted: impl Fn(&mut Types) -> Ty) -> Ty {
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let solved = t.recursive(2, |t, me| {
        let a_cell = t.cons_cell(a, me[1]);
        let b_cell = t.cons_cell(b, me[0]);
        let removed = subtracted(t);
        let kept = t.difference(b_cell, removed);
        vec![t.union(end, a_cell), t.union(end, kept)]
    });
    solved[1]
}

/// Three members whose cells all lead to one another, each subtracted from
/// (the recursive census's seed 1315). Returns `Z`, which holds `[:a, :c]`
/// through `Y`:
///
/// - `X = int | ([:a | :b | X] - [:a, :b])`
/// - `Y = [] | ([:c | Z] - list(:b)) | ([:a | X] - [:c | list(:b)] - [:b | int])`
/// - `Z = [] | ([:a | Y] - list(:a | :b) - list(:a)) | [:a | X]`
fn three_subtracted_members(t: &mut Types) -> Ty {
    let (int, a, b, c, nil) = (
        t.int(),
        t.atom_lit("a"),
        t.atom_lit("b"),
        t.atom_lit("c"),
        t.empty_list(),
    );
    let a_or_b = t.union(a, b);
    let one_b = t.cons_cell(b, nil);
    let a_then_b = t.cons_cell(a, one_b);
    let (b_list, a_list, a_or_b_list) = (t.list(b), t.list(a), t.list(a_or_b));
    let c_then_bs = t.cons_cell(c, b_list);
    let b_then_int = t.cons_cell(b, int);
    let solved = t.recursive(3, |t, me| {
        let x_cell = t.cons_cell(a_or_b, me[0]);
        let x_cell = t.difference(x_cell, a_then_b);
        let c_cell = t.cons_cell(c, me[2]);
        let c_cell = t.difference(c_cell, b_list);
        let a_over_x = t.cons_cell(a, me[0]);
        let y_a_cell = t.difference(a_over_x, c_then_bs);
        let y_a_cell = t.difference(y_a_cell, b_then_int);
        let a_over_y = t.cons_cell(a, me[1]);
        let z_cell = t.difference(a_over_y, a_or_b_list);
        let z_cell = t.difference(z_cell, a_list);
        let x = t.union(int, x_cell);
        let y = t.union(nil, c_cell);
        let y = t.union(y, y_a_cell);
        let z = t.union(nil, z_cell);
        vec![x, y, t.union(z, a_over_x)]
    });
    solved[2]
}

/// A cell whose tail is a member of the equations it sits in has the tail's
/// cells as its own, whatever its clause subtracts: `Y` below holds
/// `[:b, :a]`, so its elements are `:a | :b`. Three systems, each
/// subtracting a different set from the `:b` cell, and a fourth where three
/// members lead to one another through subtracted cells.
#[test]
fn a_subtracted_cell_over_a_member_holds_the_members_cells() {
    let mut t = Types::new();
    let (a, b, nil, int) = (t.atom_lit("a"), t.atom_lit("b"), t.empty_list(), t.int());
    let a_list = t.cons_cell(a, nil);
    let b_then_a = t.cons_cell(b, a_list);

    let one_b = |t: &mut Types| {
        let (b, nil) = (t.atom_lit("b"), t.empty_list());
        t.cons_cell(b, nil)
    };
    let as_written = subtracted_partner(&mut t, nil, one_b);
    assert_element_type_is(&mut t, as_written, b_then_a, &[a, b]);

    let only_bs = |t: &mut Types| {
        let b = t.atom_lit("b");
        t.list(b)
    };
    let every_b_list = subtracted_partner(&mut t, nil, only_bs);
    assert_element_type_is(&mut t, every_b_list, b_then_a, &[a, b]);

    let b_then_int = |t: &mut Types| {
        let (b, int) = (t.atom_lit("b"), t.int());
        t.cons_cell(b, int)
    };
    let improper = subtracted_partner(&mut t, int, b_then_int);
    let a_then_int = t.cons_cell(a, int);
    let b_a_int = t.cons_cell(b, a_then_int);
    assert_element_type_is(&mut t, improper, b_a_int, &[a, b]);

    let c = t.atom_lit("c");
    let three = three_subtracted_members(&mut t);
    let c_list = t.cons_cell(c, nil);
    let a_then_c = t.cons_cell(a, c_list);
    assert_element_type_is(&mut t, three, a_then_c, &[a, b, c]);
}

/// `X` is a cell whose head is a list starting with an `X`: a value would need
/// a smaller value of `X` inside it, so there is none.
#[test]
fn a_cell_headed_by_a_list_of_itself_denotes_nothing() {
    let mut t = Types::new();
    let solved = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let head = t.cons(me[0], me[0]);
        let tail = t.list(empty);
        vec![t.cons_cell(head, tail)]
    })[0];
    assert_eq!(solved, t.none(), "a value is finite");
}

/// `Y = {Y}` has no value, so `X = [] | {list(Y) | X, X}` is
/// `X = [] | {X, X}`: the lists of `Y` are only `[]`, which `X` holds. The
/// solver's node for `list(Y) | X` and its node for `X` are one member.
#[test]
fn a_node_that_adds_only_lists_of_nothing_is_the_member_it_adds_them_to() {
    let mut t = Types::new();
    let solved = t.recursive(2, |t, me| {
        let empty = t.empty_list();
        let lists_of_nothing = t.list(me[1]);
        let left = t.union(lists_of_nothing, me[0]);
        let pair = t.tuple(&[left, me[0]]);
        vec![t.union(empty, pair), t.tuple(&[me[1]])]
    });
    let (int, empty) = (t.int(), t.empty_list());
    let leaves = t.tuple(&[empty, empty]);
    let nested = t.tuple(&[leaves, empty]);
    let one_leaf_list = t.cons_cell(empty, empty);
    let listed = t.tuple(&[one_leaf_list, empty]);
    let of_int = t.tuple(&[int, empty]);
    for (value, held) in [
        (empty, true),
        (leaves, true),
        (nested, true),
        (one_leaf_list, false),
        (listed, false),
        (int, false),
        (of_int, false),
    ] {
        assert_eq!(t.is_subtype(&value, &solved[0]), held, "`{}`", t.display(&value));
    }
    assert_eq!(solved[1], t.none());
    let plain = t.recursive(1, |t, me| {
        let empty = t.empty_list();
        let pair = t.tuple(&[me[0], me[0]]);
        vec![t.union(empty, pair)]
    })[0];
    assert_eq!(solved[0], plain, "one meaning has one id");
}

/// The lists of `X` that are `[]`, or `[]`, are `[]`.
#[test]
fn a_list_of_itself_cut_down_to_the_empty_list_is_the_empty_list() {
    let mut t = Types::new();
    let solved = t.recursive(1, |t, me| {
        let (any, empty) = (t.any(), t.empty_list());
        let lists = t.list(me[0]);
        let not_empty = t.difference(any, empty);
        let only_empty = t.difference(lists, not_empty);
        vec![t.union(only_empty, empty)]
    })[0];
    assert_eq!(solved, t.empty_list());
}

/// `Y = {Y}` has no value, so a function from `Y` to `X` is called with
/// nothing and its result says nothing: `X` is every function of one
/// parameter, the type that `(none -> any)` already names.
#[test]
fn a_function_of_nothing_that_returns_itself_is_every_function_of_its_arity() {
    let mut t = Types::new();
    let (none, any) = (t.none(), t.any());
    let every = t.arrow(&[none], any);
    let solved = t.recursive(3, |t, me| {
        let atom = t.atom();
        let returns_itself = t.arrow(&[me[1]], me[0]);
        let returns_atom = t.arrow(&[me[1]], atom);
        vec![returns_itself, t.tuple(&[me[1]]), t.union(returns_itself, returns_atom)]
    });
    assert_eq!(solved[0], every);
    assert_eq!(solved[2], every, "both functions are every function");
}

/// `Y = {Y}` has no value, so `X` and `Z` differ only in how many functions
/// from `Y` they name, and each such function is every function of one
/// parameter: the two are one member.
#[test]
fn members_that_differ_only_in_functions_of_nothing_are_one_member() {
    let mut t = Types::new();
    let solved = t.recursive(3, |t, me| {
        let (empty, atom) = (t.empty_list(), t.atom());
        let pair = t.tuple(&[me[1], me[0]]);
        let returns_itself = t.arrow(&[me[2]], me[0]);
        let returns_atom = t.arrow(&[me[2]], atom);
        let one = t.union(empty, pair);
        let one = t.union(one, returns_itself);
        vec![t.union(one, returns_atom), one, t.tuple(&[me[2]])]
    });
    assert_eq!(solved[0], solved[1]);
    let empty = t.empty_list();
    let leaves = t.tuple(&[empty, empty]);
    assert!(t.is_subtype(&leaves, &solved[0]));
}

/// The meet of the lists of `{a, X}` and the lists of `{int, X}` is only `[]`
/// while `a` is unknown, and stays written as the meet: once `a` is `int` it
/// holds every list of `{int, X}`.
#[test]
fn a_meet_of_lists_over_a_variable_beside_a_recursive_type_waits_for_the_variable() {
    let mut t = Types::new();
    let var = TypeVarId(7);
    let solved = t.recursive(2, |t, me| {
        let (nil, int, alpha) = (t.nil(), t.int(), t.type_var(var));
        let link = t.tuple(&[int, me[0]]);
        let open_link = t.tuple(&[alpha, me[0]]);
        let links = t.list(link);
        let open_links = t.list(open_link);
        let any = t.any();
        let others = t.difference(any, open_links);
        vec![t.union(nil, link), t.difference(links, others)]
    });
    let int = t.int();
    let mut sigma = Sigma::default();
    sigma.insert(var, int);
    let at_int = t.instantiate(&solved[1], &sigma);
    let link = t.tuple(&[int, solved[0]]);
    assert_eq!(at_int, t.list(link));
}

/// `[]` less some cells is `[]`, and so is `[] | [int]` less every cell that
/// holds an `int` or an atom before `[]` or an `int`: a member's body says so
/// in the same words as the type built outside the equations.
#[test]
fn an_empty_list_less_cells_is_one_type_solved_or_built_directly() {
    fn less_every_cell(t: &mut Types) -> [Ty; 2] {
        let (empty, atom, int) = (t.empty_list(), t.atom(), t.int());
        let listed = t.cons_cell(empty, atom);
        let one_int = t.cons_cell(int, empty);
        let int_or_atom = t.union(int, atom);
        let empty_or_int = t.union(empty, int);
        let wider = t.cons_cell(int_or_atom, empty_or_int);
        let up_to_one = t.union(empty, one_int);
        [t.difference(empty, listed), t.difference(up_to_one, wider)]
    }
    for at in 0..2 {
        let mut t = Types::new();
        let solved = t.recursive(2, |t, me| vec![less_every_cell(t)[at], t.tuple(&[me[0]])]);
        let built = less_every_cell(&mut t)[at];
        let tuple = t.tuple(&[built]);
        assert_eq!(solved, [built, tuple], "case {at}: `{}`", t.display(&solved[1]));
        assert_eq!(built, t.empty_list(), "case {at}");
    }
}

/// `Y = {Y}` has no value, so nothing that needs a `Y` has one, and taking it
/// away leaves what was there: `X` and `Z` are one member.
#[test]
fn subtracting_what_needs_a_value_of_an_empty_type_changes_nothing() {
    type Pair = fn(&mut Types, Ty) -> [Ty; 2];
    let cases: [(&str, Pair); 6] = [
        ("one field", |t, nothing| {
            let int = t.int();
            [t.tuple(&[int]), t.tuple(&[nothing])]
        }),
        ("one of two fields", |t, nothing| {
            let int = t.int();
            [t.tuple(&[int, int]), t.tuple(&[int, nothing])]
        }),
        ("a list", |t, nothing| {
            let int = t.int();
            [t.non_empty_list(int), t.cons_cell(nothing, int)]
        }),
        ("a list that may be empty", |t, nothing| {
            let (int, empty) = (t.int(), t.empty_list());
            let lists = t.non_empty_list(int);
            let cell = t.cons_cell(int, nothing);
            [t.union(lists, empty), cell]
        }),
        ("a map", |t, nothing| {
            let int = t.int();
            let entry = |name: &str, value| MapTypeEntry {
                key: MapTypeKey::Literal(MapKey::Atom(name.into())),
                optional: false,
                value,
            };
            [
                t.map_of_entries(&[entry("k", int)]),
                t.map_of_entries(&[entry("j", nothing)]),
            ]
        }),
        ("a resource", |t, nothing| {
            let int = t.int();
            [t.resource(int), t.resource(nothing)]
        }),
    ];
    for (name, pair) in cases {
        let mut t = Types::new();
        let solved = t.recursive(3, |t, me| {
            let empty = t.empty_list();
            let link = t.tuple(&[me[0], me[1]]);
            let base = t.union(empty, link);
            let [whole, taken] = pair(t, me[2]);
            let left = t.difference(whole, taken);
            vec![t.union(base, left), t.union(base, whole), t.tuple(&[me[2]])]
        });
        assert_eq!(solved[0], solved[1], "{name}: `{}`", t.display(&solved[0]));
        let none = t.none();
        let [whole, _] = pair(&mut t, none);
        let empty = t.empty_list();
        let leaves = t.tuple(&[empty, empty]);
        let atom = t.atom();
        assert!(t.is_subtype(&whole, &solved[0]), "{name}: nothing was taken away");
        assert!(t.is_subtype(&leaves, &solved[0]), "{name}");
        assert!(!t.is_subtype(&atom, &solved[0]), "{name}");
    }
}

/// `list+(int) - [a | int]` with nothing for `a` is `list+(int)`: a
/// substitution that empties a subtracted cell leaves what a solved member
/// leaves.
#[test]
fn substituting_nothing_into_a_subtracted_cell_takes_the_cell_away() {
    let mut t = Types::new();
    let var = TypeVarId(7);
    let (int, alpha) = (t.int(), t.type_var(var));
    let lists = t.non_empty_list(int);
    let cell = t.cons_cell(alpha, int);
    let open = t.difference(lists, cell);
    let mut sigma = Sigma::default();
    sigma.insert(var, t.none());
    assert_eq!(t.instantiate(&open, &sigma), lists);
}
