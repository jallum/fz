//! A walker over interned types costs the number of distinct handles it
//! reaches, not the size of the tree they unfold to.
//!
//! A doubling type `{t, t}` nested `DEPTH` deep is `DEPTH` handles and a tree of
//! `2^DEPTH` leaves. Every test observes the cost as descriptor reads, which
//! count the work of a walk however it is written, rather than elapsed time.

use super::*;

const DEPTH: usize = 20;

/// Reads of any one walk of the tower that stay linear in its handles.
const LINEAR_IN_DEPTH: usize = 8 * DEPTH;

fn doubling_tower(t: &mut Types, leaf: Ty, depth: usize) -> Ty {
    (0..depth).fold(leaf, |inner, _| t.tuple(&[inner, inner]))
}

fn reads_during<R>(t: &mut Types, walk: impl FnOnce(&mut Types) -> R) -> (R, usize) {
    let before = t.descr_reads();
    let answer = walk(t);
    (answer, t.descr_reads() - before)
}

/// The context-free questions are answered where the type is interned, so
/// asking them of a doubling tower reads no descriptor below its root.
#[test]
fn context_free_questions_of_a_doubling_tower_are_answered_from_its_handle() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let (answers, reads) = reads_during(&mut t, |t| {
        (
            t.has_vars(&tower),
            t.has_open_vars(&tower),
            t.is_literal_blind(&tower),
            t.erase_closure_identity(&tower) == tower,
        )
    });

    assert_eq!(answers, (false, false, true, true));
    assert!(
        reads <= LINEAR_IN_DEPTH,
        "{reads} descriptor reads for a tower of {DEPTH}"
    );
}

/// A type with no list, callable or variable has nowhere to mint an address
/// variable, so its convergence class is itself and no walk is needed to say so.
#[test]
fn the_convergence_class_of_a_path_free_tower_is_the_tower() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let (class, reads) = reads_during(&mut t, |t| {
        t.convergence_class_at(&tower, &[], ClassReach::Demanded, KeyCollapse::Recursive)
    });

    assert_eq!(class, tower);
    assert!(
        reads <= LINEAR_IN_DEPTH,
        "{reads} descriptor reads for a tower of {DEPTH}"
    );
}

/// Whether a doubling tuple is an atom is decided by its own clause: an
/// interned coordinate is inhabited unless it is the one bottom type, so the
/// coordinates are not walked down to their leaves.
#[test]
fn a_doubling_tower_is_compared_to_an_atom_without_walking_its_tree() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let (is_atom, reads) = reads_during(&mut t, |t| t.is_subtype(&tower, &atom));

    assert!(!is_atom);
    assert!(
        reads <= LINEAR_IN_DEPTH,
        "{reads} descriptor reads for a tower of {DEPTH}"
    );
}

#[test]
fn shared_tuple_products_compare_each_distinct_child_pair_once() {
    let mut t = Types::new();
    let leaf = t.atom_lit("leaf");
    let atom = t.atom();
    let depth = 8;
    let narrow = doubling_tower(&mut t, leaf, depth);
    let wide = doubling_tower(&mut t, atom, depth);
    for (left, right, expected) in [(narrow, wide, true), (wide, narrow, false)] {
        let before = t.comparison_cache_stats().entries;
        let (answer, reads) = reads_during(&mut t, |t| t.is_subtype(&left, &right));
        assert_eq!(answer, expected);
        assert!(t.comparison_cache_stats().entries - before <= depth + 1);
        assert!(reads <= 2 * depth + 4, "{reads} reads for {depth} distinct tuple pairs");
        let (_, warm) = reads_during(&mut t, |t| t.is_subtype(&left, &right));
        assert_eq!(warm, 0);
    }
}

#[test]
fn changing_tuple_tags_reuses_the_two_list_element_differences() {
    fn nested(t: &mut Types, leaf: Ty) -> Ty {
        t.recursive(1, |t, me| {
            let list = t.non_empty_list(me[0]);
            let map = t.map_literal(&[(MapKey::Atom("leaf".into()), leaf)]);
            vec![t.union(list, map)]
        })[0]
    }

    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let left = nested(&mut t, int);
    let right = nested(&mut t, atom);
    let left = t.non_empty_list(left);
    let right = t.non_empty_list(right);
    let mut pairs = Vec::new();
    for tag in 0..16 {
        let a = t.atom_lit(&format!("left{tag}"));
        let b = t.atom_lit(&format!("right{tag}"));
        pairs.push((t.tuple(&[a, left]), t.tuple(&[b, right])));
    }
    let before = t.ctx().element_differences.builds.get();
    for (a, b) in pairs {
        t.union(a, b);
    }
    assert_eq!(t.ctx().element_differences.builds.get() - before, 2);
}

#[test]
fn an_element_difference_follows_the_contents_of_a_reused_solver_slot() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let base = t.interner.arena.len();
    let unsettled = attrs::TyAttrs::default().with_recursion(true);
    let slot = t.interner.push_unindexed(t.descr(&int).clone(), unsettled);
    let empty = |t: &Types, a, b| {
        let cx = t.ctx();
        cx.element_differences.is_empty(cx, &Coord::Interned(a), b)
    };
    assert!(empty(&t, slot, int));
    assert!(empty(&t, int, slot));
    t.interner.truncate(base);
    assert_eq!(slot, t.interner.push_unindexed(t.descr(&atom).clone(), unsettled));
    assert!(!empty(&t, slot, int));
    assert!(!empty(&t, int, slot));
}

#[test]
fn a_shared_element_difference_is_proved_again_outside_its_recursive_assumption() {
    let mut t = Types::new();
    let int = t.int();
    let a = t.recursive(1, |t, me| {
        let list = t.non_empty_list(me[0]);
        vec![t.union(int, list)]
    })[0];
    let cx = t.ctx();
    let difference = cx.descr(&a).diff(cx.descr(&int));
    let decide = || cx.element_differences.is_empty(cx, &Coord::Interned(a), int);
    assert!(cx.recursion.assume(
        recursive::Question::Empty(&difference),
        || recursive::AnswerLifetime::Root,
        decide
    ));
    assert!(!decide());
}

#[test]
fn an_element_difference_sees_a_cluster_members_final_descriptor() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let member = t
        .interner
        .push_unindexed(t.descr(&int).clone(), attrs::TyAttrs::default().with_recursion(false));
    t.interner.recursion.committing.push(member);
    let empty = |t: &Types| {
        let cx = t.ctx();
        cx.element_differences.is_empty(cx, &Coord::Interned(member), int)
    };
    assert!(empty(&t));
    t.interner.arena[member.0 as usize] = t.descr(&atom).clone();
    t.interner.recursion.committing.clear();
    assert!(!empty(&t));
}

#[test]
fn joining_a_recursive_family_with_a_case_it_already_covers_needs_no_normalization() {
    let mut t = Types::new();
    let tag = t.atom_lit("ok");
    let any_tag = t.atom();
    let tree = t.recursive(1, |t, me| {
        let child = t.non_empty_list(me[0]);
        vec![t.union(tag, child)]
    })[0];
    let case = t.tuple(&[tag, tree]);
    let family = t.tuple(&[any_tag, tree]);
    let before = t.interning_work_stats();
    assert_eq!(t.union(case, family), family);
    assert_eq!(t.interning_work_stats().normalizations - before.normalizations, 0);
}

#[test]
fn joining_equivalent_recursive_tuples_preserves_the_callable_cases() {
    for reverse_call in [false, true] {
        let mut t = Types::new();
        let tag = t.atom_lit("leaf");
        let tree = t.recursive(1, |t, me| {
            let children = t.non_empty_list(me[0]);
            vec![t.union(tag, children)]
        })[0];
        let int = t.int();
        let any = t.any();
        let narrow = t.closure_lit(ClosureTarget(66), vec![int], 2);
        let broad = t.closure_lit(ClosureTarget(66), vec![any], 2);
        let cases = t.union(narrow, broad);
        let split = t.tuple(&[cases, tree]);
        let unsplit = t.tuple(&[broad, tree]);
        assert_ne!(split, unsplit);
        assert!(t.is_equivalent(&split, &unsplit));
        let (a, b) = if reverse_call {
            (unsplit, split)
        } else {
            (split, unsplit)
        };
        assert_eq!(t.union(a, b), split);
    }
}

/// Addressing reads its input vector and nothing else, so the answer for a
/// vector is found once. A recursive type that holds a variable is the dear
/// case: remapping it rebuilds the recursion, even to arrive back at the type
/// it started from.
#[test]
fn addressing_an_input_vector_again_rebuilds_no_type() {
    let mut t = Types::new();
    let element = t.type_var(TypeVarId(70));
    let nest = t.recursive(1, |t, me| {
        let deeper = t.non_empty_list(me[0]);
        vec![t.union(element, deeper)]
    })[0];
    let flag = t.bool();

    let mut first = [flag, nest];
    t.address_inputs(&mut first);
    let before = t.interning_work_stats();
    let mut again = [flag, nest];
    t.address_inputs(&mut again);
    let after = t.interning_work_stats();

    assert_eq!(again, first);
    assert_eq!(
        (
            after.normalizations - before.normalizations,
            after.inserted - before.inserted
        ),
        (0, 0),
        "the second addressing of one vector is answered from the first"
    );
}

/// A descriptor's normal form depends on the descriptor alone, so one
/// written the same way twice is normalized once. Where it reaches a
/// recursive type, normalizing is a recursive operation, and arriving again
/// at a type that already exists is the dear way to learn nothing.
#[test]
fn a_spelling_that_reaches_recursion_is_normalized_once() {
    let mut t = Types::new();
    let (left, right) = (t.atom_lit("left"), t.atom_lit("right"));
    let tree = t.recursive(1, |t, me| {
        let child = t.non_empty_list(me[0]);
        vec![t.union(left, child)]
    })[0];
    let (a, b) = (t.tuple(&[left, tree]), t.tuple(&[right, tree]));
    let spelling = t.descr(&a).union(t.ctx(), t.descr(&b));

    let first = t.intern(spelling.clone());
    assert_ne!(*t.descr(&first), spelling, "the spelling is not its own normal form");
    let before = t.interning_work_stats();
    let again = t.intern(spelling);
    let after = t.interning_work_stats();

    assert_eq!(again, first);
    assert_eq!(
        (
            after.normalizations - before.normalizations,
            after.inserted - before.inserted
        ),
        (0, 0),
        "the second interning of one spelling is answered from the first"
    );
}

/// A vector whose variables already sit at their addresses is addressed.
/// Reading it says so, and nothing is rebuilt to find out, even where it
/// holds a recursive type and has not been asked about before.
#[test]
fn an_addressed_vector_is_recognised_without_rebuilding_a_type() {
    let mut t = Types::new();
    let element = t.type_var(TypeVarId(70));
    let nest = t.recursive(1, |t, me| {
        let deeper = t.non_empty_list(me[0]);
        vec![t.union(element, deeper)]
    })[0];
    let mut addressed = [t.bool(), nest];
    t.address_inputs(&mut addressed);
    assert_ne!(addressed[1], nest, "the variable moved to its address");

    let before = t.interning_work_stats();
    let mut again = addressed;
    t.address_inputs(&mut again);
    let after = t.interning_work_stats();

    assert_eq!(again, addressed);
    assert_eq!(
        (
            after.normalizations - before.normalizations,
            after.inserted - before.inserted
        ),
        (0, 0),
        "an addressed vector is read, not rebuilt"
    );
}

/// Admitting `[]` through a doubling tower over a list widens the list once
/// and rebuilds each level once: the tower's handles, not its leaves, are
/// what the widening visits.
#[test]
fn admitting_the_empty_list_through_a_doubling_tower_widens_each_handle_once() {
    let mut t = Types::new();
    let int = t.int();
    let empty = t.empty_list();
    let list = t.cons_cell(int, empty);
    let tower = doubling_tower(&mut t, list, DEPTH);

    let (widened, reads) = reads_during(&mut t, |t| t.with_empty_lists(tower));

    let open = t.with_empty_lists(list);
    let expected = doubling_tower(&mut t, open, DEPTH);
    assert_eq!(widened, expected);
    assert!(
        reads <= LINEAR_IN_DEPTH,
        "{reads} descriptor reads for a tower of {DEPTH}"
    );
}

/// A tower with no list anywhere has nothing to admit `[]` to, and its
/// attributes say so: the widening answers the tower itself and reads no
/// descriptor below it.
#[test]
fn admitting_the_empty_list_through_a_tower_without_lists_reads_no_descriptor() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let (widened, reads) = reads_during(&mut t, |t| t.with_empty_lists(tower));

    assert_eq!(widened, tower);
    assert_eq!(reads, 0, "{reads} descriptor reads for a tower with no list");
}

/// `{t, t}` whose two fields must hold the same value, nested `depth` deep.
fn equal_field_tower(t: &mut Types, leaf: Ty, depth: usize) -> Ty {
    (0..depth).fold(leaf, |inner, _| t.tuple_with_equal_fields(&[inner, inner], &[(0, 1)]))
}

/// Whether a tuple whose fields must agree holds a value is asked of its
/// fields, and each field is an interned handle whose emptiness is settled
/// where it was interned. Joining two such towers and comparing them read
/// each level a bounded number of times, not once per path down the tree.
/// Asking each field anew triples the reads per level, so the depth here is
/// kept to what a failing run can finish. A join normalizes each level it
/// builds, fusing rectangles and asking emptiness, so it is allowed four
/// single walks' worth of reads per level.
#[test]
fn towers_whose_fields_must_agree_are_joined_and_compared_once_per_handle() {
    const DEPTH: usize = 10;
    const LINEAR_IN_DEPTH: usize = 8 * DEPTH;
    const JOIN_LINEAR_IN_DEPTH: usize = 4 * LINEAR_IN_DEPTH;
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let left = equal_field_tower(&mut t, a, DEPTH);
    let right = equal_field_tower(&mut t, b, DEPTH);

    let (joined, union_reads) = reads_during(&mut t, |t| t.union(left, right));
    let (inside, subtype_reads) = reads_during(&mut t, |t| t.is_subtype(&left, &right));

    assert!(t.is_subtype(&left, &joined) && t.is_subtype(&right, &joined));
    assert!(!inside);
    assert!(
        union_reads <= JOIN_LINEAR_IN_DEPTH,
        "{union_reads} descriptor reads joining towers of {DEPTH}"
    );
    assert!(
        subtype_reads <= LINEAR_IN_DEPTH,
        "{subtype_reads} descriptor reads comparing towers of {DEPTH}"
    );
}

/// A runtime type test reads a value's tags, so its envelope rewrites only
/// variables and callables. A tower with neither is its own envelope, and
/// its attributes say so without a walk.
#[test]
fn the_type_test_envelope_of_a_tower_without_callables_reads_no_descriptor() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let (envelope, reads) = reads_during(&mut t, |t| t.runtime_type_test_envelope(tower));

    assert_eq!(envelope, tower);
    assert_eq!(reads, 0, "{reads} descriptor reads for a tower with nothing to rewrite");
}

/// Where a list sits under the shared tuples the attributes cannot vouch
/// for the whole tower, so the envelope maps it, once per handle.
#[test]
fn the_type_test_envelope_of_a_doubling_tower_maps_each_handle_once() {
    let mut t = Types::new();
    let int = t.int();
    let empty = t.empty_list();
    let list = t.cons_cell(int, empty);
    let tower = doubling_tower(&mut t, list, DEPTH);

    let (envelope, reads) = reads_during(&mut t, |t| t.runtime_type_test_envelope(tower));

    let leaf = t.runtime_type_test_envelope(list);
    let expected = doubling_tower(&mut t, leaf, DEPTH);
    assert_eq!(envelope, expected);
    assert!(
        reads <= LINEAR_IN_DEPTH,
        "{reads} descriptor reads for a tower of {DEPTH}"
    );
}

/// Text a rendering may spend on each distinct handle of the tower: one
/// definition of the handle and its references to the handles inside it.
const RENDERED_PER_HANDLE: usize = 64;

/// A rendering is a walk whose output is text, so it obeys the same rule:
/// its length counts the tower's distinct handles, not the leaves they
/// unfold to. Telemetry renders every type it names, so a rendering that
/// unfolds sharing makes the log of a small program unbounded.
#[test]
fn the_display_of_a_doubling_tower_is_linear_in_its_handles() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);

    let rendered = t.display(&tower);

    assert!(
        rendered.len() <= RENDERED_PER_HANDLE * DEPTH,
        "{} bytes to display a tower of {DEPTH}",
        rendered.len()
    );
}

/// The canonical rendering, which defines every type the telemetry stream
/// and the backend dump name, is bounded the same way.
#[test]
fn the_canonical_rendering_of_a_doubling_tower_is_linear_in_its_handles() {
    let mut t = Types::new();
    let int = t.int();
    let tower = doubling_tower(&mut t, int, DEPTH);
    let labels = |target: ClosureTarget| format!("{target:?}");

    let rendered = TyCanon::new(&labels).render(&t, tower);

    assert!(
        rendered.len() <= RENDERED_PER_HANDLE * DEPTH,
        "{} bytes to canonically render a tower of {DEPTH}",
        rendered.len()
    );
}
