//! What the one absorber guarantees about an axis it has finished with.

use super::*;
use crate::kernel::Types;

fn absorbed<T: Clone + 'static>(t: &Types, mut clauses: Vec<Conj<T>>, view: &AxisView<T>) -> Vec<Conj<T>> {
    let cx = t.ctx();
    let subtype = &|narrower: &Ty, wider: &Ty| cx.descr(narrower).is_subtype(cx, cx.descr(wider));
    let covers = &|wider: &Descr, narrower: &Descr| narrower.is_subtype(cx, wider);
    absorb_axis(cx, &mut clauses, subtype, covers, view);
    clauses
}

/// An axis has ONE top, the clause with no factors. The widest sig denotes the
/// same set, so it is a second spelling of it and is rewritten — otherwise the
/// two cover each other, the coverage walk keeps whichever it visited second,
/// and one set takes two identities.
#[test]
fn the_widest_sig_and_the_contentless_clause_are_one_spelling() {
    let mut t = Types::new();
    let any = t.any();
    let terminator = t.any_terminator();
    let widest = Conj::pos_of(ListSig::possibly_empty(any, terminator));
    assert_eq!(
        vec![Conj::top()],
        absorbed(&t, vec![widest.clone()], &LISTS),
        "the widest list sig IS every list"
    );
    let forward = absorbed(&t, vec![Conj::top(), widest.clone()], &LISTS);
    let backward = absorbed(&t, vec![widest, Conj::top()], &LISTS);
    assert_eq!(forward, backward, "the survivor followed the index, not the axis");
    assert_eq!(vec![Conj::top()], forward);
}

/// The contentless clause constrains nothing, so the narrower clauses beside it
/// add nothing whatever order they arrive in.
#[test]
fn a_contentless_clause_beside_narrower_sigs_absorbs_them_either_way() {
    let mut t = Types::new();
    let int = t.int();
    let empty = t.empty_list();
    let narrow = Conj::pos_of(ListSig::non_empty(int, empty));
    let forward = absorbed(&t, vec![Conj::top(), narrow.clone()], &LISTS);
    let backward = absorbed(&t, vec![narrow, Conj::top()], &LISTS);
    assert_eq!(forward, backward);
    assert_eq!(vec![Conj::top()], forward);
}

/// No union of positive-only tuple clauses is every tuple — a positive sig
/// fixes an arity — so the tuple axis answers its plain case structurally and
/// never pays the exact question for it. The contentless clause still swallows
/// its siblings there, because that answer belongs to no axis.
#[test]
fn a_positive_tuple_axis_is_never_its_top_but_a_contentless_clause_is() {
    let mut t = Types::new();
    let int = t.int();
    let any = t.any();
    let pair = Conj::pos_of(TupleSig::rectangle(vec![int, int]));
    let widest_pair = Conj::pos_of(TupleSig::rectangle(vec![any, any]));
    assert_eq!(
        vec![Conj::pos_of(TupleSig::rectangle(vec![any, any]))],
        absorbed(&t, vec![pair.clone(), widest_pair], &TUPLES),
        "the wider pair absorbs the narrower one and is still only the pairs"
    );
    let forward = absorbed(&t, vec![Conj::top(), pair.clone()], &TUPLES);
    let backward = absorbed(&t, vec![pair, Conj::top()], &TUPLES);
    assert_eq!(forward, backward);
    assert_eq!(vec![Conj::top()], forward);
}

#[test]
fn a_public_marked_prefix_keeps_an_unrelated_cell_out_in_both_union_orders() {
    let mut t = Types::new();
    let marker = t.atom_lit("object");
    let array = t.atom_lit("array");
    let empty = t.empty_list();
    let any = t.any();
    let marked = t.cons(marker, any);
    let array_cell = t.cons_cell(array, empty);
    let marker_cell = t.cons_cell(marker, empty);
    let left = t.union(empty, marked);
    let right = t.union(marked, empty);

    assert!(t.is_disjoint(&left, &array_cell));
    assert!(t.is_disjoint(&right, &array_cell));
    assert!(t.is_subtype(&marker_cell, &left));
    assert!(t.is_subtype(&marker_cell, &right));
    assert!(!t.is_subtype(&array_cell, &left));
    assert!(!t.is_subtype(&array_cell, &right));
}

#[test]
fn several_partial_head_and_ending_ranges_can_together_cover_every_list() {
    let mut t = Types::new();
    let head = t.atom_lit("object");
    let any = t.any();
    let other = t.difference(any, head);
    let nil = t.empty_list();
    let every_end = t.any_terminator();
    let improper = t.difference(every_end, nil);
    let cell = |head, end| Conj::pos_of(ListSig::possibly_empty_headed(head, any, end));
    let mut partial = vec![cell(head, every_end), cell(other, nil)];
    assert_ne!(absorbed(&t, partial.clone(), &LISTS), vec![Conj::top()]);
    partial.push(cell(other, improper));
    assert_eq!(absorbed(&t, partial, &LISTS), vec![Conj::top()]);
}

/// The first of the three surpluses that keep the callable axis out of the
/// absorber, measured rather than preferred (see the module doc for all
/// three).
///
/// An arrow is also how the compiler writes a record down: `ActivationKey`
/// keeps a specialization's inputs and result as one arrow's params and result
/// and reads them back with `Types::arrow_params`. The kernel calls an arrow
/// whose result is every value EVERY function of its arity, so a rule that
/// wrote a clause as the set it denotes would replace the key with that
/// arity's top -- after which the same reader finds no input at all, and two
/// activations over different inputs key one specialization.
#[test]
fn writing_an_arrow_as_the_set_it_denotes_would_erase_the_inputs_a_key_reads_back() {
    let mut t = Types::new();
    let any = t.any();
    let int = t.int();
    let key_shaped = t.arrow(&[any, int], any);
    let none = t.none();
    let every_binary_function = t.arrow(&[none, none], any);

    assert!(
        t.is_subtype(&key_shaped, &every_binary_function) && t.is_subtype(&every_binary_function, &key_shaped),
        "the hazard this test guards must exist: the kernel already calls this arrow every callable of its arity",
    );
    assert_eq!(
        vec![any, int],
        t.arrow_params(&key_shaped),
        "and its params are what a key reads back out of it",
    );

    assert_eq!(
        vec![none, none],
        t.arrow_params(&every_binary_function),
        "so writing it as the set it denotes would throw the inputs away",
    );
}

#[test]
fn a_pair_of_diagonal_rectangles_needs_no_product_splits() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    // Growing either diagonal rectangle introduces an off-diagonal point.
    // For each of four trials only the other rectangle can cover that point.
    let rect = |ty| vec![Coord::Interned(ty), Coord::Interned(ty)];
    let before = types.interning_work_stats().tuple_emptiness_steps;
    let mut rows = vec![rect(int), rect(atom)];
    assert!(!widen_to_axis_union(types.ctx(), &mut rows));
    let steps = types.interning_work_stats().tuple_emptiness_steps - before;
    assert_eq!(steps, 0, "the sibling's coordinate types decide each trial");
}

#[test]
fn pair_widening_agrees_with_membership_for_every_two_by_two_grid() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    let choices = [types.none(), int, atom, types.union(int, atom)];
    let cx = types.ctx();
    for a in 0..4 {
        for b in 0..4 {
            for p in 0..4 {
                for q in 0..4 {
                    let row = [cx.descr(&choices[a]), cx.descr(&choices[p])];
                    let sibling = [cx.descr(&choices[b]), cx.descr(&choices[q])];
                    let candidate = row[0].union(cx, sibling[0]);
                    let covered = widening_is_covered(cx, &row, 0, &candidate, &[&sibling, &row]);
                    // Each mask is a set of concrete coordinate values.
                    let expected = [1, 2].into_iter().all(|x| {
                        [1, 2]
                            .into_iter()
                            .all(|y| (a | b) & x == 0 || p & y == 0 || a & x != 0 || (b & x != 0 && q & y != 0))
                    });
                    assert_eq!(covered, expected, "growing ({a},{p}) beside ({b},{q})");
                }
            }
        }
    }
}

#[test]
fn several_siblings_need_only_cover_the_new_values() {
    let mut types = Types::new();
    let rect = |ty| vec![Coord::Interned(ty), Coord::Interned(ty)];
    let mut rows = vec![rect(types.int()), rect(types.atom()), rect(types.float())];
    let before = types.interning_work_stats().tuple_emptiness_steps;
    assert!(!widen_to_axis_union(types.ctx(), &mut rows));
    let steps = types.interning_work_stats().tuple_emptiness_steps - before;
    assert!(
        steps <= 18,
        "six trials need at most two siblings and one witness each, saw {steps}"
    );
}

#[test]
fn a_mixed_brand_union_must_cover_the_crossed_values_it_admits() {
    let mut types = Types::new();
    let int = types.int();
    let bin = types.str_t();
    let meters = types.mint_brand(int, "Meters");
    let utf8 = types.mint_brand(bin, "Utf8");
    let cx = types.ctx();
    let row = [cx.descr(&meters), cx.descr(&int)];
    let sibling = [cx.descr(&utf8), cx.descr(&int)];
    let candidate = row[0].union(cx, sibling[0]);
    // Both rectangles have an integer second field. Their union still
    // excludes a Meters-branded binary in the first field.
    assert!(!widening_is_covered(cx, &row, 0, &candidate, &[&row, &sibling]));
}

#[test]
fn wrapping_a_cached_tuple_union_does_not_repeat_the_inner_rectangle_proofs() {
    let run = |warm| {
        let mut types = Types::new();
        let a = types.atom_lit("a");
        let b = types.atom_lit("b");
        let c = types.atom_lit("c");
        let tag = types.atom_lit("wrapped");
        let int = types.int();
        let float = types.float();
        let atom = types.atom();
        let binary = types.str_t();
        let ai = types.tuple(&[a, int]);
        let bf = types.tuple(&[b, float]);
        let ca = types.tuple(&[c, atom]);
        let ab = types.tuple(&[a, binary]);
        let left = types.union(ai, bf);
        let right = types.union(ca, ab);
        let wrapped_left = types.tuple(&[tag, left]);
        let wrapped_right = types.tuple(&[tag, right]);

        if warm {
            let before = types.interning_work_stats().tuple_emptiness_steps;
            types.union(left, right);
            let after = types.interning_work_stats().tuple_emptiness_steps;
            assert!(after > before, "the inner union genuinely needs rectangle proofs");
        }
        let before = types.interning_work_stats().tuple_emptiness_steps;
        let wrapped = types.union(wrapped_left, wrapped_right);
        let steps = types.interning_work_stats().tuple_emptiness_steps - before;
        let joined = types.union(left, right);
        let expected = types.tuple(&[tag, joined]);
        assert_eq!(wrapped, expected, "the wrapper contains the exact child union");
        (wrapped, joined, types.display(&wrapped), steps)
    };

    let (cold, cold_child, cold_form, cold_steps) = run(false);
    let (warm, warm_child, warm_form, warm_steps) = run(true);
    assert_eq!((cold, cold_child, cold_form), (warm, warm_child, warm_form));
    assert!(
        cold_steps > 1 && warm_steps <= 1,
        "cold/warm proofs should differ only by the inner work, got {cold_steps}/{warm_steps}"
    );
}

#[test]
fn wrapped_union_has_one_identity_with_or_without_a_recursive_or_branded_child_cache_hit() {
    let run = |warm, recursive| {
        let mut types = Types::new();
        let int = types.int();
        let tag = types.atom_lit("wrapped");
        let (left, right) = if recursive {
            let standing = types.recursive(1, |types, binders| {
                let list = types.list(binders[0]);
                vec![types.union(int, list)]
            })[0];
            (standing, types.list(int))
        } else {
            let binary = types.str_t();
            (types.mint_brand(int, "Meters"), binary)
        };
        let wrapped_left = types.tuple(&[tag, left]);
        let wrapped_right = types.tuple(&[tag, right]);
        if warm {
            types.union(left, right);
        }
        let actual = types.union(wrapped_left, wrapped_right);
        let joined = types.union(left, right);
        if recursive {
            assert_eq!(joined, left, "the typed union keeps the standing recursive operand");
        }
        let expected = types.tuple(&[tag, joined]);
        assert_eq!(actual, expected);
        (actual, joined, types.display(&actual))
    };
    for recursive in [false, true] {
        assert_eq!(run(false, recursive), run(true, recursive));
    }
}

#[test]
fn tuple_coverage_uses_the_pairwise_result_and_existing_coordinate_witnesses() {
    let mut t = Types::new();
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let rect = |elems| Conj::pos_of(TupleSig::rectangle(elems));
    let (ab, aa, bb) = (rect(vec![a, b]), rect(vec![a, a]), rect(vec![b, b]));
    let short = rect(vec![b]);
    let tied = Conj::pos_of(TupleSig::with_equal_fields(vec![t.atom(); 2], [(0, 1)]));
    let cx = t.ctx();
    let sub = |x: &Ty, y: &Ty| t.is_subtype(x, y);
    let coverage = |siblings: &[&Conj<TupleSig>]| {
        assert!(!siblings.iter().any(|s| (TUPLES.clause_covers)(s, &ab, &sub)));
        let before = t.descr_reads();
        let answer = (TUPLES.coverage)(cx, &ab, siblings, &sub);
        assert_eq!(
            t.descr_reads(),
            before,
            "the available evidence settles each coordinate question"
        );
        answer
    };
    assert!(matches!(coverage(&[&aa]), Coverage::NotCovered));
    assert!(matches!(coverage(&[&aa, &short]), Coverage::NotCovered));
    assert!(matches!(coverage(&[&aa, &bb]), Coverage::Unproven));
    assert!(matches!(coverage(&[&tied]), Coverage::Unproven));

    let (aa, bb, ab) = (t.tuple(&[a, a]), t.tuple(&[b, b]), t.tuple(&[a, b]));
    let diagonal = t.union(aa, bb);
    assert!(t.is_disjoint(&ab, &diagonal));
    let covered = t.union(aa, ab);
    let either = t.union(a, b);
    let split = t.tuple(&[a, either]);
    assert!(t.is_subtype(&split, &covered));
}

#[test]
fn fusing_a_pair_requires_only_one_proof_that_the_remaining_rectangles_cannot_grow() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let ab = t.union(a, b);
    let i = t.int();
    let f = t.float();
    let s = t.str_t();
    let row = |x, y| vec![Coord::Interned(x), Coord::Interned(y)];
    let cost = |rows| {
        let before = t.interning_work_stats().tuple_emptiness_steps;
        let result = fuse_tuple_rects(t.ctx(), rows);
        assert_eq!(result.len(), 3);
        t.interning_work_stats().tuple_emptiness_steps - before
    };
    let settled = cost(vec![row(ab, i), row(i, f), row(f, s)]);
    assert!(settled > 0);
    assert_eq!(cost(vec![row(a, i), row(b, i), row(i, f), row(f, s)]), settled);
}

#[test]
fn widening_can_make_two_previously_distinct_rows_fusible() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let ab = types.union(a, b);
    let int = types.int();
    let float = types.float();
    let binary = types.str_t();
    let numbers = types.union(int, float);
    let int_or_binary = types.union(int, binary);
    let all_values = types.union(numbers, binary);
    let row = |x, y| vec![Coord::Interned(x), Coord::Interned(y)];
    let cx = types.ctx();

    let result = fuse_tuple_rects(cx, vec![row(a, int), row(b, numbers), row(ab, binary)]);
    assert_eq!(
        result.len(),
        2,
        "widening the integer row to both tags enables fusion with the binary row"
    );
    for (tag, value) in [(ab, int_or_binary), (b, all_values)] {
        assert!(
            result
                .iter()
                .any(|row| row[0].descr(cx) == cx.descr(&tag) && row[1].descr(cx) == cx.descr(&value))
        );
    }
}

/// Three rectangles over the atoms `a b c` and `x y z`, in an order that
/// refuses three steps before it keeps one:
///
/// ```text
/// {a|b|c, x}    second coordinate refused: {c, y} is in no rectangle
/// {a|b,   z}    both coordinates refused:  {c, z} and {b, y} are in none
/// {a,     y}    first refused ({b, y}); second kept: {a, x} and {a, z} are covered
/// ```
///
/// Keeping a step grows one rectangle and leaves the axis union as it was. A
/// strip of the grown rectangle holds the strip refused before, so all four
/// refusals stand and nothing is asked a second time.
#[test]
fn a_kept_step_reopens_no_step_refused_before_it() {
    let mut types = Types::new();
    let [a, b, c, x, y, z] = ["a", "b", "c", "x", "y", "z"].map(|name| types.atom_lit(name));
    let ab = types.union(a, b);
    let abc = types.union(ab, c);
    let rect = |first, second| vec![Coord::Interned(first), Coord::Interned(second)];
    let mut rows = vec![rect(abc, x), rect(ab, z), rect(a, y)];

    let before = types.interning_work_stats().tuple_emptiness_steps;
    assert!(widen_to_axis_union(types.ctx(), &mut rows), "the last rectangle grows");
    let steps = types.interning_work_stats().tuple_emptiness_steps - before;

    let cx = types.ctx();
    let xyz = cx.descr(&x).union(cx, cx.descr(&y)).union(cx, cx.descr(&z));
    assert_eq!(*rows[2][1].descr(cx), xyz, "to every second coordinate");
    assert_eq!(
        steps, STEPS_OF_FIVE_TRIALS,
        "four refusals and the kept step, each asked once"
    );
}

/// What the five trials of the test above cost, each against two siblings.
/// Asking the four refusals again after the kept step costs twelve more.
const STEPS_OF_FIVE_TRIALS: usize = 14;
