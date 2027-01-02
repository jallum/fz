use super::*;
use crate::kernel::Types;
use crate::{DispatchDemand, KeyDemand};

fn tuple_of(t: &mut Types, e: Ty) -> Ty {
    t.tuple(&[e])
}

fn nest(t: &mut Types, leaf: Ty, make: impl Fn(&mut Types, Ty) -> Ty, depth: usize) -> Ty {
    let mut ty = leaf;
    for _ in 0..depth {
        let wrapped = make(t, ty);
        ty = t.union(leaf, wrapped);
    }
    ty
}

#[test]
fn a_tuple_that_nests_itself_folds_at_the_slot_that_grew() {
    let mut t = Types::new();
    let int = t.int();
    let old = nest(&mut t, int, tuple_of, 1);
    let new = nest(&mut t, int, tuple_of, 2);
    let folded = t.clash_fold(old, new).expect("the second rung repeats the first");
    let nested = t.recursive(1, |t, me| {
        let wrapped = t.tuple(&[me[0]]);
        vec![t.union(int, wrapped)]
    })[0];
    assert_eq!(
        folded, nested,
        "μX. int | {{X}}: the repeated tuple is a back edge to its ancestor"
    );
    let notes = t.take_clash_folds();
    assert_eq!(notes.len(), 1, "one slot grew, so one fold is noted");
    assert_eq!(notes[0].path, vec![0], "the fold is at slot 0 of the outer tuple");
    assert_eq!(notes[0].ancestor_depth, 0, "the ancestor is the outer tuple's node");
    assert_eq!(notes[0].kind, ClashKind::Cycle);
    assert!(t.take_clash_folds().is_empty(), "the drain empties the notes");
}

#[test]
fn a_list_that_nests_itself_folds_at_the_element_that_grew() {
    let mut t = Types::new();
    let int = t.int();
    let old = nest(&mut t, int, |t, e| t.list(e), 1);
    let new = nest(&mut t, int, |t, e| t.list(e), 2);
    let folded = t.clash_fold(old, new).expect("list repeats itself");
    let nested = t.recursive(1, |t, me| {
        let wrapped = t.list(me[0]);
        vec![t.union(int, wrapped)]
    })[0];
    assert_eq!(folded, nested, "μX. int | [X]");
}

#[test]
fn an_iterate_that_grew_only_in_its_heads_is_widened_to_its_cells() {
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let (binary, either) = (t.str_t(), t.union(int, atom));
    let cells = t.union(either, binary);
    let rest = t.list(cells);
    let int_headed = t.cons(int, rest);
    let atom_headed = t.cons(atom, rest);
    let new = t.union(int_headed, atom_headed);
    let widened = t.clash_fold(int_headed, new).expect("the heads alone grew");
    assert_eq!(
        t.forget_list_heads(&widened),
        widened,
        "a first cell kept apart is no second channel for the climb"
    );
}

#[test]
fn a_map_that_nests_itself_folds_at_the_field_that_grew() {
    let mut t = Types::new();
    let int = t.int();
    let wrap = |t: &mut Types, e: Ty| t.map(&[(MapKey::Atom("k".to_string()), e)]);
    let old = nest(&mut t, int, wrap, 1);
    let new = nest(&mut t, int, wrap, 2);
    let folded = t.clash_fold(old, new).expect("map repeats itself");
    let nested = t.recursive(1, |t, me| {
        let wrapped = wrap(t, me[0]);
        vec![t.union(int, wrapped)]
    })[0];
    assert_eq!(folded, nested, "μX. int | %{{k: X}}");
}

#[test]
fn a_clash_no_ancestor_covers_is_not_folded_and_interns_nothing() {
    // The first rung adds `{int}` to a bare `int`: the growth is at the root,
    // where no ancestor exists to name it.
    let mut t = Types::new();
    let int = t.int();
    let rung = nest(&mut t, int, tuple_of, 1);
    let before = t.interning_work_stats().inserted;
    assert!(t.clash_fold(int, rung).is_none());
    assert_eq!(
        t.interning_work_stats().inserted,
        before,
        "a walk that does not fold interns nothing"
    );
    assert!(t.take_clash_folds().is_empty(), "a root clash notes nothing");
}

#[test]
fn a_new_head_under_a_different_head_is_ordinary_growth() {
    // [{:ok, int}] growing to [{:ok, int} | {:error, int}]: the element's new
    // head is a tuple, the only ancestor is a list, so nothing repeats.
    let mut t = Types::new();
    let (ok, err, int) = (t.atom_lit("ok"), t.atom_lit("error"), t.int());
    let ok_int = t.tuple(&[ok, int]);
    let err_int = t.tuple(&[err, int]);
    let both = t.union(ok_int, err_int);
    let (old, new) = (t.list(ok_int), t.list(both));
    let before = t.interning_work_stats().inserted;
    assert!(t.clash_fold(old, new).is_none());
    assert_eq!(t.interning_work_stats().inserted, before);
}

#[test]
fn a_node_holding_a_value_the_ancestor_never_held_is_ordinary_growth() {
    // `int | {int}` growing to `int | {int | {binary}}`: the slot gains
    // `{binary}`, a value no ancestor iterate held, so nothing has come back
    // and there is nothing to close on. The iterate is left to grow; the slot
    // closes once its whole value lies inside an ancestor's.
    let mut t = Types::new();
    let (int, bin) = (t.int(), t.str_t());
    let old = nest(&mut t, int, tuple_of, 1);
    let inner = t.tuple(&[bin]);
    let slot = t.union(int, inner);
    let grown = t.tuple(&[slot]);
    let new = t.union(int, grown);
    let before = t.interning_work_stats().inserted;
    assert!(t.clash_fold(old, new).is_none());
    assert_eq!(t.interning_work_stats().inserted, before);
}

#[test]
fn folding_is_idempotent() {
    let mut t = Types::new();
    let int = t.int();
    let old = nest(&mut t, int, tuple_of, 1);
    let new = nest(&mut t, int, tuple_of, 2);
    let folded = t.clash_fold(old, new).expect("folds");
    assert!(
        t.clash_fold(old, folded).is_none(),
        "a folded iterate repeats nothing further"
    );
    assert!(t.clash_fold(folded, folded).is_none());
}

#[test]
fn a_second_tag_under_an_untagged_ancestor_is_ordinary_growth() {
    // The outer pair's first slot holds `:a | {:l, :a}` and then also
    // `{:r, :a}`. The new tagged pair is no value of the outer `{_, int}` head
    // (its second element is an atom), so no ancestor value has come back.
    let mut t = Types::new();
    let int = t.int();
    let (a, l, r) = (t.atom_lit("a"), t.atom_lit("l"), t.atom_lit("r"));
    let left = t.tuple(&[l, a]);
    let right = t.tuple(&[r, a]);
    let before = t.union(a, left);
    let after = t.union(before, right);
    let pair = |t: &mut Types, first: Ty| {
        let outer = t.tuple(&[first, int]);
        t.union(a, outer)
    };
    let (old, new) = (pair(&mut t, before), pair(&mut t, after));
    let before_work = t.interning_work_stats().inserted;
    assert!(t.clash_fold(old, new).is_none());
    assert_eq!(t.interning_work_stats().inserted, before_work);
}

/// `insert` into a binary search tree `T = μT. nil | {int, T, T}` returns a
/// non-empty tree, `R = {int, nil, nil} | {int, R, T} | {int, T, R}`, whose
/// least solution is `{int, T, T}`. A slot that holds `T` beside the finite
/// trees still has those trees to walk: only `T` itself, already a cycle, is
/// passed over.
#[test]
fn a_slot_beside_a_recursive_type_still_folds_its_own_growth() {
    let mut t = Types::new();
    let (int, nil) = (t.int(), t.atom_lit("nil"));
    let tree = t.recursive(1, |t, me| {
        let node = t.tuple(&[int, me[0], me[0]]);
        vec![t.union(nil, node)]
    })[0];
    let step = |t: &mut Types, r: Ty| {
        let leaf = t.tuple(&[int, nil, nil]);
        let left = t.tuple(&[int, r, tree]);
        let right = t.tuple(&[int, tree, r]);
        let some = t.union(leaf, left);
        t.union(some, right)
    };
    let first = t.tuple(&[int, nil, nil]);
    let mut old = step(&mut t, first);
    let mut new = step(&mut t, old);
    let mut rounds = 0;
    while let Some(folded) = t.clash_fold(old, new) {
        let joined = t.union(folded, new);
        (old, new) = (folded, step(&mut t, joined));
        rounds += 1;
        assert!(rounds < 8, "the fold settles: {}", t.display(&new));
        if t.is_subtype(&new, &old) {
            break;
        }
    }
    let answer = t.tuple(&[int, tree, tree]);
    assert!(rounds > 0, "growth beside T is folded");
    assert!(t.is_equivalent(&old, &answer), "{} is {{int, T, T}}", t.display(&old));
}

/// A parser's value is `V = int | [V]`. One iterate holds `int`, `[int]` and
/// a list of an already recursive `L = μL. [int] | [L]`; the next wraps that
/// whole iterate in a list. The list head lives only inside `L` on the old
/// side, so growth is judged on the members a walk enters, and the wrapped
/// iterate is a back edge to the root.
#[test]
fn growth_is_judged_on_the_members_the_walk_enters() {
    let mut t = Types::new();
    let int = t.int();
    let int_list = t.list(int);
    let lists = t.recursive(1, |t, me| {
        let deeper = t.list(me[0]);
        vec![t.union(int_list, deeper)]
    })[0];
    let of_lists = t.list(lists);
    let some = t.union(int, int_list);
    let old = t.union(some, of_lists);
    let new = t.list(old);
    let folded = t.clash_fold(old, new).expect("the wrapped iterate repeats the root");
    let value = t.recursive(1, |t, me| {
        let wrapped = t.list(me[0]);
        vec![t.union(int, wrapped)]
    })[0];
    assert!(
        t.is_equivalent(&folded, &value),
        "{} is μV. int | [V]",
        t.display(&folded)
    );
}

/// `escape` returns `int | {r, r} | {:{}, [], [r]} | [r]` for the return `r` of
/// its previous round. A round later, `old` holds that shape around a
/// recursive type `R` (`escape` of the empty list's element) and the next
/// return wraps all of `old` in a list. The slot that gained the list holds
/// only the recursive `R` on the old side, which the walk passes over, yet the
/// list is the list `old` itself already holds: the wrapped type has come back
/// beneath itself, so it folds to a back edge to `old` instead of keeping
/// `R` beside it as a rung of a ladder.
#[test]
fn a_recursive_member_that_comes_back_beneath_its_ancestor_folds() {
    let mut t = Types::new();
    let (int, empty, brace) = (t.int(), t.empty_list(), t.atom_lit("{}"));
    let step = |t: &mut Types, r: Ty| {
        let pair = t.tuple(&[r, r]);
        let elements = t.list(r);
        let node = t.tuple(&[brace, empty, elements]);
        let some = t.union(int, pair);
        let more = t.union(some, node);
        t.union(more, elements)
    };
    let inner = t.recursive(1, |t, me| {
        let pair = t.tuple(&[me[0], me[0]]);
        let leaf = t.tuple(&[brace, empty, empty]);
        let some = t.union(int, pair);
        let more = t.union(some, leaf);
        vec![t.union(more, empty)]
    })[0];
    let old = step(&mut t, inner);
    let wrapped = t.list(old);
    let joined = t.union(old, wrapped);
    let folded = t
        .clash_fold(old, joined)
        .expect("the wrapped iterate repeats the list old holds");
    let expected = t.recursive(1, |t, me| {
        let pair = t.tuple(&[me[0], me[0]]);
        let elements = t.list(inner);
        let node = t.tuple(&[brace, empty, elements]);
        let own = t.list(me[0]);
        let some = t.union(int, pair);
        let more = t.union(some, node);
        vec![t.union(more, own)]
    })[0];
    assert!(
        t.is_equivalent(&folded, &expected),
        "{} is μt. int | {{t, t}} | {{:{{}}, [], [R]}} | [t]",
        t.display(&folded)
    );
}

#[test]
fn a_tree_insert_iterated_through_the_fold_settles_at_the_tree() {
    // The iterates of a binary-tree insert (a node rebuilt around the recursive
    // call's result on either side) close on `{int, T, T}` with `T = nil | {int, T, T}`.
    let mut t = Types::new();
    let (int, nil) = (t.int(), t.atom_lit("nil"));
    let tree = t.recursive(1, |t, me| {
        let node = t.tuple(&[int, me[0], me[0]]);
        vec![t.union(nil, node)]
    })[0];
    let step = |t: &mut Types, r: Ty| {
        let leaf = t.tuple(&[int, nil, nil]);
        let left = t.tuple(&[int, r, tree]);
        let right = t.tuple(&[int, tree, r]);
        let some = t.union(leaf, left);
        t.union(some, right)
    };
    let first = t.tuple(&[int, nil, nil]);
    let mut old = step(&mut t, first);
    let mut new = step(&mut t, old);
    let answer = t.tuple(&[int, tree, tree]);
    for _ in 0..8 {
        let Some(folded) = t.clash_fold(old, new) else { break };
        let joined = t.union(folded, new);
        (old, new) = (folded, step(&mut t, joined));
        if t.is_subtype(&new, &old) {
            break;
        }
    }
    assert!(t.is_subtype(&new, &old), "the iterates settle");
    assert!(
        t.is_subtype(&old, &answer) && t.is_subtype(&answer, &old),
        "{}",
        t.display(&old)
    );
}

/// `R = μt. int | [t]` closes a slot, and the next iterate holds `R` beside a
/// list whose elements are `R` or `:ok`. That list is not inside `R`, yet it
/// has `R`'s own shape, so the slot becomes its own equation taking `R`'s body
/// in. One step covers the grown iterate and stays within the closure
/// `μt. int | [t | :ok]`; the next round re-folds what it still lacks.
#[test]
fn a_slot_holding_a_closed_member_and_a_longer_list_of_it_reopens_within_the_wider_list() {
    let mut t = Types::new();
    let (int, ok) = (t.int(), t.atom_lit("ok"));
    let member = t.recursive(1, |t, me| {
        let deeper = t.list(me[0]);
        vec![t.union(int, deeper)]
    })[0];
    let old = tuple_of(&mut t, member);
    let element = t.union(member, ok);
    let rung = t.list(element);
    let grown = t.union(member, rung);
    let new = tuple_of(&mut t, grown);
    let reopened = t.clash_fold(old, new).expect("the slot's member has been outgrown");
    let notes = t.take_clash_folds();
    assert_eq!(notes.len(), 1, "one slot is reopened");
    assert_eq!(notes[0].kind, ClashKind::Replace, "a reopened slot replaces the member");
    let wide = t.recursive(1, |t, me| {
        let element = t.union(me[0], ok);
        let deeper = t.list(element);
        vec![t.union(int, deeper)]
    })[0];
    let hand = tuple_of(&mut t, wide);
    assert!(
        t.is_subtype(&new, &reopened),
        "{} covers the iterate",
        t.display(&reopened)
    );
    assert!(
        t.is_subtype(&reopened, &hand),
        "{} stays within {{μt. int | [t | :ok]}}",
        t.display(&reopened)
    );
}

/// The slot holds `int | :a` beside the tuple rung it repeats. The rung closes
/// onto the ancestor and the `int | :a` stays beside the back edge: the head is
/// cut, not dropped, so the answer is `{μt. int | :a | {t}}`.
#[test]
fn a_value_beside_a_repeated_rung_stays_beside_the_back_edge() {
    let mut t = Types::new();
    let (int, a) = (t.int(), t.atom_lit("a"));
    let base = t.union(int, a);
    let rung = |t: &mut Types, below: Ty| {
        let slot = t.union(base, below);
        tuple_of(t, slot)
    };
    let first = tuple_of(&mut t, base);
    let second = rung(&mut t, first);
    let third = rung(&mut t, second);
    let folded = t.clash_fold(second, third).expect("the third rung repeats the second");
    let closed = t.recursive(1, |t, me| {
        let deeper = tuple_of(t, me[0]);
        vec![t.union(base, deeper)]
    })[0];
    let hand = tuple_of(&mut t, closed);
    assert!(
        t.is_subtype(&folded, &hand) && t.is_subtype(&hand, &folded),
        "{} is {{μt. int | :a | {{t}}}}",
        t.display(&folded)
    );
}

/// The element slot of `[int]` grows to `int | [int]`: the slot's old value
/// `int` is not inside the list the slot sits in, so one rung is ordinary
/// growth and nothing is folded.
#[test]
fn a_slot_whose_old_value_lies_outside_the_ancestor_is_ordinary_growth() {
    let mut t = Types::new();
    let int = t.int();
    let old = t.list(int);
    let inner = t.list(int);
    let element = t.union(int, inner);
    let new = t.list(element);
    assert!(t.clash_fold(old, new).is_none());
    assert!(t.take_clash_folds().is_empty());
}

/// The iterates `int | [int]` and `int | [[int]] | [int]` of a decoder's
/// value are proper lists all the way down; the fold is the proper-list
/// closure `μt. int | [t]`, with no terminator other than `[]`.
#[test]
fn nested_proper_lists_fold_to_the_proper_list_closure() {
    let mut t = Types::new();
    let int = t.int();
    let flat = t.list(int);
    let old = t.union(int, flat);
    let nested = t.list(flat);
    let new = t.union(old, nested);
    let folded = t.clash_fold(old, new).expect("the nested list repeats the flat one");
    let hand = t.recursive(1, |t, me| {
        let deeper = t.list(me[0]);
        vec![t.union(int, deeper)]
    })[0];
    assert!(
        t.is_subtype(&folded, &hand) && t.is_subtype(&hand, &folded),
        "{} is μt. int | [t]",
        t.display(&folded)
    );
}

/// A list that was never empty becoming possibly empty is growth by `[]` alone,
/// not a rung of a ladder: the element's old and new values are the same
/// shape, so nothing is folded and the type keeps its depth.
#[test]
fn a_slot_that_only_gains_the_empty_list_is_ordinary_growth() {
    let mut t = Types::new();
    let (int, empty) = (t.int(), t.empty_list());
    let nonempty = t.cons(int, empty);
    let possibly_empty = t.list(int);
    let old_element = t.union(int, nonempty);
    let new_element = t.union(int, possibly_empty);
    let old = t.list(old_element);
    let new = t.list(new_element);
    assert!(t.clash_fold(old, new).is_none());
    assert!(t.take_clash_folds().is_empty());
}

/// An element slot that widens by a leaf (`int` becoming `int | binary`) while
/// an ancestor's joined members already hold that leaf beside a list, is the
/// element of a list that has repeated itself: the leaf-only growth folds to
/// the ancestor rather than minting one more distinct list type per round.
/// (d60 witness, reduced from :unicode_util.gc_grow/4's third return ascent.)
#[test]
fn a_leaf_only_widening_inside_a_list_that_an_ancestor_holds_folds() {
    let mut t = Types::new();
    let (int, binary, empty) = (t.int(), t.bitstring(), t.empty_list());
    let int_list = t.list(int);
    let int_bin = t.union(int, binary);
    let int_bin_list = t.list(int_bin);
    // old: [binary | [int]] | [int | [int] | binary] | [int | binary]
    let e1 = t.union(binary, int_list);
    let e2 = t.union(int_bin, int_list);
    let r1 = t.cons(e1, empty);
    let r2 = t.cons(e2, empty);
    let r3 = t.cons(int_bin, empty);
    let old = {
        let u = t.union(r1, r2);
        t.union(u, r3)
    };
    // new adds a rung whose inner list element widened: int -> int | binary
    let e1w = t.union(binary, int_bin_list);
    let e2w = t.union(int_bin, int_bin_list);
    let n1 = t.cons(e1w, empty);
    let n2 = t.cons(e2w, empty);
    let new = {
        let u = t.union(old, n1);
        t.union(u, n2)
    };
    assert!(
        t.clash_fold(old, new).is_some(),
        "old={} new={}",
        t.display(&old),
        t.display(&new)
    );
}

#[test]
fn a_recursive_list_element_has_one_equation_across_its_alternative_ends() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let (x, y) = (t.atom_lit("x"), t.atom_lit("y"));
    let left = t.cons(int, x);
    let right = t.cons(int, y);
    let lists = t.union(left, right);
    let scalars = t.union(int, binary);
    let old = t.union(scalars, lists);

    let left = t.cons(old, x);
    let right = t.cons(scalars, y);
    let lists = t.union(left, right);
    let grown = t.union(scalars, lists);
    let folded = t.clash_fold(old, grown).expect("the element recurs at the list slot");
    assert!(
        t.is_subtype(&grown, &folded),
        "folding must cover all the observed lists"
    );
    assert_eq!(
        t.descr(&folded).lists.len(),
        1,
        "the recursive slot is shared across both terminators"
    );
    let expected_ends = t.union(x, y);
    let ends = t.list_terminator_type(&folded);
    assert!(t.is_equivalent(&ends, &expected_ends));
}

/// A recursive member that a fresh recursive member outgrows, where the fresh
/// one nests a recursive list inside the closure the old member already is
/// (the shape of a JSON decoder's accumulator slot). The nested list belongs to
/// the cluster the reopened binder takes in, so the fold cuts it back to the
/// binder instead of wrapping the previous member in a new one every round.
#[test]
fn a_recursive_member_outgrown_by_a_fresh_recursive_member_with_a_nested_one_folds() {
    let mut t = Types::new();
    let (int, binary, k) = (t.int(), t.bitstring(), t.atom_lit("k"));
    let leaf = t.union(int, binary);
    let old_member = t.recursive(1, |t, me| {
        let tail = t.list(binary);
        let second = t.union(leaf, tail);
        let pair = t.tuple(&[k, second]);
        let deeper = t.list(me[0]);
        let some = t.union(leaf, pair);
        vec![t.union(some, deeper)]
    })[0];
    let new_member = t.recursive(1, |t, me| {
        let nested = t.recursive(1, |t, _| {
            let deeper = t.list(me[0]);
            vec![t.union(leaf, deeper)]
        })[0];
        let pair = t.tuple(&[k, nested]);
        let deeper = t.list(me[0]);
        let some = t.union(leaf, pair);
        vec![t.union(some, deeper)]
    })[0];
    assert!(
        t.is_subtype(&old_member, &new_member),
        "the fresh member holds the old one"
    );
    let old = tuple_of(&mut t, old_member);
    let new = tuple_of(&mut t, new_member);
    let folded = t.clash_fold(old, new).expect("the outgrown member's nested rung folds");
    assert!(t.is_subtype(&new, &folded), "{} covers the iterate", t.display(&folded));
    let slot = t.descr(&folded).tuples[0].pos[0].elems[0];
    assert!(
        t.nested_members(&slot).is_empty(),
        "{} nests no recursive type in a recursive one",
        t.display(&slot)
    );
}

/// The recursive list `R = μt. int | [t]` outgrown by the mutually recursive
/// pair `N = μt. int | {u, t} | [t]`, `u = μu. int | binary | [t]`. `u` mentions
/// `N` but is not inside it (it also carries `binary`), yet it is part of `N`'s
/// equation, so the reopened binder takes it in. The old slot also holds a
/// finite pair, so the pair head is not new.
#[test]
fn a_recursive_member_outgrown_by_a_mutually_recursive_one_that_carries_new_leaves_folds() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.bitstring());
    let old_member = t.recursive(1, |t, me| {
        let deeper = t.list(me[0]);
        vec![t.union(int, deeper)]
    })[0];
    let new_member = t.recursive(2, |t, me| {
        let pair = t.tuple(&[me[1], me[0]]);
        let deeper = t.list(me[0]);
        let some = t.union(int, pair);
        let n = t.union(some, deeper);
        let leaf = t.union(int, binary);
        let u = t.list(me[0]);
        vec![n, t.union(leaf, u)]
    })[0];
    assert!(t.is_subtype(&old_member, &new_member), "N holds R");
    let pair = t.tuple(&[int, int]);
    let (recursive_row, finite_row) = (t.tuple(&[old_member, int]), t.tuple(&[pair, binary]));
    let old = t.union(recursive_row, finite_row);
    let new = t.tuple(&[new_member, int]);
    let folded = t
        .clash_fold(old, new)
        .expect("the outgrown member's equation partner folds");
    assert!(t.is_subtype(&new, &folded), "{} covers the iterate", t.display(&folded));
    let slot = t.descr(&folded).tuples[0].pos[0].elems[0];
    assert!(
        t.nested_members(&slot).is_empty(),
        "{} nests no recursive type in a recursive one",
        t.display(&slot)
    );
}

/// One round of `M.term/1`'s return: `:leaf | [r] | [{:k, r}] | {:w, [], [r]}`.
fn term_step(t: &mut Types, r: Ty) -> Ty {
    let (leaf, w, k, empty) = (t.atom_lit("leaf"), t.atom_lit("w"), t.atom_lit("k"), t.empty_list());
    let list_of_r = t.list(r);
    let wrapped = t.tuple(&[w, empty, list_of_r]);
    let keyed = t.tuple(&[k, r]);
    let list_of_keyed = t.list(keyed);
    let with_wrapped = t.union(leaf, wrapped);
    let with_keyed = t.union(with_wrapped, list_of_keyed);
    t.union(with_keyed, list_of_r)
}

fn term_join(t: &mut Types, r: Ty) -> Ty {
    let step = term_step(t, r);
    t.union(r, step)
}

/// The return of `M.term/1` after two ascents: a cluster of two recursive
/// members, the term `O` and its list partner `μu. [O]` under `{:w, [], ·}`.
fn term_after_two_ascents(t: &mut Types) -> Ty {
    let leaf = t.atom_lit("leaf");
    let first_join = term_join(t, leaf);
    let first = t.clash_fold(leaf, first_join).unwrap_or(first_join);
    let second_join = term_join(t, first);
    t.clash_fold(first_join, second_join).expect("the second ascent folds")
}

/// `M.term/1` wraps its whole return in three different constructors. Reopening
/// the term member must take its list partner with it: a partner left behind
/// carries a closed copy of the whole previous iterate into the result, and
/// every ascent adds another layer around it. Taken together, the fold covers
/// the next iterate, no round grows past a small bound, and the ladder settles
/// on a type that holds no copy of an early iterate.
#[test]
fn a_reopened_term_takes_its_list_partner_so_the_return_ladder_settles() {
    let mut t = Types::new();
    let stale_copy = {
        let (leaf, k) = (t.atom_lit("leaf"), t.atom_lit("k"));
        let keyed = t.tuple(&[k, leaf]);
        let list = t.list(keyed);
        t.display(&list)
    };
    let two = term_after_two_ascents(&mut t);
    let next = term_join(&mut t, two);
    let mut folded = t.clash_fold(two, next).expect("the cluster reopens as a whole");
    assert!(
        t.is_subtype(&next, &folded),
        "{} covers the next iterate",
        t.display(&folded)
    );
    let mut settled_after = None;
    for round in 0..6 {
        let shown = t.display(&folded);
        assert!(shown.len() < 200, "round {round}: {} bytes: {shown}", shown.len());
        let joined = term_join(&mut t, folded);
        if joined == folded {
            assert_eq!(
                shown.matches(&stale_copy).count(),
                0,
                "the settled type holds a stale copy: {shown}"
            );
            settled_after = Some(round);
            break;
        }
        folded = t.clash_fold(folded, joined).unwrap_or(joined);
    }
    assert!(settled_after.is_some(), "the ladder settles within six rounds");
}

fn frame(t: &mut Types, tag: Ty, saved: Ty, stack: Ty) -> Ty {
    let payload = t.cons_cell(saved, stack);
    t.cons_cell(tag, payload)
}

#[test]
fn pushing_a_complete_frame_folds_after_its_saved_field() {
    let mut t = Types::new();
    let empty = t.empty_list();
    let tag = t.atom_lit("frame");
    let saved = t.int();
    let push = |t: &mut Types, stack| frame(t, tag, saved, stack);
    let first = push(&mut t, empty);
    let old = t.union(empty, first);
    let second = push(&mut t, old);
    let grown = t.union(old, second);
    let folded = t.clash_fold(old, grown).expect("the same frame was pushed again");
    assert!(t.is_subtype(&grown, &folded), "every observed stack is reachable");
    let payload = t.list_tail_type(&folded);
    assert_eq!(
        t.list_head_type(&payload),
        saved,
        "popping the tag exposes only the saved field"
    );
    let suffix = t.list_tail_type(&payload);
    assert!(
        t.is_equivalent(&suffix, &folded),
        "popping the saved field restores a stack"
    );
    let next = push(&mut t, folded);
    assert!(
        t.is_subtype(&next, &folded),
        "another complete push stays inside the fold"
    );
    assert!(
        t.clash_fold_join(folded, next).is_none(),
        "the next iteration has settled"
    );
}

#[test]
fn a_recursive_stack_of_alternate_frames_preserves_each_tags_payload() {
    let mut t = Types::new();
    let empty = t.empty_list();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let int = t.int();
    let fields = [(a, empty), (b, int)];
    let push = |t: &mut Types, stack| {
        let alternatives = fields.map(|(tag, saved)| frame(t, tag, saved, stack));
        t.union(alternatives[0], alternatives[1])
    };
    let first = push(&mut t, empty);
    let old = t.union(empty, first);
    let next = push(&mut t, old);
    let folded = t
        .clash_fold_join(old, next)
        .expect("both pushes return to the same stack");
    assert!(t.is_subtype(&old, &folded) && t.is_subtype(&next, &folded));
    for (tag, saved) in fields {
        let any = t.any();
        let guard = t.cons(tag, any);
        let matched = t.intersect(folded, guard);
        let payload = t.list_tail_type(&matched);
        assert_eq!(t.list_head_type(&payload), saved);
        let suffix = t.list_tail_type(&payload);
        assert!(t.is_equivalent(&suffix, &folded));
    }
    let grown = push(&mut t, folded);
    assert!(t.is_subtype(&grown, &folded));
}

#[test]
fn a_stack_carried_in_a_tuple_keeps_its_saved_field_when_folded() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let int = t.int();
    let tag = t.atom_lit("tag");
    let push = |t: &mut Types, stack| frame(t, tag, int, stack);
    let first = push(&mut t, nil);
    let old_stack = t.union(nil, first);
    let second = push(&mut t, old_stack);
    let new_stack = t.union(old_stack, second);
    let old = t.tuple(&[old_stack]);
    let new = t.tuple(&[new_stack]);
    let folded = t.clash_fold(old, new).expect("the tuple carries a growing stack");
    assert!(t.is_subtype(&new, &folded));
    let stack = t.descr(&folded).tuples[0].pos[0].elems[0];
    let payload = t.list_tail_type(&stack);
    assert_eq!(t.list_head_type(&payload), int);
    let next = push(&mut t, stack);
    assert!(t.is_subtype(&next, &stack));
}

#[test]
fn a_one_cell_push_and_a_two_cell_push_return_to_the_stack_at_different_depths() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let tag = t.float();
    let key = t.str_t();
    let saved = t.int();
    let push = |t: &mut Types, stack| {
        let frame = frame(t, tag, saved, stack);
        let key = t.cons_cell(key, stack);
        t.union(key, frame)
    };
    let first = push(&mut t, nil);
    let old = t.union(nil, first);
    let second = push(&mut t, old);
    let folded = t
        .clash_fold_join(old, second)
        .expect("both pushes terminate at a stack");
    let any = t.any();
    let with_tag = t.cons(tag, any);
    let tagged = t.intersect(folded, with_tag);
    let payload = t.list_tail_type(&tagged);
    assert_eq!(t.list_head_type(&payload), saved);
    let with_key = t.cons(key, any);
    let keyed = t.intersect(folded, with_key);
    let suffix = t.list_tail_type(&keyed);
    assert!(t.is_equivalent(&folded, &suffix));
    let next = push(&mut t, folded);
    assert!(t.is_subtype(&next, &folded));
}

/// Growing the empty accumulator's stack cannot put an empty stack beside
/// an accumulator that already holds a value.
#[test]
fn growing_one_callers_stack_preserves_the_other_callers_frame() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let array = t.atom_lit("array");
    let int = t.int();
    let values = t.non_empty_list(int);
    let outer = frame(&mut t, array, nil, nil);
    let parent = t.union(nil, outer);
    let matched = t.difference(parent, nil);
    let next_stack = frame(&mut t, array, nil, parent);
    let first = t.tuple(&[nil, parent]);
    let other = t.tuple(&[values, matched]);
    let prior = t.union(first, other);
    let incoming = t.tuple(&[nil, next_stack]);
    let impossible = t.tuple(&[values, nil]);
    assert!(t.is_disjoint(&prior, &impossible));
    assert!(t.is_disjoint(&incoming, &impossible));

    let folded = t
        .clash_fold_join(prior, incoming)
        .expect("the stack grows by one frame");
    assert!(t.is_subtype(&prior, &folded) && t.is_subtype(&incoming, &folded));
    assert!(
        t.is_disjoint(&folded, &impossible),
        "the other caller still has a frame"
    );
    let another_frame = frame(&mut t, array, nil, next_stack);
    let another_push = t.tuple(&[nil, another_frame]);
    assert!(
        t.is_subtype(&another_push, &folded),
        "the growing caller can push again"
    );
}

#[test]
fn a_nonempty_stack_preserves_its_shortest_frame_as_it_grows() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let array = t.atom_lit("array");
    let object = t.atom_lit("object");
    let key = t.str_t();
    let shortest = frame(&mut t, array, nil, nil);
    let object = frame(&mut t, object, nil, nil);
    let keyed = t.cons_cell(key, object);
    let mut stack = t.union(shortest, keyed);
    for _ in 0..5 {
        let next = frame(&mut t, array, nil, stack);
        if t.is_subtype(&next, &stack) {
            assert!(t.is_subtype(&shortest, &stack) && t.is_subtype(&keyed, &stack));
            let any = t.any();
            let guard = t.cons(array, any);
            let tagged = t.intersect(stack, guard);
            let payload = t.list_tail_type(&tagged);
            let rest = t.list_tail_type(&payload);
            assert!(t.is_subtype(&nil, &rest), "the shortest frame still ends in []");
            return;
        }
        stack = t.clash_fold_join(stack, next).unwrap_or_else(|| t.union(stack, next));
    }
    panic!("the nonempty stack kept growing");
}

#[test]
fn folding_a_list_summary_beside_a_constructed_frame_preserves_the_frame() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let int = t.int();
    let tag = t.atom_lit("frame");
    let fixed = frame(&mut t, tag, int, nil);
    let old = nest(&mut t, int, |t, item| t.list(item), 1);
    let new = nest(&mut t, int, |t, item| t.list(item), 2);
    let old = t.union(old, fixed);
    let new = t.union(new, fixed);
    let folded = t.clash_fold(old, new).expect("the summary's element recurs");
    let any = t.any();
    let guard = t.cons(tag, any);
    let tagged = t.intersect(folded, guard);
    assert!(
        t.is_equivalent(&tagged, &fixed),
        "only the frame has this tag: {}",
        t.display(&folded)
    );
}

#[test]
fn a_key_that_reads_all_cells_forgets_a_recursive_frames_position() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let tag = t.atom_lit("tag");
    let int = t.int();
    let stack = t.recursive(1, |t, vars| {
        let pushed = frame(t, tag, int, vars[0]);
        vec![t.union(nil, pushed)]
    })[0];
    let cells = t.union(tag, int);
    let summary = t.list(cells);
    let key = |t: &mut Types, input| {
        let any = t.any();
        let arrow = t.arrow(&[input], any);
        let demand = [DispatchDemand::Whole];
        t.activation_key_arrow(
            arrow,
            false,
            &KeyDemand {
                local: &demand,
                forwarded: &demand,
                returned: &[],
                consumes_callable_identity: false,
            },
        )
    };
    assert!(!t.probe_keys_as_itself(&stack, 0));
    assert_eq!(key(&mut t, stack), key(&mut t, summary));
    let payload = t.list_tail_type(&stack);
    assert_eq!(t.list_head_type(&payload), int);
}

#[test]
fn folding_a_walk_down_an_improper_list_keeps_every_suffix() {
    let mut t = Types::new();
    let int = t.int();
    let end = t.atom_lit("end");
    let one = t.cons_cell(int, end);
    let two = t.cons_cell(int, one);
    let three = t.cons_cell(int, two);
    let mut row = three;
    for suffix in [two, one, end] {
        let incoming = t.union(row, suffix);
        let folded = t.clash_fold_join(row, suffix).unwrap_or(incoming);
        assert!(
            t.is_subtype(&incoming, &folded),
            "{} must cover {}",
            t.display(&folded),
            t.display(&incoming)
        );
        row = folded;
    }
    for suffix in [one, two, three] {
        assert!(t.is_subtype(&suffix, &row));
    }
}

#[test]
fn reopening_keyed_object_frames_keeps_the_saved_list_separate_from_the_stack() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let int = t.int();
    let items = t.list(int);
    let array = t.atom_lit("array");
    let object = t.atom_lit("object");
    let key = t.str_t();
    let any = t.any();
    let invalid_object = frame(&mut t, object, array, any);
    let invalid_stack = t.cons_cell(key, invalid_object);

    let join = |t: &mut Types, old, next| {
        let joined = t.clash_fold_join(old, next).unwrap_or_else(|| t.union(old, next));
        assert!(t.is_subtype(&old, &joined) && t.is_subtype(&next, &joined));
        assert!(
            t.is_disjoint(&joined, &invalid_stack),
            "a key and object tag must still precede a saved list"
        );
        joined
    };
    let array_frame = frame(&mut t, array, nil, nil);
    let first = join(&mut t, nil, array_frame);
    let object_frame = frame(&mut t, object, items, nil);
    let second = join(&mut t, first, object_frame);
    let nested = frame(&mut t, object, nil, first);
    let mut stack = join(&mut t, second, nested);
    let keyed = |t: &mut Types, saved, stack| {
        let frame = frame(t, object, saved, stack);
        t.cons_cell(key, frame)
    };
    let next = keyed(&mut t, items, stack);
    stack = join(&mut t, stack, next);
    let next = keyed(&mut t, nil, stack);
    stack = join(&mut t, stack, next);
    let further = keyed(&mut t, nil, stack);
    assert!(
        t.is_subtype(&further, &stack),
        "another legal push stays inside the folded stack"
    );

    let matches_key = t.cons_cell(key, any);
    let keyed_stack = t.intersect(stack, matches_key);
    let object_frame = t.list_tail_type(&keyed_stack);
    let fields = t.list_tail_type(&object_frame);
    let saved = t.list_head_type(&fields);
    let proper = t.list(any);
    assert!(
        t.is_subtype(&saved, &proper),
        "every saved accumulator is a proper list"
    );
}

#[test]
fn a_mixed_list_between_two_returning_families_closes_under_another_list() {
    let mut t = Types::new();
    let (int, binary) = (t.int(), t.str_t());
    let trees = |t: &mut Types, leaf| {
        t.recursive(1, |t, x| {
            let list = t.list(x[0]);
            vec![t.union(leaf, list)]
        })[0]
    };
    let (numbers, binaries) = (trees(&mut t, int), trees(&mut t, binary));
    let left = t.tuple(&[numbers, int]);
    let right = t.tuple(&[binaries, binary]);
    let stable = t.atom_lit("stable");
    let pid = t.pid();
    let stable_row = t.tuple(&[pid, stable]);
    let separate = t.recursive(1, |t, x| {
        let pair = t.tuple(&[stable, x[0]]);
        vec![t.union(pid, pair)]
    })[0];
    let separate_tag = t.atom_lit("separate");
    let separate_row = t.tuple(&[separate, separate_tag]);
    let old = t.union(left, right);
    let stable_rows = t.union(stable_row, separate_row);
    let old = t.union(old, stable_rows);
    let leaves = t.union(int, binary);
    let mixed = t.list(leaves);
    let marker = t.nil();
    let fresh = t.tuple(&[mixed, marker]);
    let distributed = t.tuple(&[leaves, marker]);
    let finite_step = t.union(old, distributed);
    let retained = t.clash_fold(old, finite_step).unwrap_or(finite_step);
    assert!(
        t.is_subtype(&retained, &finite_step),
        "the scalar union already lies inside the old families"
    );
    let covered = t.union(pid, int);
    let extra_tag = t.atom_lit("covered");
    let covered_row = t.tuple(&[covered, extra_tag]);
    let next = t.union(old, covered_row);
    let next = t.union(next, fresh);
    let folded = t
        .clash_fold(old, next)
        .expect("the two list families recur beside a mixed list");
    let closure = trees(&mut t, leaves);
    let expected = t.tuple(&[closure, marker]);
    assert!(
        t.is_subtype(&expected, &folded),
        "another mixed nesting is already covered"
    );
    assert!(t.is_subtype(&next, &folded), "the equation covers each input row");
    let crossed = t.tuple(&[mixed, stable]);
    assert!(
        t.is_disjoint(&crossed, &folded),
        "a disjoint stable row keeps its field"
    );
    let tags = t.union(leaves, marker);
    let participating = t.tuple(&[closure, tags]);
    let unchanged = t.union(stable_rows, covered_row);
    let bound = t.union(unchanged, participating);
    assert!(
        t.is_subtype(&folded, &bound),
        "the fold stays within the mixed-tree equation"
    );
}

#[test]
fn an_escape_accumulator_closes_under_both_binary_tailed_pushes() {
    let mut t = Types::new();
    let (int, binary, empty) = (t.int(), t.str_t(), t.empty_list());
    let quote = t.cons(int, empty);
    let byte_tail = t.cons(int, binary);
    let push = |t: &mut Types, acc| {
        let escaped = t.cons(acc, binary);
        let plain = t.cons(acc, byte_tail);
        let pushed = t.union(escaped, plain);
        t.union(quote, pushed)
    };
    let reachable = t.recursive(1, |t, x| vec![push(t, x[0])])[0];
    let ends = t.union(empty, binary);
    let elements = t.recursive(1, |t, x| {
        let lists = t.possibly_empty_cons(x[0], ends);
        vec![t.union(int, lists)]
    })[0];
    let lists = t.possibly_empty_cons(elements, ends);
    let mut acc = quote;
    for _ in 0..6 {
        let next = push(&mut t, acc);
        if t.is_subtype(&next, &acc) {
            assert!(
                t.is_subtype(&reachable, &acc),
                "every reachable accumulator is admitted"
            );
            assert!(
                t.is_subtype(&acc, &lists),
                "only nested integer lists with these endings are admitted"
            );
            return;
        }
        let grown = t.union(acc, next);
        acc = t.clash_fold(acc, grown).unwrap_or(grown);
        assert!(
            t.is_subtype(&grown, &acc),
            "the accumulator contains the previous pushes"
        );
    }
    panic!("the inferred accumulator must hold another legal push");
}

#[test]
fn widening_a_keyed_object_call_cannot_give_it_an_array_parent() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let key = t.str_t();
    let array = t.atom_lit("array");
    let value = t.int();
    let array_frame = t.cons_cell(array, nil);
    let parents = t.union(nil, array_frame);
    let first_key = t.cons_cell(key, nil);
    let stacks = t.union(parents, first_key);
    let prior = t.tuple(&[nil, stacks]);
    let nested_key = t.cons_cell(key, parents);
    let offered = t.tuple(&[value, nested_key]);
    let observed = t.union(prior, offered);
    let widened = t.clash_fold_join(prior, offered).unwrap_or(observed);
    let forbidden = t.tuple(&[value, array_frame]);
    assert!(t.is_disjoint(&observed, &forbidden));
    assert!(t.is_disjoint(&widened, &forbidden), "{}", t.display(&widened));
    assert!(t.is_equivalent(&widened, &observed));
}

#[test]
fn one_callers_stack_closes_over_repeated_pushes() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let key = t.str_t();
    let value = t.int();
    let one = t.cons_cell(key, nil);
    let parents = t.union(nil, one);
    let before = t.tuple(&[value, parents]);
    let next = t.cons_cell(key, parents);
    let offered = t.tuple(&[value, next]);
    let observed = t.union(before, offered);
    let result = t.clash_fold_join(before, offered).unwrap_or(observed);
    let stack = t.recursive(1, |t, vars| {
        let pushed = t.cons_cell(key, vars[0]);
        vec![t.union(nil, pushed)]
    })[0];
    let expected = t.tuple(&[value, stack]);
    assert!(t.is_equivalent(&result, &expected), "{}", t.display(&result));
}

#[test]
fn a_keyed_use_of_an_existing_frame_does_not_change_the_frames_recursive_references() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let key = t.str_t();
    let object = t.atom_lit("object");
    let bare = t.recursive(1, |t, vars| {
        let keyed = t.cons_cell(key, vars[0]);
        let parents = t.union(nil, keyed);
        let saved = t.cons_cell(nil, parents);
        vec![t.cons_cell(object, saved)]
    })[0];
    let keyed = t.cons_cell(key, bare);
    let phases = t.union(bare, keyed);
    let a = t.atom_lit("first");
    let b = t.atom_lit("second");
    let saved = t.cons_cell(nil, nil);
    let finite = t.cons_cell(object, saved);
    let finite_key = t.cons_cell(key, finite);
    let old_first = t.tuple(&[bare, a]);
    let second = t.tuple(&[finite_key, b]);
    let old = t.union(old_first, second);
    let new_first = t.tuple(&[phases, a]);
    let next = t.union(new_first, second);
    let actual = t.clash_fold(old, next).unwrap_or(next);
    let any = t.any();
    let legal = t.tuple(&[phases, any]);
    assert!(t.is_subtype(&next, &actual));
    assert!(t.is_subtype(&actual, &legal), "{}", t.display(&actual));
}

#[test]
fn a_mutually_recursive_exact_cell_still_reopens() {
    let mut t = Types::new();
    let int = t.int();
    let binary = t.str_t();
    let int_or_binary = t.union(int, binary);
    let family = |t: &mut Types, leaf| {
        t.recursive(2, |t, binders| {
            let cell = t.cons_cell(binders[1], binders[0]);
            let tuple = t.tuple(&[binders[0]]);
            let empty = t.empty_list();
            vec![t.union(leaf, cell), t.union(empty, tuple)]
        })[0]
    };
    let narrow_family = family(&mut t, int);
    let wide_family = family(&mut t, int_or_binary);
    let old = t.tuple(&[narrow_family]);
    let new = t.tuple(&[wide_family]);

    let folded = t.clash_fold(old, new).expect("the exact-cell family reopens");
    assert!(t.is_subtype(&new, &folded));
    assert!(t.is_subtype(&folded, &new));
    let folds = t.take_clash_folds();
    assert_eq!(folds.len(), 1);
    assert_eq!(folds[0].path, vec![0]);
}

#[test]
fn an_excluded_head_cannot_return_through_an_exact_tail_back_edge() {
    let mut t = Types::new();
    let nil = t.empty_list();
    let object = t.atom_lit("object");
    let array = t.atom_lit("array");
    let key = t.str_t();
    let any = t.any();
    let tags = t.union(array, object);
    let array_shape = t.cons(array, any);
    let signed_bare = |t: &mut Types, stack| {
        let with_both_tags = frame(t, tags, nil, stack);
        let bare = t.difference(with_both_tags, array_shape);
        assert!(t.descr(&bare).lists.iter().any(|clause| !clause.neg.is_empty()));
        bare
    };
    let bare = signed_bare(&mut t, nil);
    let keyed = t.cons_cell(key, bare);
    let child = signed_bare(&mut t, keyed);
    let array_base = frame(&mut t, array, nil, nil);
    let prior = t.union(array_base, bare);
    let prior = t.union(prior, keyed);
    let prior = t.union(prior, child);
    let offered = t.cons_cell(key, child);
    let observed = t.union(prior, offered);
    let folded = t.clash_fold_join(prior, offered).unwrap_or(observed);
    let wrong_phase = t.cons_cell(key, array_shape);
    assert!(t.is_subtype(&observed, &folded));
    assert!(t.is_disjoint(&observed, &wrong_phase));
    assert!(t.is_disjoint(&folded, &wrong_phase), "{}", t.display(&folded));

    let genuine = t.cons_cell(key, array_base);
    let grown = t.union(folded, genuine);
    let grown = t.clash_fold_join(folded, genuine).unwrap_or(grown);
    assert!(t.is_subtype(&genuine, &grown));
}

/// A reopened family names its members through a binder. A cell whose tail
/// was a member then ends in that binder, and what the cell holds is read
/// from its new tail: a list of `:object | int` holds none of the lists that
/// end in an unknown tail, so joining the two keeps both.
#[test]
fn a_cell_whose_tail_is_replaced_holds_what_its_new_tail_holds() {
    let mut t = Types::new();
    let (int, object) = (t.int(), t.atom_lit("object"));
    let member = t.list(int);
    let cell = t.cons_cell(object, member);
    let binder = t.mint_binder();
    let reference = t.type_var(binder);
    let replaced = t.replace_members(cell, &[(member, reference)], true);
    assert_eq!(
        replaced,
        t.cons_cell(object, reference),
        "[:object | M] with M named by its binder is the cell [:object | α]"
    );
    let either = t.union(object, int);
    let lists = t.list(either);
    let joined = t.union(lists, replaced);
    assert!(
        t.is_subtype(&replaced, &joined),
        "the join of [:object | int] and [:object | α] holds [:object | α]"
    );
}

/// Standing seed 87 grows by wrapping its previous value in an equal pair.
/// Each bound on the two fields restricts the one value they share.
#[test]
fn folding_another_equal_pair_preserves_both_recursive_inputs() {
    let mut t = Types::new();
    let z = t.atom_lit("z");
    let leaf = t.non_empty_list(z);
    let q = t.atom_lit("q");
    let step = |t: &mut Types, left, right, tagged| {
        let pair = t.tuple_with_equal_fields(&[left, right], &[(0, 1)]);
        let tag = t.tuple(&[tagged, q]);
        let tuples = t.union(pair, tag);
        t.union(tuples, leaf)
    };
    let tree = t.recursive(1, |t, x| vec![step(t, x[0], x[0], x[0])])[0];
    let spine = t.recursive(1, |t, x| {
        let node = t.tuple(&[tree, x[0]]);
        let body = t.union(q, node);
        vec![t.union(body, leaf)]
    })[0];
    let node = t.tuple(&[tree, spine]);
    let branches = t.union(node, leaf);
    let restricted = |t: &mut Types, bound| t.recursive(1, |t, x| vec![step(t, x[0], bound, tree)])[0];
    let left = restricted(&mut t, branches);
    let chain = t.recursive(1, |t, x| {
        let tagged = t.tuple(&[x[0], q]);
        vec![t.union(tagged, leaf)]
    })[0];
    let tagged = t.tuple(&[chain, q]);
    let right = t.recursive(1, |t, x| vec![step(t, x[0], tagged, x[0])])[0];
    let inner = step(&mut t, tree, right, tree);
    let outer = step(&mut t, inner, branches, tree);
    let bound = step(&mut t, left, outer, tree);
    let shared = restricted(&mut t, bound);
    let old = step(&mut t, shared, shared, tree);
    let new = step(&mut t, old, old, tree);

    let folded = t
        .clash_fold(old, new)
        .expect("another equal pair closes the growing tree");
    assert!(t.is_subtype(&old, &folded));
    assert!(t.is_subtype(&new, &folded));
    let unequal = t.tuple(&[leaf, tagged]);
    assert!(t.is_disjoint(&unequal, &folded), "a list and a tuple cannot be equal");
    // The tag admits arbitrary binary trees. The equal pair still
    // requires its shared value to belong to the original tree.
    let values = t.recursive(1, |t, x| {
        let pair = t.tuple(&[x[0], x[0]]);
        let nodes = t.union(q, pair);
        vec![t.union(nodes, leaf)]
    })[0];
    let expected = step(&mut t, values, tree, values);
    assert!(t.is_subtype(&folded, &expected) && t.is_subtype(&expected, &folded));
}

#[test]
fn a_partner_keeps_its_leaf_under_the_constructor_in_either_spelling() {
    let mut t = Types::new();
    let (a, b, x, y) = (t.atom_lit("a"), t.atom_lit("b"), t.atom_lit("x"), t.atom_lit("y"));
    let family = t.recursive(2, |t, nodes| {
        let left = t.tuple(&[x, nodes[0]]);
        let right = t.tuple(&[y, nodes[1]]);
        let wrapped = t.union(left, right);
        vec![t.union(a, wrapped), t.union(b, wrapped)]
    });
    let slot = family[0];
    let separate = t.recursive(1, |t, nodes| {
        let left = t.tuple(&[x, slot]);
        let right = t.tuple(&[y, nodes[0]]);
        let wrapped = t.union(left, right);
        vec![t.union(b, wrapped)]
    })[0];
    assert_eq!(separate, family[1]);
    let old = t.tuple(&[slot]);
    let bare = t.tuple(&[b]);
    let c = t.atom_lit("c");
    let nested = t.union(separate, c);
    let left = t.tuple(&[x, slot]);
    let right = t.tuple(&[y, nested]);
    let both = t.union(left, right);
    let grown = t.union(a, both);
    let new = t.tuple(&[grown]);
    let folded = t.clash_fold(old, new).expect("the local cycle folds");
    assert!(t.is_subtype(&new, &folded));
    assert!(t.is_disjoint(&new, &bare));
    assert!(
        t.is_disjoint(&folded, &bare),
        "partner leaf escaped: {}",
        t.display(&folded)
    );
}

/// The final field keeps the marker alternative distinct during tuple normalization.
#[test]
fn a_paired_return_closes_both_paths_only_in_the_tuple_that_repeats_the_state() {
    let mut t = Types::new();
    let (leaf, tag, value, marker) = (
        t.atom_lit("leaf"),
        t.atom_lit("x"),
        t.atom_lit("v"),
        t.atom_lit("marker"),
    );
    let wrapped = t.recursive(2, |t, nodes| {
        let pair = t.tuple(&[nodes[1], value]);
        let row = t.tuple(&[tag, nodes[0], nodes[1], value]);
        vec![pair, t.union(leaf, row)]
    })[0];
    let wider = t.recursive(1, |t, nodes| {
        let pair = t.tuple(&[nodes[0], value]);
        let row = t.tuple(&[tag, nodes[0], nodes[0], value]);
        let alternatives = t.union(leaf, pair);
        vec![t.union(alternatives, row)]
    })[0];
    let previous = t.tuple(&[tag, wrapped, wider, value]);
    let old = t.union(leaf, previous);
    let step = |t: &mut Types, state| {
        let pair = t.tuple(&[state, value]);
        t.tuple(&[tag, pair, state, value])
    };
    let repeated = step(&mut t, old);
    let sibling = t.tuple(&[tag, marker, old, leaf]);
    let offer = t.union(repeated, sibling);
    let joined = t.union(old, offer);
    let folded = t.clash_fold(old, joined).expect("the two uses return to the root");
    let next = step(&mut t, folded);
    let bare = t.tuple(&[tag, leaf, leaf, value]);
    let leaked = t.tuple(&[tag, marker, repeated, leaf]);
    assert!(t.is_subtype(&joined, &folded));
    assert!(t.is_subtype(&next, &folded), "the next step still grows");
    assert!(t.is_disjoint(&bare, &folded), "a leaf escaped its wrapper");
    assert!(
        !t.is_subtype(&leaked, &folded),
        "the marker branch inherited another branch's return"
    );
}
