use super::{list_clause_empty, list_denotation, phi_tuple};
use crate::kernel::cell::ConsSig;
use crate::kernel::conj::Conj;
use crate::kernel::descr::Descr;
use crate::kernel::sigs::ListSig;
use crate::kernel::{Ty, Types};

/// Deciding emptiness carries no path of descriptors under decision, which is
/// sound only while every descriptor names descriptors interned before it.
#[test]
fn a_descriptor_names_only_types_interned_before_it() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom_lit("a");
    let list = t.list(int);
    let pair = t.tuple(&[int, list]);
    let nested = t.tuple(&[pair, list]);
    let resource = t.resource(nested);
    let arrow = t.arrow(&[nested, atom], resource);
    let either = t.union(pair, atom);
    let meet = t.intersect(either, pair);
    let rest = t.difference(nested, pair);
    let spread = t.union(arrow, rest);
    let _ = (meet, spread);

    for ty in t.interned_tys() {
        let reachable = t.reachable(ty, |_| {});
        assert!(
            reachable.iter().all(|named| named.as_u32() <= ty.as_u32()),
            "type {} names a type interned after it, so deciding its emptiness would not descend",
            ty.as_u32()
        );
    }
}

/// Proper lists over several elements, and lists ending in a non-list
/// terminator, alone and alongside `[]`.
fn list_sigs(t: &mut Types) -> Vec<ListSig> {
    let int = t.int();
    let float = t.float();
    let number = t.union(int, float);
    let any = t.any();
    let ints = t.list(int);
    let anys = t.list(any);
    let empty = t.empty_list();
    let atom = t.atom();
    let atom_or_empty = t.union(atom, empty);
    let terminator = t.any_terminator();
    let conses = [
        None,
        Some((int, empty)),
        Some((float, empty)),
        Some((number, empty)),
        Some((any, empty)),
        Some((ints, empty)),
        Some((anys, empty)),
        Some((int, atom)),
        Some((number, atom_or_empty)),
        Some((any, terminator)),
    ];
    conses
        .into_iter()
        .flat_map(|cons| {
            [true, false].map(|empty| ListSig {
                empty,
                cons: cons.map(|(elem, last)| ConsSig::homogeneous(elem, last)),
            })
        })
        .collect()
}

/// Every choice of at most two signatures from the pool, in a fixed order.
fn at_most_two(sigs: &[ListSig]) -> Vec<Vec<ListSig>> {
    let mut choices = vec![Vec::new()];
    for (i, a) in sigs.iter().enumerate() {
        choices.push(vec![a.clone()]);
        for b in &sigs[i + 1..] {
            choices.push(vec![a.clone(), b.clone()]);
        }
    }
    choices
}

/// A list clause denotes nothing exactly when its denotation is absent, so the
/// emptiness decision and the denotation can never disagree.
#[test]
fn a_list_clause_is_empty_exactly_when_it_has_no_denotation() {
    let mut t = Types::new();
    let sigs = list_sigs(&mut t);
    let choices = at_most_two(&sigs);
    let cx = t.ctx();

    let (mut empty, mut inhabited) = (0usize, 0usize);
    for pos in &choices {
        for neg in &choices {
            let clause = Conj {
                pos: pos.clone(),
                neg: neg.clone(),
            };
            let decided = list_clause_empty(cx, &clause);
            assert_eq!(
                decided,
                list_denotation(cx, &clause).is_none(),
                "emptiness and denotation disagree on {clause:?}"
            );
            if decided {
                empty += 1;
            } else {
                inhabited += 1;
            }
        }
    }
    assert!(
        empty > 1000 && inhabited > 1000,
        "the clause set must exercise both answers: {empty} empty, {inhabited} inhabited"
    );
}

/// Descriptors over every axis, in the shapes the kernel meets: finite and
/// cofinite scalars, brands, tuples of several arities, lists, maps, resources
/// and arrows, and the raw unions, complements and differences that leave
/// negative literals in a clause.
fn descriptor_pool(t: &mut Types) -> Vec<Descr> {
    let any = t.any();
    let none = t.none();
    let int = t.int();
    let float = t.float();
    let number = t.union(int, float);
    let binary = t.str_t();
    let atom = t.atom();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let a_or_b = t.union(a, b);
    let nil = t.nil();
    let boolean = t.bool();
    let pid = t.builtin_opaque(crate::kernel::BuiltinOpaque::Pid);
    let meters = t.mint_brand(int, "Meters");
    let feet = t.mint_brand(int, "Feet");
    let ints = t.list(int);
    let anys = t.list(any);
    let some_ints = t.non_empty_list(int);
    let no_list = t.empty_list();
    let unit = t.tuple(&[]);
    let one = t.tuple(&[int]);
    let pair = t.tuple(&[int, int]);
    let mixed = t.tuple(&[int, float]);
    let tagged = t.tuple(&[a, int]);
    let wide = t.tuple(&[any, any]);
    let nested = t.tuple(&[one, int]);
    let choice = t.tuple(&[number, a_or_b]);
    let triple = t.tuple(&[int, atom, number]);
    let tuple_top = t.tuple_top();
    let key = crate::ground_value::MapKey::Atom("k".to_string());
    let map_int = t.map(&[(key.clone(), int)]);
    let map_float = t.map(&[(key, float)]);
    let map_top = t.map_top();
    let res_int = t.resource(int);
    let res_any = t.resource(any);
    let to_int = t.arrow(&[int], int);
    let to_any = t.arrow(&[any], int);
    let binary_fn = t.arrow(&[int, int], int);
    let rest = t.difference(tuple_top, pair);
    let tagged_rest = t.difference(choice, tagged);
    let listy = t.union(ints, pair);

    let base: Vec<Ty> = vec![
        none,
        any,
        int,
        float,
        number,
        binary,
        atom,
        a,
        a_or_b,
        nil,
        boolean,
        pid,
        meters,
        feet,
        ints,
        anys,
        some_ints,
        no_list,
        unit,
        one,
        pair,
        mixed,
        tagged,
        wide,
        nested,
        choice,
        triple,
        tuple_top,
        map_int,
        map_float,
        map_top,
        res_int,
        res_any,
        to_int,
        to_any,
        binary_fn,
        rest,
        tagged_rest,
        listy,
    ];
    let cx = t.ctx();
    let bases: Vec<Descr> = base.iter().map(|ty| cx.descr(ty).clone()).collect();
    let mut pool = bases.clone();
    for (i, d) in bases.iter().enumerate() {
        pool.push(Descr::any().diff(d));
        pool.push(d.union(cx, &bases[(i + 1) % bases.len()]));
        pool.push(d.diff(&bases[(i + 3) % bases.len()]));
        pool.push(d.intersect(&Descr::any().diff(&bases[(i + 5) % bases.len()])));
    }
    pool
}

/// Disjointness is the emptiness of the meet, asked without building the meet,
/// on every pair of descriptors the pool offers.
#[test]
fn two_descriptors_are_disjoint_exactly_when_their_meet_is_empty() {
    let mut t = Types::new();
    let pool = descriptor_pool(&mut t);
    let cx = t.ctx();

    let (mut disjoint, mut overlapping) = (0usize, 0usize);
    for (i, a) in pool.iter().enumerate() {
        for (j, b) in pool.iter().enumerate() {
            let decided = a.is_disjoint(cx, b);
            assert_eq!(
                decided,
                a.intersect(b).is_empty(cx),
                "disjointness and the meet's emptiness disagree on pool entries {i} and {j}: {a:?} and {b:?}"
            );
            if decided {
                disjoint += 1;
            } else {
                overlapping += 1;
            }
        }
    }
    assert!(
        disjoint > 2000 && overlapping > 2000,
        "the pool must exercise both answers: {disjoint} disjoint, {overlapping} overlapping"
    );
}

/// The product-minus-union question as it was first answered: every split and
/// every disjointness probe builds its descriptors.
fn phi_tuple_by_building(cx: crate::kernel::TyCtx<'_>, t: &[Descr], n: &[Vec<&Descr>]) -> bool {
    if t.iter().any(|d| d.is_empty(cx)) {
        return true;
    }
    let Some((head, rest)) = n.split_first() else {
        return false;
    };
    if head.iter().zip(t).any(|(h, ti)| ti.intersect(h).is_empty(cx)) {
        return phi_tuple_by_building(cx, t, rest);
    }
    (0..t.len()).all(|i| {
        let mut split = t.to_vec();
        for j in 0..i {
            split[j] = split[j].intersect(head[j]);
        }
        split[i] = split[i].diff(head[i]);
        phi_tuple_by_building(cx, &split, rest)
    })
}

fn every_row(coords: &[Descr], arity: usize) -> Vec<Vec<&Descr>> {
    (0..arity).fold(vec![Vec::new()], |rows, _| {
        rows.into_iter()
            .flat_map(|row| {
                coords.iter().map(move |c| {
                    let mut next = row.clone();
                    next.push(c);
                    next
                })
            })
            .collect()
    })
}

/// A product minus up to two products is empty exactly as the building
/// algorithm says, whichever coordinates are borrowed and whichever are met.
#[test]
fn a_product_minus_products_is_decided_as_when_every_step_builds_its_descriptors() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let number = t.union(int, float);
    let atom = t.atom();
    let a = t.atom_lit("a");
    let one = t.tuple(&[int]);
    let ints = t.list(int);
    let all = [int, float, number, atom, a, one, ints];
    let cx = t.ctx();
    let mut coords: Vec<Descr> = all.iter().map(|ty| cx.descr(ty).clone()).collect();
    coords.push(Descr::any().diff(&coords[0]));
    coords.push(Descr::none());

    let (mut empty, mut inhabited) = (0usize, 0usize);
    let mut check = |arity: usize, coords: &[Descr], max_negs: usize| {
        let rows = every_row(coords, arity);
        for product in &rows {
            let owned: Vec<Descr> = product.iter().map(|d| (*d).clone()).collect();
            let mut negations: Vec<Vec<&Vec<&Descr>>> = vec![Vec::new()];
            negations.extend(rows.iter().map(|r| vec![r]));
            if max_negs > 1 {
                negations.extend(rows.iter().flat_map(|r| rows.iter().map(move |s| vec![r, s])));
            }
            for negs in negations {
                let negs: Vec<Vec<&Descr>> = negs.into_iter().cloned().collect();
                let decided = phi_tuple(cx, product, &negs);
                assert_eq!(
                    decided,
                    phi_tuple_by_building(cx, &owned, &negs),
                    "phi_tuple disagrees on {product:?} minus {negs:?}"
                );
                if decided {
                    empty += 1;
                } else {
                    inhabited += 1;
                }
            }
        }
    };
    check(2, &coords, 2);
    check(3, &coords[..5], 1);
    assert!(
        empty > 1000 && inhabited > 1000,
        "the products must exercise both answers: {empty} empty, {inhabited} inhabited"
    );
}

/// A function takes one number of arguments, so no function is in two arrows
/// of different arities, and an arrow of another arity takes nothing away.
#[test]
fn functions_of_different_arities_are_disjoint() {
    let mut t = Types::new();
    let any = t.any();
    let unary = t.arrow(&[any], any);
    let binary = t.arrow(&[any, any], any);

    let both = t.intersect(unary, binary);
    assert!(t.is_empty(&both), "no function takes one argument and two");

    let binary_less_unary = t.difference(binary, unary);
    assert!(
        !t.is_empty(&binary_less_unary) && t.is_subtype(&binary, &binary_less_unary),
        "taking the one-argument functions away leaves every two-argument one"
    );
    assert!(!t.is_subtype(&binary, &unary) && !t.is_subtype(&unary, &binary));

    let literal = t.closure_lit(crate::types::ClosureTarget(7), Vec::new(), 2);
    let literal_as_unary = t.intersect(literal, unary);
    assert!(
        t.is_empty(&literal_as_unary),
        "a two-argument closure is not a one-argument function"
    );
    let literal_as_binary = t.intersect(literal, binary);
    assert!(!t.is_empty(&literal_as_binary));
}

/// A run-time test of a function type can read one thing off a closure it
/// cannot name: how many arguments it takes. The envelope keeps that and the
/// projected test asks it.
#[test]
fn a_function_types_run_time_test_keeps_the_arity_its_arrows_state() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let unary = t.arrow(&[int], int);
    let binary = t.arrow(&[any, any], any);
    let either = t.union(unary, binary);
    let fun = t.fun_top();

    let asked = |t: &mut Types, ty| {
        let envelope = t.runtime_type_test_envelope(ty);
        t.runtime_type_predicate(&envelope).callables
    };
    assert_eq!(
        asked(&mut t, unary),
        crate::predicate::CallableShapes::of_arities(crate::finite_set::FiniteSet::lit(1))
    );
    assert_eq!(
        asked(&mut t, either),
        crate::predicate::CallableShapes::of_arities(crate::finite_set::FiniteSet::finite([1, 2]))
    );
    assert!(asked(&mut t, fun).is_any(), "`fun` states no arity");
}

/// An arrow no call can reach says only how many arguments its functions
/// take, so every such arrow of one arity is one type.
#[test]
fn an_arrow_no_call_can_reach_is_written_as_every_function_of_its_arity() {
    let mut t = Types::new();
    let (any, int, none) = (t.any(), t.int(), t.none());
    let unreachable = t.arrow(&[int, none], int);
    let every_binary_function = t.arrow(&[none, none], any);
    assert_eq!(unreachable, every_binary_function);

    let fun = t.fun_top();
    assert_ne!(every_binary_function, fun, "it is not every function");
    assert!(t.is_subtype(&every_binary_function, &fun) && !t.is_subtype(&fun, &every_binary_function));
}

/// The complement of a kind is a test that refuses exactly that kind and
/// holds for every other kind of value, rather than the widened test every
/// value passes that `any` minus the kind would give.
#[test]
fn a_runtime_test_for_the_complement_of_a_kind_refuses_exactly_that_kind() {
    let mut t = Types::new();
    let int = t.int();
    let not_int = t.runtime_complement(int).expect("an integer has an exact complement");
    let test = t.runtime_type_predicate(&not_int);

    assert!(!test.ints, "no integer passes");
    let (float, atom, nil, bits) = (t.float(), t.atom(), t.nil(), t.bitstring());
    let (tuple, list, map, fun) = (t.tuple(&[int]), t.list(int), t.map_top(), t.fun_top());
    let (pid, reference) = (t.pid(), t.reference());
    for (kind, ty) in [
        ("float", float),
        ("atom", atom),
        ("nil", nil),
        ("bitstring", bits),
        ("tuple", tuple),
        ("list", list),
        ("map", map),
        ("function", fun),
        ("pid", pid),
        ("reference", reference),
    ] {
        assert!(
            t.runtime_type_predicate(&ty).contained_in(&test),
            "a {kind} passes the complement of integer"
        );
    }
}

/// A type variable names no kind of value, so a test over its complement
/// would pass what it holds: there is no complement a run-time test can ask.
#[test]
fn a_type_with_a_variable_has_no_complement_a_runtime_test_can_ask() {
    let mut t = Types::new();
    let var = t.type_var(crate::kernel::TypeVarId(0));
    assert_eq!(t.runtime_complement(var), None);
}

#[test]
fn a_surviving_positional_list_cell_decides_emptiness_without_projecting_its_head() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let either = types.union(a, b);
    let cell = types.cons_cell(either, either);
    let cut = types.cons_cell(a, b);
    let mut clause = types.descr(&cell).lists[0].clone();
    clause.neg.push(types.descr(&cut).lists[0].pos[0].clone());
    let before = types.interning_work_stats().tuple_projection_steps;
    assert!(
        !list_clause_empty(types.ctx(), &clause),
        "the cell [b | a] still exists"
    );
    assert_eq!(types.interning_work_stats().tuple_projection_steps, before);
    clause.neg.push(types.descr(&cell).lists[0].pos[0].clone());
    assert!(
        list_clause_empty(types.ctx(), &clause),
        "excluding every cell leaves none"
    );
}

#[test]
fn an_interned_positional_tail_does_not_reopen_each_suffix_to_prove_it_inhabited() {
    let mut types = Types::new();
    let item = types.atom_lit("item");
    let mut list = types.empty_list();
    for _ in 0..12 {
        list = types.cons_cell(item, list);
    }
    let before = types.interning_work_stats();
    assert!(!list_clause_empty(types.ctx(), &types.descr(&list).lists[0]));
    let after = types.interning_work_stats();
    assert_eq!(after.tuple_emptiness_steps - before.tuple_emptiness_steps, 1);
    assert_eq!(after.tuple_projection_steps, before.tuple_projection_steps);
}

/// Two stack frames `{:array, A}` and `{:array, B}` are disjoint when no list
/// in `A` is a list in `B`. Each list here is a first cell on a known tail, and
/// no two cells merge, so the answer is a question about every pair of cells:
/// do they share a head and a tail? Asked pair by pair, each pair is read once.
/// Built as a product first, every pair is met into a clause, the clauses are
/// compared with each other to drop duplicates, and only then judged.
#[test]
fn two_frames_are_judged_disjoint_pair_by_pair_without_building_their_meet() {
    let (m, n) = (16, 16);
    let mut t = Types::new();
    let empty = t.empty_list();
    let array = t.atom_lit("array");
    let cells = |t: &mut Types, side: &str, count: usize| {
        let mut union = t.none();
        for i in 0..count {
            let head = t.atom_lit(&format!("h{i}"));
            let inner = t.atom_lit(&format!("{side}{i}"));
            let tail = t.cons_cell(inner, empty);
            let cell = t.cons_cell(head, tail);
            union = t.union(union, cell);
        }
        union
    };
    let a = cells(&mut t, "a", m);
    let b = cells(&mut t, "b", n);
    let frame_a = t.tuple(&[array, a]);
    let frame_b = t.tuple(&[array, b]);

    let before = t.descr_reads();
    assert!(
        t.is_disjoint(&frame_a, &frame_b),
        "no cell of A shares both head and tail with a cell of B"
    );
    let reads = t.descr_reads() - before;

    let pairs = m * n;
    assert!(
        reads <= 2 * pairs + 2 * (m + n) + 6,
        "two reads per pair of cells and one per cell, saw {reads} for {pairs} pairs"
    );
}

/// `X = [] | ([:c | Y] \ []) | ([:b | X] \ [:b])` and
/// `Y = [] | [:c | Y] | [:a | :b | Y]`, each body written over the members.
fn heads_narrower_than_elements(t: &mut Types, x: Ty, y: Ty) -> Vec<Ty> {
    let (nil, a, b, c) = (t.empty_list(), t.atom_lit("a"), t.atom_lit("b"), t.atom_lit("c"));
    let a_or_b = t.union(a, b);
    let c_y = t.cons_cell(c, y);
    let c_y_not_nil = t.difference(c_y, nil);
    let b_x = t.cons_cell(b, x);
    let b_nil = t.cons_cell(b, nil);
    let b_x_not_b = t.difference(b_x, b_nil);
    let ab_y = t.cons_cell(a_or_b, y);
    let x_body = [nil, c_y_not_nil, b_x_not_b]
        .into_iter()
        .fold(t.none(), |u, alt| t.union(u, alt));
    let y_body = [nil, c_y, ab_y].into_iter().fold(t.none(), |u, alt| t.union(u, alt));
    vec![x_body, y_body]
}

/// Asking whether `X` written again over the solved members is the member
/// meets cells whose first cell is narrower than the rest, so the walk meets
/// the heads with the elements, once for each time it reaches that clause.
#[test]
fn the_meet_of_a_clauses_heads_with_its_elements_is_built_once() {
    let mut t = Types::new();
    let solved = t.recursive(2, |t, me| heads_narrower_than_elements(t, me[0], me[1]));
    let again = heads_narrower_than_elements(&mut t, solved[0], solved[1]);
    assert!(t.is_equivalent(&again[0], &solved[0]), "X written again is another set");
    let meets = &t.interner.meets;
    let sets = meets.sets_built.borrow().len();
    assert!(sets > 0, "no set of types was met, so this case shows nothing");
    assert_eq!(
        meets.builds.get(),
        sets,
        "a meet was built again for a set of types already met"
    );
}

/// Three cells with exact tails, as a value read three ways through one
/// pattern gives them, met in one clause. A clause with an exact tail is
/// decided by its pieces, whose first cells and tails are the meets of its
/// positive cells' heads and tails. Each meet is a function of its set, so
/// asking about the same cells again, in any order, builds nothing.
#[test]
fn the_meets_of_a_clauses_exact_cells_are_built_once() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let number = t.union(int, float);
    let any = t.any();
    let cells: Vec<ListSig> = [(int, int), (number, number), (any, any)]
        .into_iter()
        .map(|(head, elem)| {
            let nil = t.empty_list();
            let tail = t.cons_cell(elem, nil);
            let cell = t.cons_cell(head, tail);
            t.descr(&cell).lists[0].pos[0].clone()
        })
        .collect();
    assert!(
        cells
            .iter()
            .all(|sig| sig.cons.is_some_and(|cons| cons.tail().is_some())),
        "every cell must have an exact tail, or the clause is not decided by its pieces"
    );
    let cx = t.ctx();
    let in_order = Conj {
        pos: cells.clone(),
        neg: vec![],
    };
    let reversed = Conj {
        pos: cells.iter().rev().cloned().collect(),
        neg: vec![],
    };

    for clause in [&in_order, &in_order, &reversed] {
        assert!(!list_clause_empty(cx, clause), "[1, 1] lies in every cell");
    }

    let meets = &t.interner.meets;
    assert_eq!(
        meets.sets_built.borrow().len(),
        2,
        "the clause meets one set of heads and one set of tails"
    );
    assert_eq!(meets.builds.get(), 2, "a meet was built again for a set already met");
}
