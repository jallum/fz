use super::super::conj::Conj;
use super::super::sigs::{ArrowSig, ClosureLit};
use super::super::{CallableValueKind, ClosureTarget};
use super::AddrStep::{Elem, Field, Param, VarSlot, Variant};
use super::*;
use crate::types::MapKey;

fn var(t: &mut Types, id: u32) -> Ty {
    t.type_var(TypeVarId(id))
}

#[test]
fn signed_container_coordinates_keep_their_independent_variables() {
    fn field(t: &mut Types, v: Ty) -> Ty {
        t.map(&[(MapKey::Atom("k".to_owned()), v)])
    }
    fn tuple(t: &mut Types, v: Ty) -> Ty {
        t.tuple(&[v])
    }
    fn arrow(t: &mut Types, v: Ty) -> Ty {
        let result = t.int();
        t.arrow(&[v], result)
    }
    for wrap in [Types::non_empty_list, Types::resource, field, tuple, arrow] {
        let mut t = Types::new();
        let x = var(&mut t, 70);
        let y = var(&mut t, 71);
        let left = wrap(&mut t, x);
        let right = wrap(&mut t, y);
        let remainder = t.difference(left, right);
        let mut inputs = [remainder, x, y];
        t.address_inputs(&mut inputs);
        assert_ne!(inputs[1], inputs[2], "two independent source names need two addresses");
        let left = wrap(&mut t, inputs[1]);
        let right = wrap(&mut t, inputs[2]);
        assert_eq!(inputs[0], t.difference(left, right));
        let mut relation = [inputs[0]];
        t.address_inputs(&mut relation);
        assert_eq!(relation[0], inputs[0], "readdressing keeps the same signed relation");
    }
}

#[test]
fn a_fresh_variable_preserves_an_occupied_slot_in_a_callable_surface() {
    let mut t = Types::new();
    let reserved = t.address_var(&[Param(0), Param(0), VarSlot(0)]);
    let fresh = var(&mut t, 72);
    let both = t.union(reserved, fresh);
    let result = t.int();
    let callable = t.arrow_owned(vec![both], result);
    let mut row = [callable, fresh];
    t.address_inputs(&mut row);
    let parameter = t.arrow_param(&row[0], 0);
    assert_ne!(row[1], reserved);
    assert_eq!(parameter, t.union(reserved, row[1]));
}

#[test]
fn variables_already_named_in_another_coordinate_do_not_renumber_their_siblings() {
    let mut t = Types::new();
    let x = var(&mut t, 70);
    let y = var(&mut t, 71);
    let both = t.union(x, y);
    let inner = t.tuple(&[both]);
    let outer = t.union(y, inner);
    let mut row = [outer, x, y];
    t.address_inputs(&mut row);
    let once = row;
    t.address_inputs(&mut row);
    assert_eq!(row, once);
}

#[test]
fn distinct_params_do_not_conflate_with_repeated_params() {
    // The defect this dissolves: (a, b) must not collapse to (a, a).
    let mut t = Types::new();
    let x = var(&mut t, 100);
    let y = var(&mut t, 101);
    let int = t.int();
    let ab = t.address_arrow(&[x, y], int);
    let aa = t.address_arrow(&[x, x], int);
    assert_ne!(ab, aa, "(a, b) and (a, a) must be distinct interned arrows");
}

#[test]
fn repeated_name_unifies_to_the_first_occurrence_address() {
    // flibble(t, t) :: t  -->  (a0, a0) -> a0
    let mut t = Types::new();
    let tv = var(&mut t, 5);
    let arrow = t.address_arrow(&[tv, tv], tv);
    let a0 = t.param_alpha(0);
    let expected = t.arrow(&[a0, a0], a0);
    assert_eq!(arrow, expected);
}

#[test]
fn nested_components_address_by_path() {
    // foo(a, {b, c}, d)  -->  (a0, {a1_0, a1_1}, a2) -> r0
    let mut t = Types::new();
    let a = var(&mut t, 10);
    let b = var(&mut t, 11);
    let c = var(&mut t, 12);
    let d = var(&mut t, 13);
    let r = var(&mut t, 14); // unnamed result
    let tup = t.tuple(&[b, c]);
    let foo = t.address_arrow(&[a, tup, d], r);

    let a0 = t.param_alpha(0);
    let a1_0 = t.address_var(&[Param(1), Field(0)]);
    let a1_1 = t.address_var(&[Param(1), Field(1)]);
    let a2 = t.param_alpha(2);
    let r0 = t.result_alpha();
    let etup = t.tuple(&[a1_0, a1_1]);
    let expected = t.arrow(&[a0, etup, a2], r0);
    assert_eq!(foo, expected);
}

#[test]
fn input_to_result_identity_is_preserved() {
    // (a, b) -> b stays (a, b) -> b, never (a, b) -> a.
    let mut t = Types::new();
    let x = var(&mut t, 20);
    let y = var(&mut t, 21);
    let arrow = t.address_arrow(&[x, y], y);
    let a0 = t.param_alpha(0);
    let a1 = t.param_alpha(1);
    let right = t.arrow(&[a0, a1], a1);
    let wrong = t.arrow(&[a0, a1], a0);
    assert_eq!(arrow, right, "result must reuse the second parameter's address");
    assert_ne!(arrow, wrong, "result must not collapse onto the first parameter");
}

#[test]
fn parameter_address_is_independent_of_sibling_arity() {
    // d is a2 whether the second parameter's tuple has two fields or three.
    let mut t = Types::new();
    let a = var(&mut t, 30);
    let b = var(&mut t, 31);
    let c = var(&mut t, 32);
    let e = var(&mut t, 33);
    let d = var(&mut t, 34);
    let r2 = var(&mut t, 35);
    let r3 = var(&mut t, 36);
    let tup2 = t.tuple(&[b, c]);
    let foo2 = t.address_arrow(&[a, tup2, d], r2);
    let tup3 = t.tuple(&[b, c, e]);
    let foo3 = t.address_arrow(&[a, tup3, d], r3);

    let a2 = t.param_alpha(2);
    let arg2_of_foo2 = t.callable_clauses(&foo2).unwrap()[0].args[2];
    let arg2_of_foo3 = t.callable_clauses(&foo3).unwrap()[0].args[2];
    assert_eq!(arg2_of_foo2, a2);
    assert_eq!(arg2_of_foo3, a2, "growing the sibling tuple must not renumber d");
}

#[test]
fn shared_name_crosses_depth() {
    // g(t, {t, u})  -->  (a0, {a0, a1_1}) -> r0
    let mut t = Types::new();
    let tv = var(&mut t, 40);
    let u = var(&mut t, 41);
    let r = var(&mut t, 42);
    let tup = t.tuple(&[tv, u]);
    let g = t.address_arrow(&[tv, tup], r);

    let a0 = t.param_alpha(0);
    let a1_1 = t.address_var(&[Param(1), Field(1)]);
    let etup = t.tuple(&[a0, a1_1]);
    let r0 = t.result_alpha();
    let expected = t.arrow(&[a0, etup], r0);
    assert_eq!(g, expected, "t reuses a0 inside the tuple; u addresses to a1_1");
}

#[test]
fn tagged_union_payload_variables_are_addressed_per_variant() {
    // {:cont, b} | {:halt, c} keeps b and c independent even though both
    // payloads occupy tuple field 1. Repeated b in another arm still reuses
    // b's first address through the original-variable map.
    let mut t = Types::new();
    let b = var(&mut t, 50);
    let c = var(&mut t, 51);
    let cont = {
        let tag = t.atom_lit("cont");
        t.tuple(&[tag, b])
    };
    let halt = {
        let tag = t.atom_lit("halt");
        t.tuple(&[tag, c])
    };
    let suspend = {
        let tag = t.atom_lit("suspend");
        t.tuple(&[tag, b])
    };
    let cont_or_halt = t.union(cont, halt);
    let state = t.union(cont_or_halt, suspend);
    let addressed = addressed_inputs(&mut t, &[state])[0];

    let b_addr = t.address_var(&[Param(0), Variant(0), Field(1)]);
    let c_addr = t.address_var(&[Param(0), Variant(1), Field(1)]);
    assert_ne!(b_addr, c_addr, "different tagged arms must not conflate b and c");

    let cont = {
        let tag = t.atom_lit("cont");
        t.tuple(&[tag, b_addr])
    };
    let halt = {
        let tag = t.atom_lit("halt");
        t.tuple(&[tag, c_addr])
    };
    let suspend = {
        let tag = t.atom_lit("suspend");
        t.tuple(&[tag, b_addr])
    };
    let expected = {
        let two = t.union(cont, halt);
        t.union(two, suspend)
    };
    assert_eq!(addressed, expected);
}

#[test]
fn address_inputs_is_idempotent_for_existing_element_addresses() {
    let mut t = Types::new();
    let head_a = t.address_var(&[Param(1), Elem]);
    let head_b = t.address_var(&[Param(1), Elem, VarSlot(0)]);
    let head = t.union(head_a, head_b);
    let list = t.non_empty_list(head);
    let scalar = t.param_alpha(0);
    let once = addressed_inputs(&mut t, &[scalar, list]);
    let twice = addressed_inputs(&mut t, &once);

    assert_eq!(
        twice, once,
        "re-addressing canonical list evidence must not append fresh VarSlot components"
    );
}

#[test]
fn readdressing_keeps_values_shared_with_a_callable_parameter_or_result() {
    let mut t = Types::new();
    let x = var(&mut t, 70);
    let int = t.int();
    let parameter = t.arrow(&[x], int);
    let result = t.arrow(&[int], x);
    let scalar = t.param_alpha(0);
    let nested_parameter = t.address_var(&[Param(0), Param(0)]);
    let nested_result = t.address_var(&[Param(0), AddrStep::Result]);

    for (inputs, shared) in [
        ([parameter, x], nested_parameter),
        ([result, x], nested_result),
        ([x, parameter], scalar),
        ([x, result], scalar),
    ] {
        let expected = addressed_inputs(&mut t, &inputs);
        let callable_index = usize::from(inputs[0] == x);
        let callable = &t.callable_clauses(&expected[callable_index]).unwrap()[0];
        assert_eq!(expected[1 - callable_index], shared);
        assert!(
            callable.args == [shared] || callable.ret == shared,
            "the value and the callable must share the first occurrence"
        );
        assert_eq!(addressed_inputs(&mut t, &expected), expected);
        assert_eq!(t.activation_arrow(&expected), t.activation_arrow(&inputs));
    }
}

#[test]
fn readdressing_keeps_distinct_variable_slots_first_seen_in_a_callable() {
    let mut t = Types::new();
    let x = var(&mut t, 71);
    let y = var(&mut t, 72);
    let int = t.int();
    let either = t.union(x, y);
    let callable = t.arrow(&[either], int);

    let once = addressed_inputs(&mut t, &[callable, x, y]);
    let x = t.address_var(&[Param(0), Param(0), VarSlot(0)]);
    let y = t.address_var(&[Param(0), Param(0), VarSlot(1)]);
    assert_eq!(once[1..], [x, y]);
    assert_eq!(addressed_inputs(&mut t, &once), once);
}

#[test]
fn a_callable_binder_established_in_another_surface_stays_local() {
    let mut t = Types::new();
    let x = var(&mut t, 73);
    let foreign = t.address_arrow(&[x], x);
    let local = t.param_alpha(0);
    let outer = t.param_alpha(1);

    assert_eq!(addressed_inputs(&mut t, &[foreign, local]), [foreign, outer]);
    assert_eq!(addressed_inputs(&mut t, &[foreign, outer]), [foreign, outer]);
}

#[test]
fn a_fresh_callable_variable_cannot_take_an_established_shared_slot() {
    let mut t = Types::new();
    let x = var(&mut t, 74);
    let y = var(&mut t, 75);
    let fresh = var(&mut t, 76);
    let int = t.int();
    let initial_union = t.union(x, y);
    let callable = t.arrow(&[initial_union], int);
    let original = addressed_inputs(&mut t, &[callable, x, y])[1];

    let mixed = t.union(original, fresh);
    let callable = t.arrow(&[mixed], int);
    let addressed = addressed_inputs(&mut t, &[callable, fresh, original]);
    let params = t.callable_clauses(&addressed[0]).expect("addressed callable")[0]
        .args
        .clone();
    let expected = t.union(addressed[1], original);

    assert_eq!(addressed[2], original, "the original keeps its established slot");
    assert_ne!(addressed[1], original, "a fresh variable needs a different slot");
    assert_eq!(params, [expected], "both distinct variables remain in the callable");
    assert_eq!(addressed_inputs(&mut t, &addressed), addressed);
}

#[test]
fn callable_siblings_keep_fresh_and_established_variables_separate_under_substitution() {
    use crate::types::Sigma;

    for raw_first in [false, true] {
        let mut t = Types::new();
        let x = var(&mut t, 80);
        let y = var(&mut t, 81);
        let fresh = var(&mut t, 82);
        let other = var(&mut t, 83);
        let first = t.atom_lit("a");
        let second = t.atom_lit("z");
        let (fresh_tag, retained_tag) = if raw_first { (first, second) } else { (second, first) };
        let int = t.int();
        let reused = t.union(x, y);
        let initial = t.arrow(&[retained_tag, reused], int);
        let known = addressed_inputs(&mut t, &[initial, x, y])[1];

        let introduced = t.union(fresh, other);
        let fresh_callable = t.arrow(&[fresh_tag, introduced], int);
        let retained_callable = t.arrow(&[retained_tag, known], int);
        let combined = t.union(fresh_callable, retained_callable);
        let addressed = addressed_inputs(&mut t, &[combined, fresh, other, known]);
        let singleton_x = t.atom_lit("introduced_x");
        let singleton_y = t.atom_lit("introduced_y");
        let singleton_known = t.atom_lit("retained_x");
        let sigma = Sigma::from_iter(
            addressed[1..]
                .iter()
                .zip([singleton_x, singleton_y, singleton_known])
                .map(|(ty, value)| {
                    let vars = t.free_var_ids(ty);
                    assert_eq!(vars.len(), 1);
                    (*vars.first().unwrap(), value)
                }),
        );
        assert_eq!(sigma.len(), 3, "the three outer bindings must stay distinct");

        let instantiated = t.instantiate(&addressed[0], &sigma);
        let expected_fresh = t.union(singleton_x, singleton_y);
        let expected_fresh = t.arrow(&[fresh_tag, expected_fresh], int);
        let expected_retained = t.arrow(&[retained_tag, singleton_known], int);
        let expected = t.union(expected_fresh, expected_retained);
        assert_eq!(
            t.display(&instantiated),
            t.display(&expected),
            "each sibling sees only its own substitution, raw first: {raw_first}",
        );
        assert_eq!(addressed_inputs(&mut t, &[instantiated])[0], expected);
        assert_eq!(addressed_inputs(&mut t, &addressed), addressed);
    }
}

#[test]
fn captured_values_and_nested_callable_binders_keep_scoped_correlations() {
    let mut t = Types::new();
    let shared_address = t.param_alpha(0);
    let nested = t.intern(Descr {
        funcs: vec![Conj::pos_of(ArrowSig {
            args: vec![shared_address],
            ret: shared_address,
            lit: Some(ClosureLit {
                kind: CallableValueKind::Closure,
                fn_id: Some(ClosureTarget(7)),
                captures: vec![shared_address, shared_address],
            }),
        })],
        ..Descr::unbranded()
    });
    let closure = t.closure_lit(ClosureTarget(8), vec![shared_address, nested], 1);

    t.define_test_callable(ClosureTarget(7), "nested", 1);
    t.define_test_callable(ClosureTarget(8), "outer", 1);
    let key = t.activation_arrow(&[closure]);
    let once = t.arrow_params(&key).to_vec();
    let outer_captures = t
        .closure_lit_parts(&once[0])
        .expect("addressed closure literal")
        .captures;
    assert_eq!(
        t.display(&outer_captures[0]),
        "a0_c0",
        "the prior value-surface address must be re-owned by the outer capture"
    );
    let nested_clause = t.callable_clauses(&outer_captures[1]).expect("nested callable")[0].clone();
    let nested_captures = t
        .closure_lit_parts(&outer_captures[1])
        .expect("nested closure literal")
        .captures;
    assert_eq!(
        nested_clause.args[0], shared_address,
        "the independent nested callable binder must preserve its own established address"
    );
    assert_eq!(
        nested_clause.args[0], nested_clause.ret,
        "the nested callable's arg/result correlation must survive"
    );
    assert_eq!(
        nested_captures,
        vec![nested_clause.args[0], nested_clause.args[0]],
        "repeated captures in the nested binder must reuse its callable occurrence"
    );
    assert_ne!(
        outer_captures[0], nested_clause.args[0],
        "identically spelled addresses from independent value and callable scopes must not alias"
    );

    let repeated = t.activation_arrow(&once);
    assert_eq!(
        repeated, key,
        "re-addressing an activation key must preserve every scoped correlation exactly"
    );
}

#[test]
fn generic_named_closure_capture_is_structural_and_stable_across_worlds() {
    fn relative_order(target: ClosureTarget, reverse_mint: bool) -> std::cmp::Ordering {
        let mut t = Types::new();
        if reverse_mint {
            let _ = t.float();
            let _ = t.int();
        } else {
            let _ = t.int();
            let _ = t.float();
        }
        let generic = var(&mut t, 91);
        t.define_test_callable(target, "pkg::map", 1);
        let closure = t.closure_lit(target, vec![generic], 1);
        let activation = t.activation_arrow(&[closure]);
        let input = t.arrow_params(&activation)[0];
        let capture = t.closure_lit_parts(&input).expect("named closure literal").captures[0];

        assert_eq!(t.display(&capture), "a0_c0");
        assert!(
            t.free_var_ids(&activation)
                .iter()
                .all(|id| address_path(&t.address_paths, *id).is_some()),
            "the complete named-closure activation must contain structural addresses only"
        );
        let int = t.int();
        let ground = t.activation_arrow(&[int]);
        t.cmp_activation_ty(activation, ground)
    }

    assert_eq!(
        relative_order(ClosureTarget(17), false),
        relative_order(ClosureTarget(29), true),
        "typed callable identities and structural capture addresses, not local mint ids, own the order"
    );
}

#[test]
fn capture_only_generic_is_reowned_beneath_its_literal() {
    let mut t = Types::new();
    let shared = var(&mut t, 93);
    let target = ClosureTarget(18);
    let closure = t.closure_lit(target, vec![shared], 1);

    let addressed = addressed_inputs(&mut t, &[shared, closure]);
    let capture = t
        .closure_lit_parts(&addressed[1])
        .expect("addressed closure literal")
        .captures[0];

    assert_eq!(t.display(&addressed[0]), "a0");
    assert_eq!(t.display(&capture), "a1_c0");
    assert_ne!(
        addressed[0], capture,
        "a capture may share an arrow binder only through that binder's args or result"
    );
    assert_eq!(
        addressed_inputs(&mut t, &addressed),
        addressed,
        "capture re-ownership must remain idempotent"
    );
}

#[test]
fn sibling_and_nested_callable_binders_push_and_pop_independently() {
    fn literal_sig(types: &Types, ty: Ty, target: ClosureTarget) -> ArrowSig {
        let fn_id = target;
        types
            .descr(&ty)
            .funcs
            .iter()
            .flat_map(|conj| conj.pos.iter().chain(&conj.neg))
            .find(|sig| sig.lit.as_ref().is_some_and(|lit| lit.fn_id == Some(fn_id)))
            .cloned()
            .expect("literal callable clause")
    }

    let mut t = Types::new();
    let shared = var(&mut t, 92);
    let captured = t.address_var(&[Param(5)]);
    let nested_address = t.param_alpha(0);
    let nested_target = ClosureTarget(30);
    let first_target = ClosureTarget(31);
    let second_target = ClosureTarget(32);
    let nested = t.intern(Descr {
        funcs: vec![Conj::pos_of(ArrowSig {
            args: vec![nested_address],
            ret: nested_address,
            lit: Some(ClosureLit {
                kind: CallableValueKind::Closure,
                fn_id: Some(nested_target),
                captures: vec![nested_address],
            }),
        })],
        ..Descr::unbranded()
    });
    let concrete = t.int();
    let siblings = t.intern(Descr {
        funcs: vec![
            Conj::pos_of(ArrowSig {
                args: vec![shared],
                ret: shared,
                lit: Some(ClosureLit {
                    kind: CallableValueKind::Closure,
                    fn_id: Some(first_target),
                    captures: vec![captured, shared, nested],
                }),
            }),
            Conj::pos_of(ArrowSig {
                args: vec![concrete, shared],
                ret: shared,
                lit: Some(ClosureLit {
                    kind: CallableValueKind::Closure,
                    fn_id: Some(second_target),
                    captures: vec![concrete, shared, captured],
                }),
            }),
        ],
        ..Descr::unbranded()
    });

    let addressed = addressed_inputs(&mut t, &[siblings])[0];
    let first = literal_sig(&t, addressed, first_target);
    let second = literal_sig(&t, addressed, second_target);
    let first_lit = first.lit.as_ref().expect("first literal");
    let second_lit = second.lit.as_ref().expect("second literal");
    let nested = literal_sig(&t, first_lit.captures[2], nested_target);

    assert_eq!(first.args[0], first.ret);
    assert_eq!(first.args[0], first_lit.captures[1]);
    assert_eq!(nested.args[0], nested.ret);
    assert_eq!(nested.args[0], nested.lit.as_ref().expect("nested literal").captures[0]);
    assert_eq!(second.args[1], second.ret);
    assert_eq!(second.args[1], second_lit.captures[1]);
    assert_ne!(
        first_lit.captures[0], second_lit.captures[2],
        "an established captured value must be re-owned inside each sibling binder"
    );
    assert_ne!(
        first.args[0], nested.args[0],
        "a nested binder must shadow its parent binder"
    );
    assert_eq!(
        first.args[0], second.args[1],
        "one unaddressed source generic intentionally shared across siblings must stay correlated"
    );
    assert_ne!(
        nested.args[0], second.args[1],
        "popping the nested binder must restore sibling isolation"
    );

    let repeated = addressed_inputs(&mut t, &[addressed])[0];
    assert_eq!(repeated, addressed, "scoped addressing must be idempotent");
}

#[test]
fn addresses_display_structurally_and_free_vars_stay_alpha() {
    // The legibility intent (fz-hwn.27.13): a canonical address renders by
    // its structural slot, while a free var renders as the bare `αN` — so
    // "is this canonical?" is answerable from the rendering alone.
    let mut t = Types::new();
    let a0 = t.param_alpha(0);
    let r0 = t.result_alpha();
    let a1_0 = t.address_var(&[Param(1), Field(0)]);
    assert_eq!(t.display(&a0), "a0");
    assert_eq!(t.display(&r0), "r0");
    assert_eq!(t.display(&a1_0), "a1_0", "a nested address renders by its path");

    let free = var(&mut t, 7);
    assert_eq!(t.display(&free), "α7", "a free var keeps the bare αN rendering");
}

#[test]
fn closure_surface_vars_render_as_free_not_addresses() {
    // A closure-surface var shares the low id range with addresses
    // (`closure_var_id(fn, 0)` can equal the first address's raw index), so
    // it MUST be distinguishable: the address tag keeps it rendering `αN`,
    // never a misleading `a0` that would read as canonical.
    let mut t = Types::new();
    // Mint an address first so the low dense slot 0 is claimed by `a0`.
    let _a0 = t.param_alpha(0);
    let closure = t.fn_ref_lit(ClosureTarget(0), 1);
    let shown = t.display(&closure);
    assert!(
        shown.contains('α'),
        "closure-surface vars render as free αN, not as addresses: {shown}",
    );
    assert!(
        !shown.contains("a0"),
        "a closure-surface var must not be mistaken for the address a0: {shown}",
    );
}

#[test]
fn address_tag_is_transparent_to_interning() {
    // Tagging an address id changes only its NUMBER; structurally identical
    // arrows must still fold to one interned identity, and (a, b) must still
    // differ from (a, a). The calculator reads vars by identity, never by
    // magnitude, so the tag cannot perturb equality.
    let mut t = Types::new();
    let x = var(&mut t, 100);
    let y = var(&mut t, 101);
    let int = t.int();
    let one = t.address_arrow(&[x, y], int);
    let two = t.address_arrow(&[y, x], int);
    assert_eq!(one, two, "alpha-equivalent arrows fold to one identity under tagging");
    let aa = t.address_arrow(&[x, x], int);
    assert_ne!(one, aa, "distinct params stay distinct under tagging");
}

fn addressed_inputs(t: &mut Types, inputs: &[Ty]) -> Vec<Ty> {
    let mut addressed = inputs.to_vec();
    t.address_inputs(&mut addressed);
    addressed
}

/// The addressing algorithm as it stood when remapping cloned each descriptor
/// it visited. It is the reference the in-place remap is held to.
impl Types {
    fn reference_address_inputs(&mut self, inputs: &[Ty]) -> Vec<Ty> {
        let mut correlations = AddressCorrelations::default();
        let mut path = Vec::new();
        inputs
            .iter()
            .enumerate()
            .map(|(i, &p)| self.reference_remap(p, AddrStep::Param(i as u16), &mut path, &mut correlations))
            .collect()
    }

    fn reference_address_arrow(&mut self, params: &[Ty], result: Ty) -> Ty {
        let mut correlations = AddressCorrelations::default();
        let mut path = Vec::new();
        let params: Vec<Ty> = params
            .iter()
            .enumerate()
            .map(|(i, &p)| self.reference_remap(p, AddrStep::Param(i as u16), &mut path, &mut correlations))
            .collect();
        let result = self.reference_remap(result, AddrStep::Result, &mut path, &mut correlations);
        self.arrow(&params, result)
    }

    fn reference_remap(
        &mut self,
        ty: Ty,
        root: AddrStep,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
    ) -> Ty {
        correlations.callable_addresses = Some(CallableAddresses::new(ty));
        path.push(root);
        let remapped = self.reference_remap_with(ty, path, correlations, AddressOwner::EmbeddedValue);
        path.pop();
        remapped
    }

    fn reference_remap_with(
        &mut self,
        ty: Ty,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> Ty {
        if !self.has_vars(&ty) {
            return ty;
        }
        let mut d = self.descr(&ty).clone();
        if !d.vars.cofinite && !d.vars.values.is_empty() {
            d.vars = self.reference_vars_at(&d.vars, path, correlations, owner);
        }
        self.reference_remap_children(&mut d, path, correlations, owner);
        self.intern(d)
    }

    fn reference_vars_at(
        &mut self,
        vars: &FiniteSet<TypeVarId>,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) -> FiniteSet<TypeVarId> {
        let single = vars.values.len() == 1;
        let mut set = BTreeSet::new();
        let mut originals: Vec<_> = vars.values.iter().copied().collect();
        originals.sort_unstable_by(|a, b| self.clause_order().cmp_var(*a, *b));
        for original in originals {
            let mapped = if let Some(id) = self.address_literal_return_at(original, path, correlations) {
                id
            } else if owner == AddressOwner::CallableSurface {
                let binder = correlations
                    .binders
                    .last_mut()
                    .expect("callable surface has a correlation scope");
                if let Some(&id) = binder.surface.get(&original) {
                    id
                } else {
                    let id = if address_path(&self.address_paths, original).is_some() {
                        correlations.values.retain_callable_anchor(self, original, path);
                        original
                    } else {
                        let addresses = correlations.callable_addresses.as_ref().expect("addressed input");
                        correlations
                            .values
                            .address_avoiding(self, original, path, !single, |types, path| {
                                addresses.occupies(types, path)
                            })
                    };
                    binder.surface.insert(original, id);
                    id
                }
            } else if owner == AddressOwner::CapturedValue
                && let Some(id) = correlations
                    .binders
                    .iter()
                    .rev()
                    .find_map(|binder| binder.surface.get(&original).copied())
            {
                id
            } else if owner == AddressOwner::CapturedValue
                && let Some(binder) = correlations.binders.last_mut()
            {
                binder.captures.address(self, original, path, !single)
            } else {
                correlations.values.address(self, original, path, !single)
            };
            set.insert(mapped);
        }
        FiniteSet {
            values: set,
            cofinite: false,
        }
    }

    fn reference_remap_children(
        &mut self,
        d: &mut Descr,
        path: &mut Vec<AddrStep>,
        correlations: &mut AddressCorrelations,
        owner: AddressOwner,
    ) {
        let tuple_alternatives = d
            .tuples
            .iter()
            .map(|conj| conj.pos.len() + conj.neg.len())
            .sum::<usize>();
        let discriminate_tuple_alternatives = tuple_alternatives > 1;
        let mut tuple_alternative = 0_u16;
        for conj in &mut d.tuples {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                let alternative = tuple_alternative;
                tuple_alternative = tuple_alternative.saturating_add(1);
                let depth = path.len();
                if discriminate_tuple_alternatives {
                    path.push(AddrStep::Variant(alternative));
                }
                for (j, ty) in sig.elems.iter_mut().enumerate() {
                    path.push(AddrStep::Field(j as u16));
                    *ty = self.reference_remap_with(*ty, path, correlations, owner);
                    path.pop();
                }
                path.truncate(depth);
            }
        }
        for conj in &mut d.lists {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                if let Some(cons) = &mut sig.cons {
                    path.push(AddrStep::Elem);
                    let elem = self.reference_remap_with(cons.elem, path, correlations, owner);
                    path.pop();
                    if cons.head == cons.elem {
                        cons.head = elem;
                    } else {
                        path.push(AddrStep::Head);
                        cons.head = self.reference_remap_with(cons.head, path, correlations, owner);
                        path.pop();
                    }
                    cons.elem = elem;
                    path.push(AddrStep::Last);
                    cons.last = self.reference_remap_with(cons.last, path, correlations, owner);
                    path.pop();
                }
            }
        }
        for conj in &mut d.resources {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                path.push(AddrStep::Payload);
                sig.payload = self.reference_remap_with(sig.payload, path, correlations, owner);
                path.pop();
            }
        }
        for conj in &mut d.funcs {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                correlations.binders.push(BinderCorrelations::default());
                for (i, ty) in sig.args.iter_mut().enumerate() {
                    path.push(AddrStep::Param(i as u16));
                    *ty = self.reference_remap_with(*ty, path, correlations, AddressOwner::CallableSurface);
                    path.pop();
                }
                path.push(AddrStep::Result);
                sig.ret = self.reference_remap_with(sig.ret, path, correlations, AddressOwner::CallableSurface);
                path.pop();
                if let Some(lit) = &mut sig.lit {
                    for (i, capture) in lit.captures.iter_mut().enumerate() {
                        path.push(AddrStep::Capture(i as u16));
                        *capture = self.reference_remap_with(*capture, path, correlations, AddressOwner::CapturedValue);
                        path.pop();
                    }
                }
                correlations.binders.pop().expect("callable correlation scope");
            }
        }
        for conj in &mut d.maps {
            for sig in conj.pos.iter_mut().chain(conj.neg.iter_mut()) {
                for (j, ty) in sig.child_tys_mut().enumerate() {
                    path.push(AddrStep::MapField(j as u16));
                    *ty = self.reference_remap_with(*ty, path, correlations, owner);
                    path.pop();
                }
            }
        }
    }
}

/// Types with and without variables: at the root, in tuples, lists, maps,
/// resources, arrows and closure captures, in unions, and already addressed.
fn address_pool(t: &mut Types) -> Vec<Ty> {
    let int = t.int();
    let atom = t.atom();
    let (x, y, z) = (var(t, 100), var(t, 101), var(t, 102));
    let a0 = t.param_alpha(0);
    let a1 = t.param_alpha(1);
    let mut pool = vec![int, atom, x, y, z, a0, a1];
    let xy = t.union(x, y);
    let xyz = t.union(xy, z);
    let x_or_int = t.union(x, int);
    pool.extend([xy, xyz, x_or_int]);
    let leaves = pool.clone();
    for &leaf in &leaves {
        pool.push(t.tuple(&[leaf, int]));
        pool.push(t.tuple(&[int, leaf, leaf]));
        pool.push(t.list(leaf));
        pool.push(t.resource(leaf));
        pool.push(t.map(&[(MapKey::Atom("k".into()), leaf), (MapKey::Int(1), x)]));
        pool.push(t.arrow(&[leaf], leaf));
        pool.push(t.arrow(&[int, leaf], int));
        pool.push(t.closure_lit(ClosureTarget(3), vec![leaf, x], 1));
    }
    let tuple_xy = t.tuple(&[x, y]);
    let tuple_yint = t.tuple(&[y, int]);
    let tuple_union = t.union(tuple_xy, tuple_yint);
    let list_x = t.list(x);
    let nested = t.tuple(&[list_x, tuple_xy]);
    let arrow_in_tuple = t.arrow(&[x, y], x);
    let wrapped = t.tuple(&[arrow_in_tuple, x]);
    let mixed = t.union(tuple_xy, list_x);
    pool.extend([tuple_union, nested, wrapped, mixed]);
    pool
}

#[test]
fn in_place_remap_is_the_remap_that_cloned_each_descriptor() {
    // Remapping reads the descriptor it remaps; it must answer exactly what the
    // copying algorithm answered, for every input vector, on a shared and on a
    // fresh interner (so mint order of addresses is compared as well).
    let mut shared = Types::new();
    let pool = address_pool(&mut shared);
    let mut reference = Types::new();
    let reference_pool = address_pool(&mut reference);
    assert_eq!(pool, reference_pool, "both interners mint the pool in one order");

    for (i, &a) in pool.iter().enumerate() {
        for &b in pool.iter().skip(i % 5).step_by(7) {
            let inputs = [a, b, a];
            assert_eq!(
                addressed_inputs(&mut shared, &inputs),
                reference.reference_address_inputs(&inputs),
                "address_inputs over {}, {}",
                shared.display(&a),
                shared.display(&b),
            );
            assert_eq!(
                shared.address_arrow(&[a, b], a),
                reference.reference_address_arrow(&[a, b], a),
                "address_arrow over {}, {}",
                shared.display(&a),
                shared.display(&b),
            );
            assert_eq!(
                shared.address_arrow(&[a], b),
                reference.reference_address_arrow(&[a], b),
                "address_arrow with a result over {}, {}",
                shared.display(&a),
                shared.display(&b),
            );
        }
    }
    assert_eq!(
        shared.identity_inventory(),
        reference.identity_inventory(),
        "the in-place remap interns exactly the types the copying remap interned",
    );
}

#[test]
fn an_address_asked_for_again_is_the_variable_interned_for_its_id() {
    // The type of an address is remembered per address. Each ask, first or
    // repeated, is the interned variable of that address's id, and the
    // result slot is the address `[Result]` like any other.
    let mut t = Types::new();
    let paths: [&[AddrStep]; 4] = [&[Param(0)], &[Param(1)], &[Param(1), Elem], &[AddrStep::Result]];
    for path in paths {
        let first = t.address_var(path);
        let id = t.address_id(path);
        assert_eq!(first, t.type_var(id), "{path:?} is its id's variable");
        assert_eq!(first, t.address_var(path), "{path:?} asked again");
    }
    assert_eq!(t.result_alpha(), t.address_var(&[AddrStep::Result]));
    assert_ne!(t.param_alpha(0), t.param_alpha(1));
}

#[test]
fn literal_result_stays_owned_by_its_source_at_different_input_paths() {
    let mut t = Types::new();
    let capture = t.atom_lit("capture");
    let target = ClosureTarget(266);
    let literal = t.closure_lit(target, vec![capture], 0);
    let plain = t.int();
    let first_tuple = t.tuple(&[literal, plain]);
    let second_tuple = t.tuple(&[plain, literal]);
    let first = addressed_inputs(&mut t, &[first_tuple])[0];
    for mut inputs in [[first, second_tuple], [second_tuple, first]] {
        t.address_inputs(&mut inputs);
        let vars = inputs.map(|ty| t.free_var_ids(&ty));
        assert_eq!(
            vars[0], vars[1],
            "an unresolved result keeps its source owner when it moves"
        );
        assert_eq!(vars[0].len(), 1);
        assert_eq!(
            literal_return_owner_at(&t.address_paths, *vars[0].first().unwrap()),
            Some(target)
        );
    }
}

#[test]
fn ordinary_and_resolved_literal_results_keep_normal_substitution() {
    use crate::types::Sigma;

    let mut t = Types::new();
    let owner = ClosureTarget(266);
    let int = t.int();
    let literal = t.closure_lit(owner, vec![int], 0);
    let old_slot = var(&mut t, 266 * 64 + 63);
    let mut ret_sig = t.descr(&literal).funcs[0].pos[0].clone();
    let provisional = ret_sig.ret;
    assert_ne!(
        provisional, old_slot,
        "an ordinary free variable can use the old raw id"
    );
    let wide = t.closure_lit(owner, vec![int], 64);
    let wide = &t.descr(&wide).funcs[0].pos[0];
    assert_eq!(wide.ret, provisional);
    assert_ne!(
        wide.args[63], provisional,
        "the final argument is independent of the result"
    );

    ret_sig.ret = old_slot;
    let independent = t.intern(Descr {
        funcs: vec![Conj::pos_of(ret_sig)],
        ..Descr::unbranded()
    });
    let [actual, addressed] = addressed_inputs(&mut t, &[independent, old_slot]).try_into().unwrap();
    let addressed_id = *t.free_var_ids(&addressed).first().unwrap();
    let singleton = t.atom_lit("ordinary");
    let instantiated = t.instantiate(&actual, &Sigma::from_iter([(addressed_id, singleton)]));
    assert_eq!(t.descr(&instantiated).funcs[0].pos[0].ret, singleton);

    let id = *t.free_var_ids(&provisional).first().unwrap();
    let resolved = t.instantiate(&literal, &Sigma::from_iter([(id, int)]));
    assert_eq!(t.descr(&resolved).funcs[0].pos[0].ret, int);
    assert_eq!(addressed_inputs(&mut t, &[resolved]), [resolved]);
}

#[test]
fn literal_result_uses_the_source_order_across_worlds() {
    use std::cmp::Ordering;

    let mut canonical = None;
    for (first, second) in [
        (ClosureTarget(267), ClosureTarget(268)),
        (ClosureTarget(268), ClosureTarget(267)),
    ] {
        let mut t = Types::new();
        let first_target = first;
        let second_target = second;
        let (lower_middle, upper_middle) = (ClosureTarget(269), ClosureTarget(270));
        t.define_test_callable(first, "a", 0);
        t.define_test_callable(lower_middle, "m", 0);
        t.define_test_callable(upper_middle, "n", 0);
        t.define_test_callable(second, "z", 0);
        let first = t.closure_lit(first, vec![], 0);
        let lower_middle = t.closure_lit(lower_middle, vec![], 0);
        let upper_middle = t.closure_lit(upper_middle, vec![], 0);
        let second = t.closure_lit(second, vec![], 0);
        let result = |types: &Types, literal| types.descr(&literal).funcs[0].pos[0].ret;
        let (a, m, n, z) = (
            result(&t, first),
            result(&t, lower_middle),
            result(&t, upper_middle),
            result(&t, second),
        );
        assert_ne!(a, z, "two source owners have two independent provisional answers");
        assert_eq!(t.cmp_activation_ty(a, z), Ordering::Less);
        assert_eq!(t.cmp_activation_ty(first, second), Ordering::Less);
        let az = t.union(a, z);
        let mn = t.union(m, n);
        assert_eq!(t.cmp_activation_ty(az, mn), Ordering::Less);

        let order = if first_target.0 < second_target.0 {
            [first, lower_middle, upper_middle, second]
        } else {
            [second, lower_middle, upper_middle, first]
        };
        for literal in order {
            addressed_inputs(&mut t, &[literal]);
        }
        let [a, m, n, z] = [first, lower_middle, upper_middle, second].map(|literal| {
            let addressed = addressed_inputs(&mut t, &[literal])[0];
            result(&t, addressed)
        });
        let az = t.union(a, z);
        let mn = t.union(m, n);
        assert_eq!(t.cmp_activation_ty(az, mn), Ordering::Less);
        assert_eq!(t.cmp_activation_ty(a, z), Ordering::Less);
        let labels = |owner| {
            match owner {
                owner if owner == first_target => "a",
                owner if owner == second_target => "z",
                _ => unreachable!("only the two source results are rendered"),
            }
            .to_owned()
        };
        let mut canon = crate::kernel::TyCanon::new(&labels);
        let forms = [canon.render(&t, a), canon.render(&t, z)];
        assert_ne!(
            forms[0], forms[1],
            "the same path in different source binders names distinct variables"
        );
        if let Some(prior) = &canonical {
            assert_eq!(prior, &forms);
        }
        canonical = Some(forms);
    }
}

#[test]
fn shape_only_keys_can_erase_a_literal_result_owner() {
    let mut t = Types::new();
    let first = t.closure_lit(ClosureTarget(265), vec![], 0);
    let second = t.closure_lit(ClosureTarget(266), vec![], 0);
    let first = t.activation_arrow(&[first]);
    let second = t.activation_arrow(&[second]);
    assert_ne!(first, second, "identity-reading keys can distinguish literals");
    let first = t.arrow_params(&first)[0];
    let second = t.arrow_params(&second)[0];
    assert_eq!(t.erase_closure_identity(&first), t.erase_closure_identity(&second));
}
