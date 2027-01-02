use std::collections::BTreeMap;
use std::mem;
use std::slice;

use super::*;
use crate::allocation_probe::allocations_during;
fn module_name(name: &str) -> ModuleName {
    ModuleName::parse_dotted(name).unwrap()
}
use crate::DispatchDemand;
use crate::finite_set::FiniteSet;
use crate::predicate::{CallableShape, ListShape, ListShapes, Listing, RuntimeTypePredicate};

#[test]
fn ty_is_an_integer_handle() {
    assert_eq!(mem::size_of::<Ty>(), mem::size_of::<u32>());
}

#[test]
fn factory_interns_equal_descriptors() {
    let mut t = Types::new();
    assert_eq!(t.int(), t.int());
    let a = t.int();
    let lhs = t.tuple(&[a]);
    let rhs = t.tuple(&[a]);
    assert_eq!(lhs, rhs);
}

#[test]
fn tuple_equality_interns_the_partition_independently_of_its_spanning_links() {
    let mut t = Types::new();
    let any = t.any();
    let fields = [any; 4];
    let diagonal = t.tuple_with_equal_fields(&fields, &[(2, 1), (0, 2), (0, 0)]);
    let equivalent = t.tuple_with_equal_fields(&fields, &[(1, 0), (0, 2), (2, 1)]);
    let rectangle = t.tuple(&fields);

    assert_eq!(diagonal, equivalent);
    assert_ne!(diagonal, rectangle);
    assert_eq!(t.descr(&diagonal).pure_tuple().unwrap().equal, [(0, 1), (0, 2)]);
}

#[test]
fn tuple_equality_meet_closes_transitive_links() {
    let mut t = Types::new();
    let any = t.any();
    let fields = [any; 3];
    let left = t.tuple_with_equal_fields(&fields, &[(0, 1)]);
    let right = t.tuple_with_equal_fields(&fields, &[(1, 2)]);
    let all_equal = t.tuple_with_equal_fields(&fields, &[(0, 1), (0, 2)]);

    assert_eq!(t.intersect(left, right), all_equal);
    assert_eq!(t.intersect(right, left), all_equal);
}

#[test]
fn union_of_the_same_type_returns_before_it_probes_or_normalizes() {
    let mut t = Types::new();
    let int = t.int();
    let before = t.interning_work_stats();

    assert_eq!(t.union(int, int), int);
    let expected = InterningWorkStats {
        identity_shortcuts: before.identity_shortcuts + 1,
        ..before
    };
    assert_eq!(
        t.interning_work_stats(),
        expected,
        "identity union already has its canonical Ty; it must not probe or normalize a descriptor"
    );
}

#[test]
fn empty_constant_and_self_difference_return_before_the_type_boundary() {
    let mut t = Types::new();

    let before_none = t.interning_work_stats();
    let none = t.none();
    assert_eq!(
        t.interning_work_stats(),
        before_none,
        "the empty lattice constant already has its canonical Ty; asking for it must not rebuild, hash, or probe a descriptor"
    );

    let int = t.int();
    let before_difference = t.interning_work_stats();
    let before_operations = t.binary_type_operation_stats();
    assert_eq!(t.difference(int, int), none, "t \\ t is the empty type");
    assert_eq!(
        t.interning_work_stats(),
        before_difference,
        "the self-difference law already knows the empty Ty; it must not build or intern a descriptor"
    );
    assert_eq!(
        t.binary_type_operation_stats(),
        before_operations,
        "a lattice law with a known constant result must not occupy an operand-pair result entry"
    );
}

#[test]
fn fixed_type_constructors_return_before_the_type_boundary() {
    let mut t = Types::new();
    let before = t.interning_work_stats();

    let any = t.any();
    let none = t.none();
    let nil = t.nil();
    let bool_t = t.bool();
    let int = t.int();
    let int_lit = t.int_lit(42);
    let float = t.float();
    let float_lit = t.float_lit(42.0);
    let atom = t.atom();
    let empty_list = t.empty_list();
    let str_t = t.str_t();
    let map_top = t.map_top();
    let pid = t.pid();
    let reference = t.reference();
    let c_pointer = t.c_pointer();

    assert_eq!(int_lit, int, "numeric literals use their fixed kind type");
    assert_eq!(float_lit, float, "numeric literals use their fixed kind type");
    assert_ne!(any, none, "the lattice constants stay distinct");
    assert_ne!(nil, bool_t, "fixed atom types stay distinct");
    assert_ne!(atom, empty_list, "fixed value families stay distinct");
    assert_ne!(str_t, map_top, "fixed structural tops stay distinct");
    assert_ne!(pid, reference, "built-in opaque identities stay distinct");
    assert_ne!(reference, c_pointer, "built-in opaque identities stay distinct");
    assert_eq!(
        t.interning_work_stats(),
        before,
        "a fixed type is already owned by this world; its constructor must not rebuild, hash, or probe a descriptor"
    );
}

#[test]
fn canonical_empty_identity_returns_before_the_comparison_cache() {
    let mut t = Types::new();
    let none = t.none();
    let int = t.int();
    let empty_non_empty_list = t.non_empty_list(none);
    let list = t.list(int);
    assert_eq!(
        empty_non_empty_list, none,
        "a non-empty list cannot hold an empty element type"
    );

    let before = t.comparison_cache_stats();
    assert!(t.is_empty(&none));
    assert!(t.is_empty(&empty_non_empty_list));
    assert!(!t.is_empty(&int));
    assert!(!t.is_empty(&list));
    assert_eq!(
        t.comparison_cache_stats(),
        before,
        "the interning boundary gives every empty denotation the canonical bottom Ty; checking it must not hash, cache, or traverse"
    );
}

#[test]
fn empty_operand_constructors_return_before_the_type_boundary() {
    let mut t = Types::new();
    let none = t.none();
    let empty_list = t.empty_list();
    let before = t.interning_work_stats();

    assert_eq!(t.resource(none), none, "a resource cannot carry an empty payload");
    assert_eq!(
        t.non_empty_list(none),
        none,
        "a non-empty list cannot hold an empty element type"
    );
    assert_eq!(
        t.list(none),
        empty_list,
        "a list of no possible element is exactly the retained empty-list type"
    );
    assert_eq!(
        t.interning_work_stats(),
        before,
        "canonical empty operands already determine these constructors; they must not build, inspect, hash, or probe a descriptor"
    );
}

#[test]
fn canonical_bottom_binary_laws_return_before_the_operation_boundary() {
    let mut t = Types::new();
    let none = t.none();
    let int = t.int();
    let before_interning = t.interning_work_stats();
    let before_operations = t.binary_type_operation_stats();

    assert_eq!(t.union(none, int), int, "none is union's left identity");
    assert_eq!(t.union(int, none), int, "none is union's right identity");
    assert_eq!(t.intersect(none, int), none, "none absorbs intersection on the left");
    assert_eq!(t.intersect(int, none), none, "none absorbs intersection on the right");
    assert_eq!(t.difference(none, int), none, "none minus a type remains none");
    assert_eq!(t.difference(int, none), int, "subtracting none changes no type");
    assert_eq!(
        t.interning_work_stats(),
        before_interning,
        "canonical bottom already determines each result; no descriptor may reach the interner"
    );
    assert_eq!(
        t.binary_type_operation_stats(),
        before_operations,
        "canonical bottom laws must not hash operands or occupy the binary-operation table"
    );
}

#[test]
fn impossible_tuple_returns_before_the_type_boundary() {
    let mut t = Types::new();
    let int = t.int();
    let none = t.none();
    let before = t.interning_work_stats();

    assert_eq!(
        t.tuple(&[int, none, int]),
        none,
        "a product with an uninhabited coordinate is uninhabited"
    );
    assert_eq!(
        t.interning_work_stats(),
        before,
        "an interned bottom field decides tuple emptiness without hashing or normalizing a descriptor"
    );
}

#[test]
fn impossible_map_returns_before_the_type_boundary() {
    let mut t = Types::new();
    let int = t.int();
    let none = t.none();
    let before = t.interning_work_stats();

    assert_eq!(
        t.map(&[
            (MapKey::Atom("left".to_string()), int),
            (MapKey::Atom("missing".to_string()), none),
            (MapKey::Atom("right".to_string()), int),
        ]),
        none,
        "a map with an uninhabited required field is uninhabited"
    );
    assert_eq!(
        t.interning_work_stats(),
        before,
        "a final bottom map field decides emptiness without hashing or normalizing a descriptor"
    );

    let shadowed = MapKey::Atom("shadowed".to_string());
    let overwritten = t.map(&[(shadowed.clone(), none), (shadowed.clone(), int)]);
    assert_ne!(
        overwritten, none,
        "the last value for a duplicate map key remains the required field"
    );
    assert_eq!(
        t.value_at(&overwritten, &KeyAt::Exact(shadowed)),
        int,
        "the last value for a duplicate map key remains its field type"
    );
}

#[test]
fn impossible_struct_returns_before_the_type_boundary() {
    let mut t = Types::new();
    let int = t.int();
    let none = t.none();
    let before = t.interning_work_stats();

    assert_eq!(
        t.struct_map(
            &module_name("Pkg.Impossible"),
            &[
                (MapKey::Atom("left".to_string()), int),
                (MapKey::Atom("missing".to_string()), none),
                (MapKey::Atom("right".to_string()), int),
            ],
        ),
        none,
        "a struct with an uninhabited required field is uninhabited"
    );
    assert_eq!(
        t.interning_work_stats(),
        before,
        "a final bottom struct field decides emptiness without hashing or normalizing a descriptor"
    );

    let shadowed = MapKey::Atom("shadowed".to_string());
    let overwritten = t.struct_map(
        &module_name("Pkg.Shadowed"),
        &[(shadowed.clone(), none), (shadowed.clone(), int)],
    );
    assert_ne!(
        overwritten, none,
        "the last value for a duplicate struct field remains required"
    );
    assert_eq!(
        t.value_at(&overwritten, &KeyAt::Exact(shadowed)),
        int,
        "the last value for a duplicate struct field remains its field type"
    );
}

#[test]
fn repeating_binary_type_algebra_returns_before_it_rebuilds_a_descriptor() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();

    let union = t.union(int, atom);
    let intersection = t.intersect(int, atom);
    let difference = t.difference(int, atom);
    let widened = t.refine_widen(&int, &atom);
    assert!(t.is_empty(&intersection));
    assert_eq!(difference, int);
    assert_eq!(widened, union);
    assert_eq!(
        t.binary_type_operation_stats(),
        BinaryTypeOperationStats {
            union: BinaryTypeOperationCount { hits: 1, misses: 1 },
            intersect: BinaryTypeOperationCount { hits: 0, misses: 1 },
            difference: BinaryTypeOperationCount { hits: 0, misses: 1 },
            refine_widen: BinaryTypeOperationCount { hits: 0, misses: 1 },
        },
        "the refinement reuses the union it reaches, while each first operation publishes one result"
    );

    let before_replay = t.interning_work_stats();
    assert_eq!(t.union(int, atom), union);
    assert_eq!(t.union(atom, int), union, "union is exact in either operand order");
    assert_eq!(t.intersect(int, atom), intersection);
    assert_eq!(t.difference(int, atom), difference);
    assert_eq!(t.refine_widen(&int, &atom), widened);
    assert_eq!(
        t.interning_work_stats(),
        before_replay,
        "a repeated immutable operand pair must return its remembered Ty before it rebuilds or interns a descriptor"
    );
    assert_eq!(
        t.binary_type_operation_stats(),
        BinaryTypeOperationStats {
            union: BinaryTypeOperationCount { hits: 3, misses: 1 },
            intersect: BinaryTypeOperationCount { hits: 1, misses: 1 },
            difference: BinaryTypeOperationCount { hits: 1, misses: 1 },
            refine_widen: BinaryTypeOperationCount { hits: 1, misses: 1 },
        },
        "each replay must use its operation-tagged, immutable operand result"
    );

    let before_inverse = t.interning_work_stats();
    assert_eq!(t.difference(atom, int), atom);
    assert_eq!(
        t.interning_work_stats().raw_index_probes,
        before_inverse.raw_index_probes + 1,
        "the inverse of an ordered operation must not collide with its original pair"
    );
}

#[test]
fn unchanged_map_refinement_returns_before_it_probes_or_normalizes() {
    let mut t = Types::new();
    let int = t.int();
    let key = MapKey::Atom("value".to_string());
    let map = t.map(&[(key.clone(), int)]);
    let before = t.interning_work_stats();

    assert_eq!(t.refine_map_field(&map, &key, &int), map);
    let expected = InterningWorkStats {
        identity_shortcuts: before.identity_shortcuts + 1,
        ..before
    };
    assert_eq!(
        t.interning_work_stats(),
        expected,
        "an unchanged map field already has its canonical Ty; it must not probe or normalize a descriptor"
    );
}

#[test]
fn widening_the_same_type_returns_before_it_probes_or_normalizes() {
    let mut t = Types::new();
    let int = t.int();
    let list = t.list(int);
    let before = t.interning_work_stats();

    assert_eq!(t.refine_widen(&list, &list), list);
    let expected = InterningWorkStats {
        identity_shortcuts: before.identity_shortcuts + 1,
        ..before
    };
    assert_eq!(
        t.interning_work_stats(),
        expected,
        "a self-join already has its canonical Ty; it must not probe or normalize a descriptor"
    );
}

#[test]
fn unchanged_instantiation_returns_before_it_probes_or_normalizes() {
    let mut t = Types::new();
    let int = t.int();
    let list = t.list(int);
    let concrete = t.tuple(&[list, int]);
    let unrelated = Sigma::from_iter([(TypeVarId(99), int)]);
    let template = t.type_var(TypeVarId(0));
    let empty = Sigma::default();
    let before = t.interning_work_stats();

    assert_eq!(t.instantiate(&concrete, &unrelated), concrete);
    assert_eq!(t.instantiate(&template, &empty), template);

    let expected = InterningWorkStats {
        identity_shortcuts: before.identity_shortcuts + 2,
        ..before
    };
    assert_eq!(
        t.interning_work_stats(),
        expected,
        "an instantiation without a possible replacement must not probe or normalize a descriptor"
    );

    assert_eq!(
        t.instantiate(&template, &unrelated),
        template,
        "an unrelated substitution leaves a template semantically unchanged"
    );
    let matching = Sigma::from_iter([(TypeVarId(0), int)]);
    assert_eq!(
        t.instantiate(&template, &matching),
        int,
        "a matching substitution still returns the canonical specialized Ty"
    );
}

/// The brand half of the key function alone: every slot's literals kept
/// (the forwarded mask is `Whole`), the brands erased by `local`.
fn erase_closures(t: &mut Types, arrow: Ty, local: &[DispatchDemand]) -> Ty {
    let whole = vec![DispatchDemand::Whole; local.len()];
    t.activation_key_arrow(
        arrow,
        false,
        &KeyDemand {
            local,
            forwarded: &whole,
            returned: &[],
            consumes_callable_identity: false,
        },
    )
}

/// The structural half of the key function alone: a recursive activation's key.
fn collapse_structure(t: &mut Types, arrow: Ty, mask: &[DispatchDemand], returned: &[DispatchDemand]) -> Ty {
    t.activation_key_arrow(
        arrow,
        true,
        &KeyDemand {
            local: mask,
            forwarded: mask,
            returned,
            consumes_callable_identity: false,
        },
    )
}

#[test]
fn a_key_that_changes_no_slot_returns_before_it_rebuilds_the_arrow() {
    let mut t = Types::new();
    let int = t.int();
    let arrow = t.arrow(&[int], int);
    let before = t.interning_work_stats();

    assert_eq!(erase_closures(&mut t, arrow, &[DispatchDemand::Whole]), arrow);
    assert_eq!(
        t.interning_work_stats(),
        InterningWorkStats {
            identity_shortcuts: before.identity_shortcuts + 1,
            ..before
        },
        "a key whose every slot is already its own key interns nothing; the closure-surface read shortcuts once"
    );

    let literal = t.closure_lit(ClosureTarget(7), vec![], 0);
    let closure_arrow = t.arrow(&[literal], int);
    let erased = erase_closures(&mut t, closure_arrow, &[DispatchDemand::Ignore]);
    assert_ne!(
        erased, closure_arrow,
        "an ignored closure parameter must still erase its construction identity"
    );
}

#[test]
fn a_returned_callable_keeps_its_brand_on_both_key_paths() {
    let mut t = Types::new();
    let int = t.int();
    let surface = t.arrow(&[int], int);
    let inc = t.closure_lit(ClosureTarget(7), vec![], 1);
    let inc = t.intersect(inc, surface);
    let dec = t.closure_lit(ClosureTarget(8), vec![], 1);
    let dec = t.intersect(dec, surface);
    let any = t.any();
    let inc_arrow = t.arrow(&[inc], any);
    let dec_arrow = t.arrow(&[dec], any);
    let untested = [DispatchDemand::Ignore];
    let key = |t: &mut Types, arrow: Ty, recursive: bool, returned: &[DispatchDemand]| {
        t.activation_key_arrow(
            arrow,
            recursive,
            &KeyDemand {
                local: &untested,
                forwarded: &untested,
                returned,
                consumes_callable_identity: false,
            },
        )
    };

    for recursive in [false, true] {
        assert_ne!(
            key(&mut t, inc_arrow, recursive, &[DispatchDemand::Whole]),
            key(&mut t, dec_arrow, recursive, &[DispatchDemand::Whole]),
            "a body that hands its callable back gives each caller its own (recursive: {recursive})"
        );
        assert_eq!(
            key(&mut t, inc_arrow, recursive, &[DispatchDemand::Ignore]),
            key(&mut t, dec_arrow, recursive, &[DispatchDemand::Ignore]),
            "a callable the body neither tests nor returns is freight (recursive: {recursive})"
        );
    }
}

#[test]
fn a_record_nothing_asks_about_keys_by_its_class_not_its_fields() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let any = t.any();
    let point = t.struct_map(&module_name("Point"), &[(MapKey::Atom("x".to_string()), int)]);
    let size = t.struct_map(&module_name("Size"), &[(MapKey::Atom("w".to_string()), float)]);
    let entry = t.map_literal(&[(MapKey::Atom("k".to_string()), int)]);
    let key = |t: &mut Types, input: Ty, recursive: bool, demand: DispatchDemand| {
        let arrow = t.arrow(&[input], any);
        let mask = [demand];
        let keyed = t.activation_key_arrow(
            arrow,
            recursive,
            &KeyDemand {
                local: &mask,
                forwarded: &mask,
                returned: &[],
                consumes_callable_identity: false,
            },
        );
        t.descr(&keyed).pure_arrow().expect("a key is an arrow").args[0]
    };

    for recursive in [false, true] {
        let unread_point = key(&mut t, point, recursive, DispatchDemand::Ignore);
        assert_eq!(
            unread_point,
            key(&mut t, size, recursive, DispatchDemand::Ignore),
            "two structs a body never reads share one key (recursive: {recursive})"
        );
        assert_eq!(
            unread_point,
            key(&mut t, entry, recursive, DispatchDemand::Ignore),
            "an unread struct and an unread map key alike: the key is the map class (recursive: {recursive})"
        );
        assert_ne!(
            key(&mut t, point, recursive, DispatchDemand::Whole),
            key(&mut t, size, recursive, DispatchDemand::Whole),
            "a body that reads its record keys each struct apart (recursive: {recursive})"
        );
    }

    assert!(
        t.probe_keys_as_itself(&point, 0),
        "a ground record is its own key without asking demand, which costs more than the collapse saves"
    );
}

#[test]
fn a_non_recursive_key_collapses_freight_but_bounds_nothing() {
    let mut t = Types::new();
    let int = t.int();
    let any = t.any();
    let maybe_empty = t.list(int);
    let non_empty = t.non_empty_list(int);
    let surface = t.arrow(&[int], int);
    let inc = t.closure_lit(ClosureTarget(7), vec![], 1);
    let inc = t.intersect(inc, surface);
    let untested = [DispatchDemand::Ignore];
    let key = |t: &mut Types, input: Ty, recursive: bool, returned: &[DispatchDemand]| {
        let arrow = t.arrow(&[input], any);
        let keyed = t.activation_key_arrow(
            arrow,
            recursive,
            &KeyDemand {
                local: &untested,
                forwarded: &untested,
                returned,
                consumes_callable_identity: false,
            },
        );
        t.descr(&keyed).pure_arrow().expect("a key is an arrow").args[0]
    };

    for recursive in [false, true] {
        assert_eq!(
            key(&mut t, maybe_empty, recursive, &untested),
            key(&mut t, non_empty, recursive, &untested),
            "a list nothing asks about is freight whatever its shape (recursive: {recursive})"
        );
    }

    let kept = key(&mut t, inc, false, &untested);
    let erased = t.erase_closure_identity(&inc);
    assert_eq!(
        kept, erased,
        "a non-recursive key keeps a callable's shape and erases only its brand"
    );
    let addressed = key(&mut t, inc, true, &untested);
    assert!(
        t.has_vars(&addressed),
        "a recursive key bounds the callable by its address so the ascent settles"
    );

    let returned = [DispatchDemand::Whole];
    assert_ne!(
        key(&mut t, maybe_empty, false, &returned),
        key(&mut t, non_empty, false, &returned),
        "a non-recursive key keeps a returned position as the evidence states it"
    );
    assert_eq!(
        key(&mut t, maybe_empty, true, &returned),
        key(&mut t, non_empty, true, &returned),
        "a recursive key keeps a returned position's bounded class"
    );
}

#[test]
fn structural_children_are_interned_handles() {
    let mut t = Types::new();
    let elem = t.int();
    let tuple = t.tuple(&[elem]);
    let d = t.descr(&tuple);
    assert_eq!(d.tuples[0].pos[0].elems, vec![elem]);
}

// fz-hwn.27.5 — the backend-boundary value-template predicate.
//
// `is_value_template` is the calculator's authority on "can this position hold a
// runtime value?" An activation whose input is a value template cannot become a
// backend executable: the bare-variable value has no representation and
// materializes as `Absent`, panicking on use (the fz-hwn.23 phantom).
//
// These pins establish that the cheap SYNTACTIC predicate — bare var, or tuple
// with a bare-var field — is exactly the materializability boundary, so the
// semantic `mvar` groundness (Castagna; a var is meaningful iff `t[0/α] ≠ t`) is
// NOT needed. The reason: the only types whose runtime representation depends on
// an inner variable being ground are the two the predicate catches. Everything
// else has a representation independent of its inner vars — `list(α)` is a
// pointer, `(α)->α` is one word (fz-hwn.27.12) — so those inner vars are
// representation-irrelevant, exactly as `mvar` would conclude, but decided
// syntactically without an emptiness probe.
#[test]
fn value_template_predicate_flags_unrepresentable_positions_only() {
    let mut t = Types::new();
    let a = t.type_var(TypeVarId(0));
    let b = t.type_var(TypeVarId(1));
    let int = t.int();

    // A bare variable IS the whole value: no representation → template.
    assert!(t.is_value_template(&a), "a bare variable has no runtime representation");

    // A tuple with a bare-variable field cannot be laid out → template.
    let tuple_with_var = t.tuple(&[a, int]);
    assert!(
        t.is_value_template(&tuple_with_var),
        "a tuple with a bare-variable field cannot be laid out",
    );

    // Representable values — inner vars are representation-irrelevant (this is the
    // mvar boundary, decided syntactically). These must NOT be templates, or
    // genuine polymorphic values (lists, callables) would be wrongly pruned.
    let list_of_var = t.list(a); // a list is a pointer regardless of element type
    assert!(!t.is_value_template(&list_of_var), "list(α) is a representable pointer");

    let poly_callable = t.arrow(&[a], a); // (α)->α is one word — fz-hwn.27.12
    assert!(!t.is_value_template(&poly_callable), "(α)->α is one representable word");

    let tuple_of_representable = t.tuple(&[list_of_var, int]);
    assert!(
        !t.is_value_template(&tuple_of_representable),
        "a tuple of representable fields is representable",
    );

    // Ground values are never templates.
    assert!(!t.is_value_template(&int), "a ground scalar is representable");
    let ground_tuple = t.tuple(&[int, int]);
    assert!(!t.is_value_template(&ground_tuple), "a ground tuple is representable");

    // `key_is_value_template` lifts the predicate to an activation's input vector:
    // a key is unrepresentable iff ANY input position is a template. This is the
    // shape of the real fz-hwn.23 phantom — distinct bare-var inputs `(a0, a1)`.
    assert!(
        t.key_is_value_template(&[a, b]),
        "an activation with bare-variable inputs is the fz-hwn.23 phantom",
    );
    assert!(
        !t.key_is_value_template(&[list_of_var, int]),
        "an activation of representable inputs is a real backend executable",
    );
}

#[test]
fn repeated_subtype_comparisons_are_memoized_by_type_id() {
    let mut t = Types::new();
    let int = t.atom();
    let lit = t.atom_lit("ok");

    let before = t.comparison_cache_stats();
    assert!(t.is_subtype(&lit, &int));
    let after_first = t.comparison_cache_stats();
    assert_eq!(
        after_first.misses,
        before.misses + 1,
        "the first subtype comparison should compute and cache the answer"
    );
    assert_eq!(after_first.hits, before.hits);

    assert!(t.is_subtype(&lit, &int));
    let after_second = t.comparison_cache_stats();
    assert_eq!(
        after_second.misses, after_first.misses,
        "repeating the same id comparison should not rewalk structure"
    );
    assert_eq!(
        after_second.hits,
        after_first.hits + 1,
        "repeating the same id comparison should hit the cache"
    );
    assert_eq!(
        after_second.entries, after_first.entries,
        "a cache hit should not add another entry"
    );
}

#[test]
fn runtime_type_predicate_projects_integer_kind() {
    // Numbers are presence bits: the predicate is a kind check, never a
    // value-membership set, from this pipeline. Constants are compared as
    // values by the matcher.
    let mut t = Types::new();
    let forty_two = t.int_lit(42);
    let predicate = t.runtime_type_predicate(&forty_two);
    assert_eq!(
        predicate,
        RuntimeTypePredicate {
            ints: true,
            ..RuntimeTypePredicate::none()
        }
    );
}

/// A C pointer is held as an integer word, so a run-time test of `c_pointer`
/// admits every integer and nothing else: a list, an atom or a map handed to a
/// C function that takes a pointer meets the test and is refused. The test
/// cannot tell a pointer from an integer, so `c_pointer` has no run-time
/// complement.
#[test]
fn a_c_pointer_reads_at_run_time_as_an_integer_word_and_nothing_wider() {
    let mut t = Types::new();
    let pointer = t.c_pointer();
    assert_eq!(
        t.runtime_type_predicate(&pointer),
        RuntimeTypePredicate {
            ints: true,
            opaques: FiniteSet::lit(BuiltinOpaque::CPointer),
            ..RuntimeTypePredicate::none()
        }
    );
    let atom = t.atom();
    let pointer_or_atom = t.union(pointer, atom);
    let predicate = t.runtime_type_predicate(&pointer_or_atom);
    assert_eq!(predicate.lists, ListShapes::none(), "a pointer or an atom is no list");
    assert!(!predicate.maps && predicate.atoms.is_any() && predicate.ints);
    assert_eq!(t.runtime_complement(pointer), None);
}

/// Both structural axes project their contents: a tuple's positions, and a
/// list's HEAD.
///
/// Both used to erase them. `{:cont, int}` and `{:halt, int}` were one "a
/// 2-tuple" question until fz-kdt.119 gave the tuple axis one sub-predicate
/// per position per clause; `[int]` and `[:ok]` were one "a non-empty list"
/// question until fz-kdt.107 step 3 gave the list axis one head question per
/// cons-admitting clause. In both cases the coarse reading the other callers
/// want -- arities, shapes -- is still answerable beside the fine one.
///
/// The list half is a ONE-SIDED FILTER and this states both sides of it:
/// `[:false | :true]` against `[int]` is a real separation, because a head
/// outside the question proves the whole homogeneous list outside the surface;
/// `[int]` against `[int | :ok]` is NOT, because a head inside it says nothing
/// about the tail no test reads.
#[test]
fn runtime_type_predicate_projects_tuple_positions_and_list_heads() {
    let mut t = Types::new();
    let empty_list_ty = t.empty_list();
    let empty_list = t.runtime_type_predicate(&empty_list_ty);
    assert_eq!(
        empty_list,
        RuntimeTypePredicate {
            lists: ListShapes::exact(FiniteSet::lit(ListShape::Empty), Vec::new()),
            ..RuntimeTypePredicate::none()
        },
        "[] admits no cons cell, so it puts no head question",
    );

    let int = t.int();
    let atom = t.atom();
    let int_list = t.list(int);
    let atom_list = t.list(atom);
    assert_ne!(
        t.runtime_type_predicate(&int_list),
        t.runtime_type_predicate(&atom_list),
        "a list test reads the first element, so list(int) and list(atom) are two questions",
    );

    let false_atom = t.atom_lit("false");
    let true_atom = t.atom_lit("true");
    let ok_atom = t.atom_lit("ok");
    let bools = t.union(false_atom, true_atom);
    let bool_list = t.list(bools);
    let bools_ask = t.runtime_type_predicate(&bool_list);
    let ints_ask = t.runtime_type_predicate(&int_list);
    assert!(
        !bools_ask.overlaps_on_an_erasing_axis(&ints_ask),
        "[:false | :true] and [int] have DISJOINT heads, and disjoint heads are the one \
         separation a head load can claim",
    );

    assert!(
        ints_ask.lists.is_exact() && ints_ask.lists.cells().len() == 1,
        "one head question per cons-admitting clause, which is what keeps the clauses correlated",
    );

    let ints_oks = t.union(int, ok_atom);
    let mixed_list = t.list(ints_oks);
    let mixed_ask = t.runtime_type_predicate(&mixed_list);
    assert!(
        ints_ask.overlaps_on_an_erasing_axis(&mixed_ask),
        "[int] and [int | :ok] OVERLAP at the head and differ only in a tail no test reads, \
         so a seat may not claim separation there -- claiming it seats [int] first and hands \
         [1, :ok] to a body that reads every element as an int",
    );
    assert!(
        ints_ask.contained_in(&mixed_ask) && !mixed_ask.contained_in(&ints_ask),
        "and the narrower head is still the narrower test",
    );

    let tuple_ty = t.tuple(&[int, atom]);
    let tuple = t.runtime_type_predicate(&tuple_ty);
    assert_eq!(*tuple.tuples.arities(), FiniteSet::lit(2));
    assert!(tuple.tuples.is_exact());
    assert_eq!(
        tuple.tuples.shapes(),
        [vec![t.runtime_type_predicate(&int), t.runtime_type_predicate(&atom)]],
        "each position carries its own question",
    );

    let cont = t.atom_lit("cont");
    let halt = t.atom_lit("halt");
    let binary = t.str_t();
    let cont_int = t.tuple(&[cont, int]);
    let halt_binary = t.tuple(&[halt, binary]);
    let either = t.union(cont_int, halt_binary);
    let either_predicate = t.runtime_type_predicate(&either);
    assert_eq!(
        either_predicate.tuples.shapes().len(),
        2,
        "arms that differ in their PAYLOAD as well as their tag stay two shapes: joining them \
         position-wise would admit {{:cont, binary}}, which neither arm holds",
    );
    assert!(
        !t.runtime_type_predicate(&cont_int)
            .overlaps(&t.runtime_type_predicate(&halt_binary)),
        "and the tags separate, which is the whole point",
    );
}

/// A test reads a tuple's arity and not what was subtracted from it, so it
/// admits every tuple of an arity that has any left. An arity with none left is
/// refused.
#[test]
fn a_tuple_type_less_some_of_its_tuples_is_tested_by_the_arity_they_leave() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let key = MapKey::Atom("more".to_string());
    let (more, less) = (t.map(&[(key, int)]), t.map(&[]));
    let (any_pair, int_pair) = (t.tuple(&[any, any]), t.tuple(&[int, int]));
    let (more_pair, less_pair) = (t.tuple(&[int, more]), t.tuple(&[int, less]));
    let triple = t.tuple(&[any, any, any]);
    for (whole, gone) in [(any_pair, int_pair), (less_pair, more_pair)] {
        let left = t.difference(whole, gone);
        assert!(!t.is_empty(&left));
        let test = t.runtime_type_predicate(&left);
        assert!(test.overlaps(&test), "{} passes its own test", t.display(&left));
        assert!(test.overlaps(&t.runtime_type_predicate(&gone)));
        assert!(!test.overlaps(&t.runtime_type_predicate(&triple)));
    }
    let not_a_pair = t.difference(any, any_pair);
    let not_an_int_pair = t.difference(any, int_pair);
    let admits_pairs = |t: &Types, ty: &Ty| t.runtime_type_predicate(ty).tuples.arities().contains(&2);
    assert!(!admits_pairs(&t, &not_a_pair));
    assert!(admits_pairs(&t, &not_an_int_pair));
}

/// The exact tuple arity is read from the type's axes, and it is the arity the
/// runtime predicate names when that predicate admits tuples of one arity and
/// nothing else.
#[test]
fn exact_tuple_arity_agrees_with_the_runtime_predicate() {
    fn through_the_predicate(t: &Types, ty: &Ty) -> Option<usize> {
        let predicate = t.runtime_type_predicate(ty);
        let mut arities = predicate.tuples.arities().finite_elems()?;
        let arity = arities.next()?;
        (arities.next().is_none()
            && !predicate.ints
            && !predicate.floats
            && predicate.atoms.is_none()
            && predicate.lists.shapes().is_none()
            && predicate.named_structs.is_none()
            && !predicate.allow_other_structs
            && !predicate.maps
            && predicate.bitstrings.is_none()
            && predicate.callables.is_none()
            && !predicate.resources
            && predicate.opaques.is_none())
        .then_some(arity)
    }

    let mut t = Types::new();
    let any = t.any();
    let none = t.none();
    let int = t.int();
    let float = t.float();
    let atom = t.atom();
    let ok = t.atom_lit("ok");
    let binary = t.str_t();
    let nil = t.nil();
    let empty_list = t.empty_list();
    let int_list = t.list(int);
    let non_empty = t.non_empty_list(int);
    let map_top = t.map_top();
    let resource = t.resource(int);
    let pid = t.pid();
    let reference = t.reference();
    let closure = t.closure_lit(ClosureTarget(7), vec![int], 1);
    let arrow = t.arrow(&[int], int);
    let unit = t.tuple(&[]);
    let one = t.tuple(&[int]);
    let pair = t.tuple(&[int, atom]);
    let other_pair = t.tuple(&[ok, binary]);
    let nested = t.tuple(&[pair, int_list]);
    let triple = t.tuple(&[int, int, int]);
    let capturing = t.tuple(&[closure, int]);
    let pairs = t.union(pair, other_pair);
    let one_or_pair = t.union(one, pair);
    let not_pair = t.difference(any, pair);
    let pair_without_other = t.difference(pair, other_pair);
    let pair_and_triple = t.intersect(pair, triple);
    let any_pair = t.tuple(&[any, any]);
    let any_pair_without_pair = t.difference(any_pair, pair);
    let pair_or_triple = t.union(pair, triple);
    let pair_or_triple_without_pair = t.difference(pair_or_triple, pair);
    let any_pair_or_triple = t.union(any_pair, triple);
    let any_pair_or_triple_without_pair = t.difference(any_pair_or_triple, pair);

    let mut samples = vec![
        any,
        none,
        int,
        float,
        atom,
        ok,
        binary,
        nil,
        empty_list,
        int_list,
        non_empty,
        map_top,
        resource,
        closure,
        arrow,
        unit,
        one,
        pair,
        other_pair,
        nested,
        triple,
        capturing,
        pairs,
        one_or_pair,
        not_pair,
        pair_without_other,
        pair_and_triple,
        any_pair,
        any_pair_without_pair,
        pair_or_triple,
        pair_or_triple_without_pair,
        any_pair_or_triple_without_pair,
    ];
    for kind in [
        int, float, atom, binary, empty_list, int_list, map_top, resource, pid, reference, closure, nil,
    ] {
        for tuple in [pair, nested, triple] {
            samples.push(t.union(tuple, kind));
        }
    }

    for ty in samples {
        assert_eq!(
            t.exact_tuple_arity(&ty),
            through_the_predicate(&t, &ty),
            "exact tuple arity of {}",
            t.display(&ty),
        );
        let arities = t.runtime_type_predicate(&ty).tuples.arities().clone();
        let expected = arities.finite_elems().and_then(|mut it| {
            let arity = it.next()?;
            it.next().is_none().then_some(arity)
        });
        assert_eq!(
            t.single_tuple_arity(&ty),
            expected,
            "single tuple arity of {}",
            t.display(&ty)
        );
    }
    assert_eq!(t.exact_tuple_arity(&pair), Some(2));
    assert_eq!(t.exact_tuple_arity(&pairs), Some(2));
    assert_eq!(t.exact_tuple_arity(&one_or_pair), None);
}

#[test]
fn observable_value_complements_keep_concrete_kind_exclusions() {
    let mut t = Types::new();
    let any = t.any();
    let list = t.any_list();
    let empty = t.empty_list();
    let cons = t.difference(list, empty);
    let empty_or_other = t.difference(any, cons);

    for ty in [empty_or_other, t.tuple(&[empty_or_other])] {
        let surface = t.runtime_type_test_envelope(ty);
        let predicate = t.runtime_type_predicate(&surface);
        let field = match predicate.tuple_positions(1) {
            crate::predicate::TuplePositions::AnyOf(tuples) => &tuples[0][0],
            _ => &predicate,
        };
        assert!(field.lists.shapes().contains(&crate::predicate::ListShape::Empty));
        assert!(!field.lists.shapes().contains(&crate::predicate::ListShape::NonEmpty));
        assert!(field.opaques.contains(&BuiltinOpaque::Pid));
        assert!(field.opaques.contains(&BuiltinOpaque::Ref));
    }
}

#[test]
fn runtime_type_predicate_projects_named_structs_and_widens_unknown_opaques() {
    let mut t = Types::new();
    let named_ty = t.nominal_protocol_target(module_name("box"));
    let named = t.runtime_type_predicate(&named_ty);
    assert_eq!(
        named,
        RuntimeTypePredicate {
            named_structs: FiniteSet::lit(module_name("box")),
            ..RuntimeTypePredicate::none()
        }
    );

    let mystery = t.protocol_domain_of(module_name("mystery"));
    let widened = t.runtime_type_predicate(&mystery);
    assert_eq!(widened.named_structs, FiniteSet::none());
    assert!(!widened.allow_other_structs);
    let mut every_non_struct = RuntimeTypePredicate::any();
    every_non_struct.named_structs = FiniteSet::none();
    every_non_struct.allow_other_structs = false;
    assert_eq!(widened, every_non_struct);
}

#[test]
fn runtime_type_predicate_preserves_typed_struct_exclusions_without_narrowing_generic_opaques() {
    let mut t = Types::new();
    let int = t.int();
    let foo = t.struct_map(&module_name("Pkg.Foo"), &[(MapKey::Atom("value".to_string()), int)]);
    let foo_envelope = t.runtime_type_test_envelope(foo);
    let any = t.any();
    let not_foo = t.difference(any, foo_envelope);
    assert_eq!(
        t.runtime_type_predicate(&not_foo).named_structs,
        FiniteSet::cofinite([module_name("Pkg.Foo")]),
        "a negative struct predicate must retain the exact typed schema exclusion"
    );
    assert_eq!(
        t.struct_modules([not_foo]),
        [module_name("Pkg.Foo")].into_iter().collect(),
        "schema extraction must retain the named exclusion as an exact dependency"
    );

    let generic_opaque_complement = t.intern(Descr {
        opaques: FiniteSet::cofinite([OpaqueTag::ProtocolDomain(module_name("known"))]),
        ..Descr::unbranded()
    });
    let generic = t.runtime_type_predicate(&generic_opaque_complement);
    let mut every_non_struct = RuntimeTypePredicate::any();
    every_non_struct.named_structs = FiniteSet::none();
    every_non_struct.allow_other_structs = false;
    assert_eq!(
        generic, every_non_struct,
        "a generic opaque widens every unrepresentable non-struct kind without overriding typed struct identity"
    );
}

/// A closed struct holds its declared fields and `__struct__` and nothing
/// else: it is one of the maps the open struct of the same fields describes,
/// and no map that holds another key is one of it.
#[test]
fn a_closed_struct_holds_exactly_its_declared_fields() {
    let mut t = Types::new();
    let int = t.int();
    let any = t.any();
    let pt = module_name("Pkg.Pt");
    let fields = [(MapKey::Atom("x".to_string()), int)];
    let closed = t.closed_struct_map(&pt, &fields);
    let open = t.struct_map(&pt, &fields);
    assert!(t.is_subtype(&closed, &open), "a closed %Pt{{}} is a %Pt{{}}");
    assert!(!t.is_subtype(&open, &closed), "an open %Pt{{}} may hold another key");
    let holds_z = t.map(&[(MapKey::Atom("z".to_string()), any)]);
    assert!(t.is_disjoint(&closed, &holds_z), "a closed %Pt{{}} never holds :z");
    assert!(!t.is_disjoint(&open, &holds_z), "an open %Pt{{}} may hold :z");
    assert_eq!(
        t.struct_modules([closed]),
        [pt].into_iter().collect(),
        "a closed struct still names its module"
    );
}

/// A struct is a map whose `__struct__` field is its module's atom, so two
/// structs differ exactly when those atoms do.
#[test]
fn a_structs_identity_is_the_atom_under_its_struct_key() {
    let mut t = Types::new();
    let left_name = module_name("Pkg.Left");
    let right_name = module_name("Pkg.Right");
    let left = t.struct_map(&left_name, &[]);
    let right = t.struct_map(&right_name, &[]);
    assert!(t.is_disjoint(&left, &right), "no map names two modules");
    let union = t.union(left, right);
    assert_eq!(
        t.struct_modules([union]),
        [left_name.clone(), right_name.clone()].into_iter().collect(),
        "a union names both of its structs"
    );
    let difference = t.difference(left, right);
    assert!(t.is_equivalent(&difference, &left));
    assert!(
        !t.runtime_type_predicate(&left)
            .overlaps(&t.runtime_type_predicate(&right))
    );
    assert_eq!(
        t.runtime_type_predicate(&left).named_structs,
        FiniteSet::lit(left_name.clone())
    );

    let module_atom = t.atom_lit(&left_name.atom_name());
    let spelled = t.map(&[(MapKey::Atom("__struct__".to_string()), module_atom)]);
    assert_eq!(
        spelled, left,
        "a map written with the module under `__struct__` is the struct's own type"
    );
    let segmented = t.struct_map(&ModuleName::from_segments(vec!["Pkg".into(), "Left".into()]), &[]);
    assert_eq!(
        segmented, left,
        "one atom names one struct, however the name was spelled"
    );
}

/// A field read needs no search when the type says which struct is in hand:
/// the struct's layout is then known where the read is compiled.
#[test]
fn a_type_names_its_one_struct_only_when_every_value_is_that_struct() {
    let mut t = Types::new();
    let key = |name: &str| MapKey::Atom(name.to_string());
    let point_name = ModuleName::from_segments(vec!["Point".into()]);
    let size_name = ModuleName::from_segments(vec!["Size".into()]);
    let point = Some(point_name.clone());
    let int = t.int();
    let float = t.float();
    let int_point = t.struct_map(&point_name, &[(key("x"), int)]);
    let float_point = t.struct_map(&point_name, &[(key("x"), float)]);
    let a_size = t.struct_map(&size_name, &[(key("w"), int)]);

    assert_eq!(t.sole_struct(&int_point), point);
    let either_point = t.union(int_point, float_point);
    assert_eq!(
        t.sole_struct(&either_point),
        point,
        "two field typings of one struct share its layout"
    );
    let narrowed = t.difference(either_point, float_point);
    assert_eq!(t.sole_struct(&narrowed), point, "a narrowed Point is still a Point");

    let two_structs = t.union(int_point, a_size);
    assert_eq!(t.sole_struct(&two_structs), None, "either struct may be in hand");
    let or_int = t.union(int_point, int);
    assert_eq!(t.sole_struct(&or_int), None, "an integer is not a struct");
    let plain = t.map(&[(key("x"), int)]);
    assert_eq!(t.sole_struct(&plain), None, "a plain map has no struct");
    let or_plain = t.union(int_point, plain);
    assert_eq!(t.sole_struct(&or_plain), None, "a plain map may be in hand");
    let any = t.any();
    assert_eq!(t.sole_struct(&any), None);
    let none = t.none();
    assert_eq!(t.sole_struct(&none), None, "no value is in hand at all");
}

#[test]
fn the_maps_naming_a_module_are_its_structs_whatever_fields_they_hold() {
    let mut t = Types::new();
    let key = |name: &str| MapKey::Atom(name.to_string());
    let point = ModuleName::from_segments(vec!["Point".into()]);
    let size = ModuleName::from_segments(vec!["Size".into()]);
    let int = t.int();
    let a_point = t.struct_map(&point, &[(key("x"), int)]);
    let a_size = t.struct_map(&size, &[(key("w"), int)]);
    let either = t.union(a_point, a_size);
    let point_atom = t.atom_lit(&point.atom_name());
    let points = t.maps_naming(point_atom);

    let own = t.intersect(either, points);
    assert!(
        t.is_equivalent(&own, &a_point),
        "of Point | Size, only the Point names Point"
    );
    let other = t.intersect(a_size, points);
    assert!(t.is_empty(&other), "a Size never names Point");
    let plain = t.map(&[(key("x"), int)]);
    let plain_point = t.intersect(plain, points);
    assert!(
        !t.is_empty(&plain_point),
        "a map that writes the key by hand names the module too"
    );
}

#[test]
fn listed_structs_names_each_struct_a_type_can_be() {
    let mut t = Types::new();
    let key = |name: &str| MapKey::Atom(name.to_string());
    let point = ModuleName::from_segments(vec!["Point".into()]);
    let size = ModuleName::from_segments(vec!["Size".into()]);
    let int = t.int();
    let float = t.float();
    let int_point = t.struct_map(&point, &[(key("x"), int)]);
    let float_point = t.struct_map(&point, &[(key("x"), float)]);
    let a_size = t.struct_map(&size, &[(key("w"), int)]);

    let points = t.union(int_point, float_point);
    assert_eq!(
        t.listed_structs(&points),
        Some(vec![point.clone()]),
        "two field typings of one struct list it once"
    );
    let either = t.union(points, a_size);
    assert_eq!(t.listed_structs(&either), Some(vec![point, size]));

    let or_int = t.union(either, int);
    assert_eq!(t.listed_structs(&or_int), None, "an integer names no struct");
    let plain = t.map(&[(key("x"), int)]);
    let or_plain = t.union(either, plain);
    assert_eq!(t.listed_structs(&or_plain), None, "a plain map names no struct");
    let any = t.any();
    assert_eq!(t.listed_structs(&any), None);
    let none = t.none();
    assert_eq!(t.listed_structs(&none), Some(Vec::new()), "no value lists no struct");
}

#[test]
fn replacing_the_module_of_a_struct_names_the_new_module() {
    let mut t = Types::new();
    let key = |name: &str| MapKey::Atom(name.to_string());
    let point = ModuleName::from_segments(vec!["Point".into()]);
    let size = ModuleName::from_segments(vec!["Size".into()]);
    let int = t.int();
    let a_point = t.struct_map(&point, &[(key("x"), int)]);

    let moved = t.refine_map_field(&a_point, &key("x"), &int);
    assert_eq!(t.sole_struct(&moved), Some(point), "replacing a field keeps the struct");

    let other = t.atom_lit(&size.atom_name());
    let renamed = t.refine_map_field(&a_point, &key("__struct__"), &other);
    assert_eq!(
        t.sole_struct(&renamed),
        Some(size),
        "a map names whichever module its `__struct__` field holds"
    );
    assert_eq!(
        t.value_at(&renamed, &KeyAt::Exact(key("x"))),
        int,
        "and keeps its fields"
    );

    let atom = t.atom();
    let unnamed = t.refine_map_field(&a_point, &key("__struct__"), &atom);
    assert_eq!(
        t.sole_struct(&unnamed),
        None,
        "a map whose module could be any atom names no one struct"
    );
}

#[test]
fn nominal_protocol_targets_keep_typed_identity_through_the_opaque_algebra() {
    let mut t = Types::new();
    let left_name = ModuleName::from_segments(vec!["A.B".into()]);
    let right_name = ModuleName::from_segments(vec!["A".into(), "B".into()]);
    assert_eq!(left_name.dotted(), right_name.dotted());
    let left = t.nominal_protocol_target(left_name.clone());
    let right = t.nominal_protocol_target(right_name.clone());
    let ordinary = t.protocol_domain_of(ModuleName::from_segments(vec!["protocol-target(A.B)".into()]));
    assert!(t.is_disjoint(&left, &right));
    assert!(
        t.is_disjoint(&left, &ordinary),
        "an ordinary opaque axis tag cannot manufacture a protocol target"
    );
    let union = t.union(left, right);
    let remaining = t.difference(union, right);
    assert!(t.is_equivalent(&remaining, &left));
    assert_eq!(
        t.runtime_type_predicate(&union).named_structs,
        FiniteSet::finite([left_name, right_name])
    );
    assert!(
        !t.runtime_type_predicate(&left).maps,
        "nominal targets remain in the opaque axis"
    );
}

/// A protocol asks which module a map names. A struct names its own, a
/// map literal names none, and a value known only to be a map may name any.
#[test]
fn a_runtime_test_tells_a_struct_from_a_map_naming_no_module() {
    let mut t = Types::new();
    let int = t.int();
    let range_value = t.struct_map(
        &module_name("Range"),
        &[
            (MapKey::Atom("first".to_string()), int),
            (MapKey::Atom("last".to_string()), int),
            (MapKey::Atom("step".to_string()), int),
        ],
    );
    let range_predicate = t.runtime_type_predicate(&range_value);
    assert_eq!(range_predicate.named_structs, FiniteSet::lit(module_name("Range")));
    assert!(!range_predicate.maps, "a Range is not a map naming no module");

    let plain_map = t.plain_map();
    let plain_predicate = t.runtime_type_predicate(&plain_map);
    assert!(plain_predicate.maps);
    assert_eq!(plain_predicate.named_structs, FiniteSet::none());
    assert!(
        !range_predicate.overlaps(&plain_predicate),
        "the Map implementation is not chosen for a Range"
    );

    let map_top = t.map_top();
    let every_map = t.runtime_type_predicate(&map_top);
    assert!(every_map.maps);
    assert_eq!(every_map.named_structs, FiniteSet::any());
    assert!(range_predicate.overlaps(&every_map), "a Range is a map");
}

#[test]
fn a_struct_is_a_map_and_a_map_literal_is_not_a_struct() {
    let mut t = Types::new();
    let int = t.int();
    let key = MapKey::Atom("value".to_string());
    let foo = t.struct_map(&module_name("Pkg.Foo"), &[(key.clone(), int)]);
    let literal = t.map_literal(&[(key.clone(), int)]);
    let has_value = t.map(&[(key.clone(), int)]);
    let map_top = t.map_top();
    let plain_map = t.plain_map();

    assert!(t.is_subtype(&foo, &has_value), "a Foo is a map with a `value`");
    assert!(t.is_subtype(&foo, &map_top), "and a map");
    assert!(t.is_subtype(&literal, &has_value));
    assert!(t.is_subtype(&literal, &plain_map), "a literal names no module");
    assert!(t.is_disjoint(&foo, &literal), "so no value is both");
    assert!(t.is_disjoint(&foo, &plain_map));

    let joined = t.union(foo, literal);
    let without_literal = t.difference(joined, literal);
    assert!(t.is_equivalent(&without_literal, &foo));
    assert_eq!(t.value_at(&foo, &KeyAt::Exact(key)), int);

    let extra = MapKey::Atom("extra".to_string());
    let refined = t.refine_map_field(&foo, &extra, &int);
    assert_eq!(t.value_at(&refined, &KeyAt::Exact(extra.clone())), int);
    assert_eq!(
        t.struct_modules([refined]),
        [module_name("Pkg.Foo")].into_iter().collect(),
        "a struct given another field is still that struct"
    );
    assert_eq!(t.max_tuple_arity(&foo), 0, "a struct is no tuple");

    let grown = t.refine_map_field(&literal, &extra, &int);
    assert!(
        t.is_subtype(&grown, &plain_map),
        "a literal given a field names no module"
    );
    let module = t.atom_lit(&module_name("Pkg.Foo").atom_name());
    let named = t.refine_map_field(&literal, &MapKey::Atom("__struct__".to_string()), &module);
    assert_eq!(
        t.sole_struct(&named),
        Some(module_name("Pkg.Foo")),
        "a literal given a module names it"
    );
}

/// `A ∧ ¬N = A` when no value of `A` is in `N`, and a negative another one
/// already covers is dropped: an open map known to be no struct excludes every
/// struct, so taking a `Range` away from it removes nothing, and the result is
/// that map's own id rather than a second spelling of it.
#[test]
fn a_map_difference_whose_operands_are_disjoint_is_its_left_operand() {
    let mut t = Types::new();
    let int = t.int();
    let a = t.atom_lit("a");
    let exact = t.map(&[(MapKey::Int(1), a)]);
    let plain_map = t.plain_map();
    let plain = t.intersect(exact, plain_map);
    let range = t.struct_map(
        &module_name("Range"),
        &[
            (MapKey::Atom("first".to_string()), int),
            (MapKey::Atom("last".to_string()), int),
            (MapKey::Atom("step".to_string()), int),
        ],
    );
    assert!(
        t.is_disjoint(&plain, &range),
        "every Range names a module and no plain map does"
    );

    let without_range = t.difference(plain, range);

    assert!(
        t.is_subtype(&plain, &without_range),
        "the plain map's own values are all still there"
    );
    assert_eq!(
        t.display(&without_range),
        t.display(&plain),
        "nothing subtracted is written"
    );
    assert_eq!(without_range, plain, "one type, one id");
}

/// The same rule on tuples, and through a negative another negative already
/// covers: `{int, int}` holds no pair of atoms, and every tuple outside
/// `{atom, any}` is outside `{:a, int}` too.
#[test]
fn a_negative_its_clause_is_already_disjoint_from_is_dropped_on_the_tuple_axis() {
    let mut t = Types::new();
    let (int, atom, any) = (t.int(), t.atom(), t.any());
    let a = t.atom_lit("a");

    let int_pair = t.tuple(&[int, int]);
    let atom_pair = t.tuple(&[atom, atom]);
    assert_eq!(
        t.difference(int_pair, atom_pair),
        int_pair,
        "no pair of ints is a pair of atoms"
    );

    let any_pair = t.tuple(&[any, any]);
    let atom_first = t.tuple(&[atom, any]);
    let not_atom_first = t.difference(any_pair, atom_first);
    let a_then_int = t.tuple(&[a, int]);
    assert_eq!(
        t.difference(not_atom_first, a_then_int),
        not_atom_first,
        "a pair whose first is no atom never starts with :a"
    );
}

/// Within maps whose `k` is an int or an atom, `%{k: int}` and `%{k: int |
/// float}` take the same maps away, so each makes the other idle. Which one
/// stays is a function of the clause, not of the order they were subtracted
/// in.
#[test]
fn of_two_negatives_that_take_the_same_away_one_stays_whatever_the_order() {
    let mut t = Types::new();
    let (int, atom, float) = (t.int(), t.atom(), t.float());
    let k = MapKey::Atom("k".to_string());
    let int_or_atom = t.union(int, atom);
    let int_or_float = t.union(int, float);
    let either = t.map(&[(k.clone(), int_or_atom)]);
    let int_at_k = t.map(&[(k.clone(), int)]);
    let number_at_k = t.map(&[(k.clone(), int_or_float)]);

    let int_first = t.difference(either, int_at_k);
    let int_first = t.difference(int_first, number_at_k);
    let number_first = t.difference(either, number_at_k);
    let number_first = t.difference(number_first, int_at_k);

    let atom_at_k = t.map(&[(k, atom)]);
    assert!(t.is_equivalent(&int_first, &atom_at_k), "{}", t.display(&int_first));
    assert_eq!(
        int_first,
        number_first,
        "two orders, one survivor: {} | {}",
        t.display(&int_first),
        t.display(&number_first)
    );
}

/// A variable is read as disjoint from every other value only until it is
/// substituted, so a negative is idle only in a clause that names none:
/// `{α, int} \ {int, int}` is empty once `α` is `int`, not `{int, int}`.
#[test]
fn a_clause_that_names_a_variable_keeps_its_negatives() {
    let mut t = Types::new();
    let int = t.int();
    let alpha = t.type_var(TypeVarId(0));
    let open_pair = t.tuple(&[alpha, int]);
    let int_pair = t.tuple(&[int, int]);
    let without_int_pairs = t.difference(open_pair, int_pair);

    let alpha_is_int = Sigma::from_iter([(TypeVarId(0), int)]);
    let instantiated = t.instantiate(&without_int_pairs, &alpha_is_int);
    assert!(
        t.is_empty(&instantiated),
        "a pair of ints less every pair of ints is nothing: {}",
        t.display(&instantiated)
    );
}

/// A clause rid of a negative that took nothing away is a plain rectangle, and
/// the tuple axis carves plain rectangles into one form: so the union below is
/// the one pair it denotes, whichever way it was reached.
#[test]
fn a_clause_rid_of_an_idle_negative_is_carved_with_its_siblings() {
    let mut t = Types::new();
    let (int, atom) = (t.int(), t.atom());
    let int_pair = t.tuple(&[int, int]);
    let atom_pair = t.tuple(&[atom, atom]);
    let int_then_atom = t.tuple(&[int, atom]);
    let written_with_idle_negative = t.difference(int_pair, atom_pair);
    let joined = t.union(written_with_idle_negative, int_then_atom);

    let int_or_atom = t.union(int, atom);
    let carved = t.tuple(&[int, int_or_atom]);
    assert!(t.is_equivalent(&joined, &carved));
    assert_eq!(joined, carved, "one union of pairs, one carving, one id");
}

/// A negative that the union's other clauses give back takes nothing from the
/// union, so the union is the clause without it: `{:l, int} ∨ ({any, any} \
/// {:l, int} \ {:l, :inf})` is `{any, any} \ {:l, :inf}`, one set, one id.
#[test]
fn a_negative_the_siblings_give_back_is_dropped_from_the_union() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let (limit, infinity) = (t.atom_lit("limit"), t.atom_lit("infinity"));
    let pair = t.tuple(&[any, any]);
    let limit_int = t.tuple(&[limit, int]);
    let limit_infinity = t.tuple(&[limit, infinity]);
    let without_infinity = t.difference(pair, limit_infinity);
    let without_both = t.difference(without_infinity, limit_int);
    let given_back = t.union(limit_int, without_both);

    assert!(t.is_equivalent(&given_back, &without_infinity));
    assert_eq!(
        given_back,
        without_infinity,
        "one set, one id: {} vs {}",
        t.display(&given_back),
        t.display(&without_infinity)
    );
}

/// A subtracted shape that allows every value at a key, present or absent,
/// says nothing about that key, however "every value" is written: a function
/// type beside everything it is not is every value under a second identity.
/// Giving the key a value must keep such a shape subtracted.
#[test]
fn giving_a_key_a_value_keeps_a_subtracted_shape_that_allows_every_value_there_however_written() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let (a, b) = (t.atom_lit("a"), t.atom_lit("b"));
    let a_or_b = t.union(a, b);
    let int_to_int = t.arrow(&[int], int);
    let everything_else = t.difference(any, int_to_int);
    let every_value_rewritten = t.union(int_to_int, everything_else);
    assert!(t.is_subtype(&any, &every_value_rewritten), "it is every value");

    let (k, j) = (MapKey::Atom("k".to_string()), MapKey::Atom("j".to_string()));
    let entry = |key: &MapKey, optional, value| MapTypeEntry {
        key: MapTypeKey::Literal(key.clone()),
        optional,
        value,
    };
    let line = t.map_literal_of_entries(&[entry(&k, true, any), entry(&j, false, a_or_b)]);
    for every_value in [any, every_value_rewritten] {
        let j_holds_a = t.map_literal_of_entries(&[entry(&k, true, every_value), entry(&j, false, a)]);
        let j_holds_b = t.difference(line, j_holds_a);
        let with_k = t.refine_map_field(&j_holds_b, &k, &int);
        assert_eq!(t.value_at(&with_k, &KeyAt::Exact(k.clone())), int);
        assert_eq!(
            t.value_at(&with_k, &KeyAt::Exact(j.clone())),
            b,
            "the maps whose j holds a stay subtracted"
        );
    }
}

#[test]
fn semantic_struct_envelopes_keep_projectable_fields_and_predicate_envelopes_keep_only_identity() {
    let mut t = Types::new();
    let key = MapKey::Atom("value".to_string());
    let hit = t.atom_lit("hit");
    let var = t.type_var(TypeVarId(555));
    let fields = t.tuple(&[hit, var]);
    let record = t.struct_map(&module_name("Pkg.Box"), &[(key.clone(), fields)]);
    let nested = t.tuple(&[record]);
    let semantic = t.runtime_envelope(nested);
    let semantic_record = t.tuple_field_type(&semantic, 0);
    let semantic_fields = t.value_at(&semantic_record, &KeyAt::Exact(key.clone()));
    assert_eq!(t.tuple_field_type(&semantic_fields, 0), hit);
    let any = t.any();
    assert_eq!(
        t.tuple_field_type(&semantic_fields, 1),
        any,
        "unknown field evidence widens at its own position, without erasing concrete sibling fields"
    );
    let predicate = t.runtime_type_test_envelope(nested);
    let predicate_record = t.tuple_field_type(&predicate, 0);
    assert_eq!(t.value_at(&predicate_record, &KeyAt::Exact(key.clone())), any);
    assert_eq!(
        t.runtime_type_predicate(&semantic),
        t.runtime_type_predicate(&predicate),
        "retaining semantic projection evidence does not teach the runtime type predicate a field test"
    );
    let raw_not_record = t.difference(any, record);
    let negative_semantic = t.runtime_envelope(raw_not_record);
    assert!(
        t.is_subtype(&raw_not_record, &negative_semantic),
        "unresolved negative field evidence must not exclude additional values"
    );
    let concrete = t.struct_map(&module_name("Pkg.Box"), &[(key, hit)]);
    let not_concrete = t.difference(any, concrete);
    let semantic_not_concrete = t.runtime_envelope(not_concrete);
    assert!(t.is_equivalent(&not_concrete, &semantic_not_concrete));
    let negative_predicate = t.runtime_type_test_envelope(raw_not_record);
    assert!(
        t.is_subtype(&raw_not_record, &negative_predicate),
        "a field-blind predicate must retain the untestable residue of a shaped negative struct"
    );
}

#[test]
fn substitution_descends_only_through_equal_record_tags() {
    let mut t = Types::new();
    let key = MapKey::Atom("value".to_string());
    let alpha = t.type_var(TypeVarId(0));
    let int = t.int();
    let foo_pattern = t.struct_map(&module_name("Pkg.Foo"), &[(key.clone(), alpha)]);
    let foo_witness = t.struct_map(&module_name("Pkg.Foo"), &[(key.clone(), int)]);
    let other_witness = t.struct_map(&module_name("Pkg.Bar"), &[(key, int)]);

    let mut sigma = Sigma::default();
    t.collect_instantiation_subst(&foo_pattern, &foo_witness, &mut sigma);
    assert_eq!(sigma.get(&TypeVarId(0)), Some(&int));
    let instantiated = t.instantiate(&foo_pattern, &sigma);
    assert!(t.is_equivalent(&instantiated, &foo_witness));

    let mut mismatched = Sigma::default();
    t.collect_instantiation_subst(&foo_pattern, &other_witness, &mut mismatched);
    assert!(
        mismatched.is_empty(),
        "different nominal records cannot bind each other's fields"
    );
}

/// A clause pins SEVERAL closure literals only when they name several BRANDS:
/// two literals that can name one value merge into one, intersecting their
/// captures. A value carries exactly one code brand, so the surviving clause
/// denotes nothing and interns as the bottom.
#[test]
fn a_clause_pinning_two_closure_brands_is_the_bottom() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let none = t.none();
    let over_int = t.closure_lit(ClosureTarget(66), vec![int], 1);
    let over_float = t.closure_lit(ClosureTarget(68), vec![float], 1);
    assert_eq!(
        t.intersect(over_int, over_float),
        none,
        "no value is both closure 66 and closure 68"
    );

    let any = t.any();
    let wider = t.closure_lit(ClosureTarget(66), vec![any], 1);
    let merged = t.intersect(over_int, wider);
    let clauses = t.descr(&merged).funcs.clone();
    assert_eq!(clauses.len(), 1);
    assert_eq!(
        clauses[0].pos.iter().filter(|sig| sig.lit.is_some()).count(),
        1,
        "one brand, one literal, whatever the two capture layouts said"
    );
    assert!(
        t.runtime_type_predicate(&merged).callables.is_exact(),
        "the runtime predicate receives only the surviving one-literal clause; a target-only fallback would describe an uninterned state"
    );
}

/// The predicate projection and the envelope are two roads to the same axis --
/// the plan path goes through the envelope first and projects the result -- so
/// they must decide a clause the same way or a value fails to match its own
/// arm. `runtime_type_predicate_callables` is the one place that decides;
/// `callable_identity_clauses` keeps the clause shape it decides on.
#[test]
fn the_envelope_and_the_predicate_agree_on_a_callable_clause() {
    let mut t = Types::new();
    let int = t.int();
    let surface = t.arrow(&[int], int);
    let literal = t.closure_lit(ClosureTarget(66), vec![int], 1);
    let both = t.intersect(literal, surface);

    let direct = t.runtime_type_predicate(&both).callables;
    let enveloped = t.runtime_type_test_envelope(both);
    let through_envelope = t.runtime_type_predicate(&enveloped).callables;
    assert_eq!(
        direct, through_envelope,
        "projecting a clause and projecting its envelope must reach the same callable axis",
    );
    assert_eq!(
        t.runtime_type_question(both),
        t.runtime_type_predicate(&enveloped),
        "a question asked once asks what the plan's test asks",
    );
}

/// Taking one function away from another leaves the first, and its test still
/// names it. Taking one away from every function names none.
#[test]
fn a_closure_less_another_is_still_that_closure() {
    let mut t = Types::new();
    let (f, g) = (
        t.closure_lit(ClosureTarget(1), Vec::new(), 1),
        t.closure_lit(ClosureTarget(2), Vec::new(), 1),
    );
    let either = t.union(f, g);
    let left = t.difference(either, g);
    let asked = |t: &mut Types, ty: Ty| {
        let observable = t.runtime_type_test_envelope(ty);
        t.runtime_type_predicate(&observable)
    };
    assert_eq!(asked(&mut t, left), asked(&mut t, f));
    let any = t.any();
    let open = t.difference(any, g);
    assert!(asked(&mut t, open).overlaps(&asked(&mut t, g)));
}

/// A construction is a function at one capture layout, and a capture's literal
/// is not part of a layout: one function closed over `:false` and over `:true`
/// is one construction, at any depth of nesting. A different function, or a
/// capture of another type, is another one.
#[test]
fn the_envelope_keeps_a_closures_construction_and_drops_its_capture_literals() {
    let mut t = Types::new();
    let (off, on) = (t.atom_lit("false"), t.atom_lit("true"));
    let float = t.float();
    let over = |t: &mut Types, target: u32, capture: Ty| t.closure_lit(ClosureTarget(target), vec![capture], 1);
    let envelope = |t: &mut Types, ty: Ty| t.runtime_type_test_envelope(ty);

    let (over_off, over_on) = (over(&mut t, 7, off), over(&mut t, 7, on));
    assert_eq!(
        envelope(&mut t, over_off),
        envelope(&mut t, over_on),
        "one function closed over :false and over :true is one construction"
    );

    let (wraps_off, wraps_on) = (over(&mut t, 9, over_off), over(&mut t, 9, over_on));
    assert_eq!(
        envelope(&mut t, wraps_off),
        envelope(&mut t, wraps_on),
        "the literal is dropped from a closure held in a capture as well"
    );

    let other_function = over(&mut t, 8, off);
    assert_ne!(
        envelope(&mut t, over_off),
        envelope(&mut t, other_function),
        "two functions are two constructions"
    );
    let over_float = over(&mut t, 7, float);
    assert_ne!(
        envelope(&mut t, over_off),
        envelope(&mut t, over_float),
        "an atom capture and a float capture are two capture layouts"
    );
}

/// fz-kdt.127 -- WHY the erased forwarder key and the construction axis
/// compose, stated from the side that actually decides it: the KEYING rule.
///
/// `activation_key_arrow` anonymises only the slots the
/// dispatch mask marks `Ignore` -- the ones no runtime test reads. A slot the
/// body dispatches on keeps its brand, so it stays shapeable and a test can
/// still name the construction, while the anonymous literal the erasure mints
/// lives only in the activation KEY, which no test is ever asked of. Nothing
/// in the projection has to arrange this; if it ever stops holding, the
/// `debug_assert!` in `callable_identity_literal` is what fires.
#[test]
fn the_forwarder_erasure_anonymises_only_the_slots_no_test_reads() {
    let mut t = Types::new();
    let int = t.int();
    let surface = t.arrow(&[int], int);
    let branded = t.closure_lit(ClosureTarget(3), vec![int], 1);
    let branded = t.intersect(branded, surface);
    let arrow = t.arrow(&[branded, branded], int);

    let erased = erase_closures(&mut t, arrow, &[DispatchDemand::Ignore, DispatchDemand::Whole]);
    let own_param = t.type_var(closure_var_id(ClosureTarget(3), 0));
    let own_view = t.arrow(&[own_param], int);
    let own_surface = t.closure_lit(ClosureTarget(3), vec![int], 1);
    let own_surface = t.intersect(own_surface, own_view);
    let params = t.arrow_params(&erased);
    assert_eq!(params.len(), 2);
    assert_ne!(
        params[0], branded,
        "the ignored slot is freight: the erasure takes its brand"
    );
    assert!(
        t.display(&params[0]).contains("#?"),
        "and what it leaves there is the ANONYMOUS literal, got {}",
        t.display(&params[0])
    );
    assert_eq!(
        params[1], own_surface,
        "a slot the body dispatches on keeps its brand, read at the lambda's own parameter variable -- \
         that is why an anonymous literal never reaches a runtime test"
    );

    let capturing = CallableShape {
        target: ClosureTarget(3),
        captures: vec![t.runtime_type_predicate(&int)],
    };
    assert_eq!(
        t.runtime_type_predicate(&params[1]).callables.listing(&capturing),
        Listing::Listed,
        "and the dispatch slot still names its construction",
    );
}

/// fz-kdt.127 -- a closure holds exactly one value per capture slot, so a
/// literal whose capture TYPE is empty denotes nothing at all.
///
/// The anonymous literal is one way to build one: it is every brand at once,
/// so it merges with a branded literal instead of staying distinct from it,
/// and the merged literal's capture is the two captures' intersection. Two
/// literals of the SAME brand at different capture types are the other way,
/// and that hole predates the anonymous literal. One law in
/// `func_clause_empty` closes both.
#[test]
fn a_closure_literal_with_an_empty_capture_is_empty() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let surface = t.arrow(&[int], int);
    let branded_int = t.closure_lit(ClosureTarget(3), vec![int], 1);
    let branded_int = t.intersect(branded_int, surface);
    let branded_float = t.closure_lit(ClosureTarget(4), vec![float], 1);
    let branded_float = t.intersect(branded_float, surface);
    let anon_int = t.erase_closure_identity(&branded_int);

    let meets_its_own_brand = t.intersect(anon_int, branded_int);
    assert_eq!(
        meets_its_own_brand, branded_int,
        "an anonymous literal is every brand at once, so meeting one leaves that one",
    );

    let meets_another_brand = t.intersect(anon_int, branded_float);
    assert!(
        t.is_empty(&meets_another_brand),
        "a closure over an int and a closure over a float are not one value: {}",
        t.display(&meets_another_brand)
    );

    let branded_int_at_float = t.closure_lit(ClosureTarget(3), vec![float], 1);
    let branded_int_at_float = t.intersect(branded_int_at_float, surface);
    let one_brand_two_captures = t.intersect(branded_int, branded_int_at_float);
    assert!(
        t.is_empty(&one_brand_two_captures),
        "and the same holds for ONE brand at two capture types -- the hole the anonymous \
         literal widened was already there: {}",
        t.display(&one_brand_two_captures)
    );
}

#[test]
fn symmetric_comparisons_share_one_cache_entry() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();

    let before = t.comparison_cache_stats();
    assert!(t.is_disjoint(&int, &atom));
    let after_first = t.comparison_cache_stats();
    assert_eq!(after_first.misses, before.misses + 1);

    assert!(t.is_disjoint(&atom, &int));
    let after_second = t.comparison_cache_stats();
    assert_eq!(
        after_second.misses, after_first.misses,
        "the reversed disjointness query should reuse the symmetric comparison"
    );
    assert_eq!(after_second.hits, after_first.hits + 1);
}

#[test]
fn value_disjointness_reuses_the_symmetric_operand_pair() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();

    let before = t.comparison_cache_stats();
    assert!(t.is_value_disjoint(&int, &atom));
    let after_first = t.comparison_cache_stats();
    assert_eq!(after_first.misses, before.misses + 1);

    assert!(t.is_value_disjoint(&atom, &int));
    let after_reverse = t.comparison_cache_stats();
    assert_eq!(after_reverse.misses, after_first.misses);
    assert_eq!(after_reverse.hits, after_first.hits + 1);
}

/// A type variable says nothing about the value that arrives in its place:
/// code compiled for `a` runs with an integer, an atom or a list there. So no
/// type is value-disjoint from one, and a match against a literal in such
/// code is decided when it runs.
#[test]
fn a_type_variable_shares_values_with_every_inhabited_type() {
    let mut t = Types::new();
    let var = t.type_var(TypeVarId(0));
    let other_var = t.type_var(TypeVarId(1));
    let int = t.int();
    let three = t.atom_lit("three");
    let none = t.none();

    assert!(!t.is_value_disjoint(&var, &int));
    assert!(!t.is_value_disjoint(&three, &var));
    assert!(!t.is_value_disjoint(&var, &other_var));
    let var_or_int = t.union(var, int);
    assert!(!t.is_value_disjoint(&var_or_int, &three));
    assert!(
        t.is_value_disjoint(&var, &none),
        "nothing shares a value with the empty type"
    );
}

#[test]
fn nested_runtime_values_do_not_carry_typing_metadata() {
    let mut t = Types::new();
    let int = t.int();
    let float = t.float();
    let binary = t.str_t();
    let left_brand = t.mint_brand(int, "left");
    let right_brand = t.mint_brand(int, "right");
    let text_brand = t.mint_brand(binary, "text");
    let var = t.type_var(TypeVarId(0));
    let opaque = t.c_pointer();
    let pid = t.pid();
    let reference = t.reference();
    let empty = t.empty_list();
    let left_tag = t.atom_lit("left");
    let right_tag = t.atom_lit("right");
    let tagged_left = t.tuple(&[left_tag, left_brand]);
    let tagged_right = t.tuple(&[right_tag, right_brand]);
    let pid_pair = t.tuple(&[pid]);
    let reference_pair = t.tuple(&[reference]);
    assert!(t.is_value_disjoint(&tagged_left, &tagged_right), "the tags differ");
    assert!(
        t.is_value_disjoint(&pid_pair, &reference_pair),
        "pids and references retain their kinds"
    );

    type Nest = fn(&mut Types, Ty, Ty) -> Ty;
    let nests: [(&str, Nest); 3] = [
        ("tuple", |types: &mut Types, ty, _| types.tuple(&[ty])),
        ("list", |types: &mut Types, ty, empty| types.cons_cell(ty, empty)),
        ("map", |types: &mut Types, ty, _| {
            types.map_literal(&[(MapKey::Atom("value".into()), ty)])
        }),
    ];
    for (name, nest) in nests {
        let plain = nest(&mut t, int, empty);
        let other = nest(&mut t, float, empty);
        assert!(
            t.is_value_disjoint(&plain, &other),
            "{name}: integers and floats differ"
        );
        let branded_int = nest(&mut t, left_brand, empty);
        let branded_text = nest(&mut t, text_brand, empty);
        assert!(
            t.is_value_disjoint(&branded_int, &branded_text),
            "{name}: erasing the brands keeps integer and binary disjoint"
        );
        let wrapped_int = nest(&mut t, branded_int, empty);
        let wrapped_text = nest(&mut t, branded_text, empty);
        assert!(
            t.is_value_disjoint(&wrapped_int, &wrapped_text),
            "{name}: a second layer keeps the same runtime distinction"
        );

        for (left, right, witness) in [
            (left_brand, right_brand, "the integer 7 under two brands"),
            (var, int, "the integer 7 supplied for the variable"),
            (opaque, int, "the integer word holding a C pointer"),
        ] {
            let left = nest(&mut t, left, empty);
            let right = nest(&mut t, right, empty);
            assert!(t.is_disjoint(&left, &right), "{name}: the typing sets differ");
            assert!(!t.is_value_disjoint(&left, &right), "{name}: both admit {witness}");
            assert!(!t.is_value_disjoint(&right, &left), "{name}: overlap is symmetric");
        }
    }
}

#[test]
fn runtime_overlap_preserves_values_outside_a_typed_exclusion() {
    let mut t = Types::new();
    let int = t.int();
    let left_brand = t.mint_brand(int, "left");
    let right_brand = t.mint_brand(int, "right");
    let accepted = t.atom_lit("accepted");
    let excluded = t.atom_lit("excluded");
    let atom = t.atom();

    let left = t.tuple(&[left_brand, atom]);
    let excluded_within_left = t.tuple(&[left_brand, excluded]);
    let accepted_with_right_brand = t.tuple(&[right_brand, accepted]);
    let restricted_left = t.difference(left, excluded_within_left);
    assert!(t.is_disjoint(&restricted_left, &excluded_within_left));
    assert!(
        !t.is_value_disjoint(&restricted_left, &accepted_with_right_brand),
        "{{7, :accepted}} remains a witness after the typed exclusion"
    );
    let any_tuple = t.tuple_top();
    let excludes_brand = t.difference(any_tuple, excluded_within_left);
    let excluded_with_right_brand = t.tuple(&[right_brand, excluded]);
    assert!(
        !t.is_value_disjoint(&excludes_brand, &excluded_with_right_brand),
        "the exclusion names only the left brand, so the other brand can still supply the same tuple"
    );
    let plain_exclusion = t.tuple(&[int, excluded]);
    let excludes_value = t.difference(any_tuple, plain_exclusion);
    assert!(
        t.is_value_disjoint(&excludes_value, &plain_exclusion),
        "a structural exclusion still excludes the same runtime value"
    );
}

#[test]
fn callable_value_overlap_uses_arity_instead_of_type_promises() {
    let mut t = Types::new();
    let int = t.int();
    let left = t.mint_brand(int, "left");
    let right = t.mint_brand(int, "right");
    let left_contract = t.arrow(&[left], left);
    let right_contract = t.arrow(&[right], right);
    let binary_arity = t.arrow(&[left, right], int);
    let any_function = t.fun_top();
    let excludes_left_contract = t.difference(any_function, left_contract);
    let any = t.any();
    let none = t.none();
    let any_unary = t.arrow(&[none], any);
    let excludes_unary = t.difference(any_function, any_unary);
    assert!(
        !t.is_value_disjoint(&left_contract, &right_contract),
        "the same unary identity can carry either parameter and result contract"
    );
    assert!(
        !t.is_value_disjoint(&excludes_left_contract, &right_contract),
        "a negative type promise cannot exclude all values of an arity"
    );
    assert!(
        t.is_value_disjoint(&left_contract, &binary_arity),
        "the same function cannot have both arities"
    );
    assert!(
        t.is_value_disjoint(&excludes_unary, &right_contract),
        "a negative arity constraint excludes every function of that arity"
    );
}

/// A pid and a reference are runtime kinds of their own: no binary, number or
/// tuple is ever one of them. A C pointer travels as an integer, and a
/// protocol's domain stands for whatever value implements it, so each still
/// shares values with every inhabited type.
#[test]
fn a_pid_and_a_reference_share_values_only_with_their_own_kind() {
    let mut t = Types::new();
    let (pid, reference, c_pointer) = (t.pid(), t.reference(), t.c_pointer());
    let (binary, int, float) = (t.str_t(), t.int(), t.float());
    let pair = t.tuple(&[int, binary]);

    for other in [binary, int, float, pair, reference] {
        assert!(
            t.is_value_disjoint(&pid, &other),
            "a pid is never {}",
            t.display(&other)
        );
    }
    assert!(t.is_value_disjoint(&reference, &binary));
    assert!(!t.is_value_disjoint(&pid, &pid));
    let pid_or_binary = t.union(pid, binary);
    assert!(!t.is_value_disjoint(&pid_or_binary, &binary));

    assert!(
        !t.is_value_disjoint(&c_pointer, &int),
        "a C pointer travels as an integer"
    );
    let domain = t.protocol_domain_of(ModuleName::from_segments(vec!["Size".into()]));
    assert!(!t.is_value_disjoint(&domain, &binary));
    assert!(!t.is_value_disjoint(&domain, &pid));
}

#[test]
fn comparison_cache_keys_predicates_and_order_by_operation() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();

    let before = t.comparison_cache_stats();
    assert!(t.is_disjoint(&int, &atom));
    let after_predicate = t.comparison_cache_stats();
    assert_eq!(after_predicate.entries, before.entries + 1);

    let first_order = t.cmp_activation_ty(int, atom);
    let after_order = t.comparison_cache_stats();
    assert_eq!(
        after_order.entries,
        after_predicate.entries + 1,
        "the operation tag must give predicate and ordering results distinct slots in one cache",
    );
    assert_eq!(after_order.semantic_order_entries, before.semantic_order_entries + 1);

    assert_eq!(t.cmp_activation_ty(atom, int), first_order.reverse());
    let after_reverse = t.comparison_cache_stats();
    assert_eq!(after_reverse.entries, after_order.entries);
    assert_eq!(after_reverse.semantic_order_hits, after_order.semantic_order_hits + 1);
}

macro_rules! key_helper_conformance_tests {
    ($mod_name:ident, $ctor:expr) => {
        mod $mod_name {
            use super::*;

            #[test]
            fn key_var_count_counts_top_level_vars() {
                let mut t = $ctor;
                let alpha = t.type_var(TypeVarId(0));
                let beta = t.type_var(TypeVarId(1));
                let int_top = t.int();
                let mixed = t.union(int_top, beta);
                assert_eq!(t.key_var_count(&[alpha, mixed]), 2);
            }

            #[test]
            fn key_is_strictly_more_specific_recognizes_strict_subtype_keys() {
                let mut t = $ctor;
                let atom = t.atom();
                let atom_lit = t.atom_lit("ok");
                assert!(t.key_is_strictly_more_specific(slice::from_ref(&atom_lit), slice::from_ref(&atom)));
                assert!(!t.key_is_strictly_more_specific(slice::from_ref(&atom), slice::from_ref(&atom_lit)));
            }

            #[test]
            fn default_bool_lit_uses_reserved_atom_literals() {
                let mut t = $ctor;
                let true_lit = t.bool_lit(true);
                let false_lit = t.bool_lit(false);
                assert_eq!(t.as_atom_singleton(&true_lit).as_deref(), Some("true"));
                assert_eq!(t.as_atom_singleton(&false_lit).as_deref(), Some("false"));
            }

            #[test]
            fn default_cpointer_is_builtin_opaque() {
                let mut t = $ctor;
                let ptr = t.c_pointer();
                assert_eq!(
                    t.builtin_opaque_singleton(&ptr),
                    Some(crate::types::BuiltinOpaque::CPointer)
                );
                assert_eq!(t.opaque_singleton(&ptr), None);
            }

            #[test]
            fn default_is_equivalent_recognizes_mutual_subtypes() {
                let mut t = $ctor;
                let true_lit = t.bool_lit(true);
                let false_lit = t.bool_lit(false);
                let bool_union = t.union(true_lit, false_lit);
                let bool_t = t.bool();
                assert!(t.is_equivalent(&bool_union, &bool_t));
            }
        }
    };
}

macro_rules! seam_helper_conformance_tests {
    ($mod_name:ident, $ctor:expr) => {
        mod $mod_name {
            use super::*;

            #[test]
            fn list_element_type_projects_list_axis() {
                let mut t = $ctor;
                let elem = t.int();
                let list = t.list(elem.clone());
                let projected = t.list_element_type(&list);
                assert!(t.is_equivalent(&projected, &elem));
            }

            #[test]
            fn a_type_with_no_list_in_it_has_no_list_elements() {
                let mut t = $ctor;
                let int = t.int();
                let projected = t.list_element_type(&int);
                assert!(t.is_empty(&projected));
            }

            #[test]
            fn has_list_shape_says_whether_a_list_is_a_member() {
                let mut t = $ctor;
                let int = t.int();
                let list = t.list(int.clone());
                assert!(t.has_list_shape(&list));
                assert!(!t.has_list_shape(&int));
            }

            #[test]
            fn list_element_type_projects_empty_list_as_none() {
                let mut t = $ctor;
                let empty = t.empty_list();
                let projected = t.list_element_type(&empty);
                assert!(t.is_empty(&projected));
            }

            #[test]
            fn list_element_type_of_an_unconstrained_list_is_any() {
                // `any`'s list fragment is the unconstrained conjunction: a
                // value flowing here may be ANY cons cell, so its head is
                // `any` — never the empty type. Conflating "unconstrained"
                // with "exact empty list" manufactured `none` heads under a
                // root's earned-any inputs and dead-dropped live calls.
                let mut t = $ctor;
                let any = t.any();
                let projected = t.list_element_type(&any);
                assert!(t.is_equivalent(&projected, &any));
            }

            #[test]
            fn a_type_with_no_tuple_in_it_has_no_tuple_fields() {
                let mut t = $ctor;
                let int = t.int();
                let comps = t.tuple_projections(&int, 2);
                assert_eq!(comps.len(), 2);
                assert!(comps.iter().all(|ty| t.is_empty(ty)));
            }

            #[test]
            fn a_binary_or_a_pid_travels_as_a_word_and_a_reference_as_a_stored_pair() {
                use crate::types::ValueLane;
                let mut t = $ctor;
                let binary = t.str_t();
                let bitstring = t.bitstring();
                let pid = t.pid();
                let reference = t.reference();
                let lanes = [&binary, &bitstring, &pid, &reference].map(|ty| t.value_lane(ty));
                assert_eq!(
                    lanes,
                    [ValueLane::Word, ValueLane::Word, ValueLane::Word, ValueLane::Stored],
                    "binary, bitstring, pid, reference"
                );
            }

            #[test]
            fn value_lane_repr_collapses_every_list_shape_to_one_lane() {
                // A `Value` lane is one boxed reference word: a list's
                // empty/non-empty refinement and element type do not change its
                // representation. So a clause returning a narrow `[int]` and a
                // function whose joined return is `[int] | []` must share one
                // lane, or destination-passing can't fold the result.
                let mut t = $ctor;
                let int = t.int();
                let non_empty = t.non_empty_list(int.clone()); // [int]
                let proper = t.list(int.clone()); // [int] | []
                let empty = t.empty_list(); // []
                let float = t.float();
                let float_list = t.list(float);

                let canon = t.value_lane_repr(non_empty);
                assert_eq!(t.value_lane_repr(proper), canon, "[int] and [int]|[] share a lane");
                assert_eq!(t.value_lane_repr(empty), canon, "[] shares the list lane");
                assert_eq!(t.value_lane_repr(float_list), canon, "element type does not split the lane");

                // Non-list values keep their own representation.
                assert_eq!(t.value_lane_repr(int), int, "a scalar is its own lane");
            }

            #[test]
            fn value_lane_repr_collapses_every_callable_to_one_lane() {
                // A callable value is one word — a code pointer or a closure ref —
                // regardless of signature, arity, identity, or captures. So every
                // callable shares one `Value` lane, exactly as every list does.
                // This is what keeps an opaque join of same-signature functions
                // (`add_a | add_b`) from splitting across lanes (fz-hwn.27.12).
                let mut t = $ctor;
                let int = t.int();
                let a0 = t.type_var(TypeVarId(0));
                let a1 = t.type_var(TypeVarId(1));

                let unary = t.arrow(&[int], int); // (int) -> int
                let binary = t.arrow(&[int, int], int); // (int, int) -> int
                let poly = t.arrow(&[a0, a1], a0); // (a0, a1) -> a0
                let join = t.union(unary, binary); // (int)->int | (int,int)->int

                let canon = t.value_lane_repr(unary);
                assert_eq!(t.value_lane_repr(binary), canon, "arity does not split the callable lane");
                assert_eq!(t.value_lane_repr(poly), canon, "signature/vars do not split the lane");
                assert_eq!(t.value_lane_repr(join), canon, "an opaque join shares the one callable lane");

                // A callable lane is its own class, distinct from a scalar.
                assert_ne!(canon, t.value_lane_repr(int), "callables do not share the scalar lane");
            }

            #[test]
            fn tuple_projections_project_tuple_shape() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let ok = t.atom_lit("ok");
                let tuple = t.tuple(&[one.clone(), ok.clone()]);
                let comps = t.tuple_projections(&tuple, 2);
                assert_eq!(comps, vec![one, ok]);
            }

            #[test]
            fn value_at_returns_known_field_type() {
                let mut t = $ctor;
                let forty_two = t.int_lit(42);
                let map = t.map(&[(MapKey::Atom("ok".to_string()), forty_two.clone())]);
                let field = t
                    .value_at(&map, &KeyAt::Exact(MapKey::Atom("ok".to_string())))
                    ;
                assert!(t.is_equivalent(&field, &forty_two));
            }

            #[test]
            fn a_key_every_map_requires_cannot_be_missed() {
                let mut t = $ctor;
                let key = |name: &str| MapKey::Atom(name.to_string());
                let int = t.int();
                let ab = t.map(&[(key("a"), int.clone()), (key("b"), int.clone())]);
                let a = t.map(&[(key("a"), int.clone())]);
                let either = t.union(ab, a);
                let any_map = t.map_top();

                let miss = |t: &mut Types, map, name: &str| t.can_miss(&map, &KeyAt::Exact(key(name)));
                assert!(!miss(&mut t, ab, "a") && !miss(&mut t, ab, "b"));
                assert!(miss(&mut t, ab, "c"), "c may be missing");
                assert!(!miss(&mut t, either, "a"), "both shapes have a");
                assert!(miss(&mut t, either, "b"), "one shape lacks b");
                assert!(miss(&mut t, any_map, "a"), "an arbitrary map proves nothing");
                assert!(!miss(&mut t, int, "a"), "a non-map answers no read, so it has nothing to miss");
            }

            #[test]
            fn refine_map_field_overlays_field_type() {
                let mut t = $ctor;
                let map = t.map_top();
                let value = t.int_lit(7);
                let refined = t.refine_map_field(&map, &MapKey::Atom("n".to_string()), &value);
                let field = t
                    .value_at(&refined, &KeyAt::Exact(MapKey::Atom("n".to_string())))
                    ;
                assert!(t.is_subtype(&value, &field));
                assert!(!t.is_empty(&field));
            }

            #[test]
            fn writing_a_key_into_any_map_guarantees_the_key() {
                // `%{m | k => v}` on a map nobody knows anything about: the
                // result holds `k` whatever `m` was.
                let mut t = $ctor;
                let map = t.map_top();
                let value = t.int_lit(7);
                let k = MapKey::Atom("k".to_string());
                let written = t.refine_map_field(&map, &k, &value);
                assert!(!t.can_miss(&written, &KeyAt::Exact(k)), "the written key is present");
            }

            #[test]
            fn a_write_admits_the_new_value_past_an_exclusion_that_limited_the_key_by_its_domain() {
                // `m` is any map except those whose atom keys all hold `:new`.
                // `%{k: :old}` is such an `m`; writing `k => :new` into it gives
                // `%{k: :new}`, so the result must admit that map.
                let mut t = $ctor;
                let k = MapKey::Atom("k".to_string());
                let new = t.atom_lit("new");
                let old = t.atom_lit("old");
                let all_atoms_new = t.map_of_entries(&[MapTypeEntry {
                    key: MapTypeKey::Domain(MapDomain::Atom),
                    optional: true,
                    value: new,
                }]);
                let any_map = t.map_top();
                let m = t.difference(any_map, all_atoms_new);
                let before = t.map_literal(&[(k.clone(), old)]);
                assert!(t.is_subtype(&before, &m), "%{{k: :old}} is a legal input");
                let written = t.refine_map_field(&m, &k, &new);
                let after = t.map_literal(&[(k.clone(), new)]);
                assert!(t.is_subtype(&after, &written), "the write of :new into %{{k: :old}} is admitted");
            }

            #[test]
            fn a_write_keeps_an_exclusion_that_says_nothing_about_the_key() {
                // `m` is any map without `:tag => :bad`. Writing `k` does not
                // touch `:tag`, so the result still excludes it.
                let mut t = $ctor;
                let k = MapKey::Atom("k".to_string());
                let tag = MapKey::Atom("tag".to_string());
                let bad = t.atom_lit("bad");
                let value = t.int_lit(7);
                let tagged_bad = t.map(&[(tag.clone(), bad)]);
                let any_map = t.map_top();
                let m = t.difference(any_map, tagged_bad);
                let written = t.refine_map_field(&m, &k, &value);
                let bad_after = t.map_literal(&[(k, value), (tag, bad)]);
                assert!(!t.is_subtype(&bad_after, &written), "`:tag => :bad` stays excluded");
            }

            #[test]
            fn a_type_that_may_be_an_atom_or_something_else_is_not_that_atom() {
                let mut t = $ctor;
                let a = t.atom_lit("a");
                let int = t.int();
                let binary = t.str_t();
                let float = t.float();
                for other in [int, binary, float] {
                    let mixed = t.union(other, a);
                    assert_eq!(t.as_atom_singleton(&mixed), None);
                    assert!(t.as_map_key(&mixed).is_none());
                    assert!(!t.is_singleton_lit(&mixed));
                }
                assert_eq!(t.as_atom_singleton(&a).as_deref(), Some("a"));
            }

            #[test]
            fn as_map_key_recognizes_atom_singletons_only() {
                // Int keys ride the lowering as values (LoweredMapKey); the
                // lattice holds no numeric singletons to project.
                let mut t = $ctor;
                let ok = t.atom_lit("ok");
                let seven = t.int_lit(7);
                let wide = t.atom();
                assert!(matches!(
                    t.as_map_key(&ok),
                    Some(MapKey::Atom(name)) if name == "ok"
                ));
                assert!(t.as_map_key(&seven).is_none());
                assert!(t.as_map_key(&wide).is_none());
            }

        }
    };
}

macro_rules! semantic_helper_conformance_tests {
    ($mod_name:ident, $ctor:expr) => {
        mod $mod_name {
            use super::*;

            fn sigma_of<T>(bindings: impl IntoIterator<Item = (u32, T)>) -> Sigma<T> {
                bindings.into_iter().map(|(id, ty)| (TypeVarId(id), ty)).collect()
            }

            #[test]
            fn arrow_join_return_union_of_clauses() {
                let mut t = $ctor;
                let int_arg = t.int();
                let int_ret = t.int();
                let int_arrow = t.arrow(&[int_arg], int_ret);
                let str_arg = t.str_t();
                let bool_ret = t.bool();
                let bool_arrow = t.arrow(&[str_arg], bool_ret.clone());
                let callable = t.union(int_arrow, bool_arrow);
                let got = t.arrow_join_return(&callable);
                let int = t.int();
                let want = t.union(int, bool_ret);
                assert!(t.is_equivalent(&got, &want));
            }

            #[test]
            fn arrow_join_return_top_is_any() {
                let mut t = $ctor;
                let any = t.any();
                let got = t.arrow_join_return(&any);
                assert!(t.is_equivalent(&got, &any));
            }

            #[test]
            fn arrow_join_return_empty_is_any() {
                let mut t = $ctor;
                let (int, any) = (t.int(), t.any());
                let got = t.arrow_join_return(&int);
                assert!(t.is_equivalent(&got, &any));
            }

            #[test]
            fn value_disjoint_erases_embedded_brand_correctly() {
                // mint_brand embeds the inner's structural axes; erasing the brand
                // just clears the brands field — no external map needed.
                let mut t = $ctor;
                let str_inner = t.str_t();
                let int = t.int();
                let utf8 = t.mint_brand(str_inner, "utf8");
                let plain = t.str_t();
                // utf8 and int are structurally different runtime kinds — value-disjoint.
                assert!(t.is_value_disjoint(&utf8, &int));
                // utf8 and plain binary share the same runtime kind after erasing brands — NOT value-disjoint.
                assert!(!t.is_value_disjoint(&utf8, &plain));
            }

            #[test]
            fn has_vars_distinguishes_concrete_from_polymorphic() {
                let mut t = $ctor;
                let int = t.int();
                let any = t.any();
                let var = t.type_var(TypeVarId(0));
                assert!(!t.has_vars(&int));
                assert!(!t.has_vars(&any));
                assert!(t.has_vars(&var));
            }

            #[test]
            fn instantiate_replaces_top_level_var() {
                let mut t = $ctor;
                let pattern = t.type_var(TypeVarId(0));
                let int = t.int();
                let sigma = sigma_of([(0, int.clone())]);
                let result = t.instantiate(&pattern, &sigma);
                assert!(t.is_equivalent(&result, &int));
            }

            #[test]
            fn instantiate_is_identity_when_no_vars_match() {
                let mut t = $ctor;
                let pattern = t.type_var(TypeVarId(0));
                let int = t.int();
                let sigma = sigma_of([(1, int)]);
                let result = t.instantiate(&pattern, &sigma);
                assert!(t.is_equivalent(&result, &pattern));
            }

            #[test]
            fn instantiate_walks_into_lists() {
                let mut t = $ctor;
                let var = t.type_var(TypeVarId(0));
                let list_of_var = t.list(var);
                let int = t.int();
                let sigma = sigma_of([(0, int.clone())]);
                let result = t.instantiate(&list_of_var, &sigma);
                let list_of_int = t.list(int);
                assert!(t.is_equivalent(&result, &list_of_int));
            }

            #[test]
            fn instantiate_walks_into_tuples() {
                let mut t = $ctor;
                let alpha = t.type_var(TypeVarId(0));
                let beta = t.type_var(TypeVarId(1));
                let tuple = t.tuple(&[alpha, beta]);
                let int = t.int();
                let str_t = t.str_t();
                let sigma = sigma_of([(0, int.clone()), (1, str_t.clone())]);
                let result = t.instantiate(&tuple, &sigma);
                let expected = t.tuple(&[int, str_t]);
                assert!(t.is_equivalent(&result, &expected));
            }

            #[test]
            fn instantiate_walks_into_arrow_args_and_ret() {
                let mut t = $ctor;
                let alpha = t.type_var(TypeVarId(0));
                let beta = t.type_var(TypeVarId(1));
                let arrow = t.arrow(&[alpha], beta);
                let int = t.int();
                let bool_t = t.bool();
                let sigma = sigma_of([(0, int.clone()), (1, bool_t.clone())]);
                let result = t.instantiate(&arrow, &sigma);
                let expected = t.arrow(&[int], bool_t);
                assert!(t.is_equivalent(&result, &expected));
            }

            #[test]
            fn collect_subst_binds_top_level_var_to_witness() {
                let mut t = $ctor;
                let pattern = t.type_var(TypeVarId(0));
                let witness = t.int();
                let mut sigma = Sigma::default();
                t.collect_instantiation_subst(&pattern, &witness, &mut sigma);
                assert_eq!(sigma.len(), 1);
                assert!(t.is_equivalent(&sigma[&TypeVarId(0)], &witness));
            }

            #[test]
            fn collect_subst_is_noop_on_concrete_pattern() {
                let mut t = $ctor;
                let pattern = t.int();
                let witness = t.int();
                let mut sigma = Sigma::default();
                t.collect_instantiation_subst(&pattern, &witness, &mut sigma);
                assert!(sigma.is_empty());
            }

            #[test]
            fn collect_subst_then_instantiate_is_identity_on_concrete_args() {
                let mut t = $ctor;
                let pat_arg = t.type_var(TypeVarId(0));
                let pat_ret = t.type_var(TypeVarId(0));
                let witness = t.int();
                let mut sigma = Sigma::default();
                t.collect_instantiation_subst(&pat_arg, &witness, &mut sigma);
                let resolved_ret = t.instantiate(&pat_ret, &sigma);
                assert!(t.is_equivalent(&resolved_ret, &witness));
            }

            #[test]
            fn collect_subst_distinct_vars_bind_independently() {
                let mut t = $ctor;
                let alpha = t.type_var(TypeVarId(0));
                let beta = t.type_var(TypeVarId(1));
                let int = t.int();
                let bool_t = t.bool();
                let mut sigma = Sigma::default();
                t.collect_instantiation_subst(&alpha, &int, &mut sigma);
                t.collect_instantiation_subst(&beta, &bool_t, &mut sigma);
                assert_eq!(sigma.len(), 2);
                assert!(t.is_equivalent(&sigma[&TypeVarId(0)], &int));
                assert!(t.is_equivalent(&sigma[&TypeVarId(1)], &bool_t));
            }

            #[test]
            fn tuple_field_projection_skips_impossible_mixed_arity_conjunctions() {
                let mut t = $ctor;
                let done_tuple = {
                    let tag = t.atom_lit("done");
                    let payload = t.int();
                    t.tuple(&[tag, payload])
                };
                let halted_tuple = {
                    let tag = t.atom_lit("halted");
                    let payload = t.int();
                    t.tuple(&[tag, payload])
                };
                let suspended_tuple = {
                    let tag = t.atom_lit("suspended");
                    let payload = t.int();
                    let continuation = t.int();
                    t.tuple(&[tag, payload, continuation])
                };
                let outcomes = {
                    let two = t.union(done_tuple, halted_tuple);
                    t.union(two, suspended_tuple)
                };
                let two_tuple = {
                    let a = t.any();
                    let b = t.any();
                    t.tuple(&[a, b])
                };
                let narrowed = t.intersect(outcomes, two_tuple);
                let first = t.tuple_field_type(&narrowed, 0);
                let expected = {
                    let done = t.atom_lit("done");
                    let halted = t.atom_lit("halted");
                    t.union(done, halted)
                };
                assert!(
                    t.is_equivalent(&first, &expected),
                    "projecting a 2-tuple narrowing must ignore impossible 3-tuple conjunctions, got {}",
                    t.display(&first)
                );
            }

            #[test]
            fn refine_widen_collapses_int_literals_to_int() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let two = t.int_lit(2);
                let int = t.int();
                let w_lits = t.refine_widen(&one, &two);
                let w_lit_base = t.refine_widen(&one, &int);
                let w_base = t.refine_widen(&int, &int);
                assert!(t.is_equivalent(&w_lits, &int));
                assert!(t.is_equivalent(&w_lit_base, &int));
                assert!(t.is_equivalent(&w_base, &int));
            }

            #[test]
            fn refine_widen_keeps_mismatched_callable_identities_apart() {
                // Pairwise arrow-merging is an economy, not a law: it is
                // only valid when the two clauses describe the same callable
                // value. Distinct fn refs flowing into one slot (a case that
                // yields add_a on one arm and add_b on the other) must
                // survive as two identity-bearing clauses, or downstream
                // closure callsites become unresolvable opaque callables.
                let mut t = $ctor;
                let a = t.fn_ref_lit(ClosureTarget(11), 2);
                let b = t.fn_ref_lit(ClosureTarget(12), 2);
                let w = t.refine_widen(&a, &b);
                let union = t.union(a, b);
                assert!(
                    t.is_equivalent(&w, &union),
                    "mismatched closure lits widen to their union, got {}",
                    t.display(&w)
                );
            }

            #[test]
            fn refine_widen_collapses_float_literals_to_float() {
                let mut t = $ctor;
                let a = t.float_lit(1.0);
                let b = t.float_lit(2.0);
                let float = t.float();
                let w = t.refine_widen(&a, &b);
                assert!(t.is_equivalent(&w, &float));
            }

            #[test]
            fn refine_widen_recurses_into_list_elements() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let two = t.int_lit(2);
                let int = t.int();
                let l1 = t.list(one);
                let l2 = t.list(two);
                let lint = t.list(int);
                let w = t.refine_widen(&l1, &l2);
                assert!(t.is_equivalent(&w, &lint));
            }

            #[test]
            fn refine_widen_merges_empty_and_non_empty_list_shapes() {
                let mut t = $ctor;
                let int = t.int();
                let empty = t.empty_list();
                let non_empty = t.non_empty_list(int.clone());
                let expected = t.list(int);
                let widened = t.refine_widen(&empty, &non_empty);
                assert!(t.is_equivalent(&widened, &expected));
            }

            #[test]
            fn union_keeps_normalized_list_evidence_when_rejoined_with_empty_list() {
                let mut t = $ctor;
                let elem = t.type_var(TypeVarId(0));
                let empty = t.empty_list();
                let non_empty = t.non_empty_list(elem);
                let proper = t.union(empty.clone(), non_empty);
                let rejoined = t.union(proper.clone(), empty.clone());

                assert!(
                    t.is_equivalent(&rejoined, &proper),
                    "rejoining {} with {} lowered or widened the list evidence to {}",
                    t.display(&proper),
                    t.display(&empty),
                    t.display(&rejoined)
                );
                assert!(
                    !t.is_equivalent(&rejoined, &empty),
                    "rejoining normalized list evidence collapsed to exact empty list"
                );

                let predicate = t.runtime_type_predicate(&rejoined);
                assert_eq!(
                    *predicate.lists.shapes(),
                    FiniteSet::finite([ListShape::Empty, ListShape::NonEmpty])
                );
            }

            #[test]
            fn convergence_class_unifies_all_list_shapes_but_separates_other_families() {
                let mut t = $ctor;
                let int = t.int();
                let empty = t.empty_list();
                let nonempty = t.non_empty_list(int.clone());
                let list = t.list(int.clone());
                let empty_class = t.convergence_class(&empty);
                let nonempty_class = t.convergence_class(&nonempty);
                let list_class = t.convergence_class(&list);
                assert!(t.is_equivalent(&empty_class, &nonempty_class));
                assert!(t.is_equivalent(&nonempty_class, &list_class));
                let joined = t.union(empty, nonempty);
                let joined_class = t.convergence_class(&joined);
                assert!(
                    t.is_equivalent(&joined_class, &list_class),
                    "empty | non-empty list unions should share the recursive list convergence class"
                );

                let tagged = t.tuple(&[int.clone(), int.clone()]);
                let tagged_class = t.convergence_class(&tagged);
                assert!(!t.is_equivalent(&tagged_class, &list_class));

                let int_class = t.convergence_class(&int);
                assert!(!t.is_equivalent(&int_class, &list_class));
            }

            #[test]
            fn convergence_class_collapses_nested_list_and_callable_runtime_detail() {
                let mut t = $ctor;
                let int = t.int();
                let empty = t.empty_list();
                let nonempty = t.non_empty_list(int.clone());
                let cont = t.atom_lit("cont");
                let halt = t.atom_lit("halt");
                let callable_a = t.arrow(std::slice::from_ref(&int), cont);
                let callable_b = t.arrow(std::slice::from_ref(&int), halt);
                let tuple_a = t.tuple(&[empty, callable_a]);
                let tuple_b = t.tuple(&[nonempty, callable_b]);

                let class_a = t.convergence_class(&tuple_a);
                let class_b = t.convergence_class(&tuple_b);

                assert!(
                    t.is_equivalent(&class_a, &class_b),
                    "ignored recursive tuple slots should collapse nested list/callable detail while preserving tuple family"
                );
            }

            #[test]
            fn convergence_collapse_widens_only_non_dispatch_slots_of_the_arrow() {
                // The dispatch KEY of a recursive activation is a whole-arrow
                // collapse of its precise evidence arrow (fz-hwn.27.7): a
                // non-dispatch list slot widens to its ADDRESSED convergence
                // class so the recursive ascent settles, while dispatch slots and
                // the result are preserved exactly. Here slot 0 dispatches and
                // slot 1 does not, so slot 1's `list(int)` collapses to
                // `list(a1_e)` — a resolvable element address var at the slot's
                // structural address, not the path-blind `list(any)`
                // (fz-f98.14.10.2). Breadth is still one address per position so
                // fz-y6w termination holds.
                let mut t = $ctor;
                let int = t.int();
                let list_int = t.list(int.clone());
                let arrow = t.arrow(&[list_int.clone(), list_int.clone()], int.clone());
                let collapsed = collapse_structure(&mut t, arrow, &[DispatchDemand::Whole, DispatchDemand::Ignore], &[]);

                let params = t.arrow_params(&collapsed).to_vec();
                let ret = t.arrow_join_return(&collapsed);
                assert_eq!(t.display(&params[0]), "[int]");
                assert_eq!(t.display(&params[1]), "[a1_e]");
                assert_eq!(t.display(&ret), "int");
            }

            #[test]
            fn convergence_collapse_list_shape_keeps_element_but_not_recursive_list_shape() {
                let mut t = $ctor;
                let int = t.int();
                let non_empty = t.non_empty_list(int.clone());
                let list_int = t.list(int);
                let joined_list_family = t.union(list_int, non_empty);
                let sentinel = t.none();
                let arrow = t.arrow(&[joined_list_family], sentinel.clone());
                let collapsed = collapse_structure(&mut t,
                    arrow,
                    &[DispatchDemand::ListShape(Box::new(DispatchDemand::Whole))],
                    &[],
                );

                let expected = t.arrow(&[list_int], sentinel);
                assert!(
                    t.is_equivalent(&collapsed, &expected),
                    "recursive list-shape dispatch should converge joined list-family shape while preserving demanded element type"
                );
            }

            #[test]
            fn convergence_collapse_preserves_nested_dispatch_field_and_collapses_payload() {
                let mut t = $ctor;
                let elem = t.type_var(TypeVarId(0));
                let payload = t.list(elem);
                let tag = t.atom_lit("cont");
                let state = t.tuple(&[tag, payload]);
                let sentinel = t.none();
                let arrow = t.arrow(&[state], sentinel);
                let mut fields = BTreeMap::new();
                fields.insert(0, DispatchDemand::Whole);
                let collapsed = collapse_structure(&mut t, arrow, &[DispatchDemand::TupleFields(fields)], &[]);

                // The dispatch tag (field 0) is preserved exactly; the ignored
                // payload (field 1) collapses to its ADDRESSED class — the list
                // element addressed at `[Param(0), Field(1), Elem]`, displayed
                // `a0_1_e` — not the path-blind `list(any)` (fz-f98.14.10.2).
                let params = t.arrow_params(&collapsed).to_vec();
                assert_eq!(
                    t.display(&params[0]),
                    "{:cont, [a0_1_e]}",
                    "nested dispatch demand should preserve the tag and collapse the payload to its addressed class: {}",
                    t.display(&collapsed)
                );
                let _ = sentinel;
            }

            #[test]
            fn convergence_collapse_tuple_union_arrow_roundtrips_through_address_inputs() {
                // A multi-alternative tagged union slot collapsed by the recursive
                // dispatch-key mint MUST round-trip through `address_inputs` (the
                // canonical addresser, fz-hwn.27): the collapsed arrow is already
                // canonically addressed, so re-addressing it is the identity. This
                // fails if `convergence_collapse` omits the per-variant `Variant(k)`
                // discriminator that `address_inputs` inserts when alternatives > 1
                // (fz-go4.18.3.2.1).
                let mut t = $ctor;
                let elem = t.type_var(TypeVarId(0));
                let payload = t.list(elem); // [T]
                let cont = {
                    let tag = t.atom_lit("cont");
                    t.tuple(&[tag, payload])
                };
                let halt = {
                    let tag = t.atom_lit("halt");
                    t.tuple(&[tag, payload])
                };
                let union = t.union(cont, halt); // {:cont,[T]} | {:halt,[T]}
                let sentinel = t.none();
                let arrow = t.arrow(&[union], sentinel);
                let mut fields = BTreeMap::new();
                fields.insert(0, DispatchDemand::Whole); // tag dispatches, payload ignored
                let collapsed = collapse_structure(&mut t, arrow, &[DispatchDemand::TupleFields(fields)], &[]);

                let params = t.arrow_params(&collapsed).to_vec();
                let mut readdressed = params.clone();
                t.address_inputs(&mut readdressed);
                assert_eq!(
                    readdressed, params,
                    "collapsed union slot must be canonically addressed (round-trip): {} vs {}",
                    t.display(&readdressed[0]),
                    t.display(&params[0]),
                );
            }

            #[test]
            fn refine_widen_recurses_into_tuple_fields() {
                let mut t = $ctor;
                let empty = t.empty_list();
                let int = t.int();
                let non_empty = t.non_empty_list(int.clone());
                let two = t.int_lit(2);
                let one = t.int_lit(1);
                let lhs = t.tuple(&[empty, two]);
                let rhs = t.tuple(&[non_empty, one]);
                let list_int = t.list(int.clone());
                let expected = t.tuple(&[list_int, int]);
                let widened = t.refine_widen(&lhs, &rhs);
                assert!(t.is_equivalent(&widened, &expected));
            }

            #[test]
            fn refine_widen_recurses_into_resource_payloads() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let two = t.int_lit(2);
                let int = t.int();
                let lhs = t.resource(one);
                let rhs = t.resource(two);
                let expected = t.resource(int);
                let widened = t.refine_widen(&lhs, &rhs);
                assert!(t.is_equivalent(&widened, &expected));
            }

            #[test]
            fn refine_widen_recurses_into_arrow_returns_and_unions_args() {
                let mut t = $ctor;
                let int = t.int();
                let float = t.float();
                let empty = t.empty_list();
                let one = t.int_lit(1);
                let lhs_ret = t.tuple(&[empty, one]);
                let lhs = t.arrow(slice::from_ref(&int), lhs_ret);
                let non_empty = t.non_empty_list(int.clone());
                let two = t.int_lit(2);
                let rhs_ret = t.tuple(&[non_empty, two]);
                let rhs = t.arrow(slice::from_ref(&float), rhs_ret);
                let union = t.union(int.clone(), float);
                let list_int = t.list(int.clone());
                let ret = t.tuple(&[list_int, int]);
                let expected = t.arrow(&[union], ret);
                let widened = t.refine_widen(&lhs, &rhs);
                assert!(t.is_equivalent(&widened, &expected));
            }

            #[test]
            fn refine_widen_recurses_into_map_fields() {
                let mut t = $ctor;
                let key = MapKey::Atom("value".to_string());
                let int = t.int();
                let empty = t.empty_list();
                let one = t.int_lit(1);
                let lhs_value = t.tuple(&[empty, one]);
                let lhs = t.map(&[(key.clone(), lhs_value)]);
                let non_empty = t.non_empty_list(int.clone());
                let two = t.int_lit(2);
                let rhs_value = t.tuple(&[non_empty, two]);
                let rhs = t.map(&[(key.clone(), rhs_value)]);
                let list_int = t.list(int.clone());
                let expected_value = t.tuple(&[list_int, int]);
                let expected = t.map(&[(key, expected_value)]);
                let widened = t.refine_widen(&lhs, &rhs);
                assert!(t.is_equivalent(&widened, &expected));
            }

            #[test]
            fn refine_widen_falls_back_to_union_for_incompatible_fields_monotonically() {
                let mut t = $ctor;
                let int = t.int();
                let empty = t.empty_list();
                let tuple = t.tuple(&[empty.clone(), int.clone()]);
                let prev = t.union(int, tuple.clone());
                let observed = tuple;
                let widened = t.refine_widen(&prev, &observed);
                assert!(t.is_subtype(&prev, &widened));
                assert!(t.is_subtype(&observed, &widened));
            }

            #[test]
            fn refine_widen_keeps_int_and_float_apart_no_number_rung() {
                let mut t = $ctor;
                let i = t.int_lit(1);
                let f = t.float_lit(2.0);
                let int = t.int();
                let float = t.float();
                let union = t.union(int, float);
                let any = t.any();
                let widened = t.refine_widen(&i, &f);
                assert!(t.is_equivalent(&widened, &union));
                assert!(!t.is_equivalent(&widened, &any));
            }

            #[test]
            fn refine_widen_any_absorbs() {
                let mut t = $ctor;
                let int = t.int();
                let any = t.any();
                let widened = t.refine_widen(&int, &any);
                assert!(t.is_equivalent(&widened, &any));
            }

            #[test]
            fn numeric_literals_in_type_position_mean_their_kind() {
                // The lattice cannot express a numeric singleton: a literal
                // constructor yields the kind itself, and no singleton is
                // ever observable. Atoms keep their singletons.
                let mut t = $ctor;
                let one = t.int_lit(1);
                let int = t.int();
                assert!(t.is_equivalent(&one, &int));
                assert_eq!(t.as_int_singleton(&one), None);
                let pi = t.float_lit(2.5);
                let float = t.float();
                assert!(t.is_equivalent(&pi, &float));
                assert_eq!(t.as_float_singleton(&pi), None);
                assert!(!t.is_singleton_lit(&one));
                let ok = t.atom_lit("ok");
                assert!(t.is_singleton_lit(&ok));
            }
        }
    };
}

macro_rules! closure_helper_conformance_tests {
    ($mod_name:ident, $ctor:expr) => {
        mod $mod_name {
            use super::*;

            /// The erasure drops the BRAND and keeps the capture types: two
            /// lambdas closed over the same thing become one key, one lambda
            /// closed over two things stays two, and neither result is a
            /// singleton any consumer could call directly (fz-kdt.127).
            #[test]
            fn erase_closure_identity_drops_the_brand_and_keeps_the_captures() {
                let mut t = $ctor;
                let ten = t.int_lit(10);
                let lit = t.closure_lit(ClosureTarget(3), vec![ten], 2);
                let erased = t.erase_closure_identity(&lit);
                assert!(
                    t.closure_lit_parts(&erased).is_none(),
                    "an erased literal names no target, so nothing may call it directly"
                );
                let clauses = t
                    .callable_clauses(&erased)
                    .expect("erased closure should remain callable");
                assert_eq!(clauses.len(), 1);
                assert_eq!(clauses[0].args.len(), 2);
                assert!(clauses[0].closure.is_none());

                // Compared over ONE declared surface, the way a key is: a raw
                // literal's own arrow is written in the minting lambda's
                // surface vars, which the key addresses away before erasing.
                let int = t.int();
                let surface = t.arrow(&[int, int], int);
                let left = t.closure_lit(ClosureTarget(3), vec![int], 2);
                let left = t.intersect(left, surface);
                let left = t.erase_closure_identity(&left);
                let right = t.closure_lit(ClosureTarget(4), vec![int], 2);
                let right = t.intersect(right, surface);
                let right = t.erase_closure_identity(&right);
                assert_eq!(
                    left, right,
                    "two lambdas closed over the same type are one key: the brand is freight"
                );

                let float = t.float();
                let other = t.closure_lit(ClosureTarget(3), vec![float], 2);
                let other = t.intersect(other, surface);
                let other = t.erase_closure_identity(&other);
                assert_ne!(
                    other, left,
                    "one lambda closed over two types is two keys: the captures are meaning"
                );

                let bare = t.closure_lit(ClosureTarget(3), Vec::new(), 2);
                let bare = t.intersect(bare, surface);
                let erased_bare = t.erase_closure_identity(&bare);
                assert_eq!(
                    erased_bare, surface,
                    "a capture-free literal has nothing left to say once its brand is gone, so \
                     it erases to the bare arrow"
                );
            }

            #[test]
            fn a_surface_met_with_a_closure_specializes_its_vars() {
                let mut t = $ctor;
                let closure = t.fn_ref_lit(ClosureTarget(3), 1);
                let int = t.int();
                let nil = t.nil();
                let surface = t.arrow(&[int], nil);
                let refined = t.intersect(closure, surface);
                let clauses = t
                    .callable_clauses(&refined)
                    .expect("refined callable should expose value clauses");
                assert_eq!(clauses.len(), 1);
                let clause = &clauses[0];
                assert!(clause.closure.is_some(), "value clauses should preserve closure identity");
                assert!(t.is_integer(&clause.args[0]), "the surface should specialize the closure arg");
                assert!(t.is_nil(&clause.ret), "the surface should specialize the closure return");
            }

            /// A meet and a union of a literal and a surface are different
            /// value sets, and the clauses say so. The meet is the literal AND
            /// answers to the surface, so its one clause is the literal seen
            /// through it. The union is the literal OR another function, so the
            /// literal reads as it was minted and the surface beside it as a
            /// function of its own.
            #[test]
            fn a_surface_met_specializes_a_literal_and_a_surface_beside_it_does_not() {
                let mut t = $ctor;
                let closure = t.fn_ref_lit(ClosureTarget(3), 1);
                let int = t.int();
                let nil = t.nil();
                let surface = t.arrow(&[int], nil);
                let minted = t.callable_clauses(&closure).expect("a literal is callable");

                let met = t.intersect(closure, surface);
                let met = t.callable_clauses(&met).expect("the meet stays callable");
                assert_eq!(met.len(), 1);
                assert!(met[0].closure.is_some() && t.is_integer(&met[0].args[0]) && t.is_nil(&met[0].ret));

                let beside = t.union(closure, surface);
                let read = t.callable_clauses(&beside).expect("the union stays callable");
                let (named, unnamed): (Vec<_>, Vec<_>) = read.into_iter().partition(|clause| clause.closure.is_some());
                assert_eq!(named, minted, "the literal beside a surface is read as minted");
                assert_eq!(unnamed.len(), 1, "the surface beside a literal is a function of its own");
                assert!(t.is_integer(&unnamed[0].args[0]) && t.is_nil(&unnamed[0].ret));
            }

            #[test]
            fn refine_widen_same_fn_ref_preserves_closure_identity() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let two = t.int_lit(2);
                let nil = t.nil();
                let fn_ref = t.fn_ref_lit(ClosureTarget(3), 1);
                let one_surface = t.arrow(&[one], nil);
                let two_surface = t.arrow(&[two], nil);
                let a = t.intersect(fn_ref, one_surface);
                let b = t.intersect(fn_ref, two_surface);
                let widened = t.refine_widen(&a, &b);
                let clauses = t
                    .callable_clauses(&widened)
                    .expect("same-target fn-ref widen should stay callable");
                assert_eq!(clauses.len(), 1);
                let clause = &clauses[0];
                assert!(
                    clause.closure.is_some(),
                    "same-target fn-ref widen should preserve callable identity instead of erasing to an opaque surface"
                );
                assert!(
                    t.is_integer(&clause.args[0]),
                    "same-target fn-ref widen should widen literal arg observations through the preserved callable clause"
                );
                assert!(t.is_nil(&clause.ret));
            }

            #[test]
            fn refine_widen_same_closure_target_preserves_widened_captures() {
                let mut t = $ctor;
                let one = t.int_lit(1);
                let two = t.int_lit(2);
                let a = t.closure_lit(ClosureTarget(3), vec![one], 1);
                let b = t.closure_lit(ClosureTarget(3), vec![two], 1);
                let widened = t.refine_widen(&a, &b);
                let parts = t
                    .closure_lit_parts(&widened)
                    .expect("same-target closure widen should preserve closure identity");
                assert_eq!(parts.target, ClosureTarget(3));
                assert_eq!(parts.captures.len(), 1);
                assert!(
                    t.is_integer(&parts.captures[0]),
                    "same-target closure widen should widen captures elementwise through the preserved closure literal"
                );
            }

            #[test]
            fn closure_lit_intersect_same_fn_narrows_captures() {
                let mut t = $ctor;
                let int = t.int();
                let ten = t.int_lit(10);
                let a = t.closure_lit(ClosureTarget(3), vec![int], 1);
                let b = t.closure_lit(ClosureTarget(3), vec![ten], 1);
                let narrowed = t.intersect(a, b);
                let parts = t
                    .closure_lit_parts(&narrowed)
                    .expect("same-target closure meet should stay a singleton");
                assert_eq!(parts.target, ClosureTarget(3));
                assert_eq!(parts.captures.len(), 1);
                assert_eq!(
                    parts.captures[0], ten,
                    "same-target closure meet should narrow captures elementwise"
                );
            }

            #[test]
            fn closure_lit_intersect_different_fn_ids_is_empty() {
                let mut t = $ctor;
                let a = t.closure_lit(ClosureTarget(3), Vec::new(), 1);
                let b = t.closure_lit(ClosureTarget(4), Vec::new(), 1);
                let intersection = t.intersect(a, b);
                assert!(
                    t.is_empty(&intersection),
                    "different closure identities should have an empty meet"
                );
            }

            #[test]
            fn display_distinguishes_fn_ref_from_closure_on_same_fn_id() {
                // fz-go4.18.28.14 audit finding: `ArrowSig`'s `lit: Option<ClosureLit>`
                // is part of its `Eq`/`Hash` identity via `kind` + `fn_id` +
                // `captures` (see `ClosureLit`'s doc comment in sigs.rs), but the
                // old `format_arrow_clause` only ever rendered `lit.fn_id`,
                // discarding `kind` and `captures` entirely. A `FnRef` lit and a
                // `Closure` lit sharing one `fn_id` (`t.fn_ref_lit` and
                // `t.closure_lit` both key their `args`/`ret` template vars off the
                // same `fn_id`, so those match too) are distinct interned `Ty`s
                // that used to render to the identical string.
                let mut t = $ctor;
                let fn_ref = t.fn_ref_lit(ClosureTarget(3), 1);
                let closure = t.closure_lit(ClosureTarget(3), Vec::new(), 1);
                assert_ne!(
                    fn_ref, closure,
                    "a FnRef lit and a Closure lit on the same fn_id must intern to distinct Tys"
                );
                assert_ne!(
                    t.display(&fn_ref),
                    t.display(&closure),
                    "distinct ArrowSig identities (FnRef vs Closure on the same fn_id) must not collide on display(), \
                     got fn_ref={} closure={}",
                    t.display(&fn_ref),
                    t.display(&closure)
                );
            }

            #[test]
            fn display_distinguishes_closure_lits_by_captures_on_same_fn_id() {
                // Same audit finding, the other axis of `ClosureLit` identity:
                // two `Closure` lits on the same `fn_id` with different
                // `captures` are distinct by `ArrowSig`'s `Eq`/`Hash` (captures
                // participate elementwise), but the old renderer never looked at
                // `captures` at all, so both collapsed to the same `#{fn_id}`
                // string.
                let mut t = $ctor;
                let one = t.atom_lit("one");
                let two = t.atom_lit("two");
                let closure_a = t.closure_lit(ClosureTarget(3), vec![one], 1);
                let closure_b = t.closure_lit(ClosureTarget(3), vec![two], 1);
                assert_ne!(
                    closure_a, closure_b,
                    "closures over the same fn_id with different captures must intern to distinct Tys"
                );
                assert_ne!(
                    t.display(&closure_a),
                    t.display(&closure_b),
                    "distinct capture sets on the same fn_id must not collide on display(), \
                     got closure_a={} closure_b={}",
                    t.display(&closure_a),
                    t.display(&closure_b)
                );
            }

            #[test]
            fn display_fn_ref_lit_rendering_is_unchanged() {
                // The common, non-colliding case (a bare `FnRef` lit, which per
                // `ClosureLit`'s invariant always carries empty `captures`) keeps
                // its original `(args) -> ret#{fn_id}` rendering — the fix only
                // adds a disambiguating suffix to `Closure` lits.
                let mut t = $ctor;
                let fn_ref = t.fn_ref_lit(ClosureTarget(3), 1);
                let rendered = t.display(&fn_ref);
                assert!(
                    rendered.ends_with("#3"),
                    "FnRef lit rendering should be unchanged, plain `#{{fn_id}}` suffix, got {}",
                    rendered
                );
            }

            #[test]
            fn tuple_contract_meet_keeps_a_single_specialized_tuple_shape() {
                let mut t = $ctor;
                let any = t.any();
                let suspended_tag = t.atom_lit("suspended");
                let continuation_surface = t.arrow(&[], any);
                let captured = t.atom_lit("captured");
                let payload = t.atom_lit("payload");
                let continuation = t.closure_lit(ClosureTarget(7), vec![captured], 0);
                let observed = t.tuple(&[suspended_tag, payload, continuation]);
                let contract = t.tuple(&[suspended_tag, any, continuation_surface]);

                let refined = t.intersect(observed, contract);
                let fields = t
                    .tuple_lit_elems(&refined)
                    .expect("tuple meets should collapse to one tuple shape, not a conjunction of tuple clauses");
                assert_eq!(fields.len(), 3);

                let repeated = t.intersect(refined, contract);
                assert_eq!(
                    repeated, refined,
                    "meeting the same tuple contract again should stay stable"
                );
            }

            #[test]
            fn intersect_preserves_concrete_suspended_return_when_it_is_already_within_contract() {
                let mut t = $ctor;
                let any = t.any();
                let list_any = t.list(any);
                let cont_tag = t.atom_lit("cont");
                let halt_tag = t.atom_lit("halt");
                let suspend_tag = t.atom_lit("suspend");
                let done_tag = t.atom_lit("done");
                let halted_tag = t.atom_lit("halted");
                let suspended_tag = t.atom_lit("suspended");
                let reducer_surface = {
                    let cont = t.tuple(&[cont_tag, any]);
                    let halt = t.tuple(&[halt_tag, any]);
                    let suspend = t.tuple(&[suspend_tag, any]);
                    let states = t.union(cont, halt);
                    let states = t.union(states, suspend);
                    t.arrow(&[any, any], states)
                };
                let continuation_surface = t.arrow(&[], any);
                let continuation = {
                    let lit = t.closure_lit(ClosureTarget(7), vec![list_any, any, reducer_surface], 0);
                    t.intersect(lit, continuation_surface)
                };
                let done = t.tuple(&[done_tag, any]);
                let halted = t.tuple(&[halted_tag, any]);
                let suspended = t.tuple(&[suspended_tag, any, continuation]);
                let observed = {
                    let two = t.union(done, halted);
                    t.union(two, suspended)
                };

                let contract = {
                    let done = t.tuple(&[done_tag, any]);
                    let halted = t.tuple(&[halted_tag, any]);
                    let suspended = t.tuple(&[suspended_tag, any, continuation_surface]);
                    let two = t.union(done, halted);
                    t.union(two, suspended)
                };

                assert!(
                    t.is_subtype(&observed, &contract),
                    "the concrete suspended-return shape should already satisfy its declared contract: observed={} contract={}",
                    t.display(&observed),
                    t.display(&contract),
                );

                let refined = t.intersect(observed, contract);
                assert_eq!(
                    refined, observed,
                    "intersecting a subtype with its contract should be an identity, not a larger conjunction"
                );

                let repeated = t.intersect(refined, contract);
                assert_eq!(repeated, observed, "repeating the same contract meet should stay stable");
            }
        }
    };
}

macro_rules! impl_types_conformance_tests {
    ($key_mod:ident, $shape_mod:ident, $semantic_mod:ident, $closure_mod:ident, $ctor:expr) => {
        key_helper_conformance_tests!($key_mod, $ctor);
        seam_helper_conformance_tests!($shape_mod, $ctor);
        semantic_helper_conformance_tests!($semantic_mod, $ctor);
        closure_helper_conformance_tests!($closure_mod, $ctor);
    };
}

impl_types_conformance_tests!(
    types_key_helpers,
    types_shape_helpers,
    types_semantics,
    types_closure,
    Types::new()
);

// Tuple-clause emptiness must prune, not fan out.
//
// A tuple type minus a union of overlapping tuple negations drives
// `emptiness::phi_tuple`. Each negation below constrains exactly one coordinate
// (the others are `any`), so an unpruned phi recursion visits
// `arity ^ |negs|` leaves (4^14 here) before concluding — the shape that made
// 00277_enum_tier0_fixture burn >120s inside one `is_subtype` query. With
// empty-product and disjoint-negation pruning the same query is linear in the
// negation count. The intent captured: the ANSWERS are the emptiness semantics
// (unchanged), and the walk's step count, observed through the interning work
// counters, is pinned rather than any elapsed time.
#[test]
fn tuple_emptiness_under_many_overlapping_negations_is_tractable() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let elem = t.union(int, atom);
    let any = t.any();
    let none = t.none();
    let arity = 4;
    let big = t.tuple(&vec![elem; arity]);

    let mut cover = none;
    for i in 0..14 {
        let a = t.atom_lit(&format!("a{i}"));
        let mut elems = vec![any; arity];
        elems[i % arity] = a;
        let neg = t.tuple(&elems);
        cover = t.union(cover, neg);
    }

    let before = t.interning_work_stats().tuple_emptiness_steps;
    // `{int, int, int, int}` inhabits `big` and no negation covers it: the
    // difference is non-empty, so `big` is NOT a subtype of the cover.
    assert!(
        !t.is_subtype(&big, &cover),
        "an all-int tuple escapes every single-coordinate atom negation"
    );
    // And with a top tuple added, the cover is total: the difference IS empty.
    let full = t.tuple(&vec![any; arity]);
    let cover_full = t.union(cover, full);
    assert!(
        t.is_subtype(&big, &cover_full),
        "adding the top tuple covers everything"
    );
    let steps = t.interning_work_stats().tuple_emptiness_steps - before;
    assert_eq!(
        steps, 5,
        "tuple emptiness under many negations must visit a bounded number of walk steps, not arity^negations"
    );
}

// Projecting every field out of the same many-negation difference visits the
// inhabited pieces, ended early by saturation, rather than `arity ^ |negs|`
// leaves. The count is observed through the interning work counters; the
// emptiness walk on the same cover is pinned above at 7 steps.
#[test]
fn tuple_projection_under_many_overlapping_negations_is_tractable() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let elem = t.union(int, atom);
    let any = t.any();
    let none = t.none();
    let arity = 4;
    let big = t.tuple(&vec![elem; arity]);
    let mut cover = none;
    for i in 0..14 {
        let a = t.atom_lit(&format!("a{i}"));
        let mut elems = vec![any; arity];
        elems[i % arity] = a;
        let neg = t.tuple(&elems);
        cover = t.union(cover, neg);
    }
    let left = t.difference(big, cover);

    let before = t.interning_work_stats();
    let fields = t.tuple_projections(&left, arity);
    let after = t.interning_work_stats();
    let projection = after.tuple_projection_steps - before.tuple_projection_steps;
    for (i, field) in fields.iter().enumerate() {
        // A tuple whose field `i` is `a_j` for `j % 4 == i` is one of the negations.
        let mut expected = elem;
        for j in (i..14).step_by(arity) {
            let removed = t.atom_lit(&format!("a{j}"));
            expected = t.difference(expected, removed);
        }
        assert!(t.is_equivalent(field, &expected), "field {i} is {}", t.display(field));
    }
    assert_eq!(
        (after.tuple_emptiness_steps - before.tuple_emptiness_steps, projection),
        (0, 5),
        "projecting four fields visits a bounded number of walk steps, fewer than the 7 that deciding this difference's subtyping takes"
    );
}

// fz-go4.24 — the tuples axis of an interned descriptor is hygienic by
// construction: the clause product dedups (`A ∨ A = A`), drops clauses that are
// empty by construction (arity mismatch, empty coordinate — a product with an
// empty factor is `∅`), and the persistence boundary absorbs subsumed clauses
// (`A ⊆ B ⇒ A ∨ B = B`). Without this, evidence-join traffic accumulates
// garbage clauses unboundedly (00277 interned a 60-clause tuple DNF with 54
// provably-empty clauses) and every garbage clause doubles a `dnf_neg` factor.
mod tuple_dnf_hygiene {
    use super::*;

    /// A tuple difference whose cover differs in one coordinate is still one
    /// rectangle. Keeping the negated cover as a separate clause makes the
    /// same set intern apart from its direct coordinate-difference form.
    #[test]
    fn tuple_difference_normalizes_a_single_coordinate_cover() {
        let mut t = Types::new();
        let any = t.any();
        let false_ = t.bool_lit(false);
        let true_ = t.bool_lit(true);
        let boolean = t.union(false_, true_);

        let all_booleans = t.tuple(&[any, boolean]);
        let false_booleans = t.tuple(&[any, false_]);
        let through_difference = t.difference(all_booleans, false_booleans);
        let direct = t.tuple(&[any, true_]);

        assert_eq!(
            through_difference, direct,
            "the interning boundary must give equivalent tuple forms one identity"
        );
    }

    /// The clause product of two overlapping tuple unions yields the same
    /// merged clause from symmetric pairs; idempotence collapses them and
    /// absorption drops the clause the wider survivors already contain.
    #[test]
    fn intersect_product_dedups_and_absorbs() {
        let mut t = Types::new();
        let int = t.int();
        let any = t.any();
        let str_t = t.str_t();
        let float = t.float();

        let x = t.tuple(&[int, any]);
        let y = t.tuple(&[any, int]);
        let ss = t.tuple(&[str_t, str_t]);
        let ff = t.tuple(&[float, float]);

        let a = {
            let xy = t.union(x, y);
            t.union(xy, ss)
        };
        let b = {
            let yx = t.union(y, x);
            t.union(yx, ff)
        };
        let meet = t.intersect(a, b);

        // Product pairs: X∧Y = Y∧X = {int,int} (duplicate, and subsumed by
        // both survivors), X∧X = {int,any}, Y∧Y = {any,int}; every pair
        // involving {str,str} or {float,float} has an empty coordinate.
        let d = t.descr(&meet);
        assert_eq!(
            d.tuples.len(),
            2,
            "expected exactly the two live clauses {{int,any}} and {{any,int}}, got {}",
            t.display(&meet)
        );
        let expected = t.union(x, y);
        assert!(t.is_equivalent(&meet, &expected), "hygiene must not change the set");
    }

    /// Tuples of different arity are disjoint products: their conjunction is
    /// `∅` by construction and must not persist as a multi-pos clause.
    #[test]
    fn arity_mismatched_tuple_intersection_persists_no_clause() {
        let mut t = Types::new();
        let int = t.int();
        let one = t.tuple(&[int]);
        let two = t.tuple(&[int, int]);
        let meet = t.intersect(one, two);
        assert!(t.descr(&meet).tuples.is_empty(), "∅ must persist no tuple clause");
        assert!(t.is_empty(&meet));

        // A mixed-arity union intersect keeps exactly the matching arity.
        let three = t.tuple(&[int, int, int]);
        let a = t.union(one, two);
        let b = t.union(two, three);
        let meet = t.intersect(a, b);
        assert_eq!(t.descr(&meet).tuples.len(), 1);
        assert!(t.is_equivalent(&meet, &two));
    }

    /// `∏Aᵢ ∩ ∏Bᵢ = ∏(Aᵢ∩Bᵢ)`: one empty coordinate empties the product, so
    /// the merged clause is dropped instead of persisting provably-empty.
    #[test]
    fn empty_coordinate_tuple_intersection_persists_no_clause() {
        let mut t = Types::new();
        let int = t.int();
        let str_t = t.str_t();
        let a = t.tuple(&[int, int]);
        let b = t.tuple(&[str_t, int]);
        let meet = t.intersect(a, b);
        assert!(t.descr(&meet).tuples.is_empty(), "∅ must persist no tuple clause");
        assert!(t.is_empty(&meet));
    }

    /// Absorption at union: `A ⊆ B ⇒ A ∨ B = B`. Near-duplicate evidence-join
    /// clauses collapse instead of accumulating across fixpoint iterations.
    #[test]
    fn union_absorbs_subsumed_tuple_clauses() {
        let mut t = Types::new();
        let int = t.int();
        let str_t = t.str_t();
        let any = t.any();
        let narrow = t.tuple(&[int, int]);
        let wide_elem = t.union(int, str_t);
        let wide = t.tuple(&[wide_elem, any]);

        let joined = t.union(narrow, wide);
        assert_eq!(t.descr(&joined).tuples.len(), 1, "narrow ⊆ wide ⇒ narrow ∨ wide = wide");
        assert!(t.is_equivalent(&joined, &wide));

        // Symmetric order: the wider clause survives regardless of position.
        let joined = t.union(wide, narrow);
        assert_eq!(t.descr(&joined).tuples.len(), 1);
        assert!(t.is_equivalent(&joined, &wide));
    }
}

/// `A ∨ ∅ = A`, on every axis the DNF kernel carries.
mod empty_clause_hygiene {
    use super::*;

    /// One axis's witnesses: an alternative the subtrahend covers, one it does
    /// not, the subtrahend, and the reader for that axis's clause list.
    struct AxisCase {
        axis: &'static str,
        covered: Ty,
        survivor: Ty,
        cover: Ty,
        clause_count: fn(&Descr) -> usize,
    }

    /// A difference carves the axis it is taken on into one clause per
    /// alternative of the minuend. An alternative the subtrahend COVERS —
    /// covers without being spelled the same, so no `P ∧ ¬P` collapse
    /// applies — denotes nothing. Every axis drops that clause before an
    /// identity is assigned, so the difference persists as its survivor and
    /// nothing beside it.
    #[test]
    fn an_empty_clause_is_dropped_on_every_axis() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let float = t.float();
        let wide = t.union(int, bin);
        let key = MapKey::Atom("k".to_string());

        let cases = [
            AxisCase {
                axis: "tuples",
                covered: t.tuple(&[int]),
                survivor: t.tuple(&[float]),
                cover: t.tuple(&[wide]),
                clause_count: |d| d.tuples.len(),
            },
            AxisCase {
                axis: "lists",
                covered: t.non_empty_list(int),
                survivor: t.non_empty_list(float),
                cover: t.non_empty_list(wide),
                clause_count: |d| d.lists.len(),
            },
            AxisCase {
                axis: "resources",
                covered: t.resource(int),
                survivor: t.resource(float),
                cover: t.resource(wide),
                clause_count: |d| d.resources.len(),
            },
            AxisCase {
                axis: "funcs",
                covered: t.closure_lit(ClosureTarget(66), vec![int], 1),
                survivor: t.closure_lit(ClosureTarget(68), vec![float], 1),
                cover: t.closure_lit(ClosureTarget(66), vec![wide], 1),
                clause_count: |d| d.funcs.len(),
            },
            AxisCase {
                axis: "maps",
                covered: t.map(&[(key.clone(), int)]),
                survivor: t.map(&[(key.clone(), float)]),
                cover: t.map(&[(key, wide)]),
                clause_count: |d| d.maps.len(),
            },
        ];

        for case in cases {
            let carved = t.union(case.covered, case.survivor);
            let rest = t.difference(carved, case.cover);
            assert_eq!(
                (case.clause_count)(t.descr(&rest)),
                1,
                "{}: the covered alternative must not persist as an empty clause",
                case.axis
            );
            assert!(
                t.is_equivalent(&rest, &case.survivor),
                "{}: and the survivor is the whole answer",
                case.axis
            );
        }
    }
}

// fz-go4.25 — list-clause emptiness: exact-empty evidence must survive the
// positive elem fold.
//
// A list clause's positive fold tracks the element type of the NONEMPTY
// fragment of the intersection. An exact-empty sig (`elem: None`) admits no
// nonempty lists, so once one is folded the nonempty fragment is proven void
// — a later `elem: Some(_)` sig must not resurrect it. The old fold's single
// `Option<Descr>` cell used `None` for both "no evidence yet" and "fragment
// proven empty" (the unknown-is-not-none conflation), so
// `[exact_empty, list(int)]` folded to `Some(int)` and the clause
// `pos=[exact_empty, list(int)], neg=[list(atom)]` — which denotes ∅, since
// the positive intersection is exactly `{[]}` and `list(atom)` covers `[]` —
// was judged non-empty. Conservative direction only, but it poisons
// subtype/disjoint answers built on it.
//
// The tests drive the clause shapes through the public Ty algebra:
// `difference` uses the raw descriptor ops, so double negation stacks two
// positive sigs into one clause without the MergeSig collapse that
// `Types::intersect` applies.
mod list_clause_emptiness_matrix {
    use super::*;

    /// `pos=[p1, p2]` as ONE list clause: `p1 ∩ ¬¬p2` — the raw descriptor
    /// intersection concatenates positive sigs instead of merging them.
    fn stacked_pos(t: &mut Types, p1: Ty, p2: Ty) -> Ty {
        let any = t.any();
        let not_p2 = t.difference(any, p2);
        t.difference(p1, not_p2)
    }

    #[test]
    fn exact_empty_then_elem_sig_keeps_empty_evidence() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let e = t.empty_list();
        let li = t.list(int);
        let la = t.list(atom);

        // pos=[exact_empty, list(int)] denotes exactly {[]}: non-empty…
        let mixed = stacked_pos(&mut t, e, li);
        assert!(!t.is_empty(&mixed), "[] ∩ list(int) = {{[]}} is inhabited");
        // …and {[]} ⊆ list(atom) (which allows []), so the difference is ∅.
        let bad = t.difference(mixed, la);
        assert!(
            t.is_empty(&bad),
            "([] ∩ list(int)) \\ list(atom) = {{[]}} \\ list(atom) = ∅"
        );
        assert!(
            t.is_subtype(&mixed, &la),
            "[] ∩ list(int) = {{[]}} is a subtype of list(atom)"
        );
    }

    #[test]
    fn elem_sig_then_exact_empty_keeps_empty_evidence() {
        // Same clause, opposite fold order — pins the (inhabited, exact-empty)
        // arm as well as the (empty-evidence, elem) arm.
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let e = t.empty_list();
        let li = t.list(int);
        let la = t.list(atom);

        let mixed = stacked_pos(&mut t, li, e);
        assert!(!t.is_empty(&mixed), "list(int) ∩ [] = {{[]}} is inhabited");
        let bad = t.difference(mixed, la);
        assert!(
            t.is_empty(&bad),
            "(list(int) ∩ []) \\ list(atom) = {{[]}} \\ list(atom) = ∅"
        );
    }

    #[test]
    fn empty_list_minus_empty_list_is_empty() {
        // The audit's structurally-identical pair: P ∧ ¬P. The DNF builder's
        // hygiene drop already catches this shape; the answer is pinned here
        // so the semantic layer stays honest if that drop ever moves.
        let mut t = Types::new();
        let e = t.empty_list();
        let d = t.difference(e, e);
        assert!(t.is_empty(&d), "[] \\ [] = ∅");

        // Non-structural variant that reaches list_clause_empty: [] minus a
        // DIFFERENT sig that still covers [].
        let atom = t.atom();
        let la = t.list(atom);
        let d2 = t.difference(e, la);
        assert!(t.is_empty(&d2), "[] \\ list(atom) = ∅ (list(atom) allows [])");
    }

    // SOUNDNESS guards: the fix may only flip answers empty-ward for
    // genuinely-empty sets. These pin inhabited neighbors of the fixed cases
    // as non-empty — evidence that inhabited fragments are never dropped.
    #[test]
    fn inhabited_neighbors_stay_non_empty() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let e = t.empty_list();
        let li = t.list(int);
        let la = t.list(atom);
        let nea = t.non_empty_list(atom);

        // {[]} minus only the NONEMPTY atom lists keeps []: inhabited.
        let mixed = stacked_pos(&mut t, e, li);
        let keeps_nil = t.difference(mixed, nea);
        assert!(
            !t.is_empty(&keeps_nil),
            "{{[]}} \\ non_empty_list(atom) still contains []"
        );

        // list(int) \ list(atom) keeps every nonempty int list: inhabited.
        let ints_escape = t.difference(li, la);
        assert!(!t.is_empty(&ints_escape), "list(int) \\ list(atom) contains [1]");

        // And the fully-covered nonempty case still collapses: empty.
        let nei = t.non_empty_list(int);
        let covered = t.difference(nei, li);
        assert!(t.is_empty(&covered), "non_empty_list(int) \\ list(int) = ∅");
    }
}

mod smoke {
    use super::*;

    fn smoke_primitives_distinct(t: &mut Types) {
        let i = t.int();
        let f = t.float();
        let a = t.atom();
        assert!(t.is_disjoint(&i, &f), "int vs float must be disjoint");
        assert!(t.is_disjoint(&i, &a), "int vs atom must be disjoint");
        assert!(t.is_disjoint(&f, &a), "float vs atom must be disjoint");
        assert!(!t.is_disjoint(&i, &i), "int must overlap itself");
    }

    fn smoke_union_idempotent(t: &mut Types) {
        let i = t.int();
        let u = t.union(i, i);
        assert!(t.is_equivalent(&u, &i));
    }

    fn smoke_intersect_idempotent(t: &mut Types) {
        let i = t.int();
        let x = t.intersect(i, i);
        assert!(t.is_equivalent(&x, &i));
    }

    /// There is no `complement`: the lattice's primitive is `difference`,
    /// because the complement of a branded type is not representable (see
    /// `Descr::neg_structure`). Subtracting from `any` is the complement of an
    /// UNBRANDED type, which is what these smoke laws are about.
    fn complement(t: &mut Types, a: Ty) -> Ty {
        let any = t.any();
        t.difference(any, a)
    }

    fn smoke_complement_involution(t: &mut Types) {
        let i = t.int();
        let once = complement(t, i);
        let twice = complement(t, once);
        assert!(t.is_equivalent(&twice, &i));
    }

    fn smoke_de_morgan(t: &mut Types) {
        let i = t.int();
        let f = t.float();
        let u = t.union(i, f);
        let lhs = complement(t, u);
        let ni = complement(t, i);
        let nf = complement(t, f);
        let rhs = t.intersect(ni, nf);
        assert!(t.is_equivalent(&lhs, &rhs));
    }

    fn smoke_subtype_reflexive(t: &mut Types) {
        let i = t.int();
        assert!(t.is_subtype(&i, &i));
    }

    fn smoke_int_lit_in_int(t: &mut Types) {
        // A literal in type position means its kind: int_lit IS int. The
        // lattice cannot express a numeric singleton, by design.
        let i = t.int();
        let lit = t.int_lit(42);
        assert!(t.is_subtype(&lit, &i));
        assert!(t.is_subtype(&i, &lit));
    }

    fn smoke_nil_in_atom(t: &mut Types) {
        let n = t.nil();
        let a = t.atom();
        assert!(t.is_subtype(&n, &a));
    }

    fn smoke_top_bottom(t: &mut Types) {
        let top = t.any();
        let bot = t.none();
        assert!(t.is_empty(&bot));
        assert!(!t.is_equivalent(&bot, &top));
        assert!(!t.is_empty(&top));
    }

    fn smoke_tuple_element_disjoint(t: &mut Types) {
        let i = t.int();
        let a = t.atom();
        let ti = t.tuple(&[i]);
        let ta = t.tuple(&[a]);
        assert!(t.is_disjoint(&ti, &ta));
    }

    fn smoke_arrow_contravariance(t: &mut Types) {
        let any = t.any();
        let i = t.int();
        let wide = t.arrow(&[any], i);
        let arg = i;
        let narrow = t.arrow(slice::from_ref(&arg), i);
        assert!(t.is_subtype(&wide, &narrow));
    }

    fn smoke_list_covariance(t: &mut Types) {
        let i = t.int();
        let lit = t.int_lit(42);
        let l_lit = t.list(lit);
        let l_int = t.list(i);
        assert!(t.is_subtype(&l_lit, &l_int));
        assert!(t.is_subtype(&l_lit, &l_lit));
    }

    fn smoke_core_predicates(t: &mut Types) {
        let one = t.int_lit(1);
        let int = t.int();
        let float = t.float();
        let resource = t.resource(int);
        let nil = t.nil();
        let bool_t = t.bool();
        let atom_lit = t.atom_lit("ok");
        let atom = t.atom();
        let top = t.any();
        let bot = t.none();

        assert!(t.is_integer(&one));
        assert!(t.is_integer(&int));
        assert!(!t.is_integer(&float));
        assert!(
            !t.is_integer(&resource),
            "resource(integer) must stay a boxed resource value, not collapse into the raw integer lane",
        );
        assert!(t.is_floating(&float));
        assert!(!t.is_floating(&int));
        assert!(t.is_nil(&nil));
        assert!(!t.is_nil(&top));
        assert!(t.is_bool(&bool_t));
        assert!(!t.is_bool(&atom_lit));
        assert!(t.is_atom_type(&nil));
        assert!(t.is_atom_type(&bool_t));
        assert!(t.is_atom_type(&atom));
        assert!(!t.is_atom_type(&int));
        assert!(t.is_empty(&bot));
    }

    fn smoke_display_renders(t: &mut Types) {
        let i = t.int();
        let s = t.display(&i);
        assert_eq!(s, "int", "display should name the integer axis, not collapse it to any");
    }

    macro_rules! impl_smoke_suite {
        ($impl_name:ident, $ctor:expr) => {
            mod $impl_name {
                use super::*;

                #[test]
                fn primitives_distinct() {
                    smoke_primitives_distinct(&mut $ctor);
                }

                #[test]
                fn union_idempotent() {
                    smoke_union_idempotent(&mut $ctor);
                }

                #[test]
                fn intersect_idempotent() {
                    smoke_intersect_idempotent(&mut $ctor);
                }

                #[test]
                fn complement_involution() {
                    smoke_complement_involution(&mut $ctor);
                }

                #[test]
                fn de_morgan() {
                    smoke_de_morgan(&mut $ctor);
                }

                #[test]
                fn subtype_reflexive() {
                    smoke_subtype_reflexive(&mut $ctor);
                }

                #[test]
                fn int_lit_in_int() {
                    smoke_int_lit_in_int(&mut $ctor);
                }

                #[test]
                fn nil_in_atom() {
                    smoke_nil_in_atom(&mut $ctor);
                }

                #[test]
                fn top_bottom() {
                    smoke_top_bottom(&mut $ctor);
                }

                #[test]
                fn tuple_element_disjoint() {
                    smoke_tuple_element_disjoint(&mut $ctor);
                }

                #[test]
                fn arrow_contravariance() {
                    smoke_arrow_contravariance(&mut $ctor);
                }

                #[test]
                fn list_covariance() {
                    smoke_list_covariance(&mut $ctor);
                }

                #[test]
                fn core_predicates() {
                    smoke_core_predicates(&mut $ctor);
                }

                #[test]
                fn display_renders() {
                    smoke_display_renders(&mut $ctor);
                }
            }
        };
    }

    impl_smoke_suite!(types, Types::new());
}

/// fz-kdt.80 — the interned DNF carries no exact-duplicate clause on any axis.
///
/// The activation key is supposed to be a join homomorphism: keying the union
/// of two evidence rows must give the same key as keying either row, whenever
/// the key language cannot tell them apart. `erase_closure_identity` is the
/// step that makes two branded closures indistinguishable — and the union it
/// erases carries one funcs clause per brand. Erasing the brands in place
/// leaves `A ∨ A`, which interns as a DIFFERENT `Ty` than `A` unless the
/// persistence boundary collapses it.
mod erased_closure_dnf_hygiene {
    use super::*;

    /// Two closures over one declared surface, differing only in brand.
    fn branded_pair(t: &mut Types) -> (Ty, Ty) {
        let int = t.int();
        let nil = t.nil();
        let surface = t.arrow(&[int], nil);
        let left = t.closure_lit(ClosureTarget(3), vec![], 1);
        let right = t.closure_lit(ClosureTarget(4), vec![], 1);
        let left = t.intersect(left, surface);
        let right = t.intersect(right, surface);
        (left, right)
    }

    #[test]
    fn erasing_two_brands_of_one_surface_leaves_one_funcs_clause() {
        let mut t = Types::new();
        let (left, right) = branded_pair(&mut t);
        let joined = t.union(left, right);
        assert_eq!(
            t.descr(&joined).funcs.len(),
            2,
            "the brands are distinguishable before erasure, so the union keeps both clauses"
        );

        let erased = t.erase_closure_identity(&joined);
        assert_eq!(
            t.descr(&erased).funcs.len(),
            1,
            "A ∨ A = A: erasing the only distinguishing field must not leave two copies, got {}",
            t.display(&erased)
        );
        assert_eq!(
            erased,
            t.erase_closure_identity(&left),
            "and the collapsed union must be the very same interned id as either erased arm"
        );
    }

    #[test]
    fn the_activation_key_of_an_erased_union_is_the_key_of_each_arm() {
        let mut t = Types::new();
        let (left, right) = branded_pair(&mut t);
        let joined = t.union(left, right);

        let key_of = |t: &mut Types, ty: Ty| {
            let erased = t.erase_closure_identity(&ty);
            t.activation_arrow(&[erased])
        };
        let left_key = key_of(&mut t, left);
        let right_key = key_of(&mut t, right);
        let joined_key = key_of(&mut t, joined);

        assert_eq!(left_key, right_key, "same surface, erased brand: one key");
        assert_eq!(
            joined_key, left_key,
            "the key must be a join homomorphism where the key language cannot see the difference"
        );
    }
}

/// fz-kdt.105 — a union's interned identity is its DENOTATION, not the order
/// its clauses arrived in.
///
/// `dnf_union` concatenates clause lists, so `A ∨ B` and `B ∨ A` reach the
/// interner as two different `Vec<Conj<_>>` and hash to two different `Descr`s.
/// Two `Ty`s for one set means the ACTIVATION KEY built from them differs too,
/// so which specializations exist becomes a function of the scheduler's arrival
/// order rather than of the program. The shape below is the one the reduce
/// bridge actually joins: `{:cont, list(int)} | {:halt, int}`.
mod union_clause_order {
    use super::*;

    fn cont_and_halt(t: &mut Types) -> (Ty, Ty) {
        let int = t.int();
        let ints = t.list(int);
        let cont = t.atom_lit("cont");
        let halt = t.atom_lit("halt");
        let cont_arm = t.tuple(&[cont, ints]);
        let halt_arm = t.tuple(&[halt, int]);
        (cont_arm, halt_arm)
    }

    #[test]
    fn a_union_interns_to_one_type_whichever_arm_arrives_first() {
        let mut t = Types::new();
        let (cont, halt) = cont_and_halt(&mut t);
        let forward = t.union(cont, halt);
        let backward = t.union(halt, cont);
        assert_eq!(
            forward,
            backward,
            "one denotation, one interned id: got {} vs {}",
            t.display(&forward),
            t.display(&backward)
        );
    }

    #[test]
    fn the_activation_key_of_a_union_does_not_depend_on_arm_order() {
        let mut t = Types::new();
        let (cont, halt) = cont_and_halt(&mut t);
        let forward = t.union(cont, halt);
        let backward = t.union(halt, cont);

        // `from_inputs` addresses its inputs, and the addresser numbers a tuple
        // union's alternatives by CLAUSE POSITION (`AddrStep::Variant`), so one
        // key for both arms is also the assertion that the variant numbering —
        // and every `a0_uK_…` var name derived from it — follows canonical
        // order rather than arrival order.
        let key_of = |t: &mut Types, ty: Ty| t.activation_arrow(&[ty]);
        let forward_key = key_of(&mut t, forward);
        let backward_key = key_of(&mut t, backward);
        assert_eq!(
            forward_key, backward_key,
            "the specialization a callee gets must be a function of the type it is passed, \
             not of which branch the scheduler ran first"
        );
    }
}

/// One tuple union has many carvings, and they are one type.
///
/// A DNF axis stores a union of rectangles, and the same set of tuples can be
/// cut into rectangles more than one way. No clause-by-clause rule sees it —
/// neither carving's clauses contain the other's — so the axis needs a rewrite
/// both carvings reach.
mod tuple_carving_fusion {
    use super::*;

    /// Two rectangles that agree on every coordinate but one are one rectangle
    /// over the union of that coordinate: `{A,C} ∨ {B,C}` is exactly
    /// `{A∨B, C}`. This is the shape a tagged-union ladder grows in, so fusing
    /// it turns width growth into depth growth.
    #[test]
    fn two_carvings_of_one_tuple_union_intern_once() {
        let mut t = Types::new();
        let int = t.int();
        let ints = t.list(int);
        let false_ = t.bool_lit(false);
        let true_ = t.bool_lit(true);

        let carved = {
            let with_false = t.tuple(&[ints, false_]);
            let with_true = t.tuple(&[ints, true_]);
            t.union(with_false, with_true)
        };
        let fused = {
            let either = t.union(false_, true_);
            t.tuple(&[ints, either])
        };
        assert_eq!(
            carved,
            fused,
            "one union of pairs, one interned id: got {} vs {}",
            t.display(&carved),
            t.display(&fused)
        );
        assert_eq!(t.descr(&carved).tuples.len(), 1, "and it is one rectangle");
    }

    /// Two carvings that differ in BOTH coordinates meet only by widening a
    /// coordinate to the axis union and keeping the step while the rectangle
    /// stays inside that union. The extra pair `{[], []}` the second carving
    /// names is already in the first carving's own first rectangle.
    #[test]
    fn two_carvings_that_overlap_differently_intern_once() {
        let mut t = Types::new();
        let int = t.int();
        let ints = t.list(int);
        let empty = t.empty_list();
        let non_empty = t.non_empty_list(int);

        let narrow = {
            let left = t.tuple(&[ints, empty]);
            let right = t.tuple(&[empty, non_empty]);
            t.union(left, right)
        };
        let wide = {
            let left = t.tuple(&[ints, empty]);
            let right = t.tuple(&[empty, ints]);
            t.union(left, right)
        };
        assert!(t.is_equivalent(&narrow, &wide), "the two carvings denote one set");
        assert_eq!(
            narrow,
            wide,
            "one denotation, one interned id: got {} vs {}",
            t.display(&narrow),
            t.display(&wide)
        );
    }
}

/// One absorber for every axis a denotation fully describes.
///
/// The callable axis is not among them; `types::axis` states why.
mod clause_absorption {
    use super::*;

    /// A clause no SINGLE sibling contains, but the two of them together do.
    /// This is what union coverage buys over pairwise containment, and it is
    /// the case a per-axis subsumption rule cannot see.
    #[test]
    fn a_clause_two_siblings_cover_between_them_is_dropped() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let float = t.float();
        let int_or_bin = t.union(int, bin);

        // {int|binary, float} is inside {int, float} ∨ {binary, float} and
        // inside neither alone.
        let covered = t.tuple(&[int_or_bin, float]);
        let left = t.tuple(&[int, float]);
        let right = t.tuple(&[bin, float]);
        assert!(!t.is_subtype(&covered, &left) && !t.is_subtype(&covered, &right));

        let siblings = t.union(left, right);
        let joined = t.union(siblings, covered);
        assert_eq!(
            t.descr(&joined).tuples.len(),
            1,
            "the two siblings fuse and swallow the clause: {}",
            t.display(&joined)
        );
        assert!(t.is_equivalent(&joined, &siblings));

        // A list that admits `[]` is inside `[] ∨ non_empty_list(int)` and
        // inside neither alone.
        let empty = t.empty_list();
        let non_empty = t.non_empty_list(int);
        let whole = t.list(int);
        assert!(!t.is_subtype(&whole, &empty) && !t.is_subtype(&whole, &non_empty));
        let shapes = t.union(empty, non_empty);
        assert_eq!(shapes, whole, "the two shapes ARE the possibly-empty list");
    }

    /// An axis whose clauses between them cover it IS its top, and there is ONE
    /// spelling of that top: the contentless clause, the same one `Descr::any()`
    /// writes. A second spelling would be a second identity for one set.
    #[test]
    fn an_axis_its_clauses_cover_becomes_the_contentless_clause() {
        let mut t = Types::new();
        let any = t.any();

        let every_list = {
            let empty = t.empty_list();
            let non_empty = t.cons(any, any);
            t.union(empty, non_empty)
        };
        assert_eq!(every_list, t.any_list(), "one set of lists, one id");
        assert!(
            t.descr(&every_list).lists.iter().all(Conj::is_top),
            "the top is the contentless clause: {:?}",
            t.descr(&every_list).lists
        );
        assert_eq!(t.display(&every_list), "[any | any]", "and a type a user could write");
        let proper = t.list(any);
        assert!(
            !t.descr(&proper).lists.iter().all(Conj::is_top),
            "every PROPER list is not every list: `[1 | 2]` is a list"
        );
        assert_eq!(
            t.list_element_type(&every_list),
            any,
            "a reader projecting the element still finds one"
        );

        let every_resource = t.resource(any);
        assert!(t.descr(&every_resource).resources.iter().all(Conj::is_top));
        assert_eq!(t.display(&every_resource), "resource(any)");
        assert_eq!(t.resource_payload_type(&every_resource), any);

        // A single positive clause on the other two axes is never their top:
        // a positive tuple sig fixes an arity and a positive map sig fixes a
        // tag, and both are unbounded.
        let pair = t.tuple(&[any, any]);
        assert_eq!(t.descr(&pair).tuples.len(), 1);
        assert!(!t.descr(&pair).tuples[0].pos.is_empty(), "a tuple axis keeps its sig");
        let key = MapKey::Atom("k".to_string());
        let open = t.map(&[(key, any)]);
        assert!(!t.descr(&open).maps[0].pos.is_empty(), "a map axis keeps its sig");
    }

    /// One spelling means `any` stays `any`: unioning it with a type it already
    /// contains cannot mint a second identity for the whole lattice.
    #[test]
    fn any_absorbs_what_it_already_contains() {
        let mut t = Types::new();
        let any = t.any();
        let int = t.int();
        let key = MapKey::Atom("k".to_string());
        let operands = [
            t.list(any),
            t.resource(any),
            t.list(int),
            t.tuple(&[any, any]),
            t.map(&[(key, any)]),
            t.empty_list(),
            int,
        ];
        for operand in operands {
            let joined = t.union(any, operand);
            assert_eq!(
                joined,
                any,
                "any | {} minted a second identity for the whole lattice: {}",
                t.display(&operand),
                t.display(&joined)
            );
            assert!(t.descr(&joined).looks_full(), "and it must still LOOK full");
        }
    }

    /// The list top written the long way round and the list top written as a
    /// single sig are one descriptor, so they are one id.
    #[test]
    fn the_axis_top_has_one_spelling_however_it_is_built() {
        let mut t = Types::new();
        let any = t.any();

        let by_sig = t.any_list();
        let by_shapes = {
            let empty = t.empty_list();
            let non_empty = t.cons(any, any);
            t.union(empty, non_empty)
        };
        let by_clause = t.intern(Descr {
            lists: vec![Conj::top()],
            ..Descr::unbranded()
        });
        assert_eq!(by_sig, by_shapes);
        assert_eq!(by_sig, by_clause, "the widest sig IS the contentless clause");

        let resource_by_sig = t.resource(any);
        let resource_by_clause = t.intern(Descr {
            resources: vec![Conj::top()],
            ..Descr::unbranded()
        });
        assert_eq!(resource_by_sig, resource_by_clause);
    }

    /// `any` has more than one descriptor, because the callable axis is left
    /// unabsorbed at intern: `f ∨ ¬f` is every callable in two clauses, so a
    /// descriptor carrying it denotes everything without LOOKING full.
    ///
    /// A structural reading of "is this element everything" would then answer
    /// no for that spelling, `[x]` would keep its sig clause while `[any]`
    /// became the contentless one, and one set of lists would take two ids and
    /// two canonical forms — a false difference from the oracle
    /// `canon_is_faithful_over_the_full_arena_of_both_target_fixtures` exists
    /// to forbid. So the question goes to `Descr::is_full`, which falls through
    /// to the calculator, and the same rule answers the resource axis.
    #[test]
    fn an_element_that_is_any_written_another_way_still_reaches_the_axis_top() {
        let mut t = Types::new();
        let any = t.any();
        let int = t.int();
        let arrow = t.arrow(&[int], int);
        let every_value = {
            let rest = t.difference(any, arrow);
            t.union(rest, arrow)
        };
        assert_ne!(
            t.descr(&every_value).funcs.len(),
            1,
            "the reproducer needs the unabsorbed callable axis; got {}",
            t.display(&every_value)
        );
        assert!(t.is_equivalent(&every_value, &any), "but it must still BE any");

        let labels = |_: ClosureTarget| String::new();
        let mut canon = TyCanon::new(&labels);

        let (widest, top) = (t.possibly_empty_cons(every_value, every_value), t.any_list());
        assert_eq!(
            widest,
            top,
            "one set of lists, one id: {} vs {}",
            t.display(&widest),
            t.display(&top)
        );
        assert_eq!(canon.render(&t, widest), canon.render(&t, top));

        let (widest, top) = (t.resource(every_value), t.resource(any));
        assert_eq!(widest, top, "and one set of resources: {}", t.display(&widest));
        assert_eq!(canon.render(&t, widest), canon.render(&t, top));
    }

    /// A finite union of POSITIVE-ONLY tuple or map clauses never covers its
    /// axis: a positive tuple sig fixes an arity and a positive map sig fixes a
    /// tag, and both are unbounded. A clause carrying a NEGATIVE factor is a
    /// different shape — `A ∨ ¬A` is every value of the kind, whatever `A` is —
    /// and no structural rule reads it, so the exact calculator question
    /// decides. All four axes then reach the one spelling of their top.
    #[test]
    fn a_clause_and_its_complement_are_the_whole_axis() {
        let mut t = Types::new();
        let any = t.any();
        let int = t.int();

        let every_tuple = t.intern(Descr {
            tuples: vec![Conj::top()],
            ..Descr::unbranded()
        });
        let pair = t.tuple(&[any, any]);
        let carved = t.difference(every_tuple, pair);
        let joined = t.union(carved, pair);
        assert_eq!(
            joined,
            every_tuple,
            "the pairs and everything that is not a pair are every tuple: {}",
            t.display(&joined)
        );

        let every_map = t.intern(Descr {
            maps: vec![Conj::top()],
            ..Descr::unbranded()
        });
        let open = t.map(&[(MapKey::Atom("k".to_string()), any)]);
        let carved = t.difference(every_map, open);
        let joined = t.union(carved, open);
        assert_eq!(joined, every_map, "got {}", t.display(&joined));

        let every_list = t.any_list();
        let ints = t.list(int);
        let carved = t.difference(every_list, ints);
        let joined = t.union(carved, ints);
        assert_eq!(joined, every_list, "got {}", t.display(&joined));

        let every_resource = t.resource(any);
        let int_resource = t.resource(int);
        let carved = t.difference(every_resource, int_resource);
        let joined = t.union(carved, int_resource);
        assert_eq!(joined, every_resource, "got {}", t.display(&joined));
    }

    /// Absorption rewrites a descriptor to a semantically equal one, and
    /// "equal" means equal under the relation the calculator answers with. On
    /// the resource axis that relation is narrower than reading a resource as
    /// a set of payloads: the kernel decides a resource clause carrying
    /// negatives by asking whether a SINGLE negative swallows the payload
    /// (`emptiness::resource_clause_empty`), never whether their union does.
    /// So `resource(:a|:b)` is NOT inside
    /// `resource(:a|:c) ∨ resource(:b|:c)`, and an axis rule that folded the
    /// payloads would drop it and leave a union that does not contain its own
    /// operand.
    #[test]
    fn a_resource_union_keeps_a_clause_no_single_sibling_contains() {
        let mut t = Types::new();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let c = t.atom_lit("c");
        let (ab, ac, bc) = (t.union(a, b), t.union(a, c), t.union(b, c));
        let (rab, rac, rbc) = (t.resource(ab), t.resource(ac), t.resource(bc));

        let siblings = t.union(rac, rbc);
        assert!(
            !t.is_subtype(&rab, &siblings),
            "the calculator's own relation: {} is not inside {}",
            t.display(&rab),
            t.display(&siblings)
        );

        let joined = t.union(siblings, rab);
        assert_eq!(t.descr(&joined).resources.len(), 3, "got {}", t.display(&joined));
        assert!(
            t.is_subtype(&rab, &joined),
            "a union must contain the operand it was built from"
        );
    }

    /// The other half of the same rule: one sibling containing the clause
    /// alone is exactly when a resource clause is absorbed, and it still is.
    #[test]
    fn a_resource_clause_one_sibling_contains_is_dropped() {
        let mut t = Types::new();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let c = t.atom_lit("c");
        let ab = t.union(a, b);
        let abc = t.union(ab, c);
        let (rab, rabc) = (t.resource(ab), t.resource(abc));

        let joined = t.union(rab, rabc);
        assert_eq!(joined, rabc, "got {}", t.display(&joined));
    }

    /// And the axis top follows the same relation. `resource(int)` and
    /// `resource(not int)` partition the payloads between them, but under the
    /// kernel's containment their union is not every resource, so the axis
    /// does not saturate and keeps both clauses.
    #[test]
    fn two_resource_clauses_that_partition_the_payload_are_not_every_resource() {
        let mut t = Types::new();
        let any = t.any();
        let int = t.int();
        let not_int = t.difference(any, int);
        let split = {
            let lhs = t.resource(int);
            let rhs = t.resource(not_int);
            t.union(lhs, rhs)
        };
        assert_eq!(t.descr(&split).resources.len(), 2, "got {}", t.display(&split));

        let every_resource = t.resource(any);
        assert!(
            !t.is_subtype(&every_resource, &split),
            "the calculator says the split is not every resource, so the axis must not say it is"
        );
    }
}

/// A clause is its factor SET: `A ∧ B` and `B ∧ A` are one clause.
///
/// `Conj::pos` grows as the clause product walks its operands, so an
/// intersection whose factors cannot merge into one signature records them in
/// arrival order. Two arrivals then reach the interner as two different
/// `Vec<Conj<_>>`, hash to two different `Descr`s, and are handed two `Ty`s for
/// one set of values — the same schedule dependence clause order carries, one
/// level down.
mod clause_factor_order {
    use super::*;

    /// Taking two arrows away from the functions leaves one clause holding
    /// both as negative factors, in whichever order they were taken.
    #[test]
    fn two_factor_orders_of_one_difference_intern_once() {
        let mut t = Types::new();
        let int = t.int();
        let fun = t.fun_top();
        let unary = t.arrow(&[int], int);
        let binary = t.arrow(&[int, int], int);

        let less_unary = t.difference(fun, unary);
        let forward = t.difference(less_unary, binary);
        let less_binary = t.difference(fun, binary);
        let backward = t.difference(less_binary, unary);

        let clauses = &t.descr(&forward).funcs;
        assert_eq!(clauses.len(), 1, "one clause");
        assert_eq!(clauses[0].neg.len(), 2, "holding both arrows as factors");
        assert_eq!(
            forward,
            backward,
            "one denotation, one interned id: got {} vs {}",
            t.display(&forward),
            t.display(&backward)
        );
    }

    /// Two arrows of different arity share no function, so their meet is the
    /// one empty type whichever operand arrives first.
    #[test]
    fn arrows_of_two_arities_meet_in_nothing_in_either_order() {
        let mut t = Types::new();
        let int = t.int();
        let unary = t.arrow(&[int], int);
        let binary = t.arrow(&[int, int], int);

        let forward = t.intersect(unary, binary);
        let backward = t.intersect(binary, unary);

        assert!(t.is_empty(&forward), "got {}", t.display(&forward));
        assert_eq!(forward, backward, "one denotation, one interned id");
    }
}

/// fz-kdt.198 — the documented brand law, as pins.
///
/// `.agents/docs/set-theoretic-types.md` states it in one line: `utf8 <:
/// binary` because a brand is a nominal REFINEMENT of its inner — the same
/// structure, with the `brands` slot narrowed — while a plain `binary` is not
/// a `utf8` because its slot is unconstrained. Every consumer of the lattice
/// inherits the direction: a `@spec` position declared `binary` must accept a
/// `utf8` argument, and a position declared `utf8` must reject a bare
/// `binary`.
mod brand_lattice_law {
    use super::*;

    fn meters(t: &mut Types) -> Ty {
        let int = t.int();
        t.mint_brand(int, "Meters")
    }

    fn feet(t: &mut Types) -> Ty {
        let int = t.int();
        t.mint_brand(int, "Feet")
    }

    fn utf8(t: &mut Types) -> Ty {
        let bin = t.str_t();
        t.mint_brand(bin, "utf8")
    }

    #[test]
    fn a_brand_is_a_subtype_of_its_inner() {
        let mut t = Types::new();
        let int = t.int();
        let meters = meters(&mut t);
        assert!(
            t.is_subtype(&meters, &int),
            "Meters refines int, so it is inside int; got Meters = {}",
            t.display(&meters)
        );
    }

    #[test]
    fn the_inner_is_not_a_subtype_of_the_brand() {
        let mut t = Types::new();
        let int = t.int();
        let meters = meters(&mut t);
        assert!(
            !t.is_subtype(&int, &meters),
            "a bare int lacks the tag, so it is NOT a Meters; got Meters = {}",
            t.display(&meters)
        );
    }

    #[test]
    fn utf8_is_a_subtype_of_binary() {
        let mut t = Types::new();
        let bin = t.str_t();
        let utf8 = utf8(&mut t);
        assert!(t.is_subtype(&utf8, &bin), "utf8 = {}", t.display(&utf8));
    }

    #[test]
    fn binary_is_not_a_subtype_of_utf8() {
        let mut t = Types::new();
        let bin = t.str_t();
        let utf8 = utf8(&mut t);
        assert!(!t.is_subtype(&bin, &utf8), "utf8 = {}", t.display(&utf8));
    }

    /// One value carries at most one brand — the language rule — so two brands
    /// over one inner are lattice-disjoint. `Positive and Even` is never,
    /// silently; there is no intersection type expression to write it with.
    #[test]
    fn two_brands_of_one_inner_are_disjoint() {
        let mut t = Types::new();
        let meters = meters(&mut t);
        let feet = feet(&mut t);
        let met = t.intersect(meters, feet);
        assert!(t.is_empty(&met), "Meters and Feet met at {}", t.display(&met));
        assert!(t.is_disjoint(&meters, &feet));
    }

    /// Subtracting a brand from its inner leaves the un-branded ints (and
    /// every OTHER brand of int) — it must not empty the inner.
    #[test]
    fn subtracting_a_brand_from_its_inner_leaves_the_inner() {
        let mut t = Types::new();
        let int = t.int();
        let meters = meters(&mut t);
        let rest = t.difference(int, meters);
        assert!(
            !t.is_empty(&rest),
            "int minus Meters must still hold a bare int; got {}",
            t.display(&rest)
        );
    }

    /// `opaque` mints through the same `mint_brand` call as `refines`, so an
    /// opaque type obeys the brand law stated for `Meters`/`utf8` above.
    #[test]
    fn opaque_over_integer_is_a_subtype_of_integer() {
        let mut t = Types::new();
        let int = t.int();
        let handle = t.mint_brand(int, "Handle");
        assert!(
            t.is_subtype(&handle, &int),
            "an opaque type mints a brand over its inner, so it stays inside int; got Handle = {}",
            t.display(&handle)
        );
    }

    #[test]
    fn integer_is_not_a_subtype_of_an_opaque_over_integer() {
        let mut t = Types::new();
        let int = t.int();
        let handle = t.mint_brand(int, "Handle");
        assert!(
            !t.is_subtype(&int, &handle),
            "a bare int lacks the opaque tag, so it is NOT a Handle; got Handle = {}",
            t.display(&handle)
        );
    }

    #[test]
    fn a_brand_is_equivalent_only_to_itself() {
        let mut t = Types::new();
        let int = t.int();
        let a = meters(&mut t);
        let b = meters(&mut t);
        assert_eq!(a, b, "one brand over one inner interns once");
        assert!(t.is_equivalent(&a, &b));
        assert!(!t.is_equivalent(&a, &int), "Meters is strictly inside int");
        let feet = feet(&mut t);
        assert!(!t.is_equivalent(&a, &feet));
    }

    /// A refinement is not a union: `Meters` denotes SOME ints, so rendering
    /// it as `int | Meters` reads as a supertype of `int`.
    #[test]
    fn a_brand_renders_as_a_refinement_not_a_union() {
        let mut t = Types::new();
        let meters = meters(&mut t);
        let shown = t.display(&meters);
        assert_eq!(shown, "Meters(int)", "a refinement wraps its inner");
    }

    /// The union of a brand and its inner is the inner: nothing is added.
    #[test]
    fn joining_a_brand_with_its_inner_is_the_inner() {
        let mut t = Types::new();
        let int = t.int();
        let meters = meters(&mut t);
        let joined = t.union(meters, int);
        assert!(
            t.is_equivalent(&joined, &int),
            "Meters | int = int; got {}",
            t.display(&joined)
        );
    }

    /// The law has to survive a structural position, because that is where a
    /// call's argument tuple meets a declared parameter tuple.
    #[test]
    fn the_law_holds_inside_a_tuple() {
        let mut t = Types::new();
        let int = t.int();
        let meters = meters(&mut t);
        let branded_pair = t.tuple(&[meters, int]);
        let plain_pair = t.tuple(&[int, int]);
        assert!(
            t.is_subtype(&branded_pair, &plain_pair),
            "{{Meters, int}} <: {{int, int}}; got {}",
            t.display(&branded_pair)
        );
        assert!(
            !t.is_subtype(&plain_pair, &branded_pair),
            "{{int, int}} is not {{Meters, int}}; got {}",
            t.display(&plain_pair)
        );
    }

    /// Typing is brand-aware; the runtime is brand-blind (fz-bsx). Both still
    /// hold with the refinement direction fixed.
    #[test]
    fn the_runtime_stays_brand_blind() {
        let mut t = Types::new();
        let bin = t.str_t();
        let int = t.int();
        let utf8 = utf8(&mut t);
        assert!(!t.is_value_disjoint(&utf8, &bin), "== between a utf8 and a binary runs");
        assert!(t.is_value_disjoint(&utf8, &int));
        assert!(
            !t.is_disjoint(&bin, &utf8),
            "typing keeps them overlapping: a utf8 IS one of the binaries"
        );
    }

    /// The runtime reading is the type with every brand erased: `utf8` is a
    /// `binary`, and a value that is not a brand reads as itself.
    #[test]
    fn the_runtime_reading_of_a_brand_is_its_inner() {
        let mut t = Types::new();
        let bin = t.str_t();
        let int = t.int();
        let utf8 = utf8(&mut t);
        let utf8_or_int = t.union(utf8, int);
        let bin_or_int = t.union(bin, int);

        assert_eq!(t.runtime_reading(&utf8), bin);
        assert_eq!(t.runtime_reading(&bin), bin);
        assert_eq!(t.runtime_reading(&utf8_or_int), bin_or_int);
    }

    /// A clause's domain is the union over every instantiation of its free
    /// variables: a variable under an arrow's parameter reads as `none`, so
    /// `(t) -> nil` is the arrow every instantiation's callable fits.
    #[test]
    fn the_clause_domain_reads_a_free_variable_under_an_arrow_parameter_as_none() {
        let mut t = Types::new();
        let var = t.type_var(TypeVarId(0));
        let nil = t.nil();
        let int = t.int();
        let none = t.none();
        let domain = t.arrow(&[var], nil);
        let expected = t.arrow(&[none], nil);

        let read = t.clause_domain_envelope(domain, &Sigma::default());

        assert_eq!(read, expected, "got {}", t.display(&read));
        let int_to_nil = t.arrow(&[int], nil);
        assert!(t.is_subtype(&int_to_nil, &read));
        assert!(t.is_disjoint(&int, &read));
        assert_eq!(t.narrow_to_clause_domain(int_to_nil, read), int_to_nil);
    }

    #[test]
    fn the_clause_domain_reads_a_covariant_free_variable_as_any() {
        let mut t = Types::new();
        let var = t.type_var(TypeVarId(0));
        let int = t.int();
        let any = t.any();
        let none = t.none();
        let pair = t.tuple(&[int, var]);
        let identity = t.arrow(&[var], var);

        let pair_read = t.clause_domain_envelope(pair, &Sigma::default());
        let identity_read = t.clause_domain_envelope(identity, &Sigma::default());

        assert_eq!(pair_read, t.tuple(&[int, any]));
        assert_eq!(identity_read, t.arrow(&[none], any));
    }

    /// A brand inside a structure is just as invisible to the running program
    /// as one at the top.
    #[test]
    fn the_runtime_reading_erases_a_brand_inside_a_tuple_and_a_list() {
        let mut t = Types::new();
        let bin = t.str_t();
        let int = t.int();
        let utf8 = utf8(&mut t);
        let branded_pair = t.tuple(&[utf8, int]);
        let plain_pair = t.tuple(&[bin, int]);
        let branded_list = t.list(utf8);
        let plain_list = t.list(bin);

        assert_eq!(t.runtime_reading(&branded_pair), plain_pair);
        assert_eq!(t.runtime_reading(&branded_list), plain_list);
    }

    /// fz-kdt.198 / fz-kdt.192 probe X5 — the arrow matcher at a branded
    /// argument.
    ///
    /// `({int, a}) :: a` applied to `{Meters, int}` must answer `Known` with
    /// `a := int`: `Meters` is inside `int`, so the first coordinate fits and
    /// the second binds the variable. Under the refinement law the verdict
    /// follows from the lattice rather than from an overlap accident, which is
    /// what lets fz-kdt.192 replace the pattern-derived witness with the raw
    /// argument and keep this answer.
    #[test]
    fn the_arrow_matcher_admits_a_branded_coordinate_at_its_inner() {
        let mut t = Types::new();
        let int = t.int();
        let meters = t.mint_brand(int, "Meters");
        let var = t.type_var(TypeVarId(0));
        let param = t.tuple(&[int, var]);
        let arg = t.tuple(&[meters, int]);

        let outcome = t.match_arrow(&[param], &var, &BTreeMap::new(), &[arg]);
        let ArrowMatch::Known { result, .. } = outcome else {
            panic!("expected Known for {{Meters, int}} at ({{int, a}}) :: a, got {outcome:?}");
        };
        assert_eq!(result, int, "a := int; got {}", t.display(&result));
    }

    /// KNOWN-WRONG PIN — the one place this encoding is not exact, owned by
    /// fz-kdt.203.
    ///
    /// A descriptor holds ONE (structure, brand-slot) rectangle and `union` is
    /// the pointwise hull of both factors. That is exact whenever the operands
    /// agree on one factor (`Meters | int = int`, `Meters | Feet`), but ANY
    /// union whose operands disagree on BOTH factors releases the slot to top
    /// and loses the brand entirely. It takes only ONE brand to reach:
    /// `utf8 | nil` is the shape every optional `@spec` is written in, and it
    /// admits a bare binary. HEAD admits the same program, so this is strictly
    /// smaller than the inverted order it replaces, and it is a missed
    /// diagnostic rather than a miscompile (brands are erased before the
    /// backend). The cure is a descriptor holding a union of rectangles — the
    /// slot pushed down onto the per-axis DNF clauses — which is a data-model
    /// change, not a patch: see fz-kdt.203, where these two `is_subtype`
    /// answers flipping to `false` is the red-first signal.
    #[test]
    fn a_union_that_disagrees_on_both_factors_releases_the_brand_slot() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let meters = t.mint_brand(int, "Meters");
        let utf8 = t.mint_brand(bin, "utf8");

        // ONE brand is enough: `@spec take(utf8 | nil)` accepts a bare binary.
        let nil = t.nil();
        let optional = t.union(utf8, nil);
        assert_eq!(t.display(&optional), "binary | :nil", "the slot is released to top");
        assert!(
            t.is_subtype(&bin, &optional),
            "KNOWN-WRONG (fz-kdt.203): a bare binary is inside {}",
            t.display(&optional)
        );

        // Two brands widen the same way, pairing each slot with each structure.
        let joined = t.union(meters, utf8);
        assert_eq!(
            t.display(&joined),
            "(Meters | utf8)(int | binary)",
            "the hull pairs both slots with both structures"
        );
        assert!(t.is_subtype(&meters, &joined));
        assert!(t.is_subtype(&utf8, &joined));
        assert!(!t.is_subtype(&int, &joined));
        assert!(!t.is_subtype(&bin, &joined));
        let branded_binary = t.mint_brand(bin, "Meters");
        assert!(
            t.is_subtype(&branded_binary, &joined),
            "KNOWN-WRONG (fz-kdt.203): Meters(binary) is admitted by Meters(int) | utf8(binary)"
        );
    }
}

/// fz-kdt.198 — the rectangle algebra the refinement law rests on.
///
/// A `Descr` denotes `S x B`: the kind axes it always had, times a brand slot
/// over "brand names, plus the unbranded case". The unbranded case is the
/// element every COFINITE `FiniteSet<String>` contains and no finite one
/// names, so `FiniteSet` itself needs no change and an unbranded `int` is
/// simply a top slot. These pin the algebra's laws, the two bases
/// (`Descr::none()` vs `Descr::unbranded()`), and the places precision is
/// deliberately traded for termination.
mod brand_lattice_algebra {
    use super::super::canon::TyCanon;
    use super::*;

    fn meters(t: &mut Types) -> Ty {
        let int = t.int();
        t.mint_brand(int, "Meters")
    }

    fn feet(t: &mut Types) -> Ty {
        let int = t.int();
        t.mint_brand(int, "Feet")
    }

    fn utf8(t: &mut Types) -> Ty {
        let bin = t.str_t();
        t.mint_brand(bin, "utf8")
    }

    /// The slot is a finite/cofinite set lattice and every kind axis is a set
    /// lattice, so the product distributes componentwise.
    #[test]
    fn union_distributes_over_intersect_at_the_slot() {
        let mut t = Types::new();
        let a = meters(&mut t);
        let b = feet(&mut t);
        let c = t.int();
        let bc = t.intersect(b, c);
        let lhs = t.union(a, bc);
        let ab = t.union(a, b);
        let ac = t.union(a, c);
        let rhs = t.intersect(ab, ac);
        assert!(
            t.is_equivalent(&lhs, &rhs),
            "A|(B&C) = {} but (A|B)&(A|C) = {}",
            t.display(&lhs),
            t.display(&rhs)
        );
    }

    /// Disjoint slots subtract nothing: `Meters(int) \ utf8(binary)` is the
    /// whole `Meters(int)`.
    #[test]
    fn a_brand_survives_subtracting_a_brand_over_another_inner() {
        let mut t = Types::new();
        let m = meters(&mut t);
        let u = utf8(&mut t);
        let d = t.difference(m, u);
        assert!(t.is_equivalent(&d, &m), "got {}", t.display(&d));
    }

    /// The refinement law is not a top-level special case: it survives
    /// arbitrary nesting, which is where a call's argument meets a spec.
    #[test]
    fn the_law_survives_a_map_of_a_list_of_a_tuple() {
        let mut t = Types::new();
        let int = t.int();
        let m = meters(&mut t);
        let branded_pair = t.tuple(&[m, int]);
        let plain_pair = t.tuple(&[int, int]);
        let branded_list = t.list(branded_pair);
        let plain_list = t.list(plain_pair);
        let key = MapKey::Atom("k".to_string());
        let branded_map = t.map(&[(key.clone(), branded_list)]);
        let plain_map = t.map(&[(key, plain_list)]);
        assert!(
            t.is_subtype(&branded_map, &plain_map),
            "branded {} must be inside plain {}",
            t.display(&branded_map),
            t.display(&plain_map)
        );
        assert!(
            !t.is_subtype(&plain_map, &branded_map),
            "the bare map is NOT the branded one; got {}",
            t.display(&plain_map)
        );
    }

    /// Two cofinite slots meet at a cofinite slot naming both brands, and the
    /// result still holds every unbranded int. One wrapping, not two.
    #[test]
    fn cofinite_slots_meet() {
        let mut t = Types::new();
        let int = t.int();
        let m = meters(&mut t);
        let f = feet(&mut t);
        let not_m = t.difference(int, m);
        let not_f = t.difference(int, f);
        let both = t.intersect(not_m, not_f);
        assert!(!t.is_empty(&both), "got {}", t.display(&both));
        assert_eq!(t.display(&both), "not(Feet | Meters)(int)");
        assert!(t.is_subtype(&both, &int));
        assert!(t.is_disjoint(&both, &m));
        assert!(t.is_disjoint(&both, &f));
    }

    /// A refinement of nothing is nothing; a refinement of everything is
    /// inside everything, and strictly.
    #[test]
    fn brands_on_the_two_bases() {
        let mut t = Types::new();
        let none = t.none();
        let any = t.any();
        let branded_none = t.mint_brand(none, "X");
        let branded_any = t.mint_brand(any, "X");
        assert!(t.is_empty(&branded_none), "got {}", t.display(&branded_none));
        assert!(t.is_equivalent(&branded_none, &none));
        assert!(t.is_subtype(&branded_any, &any));
        assert!(!t.is_subtype(&any, &branded_any));
    }

    /// `mint_brand` REBRANDS — it overwrites the slot, so there is no
    /// Meters-of-Feet and no nesting. One brand per value, at the constructor.
    #[test]
    fn minting_twice_rebrands_rather_than_nesting() {
        let mut t = Types::new();
        let m = meters(&mut t);
        let refeet = t.mint_brand(m, "Feet");
        let f = feet(&mut t);
        assert_eq!(refeet, f, "minting over a brand replaces the slot");
    }

    /// A brand over a UNION inner is still ONE rectangle — "an X whose
    /// structure is an int or a binary".
    #[test]
    fn minting_over_a_union_inner() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let both = t.union(int, bin);
        let x = t.mint_brand(both, "X");
        assert!(t.is_subtype(&x, &both));
        assert!(!t.is_subtype(&both, &x));
        assert_eq!(t.display(&x), "X(int | binary)");
    }

    /// ONE BOTTOM. The three descriptor shapes that reach the empty set take
    /// three different routes — `Descr::none()` empties the brand slot, a meet
    /// of two disjoint kinds empties the kind axes with the slot still at top,
    /// a meet of two brands empties the slot with the kind axes inhabited —
    /// and a tuple with an empty coordinate or a non-empty list of an empty
    /// element reaches it through a structural axis. All five denote the same
    /// set, so `Types::intern` answers them with one id.
    #[test]
    fn every_bottom_interns_once() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let m = meters(&mut t);
        let f = feet(&mut t);
        let none = t.none();

        let kinds_meet = t.intersect(int, bin);
        let brands_meet = t.intersect(m, f);
        let empty_coordinate = t.tuple(&[int, none]);
        let list_of_nothing = t.non_empty_list(none);

        for (spelling, bottom) in [
            ("int and binary", kinds_meet),
            ("Meters and Feet", brands_meet),
            ("{int, none}", empty_coordinate),
            ("non-empty [none]", list_of_nothing),
        ] {
            assert!(t.is_empty(&bottom), "{spelling} denotes the empty set");
            assert_eq!(bottom, none, "{spelling} must intern as the one bottom");
        }
    }

    /// The bottom is the UNION IDENTITY.
    ///
    /// A `Descr` joins its factors pointwise, and the bottom's brand slot is
    /// EMPTY. Read pointwise that slot would say "no brand at all" and erase
    /// the other operand's — `nothing | Meters(int)` would answer `int`.
    /// `union` answers on `looks_empty()` before it joins anything, so the
    /// join keeps the inhabited operand exactly.
    #[test]
    fn the_bottom_is_the_union_identity() {
        let mut t = Types::new();
        let int = t.int();
        let nil = t.nil();
        let m = meters(&mut t);
        let none = t.none();
        for inhabited in [m, nil, int] {
            let joined = t.union(none, inhabited);
            assert_eq!(
                joined,
                inhabited,
                "nothing | {} must be {} itself, not a widening of it",
                t.display(&inhabited),
                t.display(&inhabited)
            );
            let flipped = t.union(inhabited, none);
            assert_eq!(flipped, joined, "and the join commutes");
        }
        assert_eq!(t.union(none, none), none, "a join of two nothings is the nothing");
    }

    /// `Types::is_empty` and `== none()` are one question once every provably
    /// empty descriptor interns as the bottom.
    #[test]
    fn is_empty_holds_exactly_at_the_one_bottom() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let m = meters(&mut t);
        let f = feet(&mut t);
        let none = t.none();
        let any = t.any();
        let nil = t.nil();
        let kinds_meet = t.intersect(int, bin);
        let brands_meet = t.intersect(m, f);
        let pair = t.tuple(&[int, m]);
        let empty_pair = t.tuple(&[int, none]);
        for ty in [none, any, nil, int, m, kinds_meet, brands_meet, pair, empty_pair] {
            assert_eq!(
                t.is_empty(&ty),
                ty == none,
                "is_empty and the bottom identity must agree on {}",
                t.display(&ty)
            );
        }
    }

    /// The canonical form answers on emptiness before it reads any axis, so a
    /// bottom renders `none` whatever descriptor reached it. One interned
    /// bottom makes that hard to break silently, and this keeps it pinned.
    #[test]
    fn the_canon_renders_the_bottom_as_none() {
        let mut t = Types::new();
        let none = t.none();
        let labels = |_: ClosureTarget| String::new();
        let mut canon = TyCanon::new(&labels);
        assert_eq!(canon.fingerprint(&t, none).as_ref(), "fp[none]");
        assert!(
            canon.render(&t, none).ends_with("none"),
            "got {}",
            canon.render(&t, none)
        );
    }

    /// Erasing the refinement must not RESURRECT an empty type. `Meters and
    /// Feet` is empty BECAUSE its slot is, so releasing the slot to top would
    /// hand `is_value_disjoint` — the live brand-blind runtime question
    /// (fz-bsx) — a fully inhabited `int`.
    #[test]
    fn erasing_a_brand_keeps_an_empty_type_empty() {
        let mut t = Types::new();
        let int = t.int();
        let m = meters(&mut t);
        let f = feet(&mut t);
        let bottom = t.intersect(m, f);
        assert!(t.is_empty(&bottom));
        assert!(
            t.is_value_disjoint(&bottom, &int),
            "an empty type shares no runtime value with int"
        );
        assert!(t.is_value_disjoint(&bottom, &bottom));
    }

    /// `diff`'s equal-structures case is SYNTACTIC. It is exact for every
    /// shape `mint_brand` builds — the constructor clones its inner — and
    /// falls back to returning the whole minuend otherwise, which is the
    /// over-approximating side. Sound, deliberately imprecise, and the reason
    /// there is no `is_equiv` call inside `diff`.
    #[test]
    fn the_equal_structures_case_is_syntactic() {
        let mut t = Types::new();
        let int = t.int();
        let bin = t.str_t();
        let carved = t.union(int, bin);
        let branded = t.mint_brand(carved, "X");
        let exact = t.difference(carved, branded);
        assert_eq!(
            t.display(&exact),
            "not(X)(int | binary)",
            "the brand's own inner subtracts exactly"
        );
        let float = t.float();
        let wider = t.union(carved, float);
        let widened = t.difference(wider, branded);
        assert_eq!(
            t.display(&widened),
            t.display(&wider),
            "a structurally different minuend gets no slot subtraction at all"
        );
    }
}

/// The interner answers from its index before it normalizes, which is sound
/// only because a descriptor's normal form is a pure function of the
/// descriptor. Storage clause order is the part of that which had to be won:
/// a closure literal orders by its `ClosureTarget` alone, so registering the owner's
/// typed origin later cannot move a clause that is already interned.
mod normal_form_is_a_function_of_the_descriptor {
    use super::*;

    fn closure_pair(t: &mut Types) -> (Ty, Ty) {
        let low = t.closure_lit(ClosureTarget(2), Vec::new(), 1);
        let high = t.closure_lit(ClosureTarget(9), Vec::new(), 1);
        (low, high)
    }

    /// The defect this rule closes: a union of two closure literals interned
    /// BEFORE either owner registered, then registered, then unioned again.
    /// Under an origin-reading storage order the second union hit the index on
    /// its stale pre-registration form while the mirror-image union minted a
    /// fresh id — two identities for one set, decided by arrival.
    #[test]
    fn registering_an_origin_does_not_move_an_interned_clause() {
        let mut t = Types::new();
        let (low, high) = closure_pair(&mut t);

        let before = t.union(low, high);
        assert_eq!(t.union(high, low), before, "the union is a set before registration");

        t.define_test_callable(ClosureTarget(9), "a", 1);
        t.define_test_callable(ClosureTarget(2), "z", 1);

        assert_eq!(
            t.union(low, high),
            before,
            "an interned union keeps its identity when an owner registers"
        );
        assert_eq!(
            t.union(high, low),
            before,
            "and the mirror-image union reaches that same identity, not a fresh one"
        );
    }

    /// The same statement read the other way: the origins decide the ACTIVATION
    /// order, and that order is free to read them because every activation
    /// surface has registered by the time it is asked. Registration must not
    /// leak into storage, and this is the relation it is allowed to reach.
    #[test]
    fn the_activation_order_still_reads_the_registered_origin() {
        for reverse in [false, true] {
            let mut t = Types::new();
            let (low, high) = closure_pair(&mut t);
            let (ordered_first, ordered_second) = if reverse { (high, low) } else { (low, high) };
            let (first_target, second_target) = if reverse {
                (ClosureTarget(9), ClosureTarget(2))
            } else {
                (ClosureTarget(2), ClosureTarget(9))
            };
            t.define_test_callable(first_target, "same", 2);
            t.define_test_callable(second_target, "same", 10);
            let arrow = |t: &mut Types, lit: Ty| {
                let int = t.int();
                let nil = t.nil();
                let sig = ArrowSig {
                    args: vec![int],
                    ret: nil,
                    lit: t.descr(&lit).as_closure_lit().cloned(),
                };
                t.intern(Descr {
                    funcs: vec![Conj::pos_of(sig)],
                    ..Descr::unbranded()
                })
            };
            let two = arrow(&mut t, ordered_first);
            let ten = arrow(&mut t, ordered_second);
            assert_eq!(
                t.cmp_activation_ty(two, ten),
                std::cmp::Ordering::Less,
                "arity 2 precedes arity 10 numerically, whichever id was minted first"
            );
        }
    }

    /// A descriptor the index already holds costs nothing but the lookup: the
    /// absorption's containment questions are the calculator's only customer at
    /// this boundary, and on a hit none of them is asked.
    ///
    /// Joining a type with itself is what hands the boundary a descriptor it
    /// already holds: `A ∨ A = A` clause by clause, so the join rebuilds the
    /// stored descriptor exactly. Rejoining `[] ∨ non_empty_list(int)` would
    /// not — that is the list normal form's input, not its output.
    #[test]
    fn re_interning_an_indexed_descriptor_asks_the_calculator_nothing() {
        let mut t = Types::new();
        let int = t.int();
        let empty = t.empty_list();
        let non_empty = t.non_empty_list(int);

        let first = t.union(empty, non_empty);
        let after_first = t.comparison_cache_stats();

        assert_eq!(t.union(first, first), first);
        assert_eq!(
            t.comparison_cache_stats(),
            after_first,
            "the second union answers from the index without re-deriving the normal form"
        );
    }

    /// The lattice constants are not derived facts. The store interns them
    /// when it is built and hands the same ids back forever, so asking for one
    /// builds no descriptor — and their exact self-laws mint nothing and ask
    /// the calculator nothing.
    #[test]
    fn the_ids_of_lattice_constants_are_held_rather_than_re_derived() {
        let mut t = Types::new();
        let any = t.any();
        let none = t.none();
        let inventory = t.identity_inventory();
        let comparisons = t.comparison_cache_stats();

        assert_eq!(t.any(), any, "the id of a constant does not move");
        assert_eq!(t.none(), none, "the id of a constant does not move");
        assert_eq!(t.union(any, any), any, "top joined with itself is top");
        assert_eq!(t.difference(any, any), none, "top minus itself is bottom");
        assert_eq!(t.identity_inventory(), inventory, "which minted no id");
        assert_eq!(t.comparison_cache_stats(), comparisons, "and re-derived no normal form");
    }
}

/// One list normal form, applied where identity is assigned.
///
/// A `ListSig` denotes `[]` (when `empty`) together with every non-empty list
/// whose elements all lie in `elem`. Two facts follow, and both are the
/// boundary's to enforce: a union is its MEMBER SET, so folding the same
/// members in any order reaches one id; and a clause is what it DENOTES, so
/// every construction route to one denotation reaches one id.
mod list_normal_form {
    use super::*;

    fn fold(t: &mut Types, members: &[Ty]) -> Ty {
        let (first, rest) = members.split_first().expect("a union needs a member");
        rest.iter().fold(*first, |acc, member| t.union(acc, *member))
    }

    fn folded_every_way(t: &mut Types, members: &[Ty]) -> Vec<(String, Ty)> {
        let mut orders: Vec<(String, Vec<Ty>)> = vec![("forward".to_string(), members.to_vec())];
        let mut reversed = members.to_vec();
        reversed.reverse();
        orders.push(("reverse".to_string(), reversed));
        for rotation in 1..members.len() {
            let mut rotated = members.to_vec();
            rotated.rotate_left(rotation);
            orders.push((format!("rotated by {rotation}"), rotated));
        }
        orders
            .into_iter()
            .map(|(name, order)| (name, fold(t, &order)))
            .collect()
    }

    /// The witness a randomized sweep found: four list members whose forward
    /// and reverse folds reached two ids. Folded forward the union-path
    /// normalizer saw `[]` last and merged nothing; folded in reverse it saw
    /// `[]` first and widened only what had already arrived.
    #[test]
    fn one_union_of_lists_interns_once_whichever_order_it_is_folded_in() {
        let mut t = Types::new();
        let binary = t.str_t();
        let nil = t.nil();
        let binaries = t.non_empty_list(binary);
        let nils = t.non_empty_list(nil);
        let empty = t.empty_list();
        let members = vec![binaries, nils, nils, empty];

        let folds = folded_every_way(&mut t, &members);
        let (_, first) = folds[0].clone();
        for (order, got) in &folds {
            assert_eq!(
                *got,
                first,
                "{order} fold is the same union: {} vs {}",
                t.display(got),
                t.display(&first)
            );
        }
    }

    /// Four routes to `list(int)`: built directly, joined from its two
    /// fragments, carved out of a wider list by a subtraction that removes
    /// nothing, met with a wider list from the side, and substituted into.
    #[test]
    fn every_route_to_a_possibly_empty_list_interns_once() {
        let mut t = Types::new();
        let int = t.int();
        let nil = t.nil();
        let binary = t.str_t();

        let direct = t.list(int);

        let empty = t.empty_list();
        let non_empty = t.non_empty_list(int);
        let joined = t.union(empty, non_empty);

        // A non-empty list over `int` is never a non-empty list over `:nil`,
        // so this subtracts nothing at all.
        let disjoint_lists = t.non_empty_list(nil);
        let carved = t.difference(direct, disjoint_lists);

        let with_binary = t.union(direct, binary);
        let with_nil = t.union(direct, nil);
        let met = t.intersect(with_binary, with_nil);

        let var = t.type_var(TypeVarId(0));
        let template = t.list(var);
        let sigma: Sigma<Ty> = [(TypeVarId(0), int)].into_iter().collect();
        let substituted = t.instantiate(&template, &sigma);

        for (route, got) in [
            ("union", joined),
            ("difference", carved),
            ("intersect", met),
            ("substitution", substituted),
        ] {
            assert_eq!(
                got,
                direct,
                "the {route} route reaches list(int) and must intern as it: {} vs {}",
                t.display(&got),
                t.display(&direct)
            );
        }
    }

    /// `list(T) ∧ ¬[]` IS `non_empty_list(T)`, so the difference route reaches
    /// the same id the constructor does.
    #[test]
    fn every_route_to_a_non_empty_list_interns_once() {
        let mut t = Types::new();
        let int = t.int();
        let direct = t.non_empty_list(int);
        let list = t.list(int);
        let empty = t.empty_list();
        let carved = t.difference(list, empty);
        assert_eq!(
            carved,
            direct,
            "list(int) without [] is non_empty_list(int): {} vs {}",
            t.display(&carved),
            t.display(&direct)
        );

        let any = t.any();
        let any_list = t.list(any);
        let every_non_empty = t.difference(any_list, empty);
        let direct_any = t.non_empty_list(any);
        assert_eq!(
            every_non_empty,
            direct_any,
            "and the same holds at the axis top: {} vs {}",
            t.display(&every_non_empty),
            t.display(&direct_any)
        );
    }

    /// The WIDEST list has one spelling too. Removing the union path's merge
    /// would leave `[] ∨ non_empty_list(any)` a two-clause axis beside the one
    /// clause `list(any)` is built as, and the top rule above would then be
    /// reached from one of them and not the other.
    #[test]
    fn the_widest_list_interns_once_whichever_fragments_build_it() {
        let mut t = Types::new();
        let any = t.any();
        let direct = t.list(any);
        let empty = t.empty_list();
        let non_empty = t.non_empty_list(any);
        let joined = t.union(empty, non_empty);
        assert_eq!(
            joined,
            direct,
            "every list is `[]` plus every non-empty list: {} vs {}",
            t.display(&joined),
            t.display(&direct)
        );
    }

    /// The union path is a plain DNF concatenation. It owns no list rule, so
    /// it cannot make the result depend on when a member arrived.
    #[test]
    fn the_union_path_owns_no_list_normalizer() {
        let mut t = Types::new();
        let int = t.int();
        let empty = t.empty_list();
        let non_empty = t.non_empty_list(int);
        let joined = {
            let cx = t.ctx();
            cx.descr(&empty).union(cx, cx.descr(&non_empty))
        };
        assert_eq!(
            joined.lists,
            vec![
                Conj::pos_of(ListSig::empty()),
                Conj::pos_of(ListSig::non_empty(int, empty)),
            ],
            "Descr::union concatenates the two clauses and leaves them alone"
        );
        let interned = t.union(empty, non_empty);
        let list = t.list(int);
        assert_eq!(interned, list, "the boundary is what merges them");
    }

    /// The one residue: a var-bearing list DIFFERENCE is one denotation with
    /// two ids.
    ///
    /// The boundary skips element arithmetic when a clause's elements carry
    /// type variables, so `non_empty_list(α) \ non_empty_list(int)` is stored
    /// as it was built rather than as the `non_empty_list(α)` it denotes. The
    /// cure is a variable-aware meet, which the kernel does not have. Until it
    /// does, `TyCanon` reads the denotation on both and gives them one
    /// canonical form, so the oracle counts this as one denotation holding two
    /// ids -- the finding -- instead of two renderings, which would hide it.
    /// Fix the meet and this test flips: the two become one id.
    #[test]
    fn a_var_bearing_list_difference_is_one_denotation_with_two_ids() {
        let mut t = Types::new();
        let int = t.int();
        let var = t.type_var(TypeVarId(0));
        let over_var = t.non_empty_list(var);
        let over_int = t.non_empty_list(int);
        let carved = t.difference(over_var, over_int);

        assert!(
            t.is_equivalent(&carved, &over_var),
            "a variable is disjoint from int, so the subtraction removes nothing: {} vs {}",
            t.display(&carved),
            t.display(&over_var)
        );
        assert_ne!(
            carved,
            over_var,
            "but the boundary stores the clause as built: {} vs {}",
            t.display(&carved),
            t.display(&over_var)
        );

        let labels = |_: ClosureTarget| String::new();
        let mut canon = TyCanon::new(&labels);
        assert_eq!(
            canon.render(&t, carved),
            canon.render(&t, over_var),
            "and the rendering reads the denotation, so the census sees one denotation, two ids"
        );
    }

    /// A seeded sweep over list-heavy unions: whatever the members, the fold
    /// order may not decide the identity.
    #[test]
    fn list_heavy_unions_intern_once_whichever_order_they_are_folded_in() {
        let mut rng = 0x5eed_1234_u64;
        let mut next = move || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut t = Types::new();
        let leaves: Vec<Ty> = {
            let int = t.int();
            let binary = t.str_t();
            let nil = t.nil();
            let ok = t.atom_lit("ok");
            let pair = t.tuple(&[int, binary]);
            vec![int, binary, nil, ok, pair]
        };

        for case in 0..400_u64 {
            let count = 2 + (next() % 4) as usize;
            let members: Vec<Ty> = (0..count)
                .map(|_| {
                    let leaf = leaves[(next() % leaves.len() as u64) as usize];
                    match next() % 5 {
                        0 => t.empty_list(),
                        1 => t.list(leaf),
                        2 => t.non_empty_list(leaf),
                        3 => {
                            let inner = t.list(leaf);
                            t.non_empty_list(inner)
                        }
                        _ => t.tuple(&[leaf, leaf]),
                    }
                })
                .collect();
            let folds = folded_every_way(&mut t, &members);
            let (_, first) = folds[0].clone();
            for (order, got) in &folds {
                assert_eq!(
                    *got,
                    first,
                    "case {case}: the {order} fold of {:?} reached a second id: {} vs {}",
                    members.iter().map(|m| t.display(m)).collect::<Vec<_>>(),
                    t.display(got),
                    t.display(&first)
                );
            }
        }
    }
}

#[test]
fn the_tuple_top_is_every_tuple_and_nothing_else() {
    let mut t = Types::new();
    let top = t.tuple_top();
    let int = t.int();
    let empty = t.tuple(&[]);
    let pair = t.tuple(&[int, int]);
    let list = t.list(int);
    let map_top = t.map_top();

    assert_eq!(top, t.tuple_top(), "the tuple top is interned once");
    assert!(t.is_subtype(&empty, &top), "the empty tuple is a tuple");
    assert!(t.is_subtype(&pair, &top), "a pair is a tuple");
    assert!(t.is_disjoint(&int, &top));
    assert!(t.is_disjoint(&list, &top));
    assert!(t.is_disjoint(&map_top, &top));
    let any = t.any();
    assert!(t.is_subtype(&top, &any));
}

#[test]
fn is_tuple_type_asks_whether_every_value_is_a_tuple() {
    let mut t = Types::new();
    let int = t.int();
    let top = t.tuple_top();
    let empty = t.tuple(&[]);
    let pair = t.tuple(&[int, int]);
    let any = t.any();
    let none = t.none();
    let list = t.list(int);
    let int_or_pair = t.union(int, pair);

    assert!(t.is_tuple_type(&top));
    assert!(t.is_tuple_type(&empty), "the empty tuple is a tuple");
    assert!(t.is_tuple_type(&pair));
    assert!(!t.is_tuple_type(&any), "any merely contains tuples");
    assert!(!t.is_tuple_type(&int_or_pair));
    assert!(!t.is_tuple_type(&int));
    assert!(!t.is_tuple_type(&list));
    assert!(!t.is_tuple_type(&none), "the empty type has no values to be tuples");
}

#[test]
fn a_struct_type_answers_its_module_atom_for_the_struct_key() {
    let mut t = Types::new();
    let int = t.int();
    let key = MapKey::Atom("x".to_string());
    let module_key = MapKey::Atom("__struct__".to_string());
    let point = t.struct_map(&module_name("Geo.Pt"), &[(key.clone(), int)]);
    let plain = t.map(&[(key, int)]);

    let module_atom = t.atom_lit("Elixir.Geo.Pt");
    assert_eq!(
        t.value_at(&point, &KeyAt::Exact(module_key.clone())),
        module_atom,
        "the struct's module is the singleton atom an alias in value position has"
    );
    let any_or_nil = {
        let any = t.any();
        let nil = t.nil();
        t.union(any, nil)
    };
    assert_eq!(
        t.value_at(&plain, &KeyAt::Exact(module_key)),
        any_or_nil,
        "a plain map's absent key stays unconstrained"
    );
}

/// Widening a literal never changes what kind of value a type describes, only
/// which one: every atom-bearing shape goes to its kind, every shape that names
/// no atom is already itself, and widening twice is widening once.
#[test]
fn widening_literals_names_the_kind_and_is_idempotent() {
    let mut t = Types::new();
    let atom = t.atom();
    let int = t.int();
    let float = t.float();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let nil = t.nil();
    let truth = t.bool_lit(true);
    let boolean = t.bool();
    let a_or_b = t.union(a, b);
    let pair = t.tuple(&[a, int]);
    let atom_pair = t.tuple(&[atom, int]);
    let list_of_atoms = t.list(a_or_b);
    let atom_list = t.list(atom);
    let binary = t.str_t();

    let widened = [
        (a, atom, "an atom"),
        (a_or_b, atom, "a union of atoms"),
        (nil, atom, "nil"),
        (truth, atom, "true"),
        (boolean, atom, "a boolean"),
        (pair, atom_pair, "a tuple of atoms"),
        (list_of_atoms, atom_list, "a list of atoms"),
    ];
    for (ty, expected, what) in widened {
        let once = t.widen_literals(&ty);
        assert_eq!(once, expected, "{what} widens to its kind");
        assert_eq!(t.widen_literals(&once), once, "{what}: widening is idempotent");
        assert!(!t.is_literal_blind(&ty), "{what} names a literal");
        assert!(t.is_literal_blind(&once), "{what}: the widened type names none");
    }
    for (ty, what) in [
        (int, "an integer"),
        (float, "a float"),
        (binary, "a binary"),
        (atom, "atom"),
    ] {
        assert_eq!(t.widen_literals(&ty), ty, "{what} has no literal to widen");
        assert!(t.is_literal_blind(&ty), "{what} is literal-blind");
    }
}

/// `is_literal_blind` is the pure form of `widen_literals(a) == a`; the plan
/// builder asks the first, the key function applies the second, and they must
/// never disagree.
#[test]
fn literal_blindness_is_exactly_the_fixed_point_of_widening() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let a = t.atom_lit("a");
    let nil = t.nil();
    let any = t.any();
    let samples = [
        int,
        atom,
        a,
        nil,
        any,
        t.tuple(&[a, int]),
        t.tuple(&[atom, int]),
        t.list(a),
        t.list(atom),
        t.non_empty_list(a),
        t.union(int, a),
    ];
    for ty in samples {
        let widened = t.widen_literals(&ty);
        assert_eq!(
            t.is_literal_blind(&ty),
            widened == ty,
            "blindness and the widening fixed point agree on {}",
            t.display(&ty)
        );
    }
}

/// A key already at its widest is its own key, so re-keying it changes nothing:
/// the probe that lets an activation skip the key function reads the same fact.
#[test]
fn a_widened_key_keys_as_itself() {
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let atom = t.atom();
    let pair = t.tuple(&[a, atom]);
    assert!(
        !t.probe_keys_as_itself(&pair, 0),
        "a row that holds a literal is not its own key"
    );
    let widened = t.widen_literals(&pair);
    assert!(t.probe_keys_as_itself(&widened, 0), "its widening is");
}

/// A key is a fixed point of the key function: re-keying a key returns it, for
/// every demand and on both paths, because an activation key is re-read as the
/// inputs of the next minting.
#[test]
fn re_keying_a_key_returns_the_key() {
    let mut t = Types::new();
    let atom = t.atom();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let int = t.int();
    let a_or_b = t.union(a, b);
    let pair = t.tuple(&[a_or_b, int]);
    let atoms = t.list(a_or_b);
    let demands = [
        DispatchDemand::Ignore,
        DispatchDemand::Class,
        DispatchDemand::Whole,
        DispatchDemand::ListShape(Box::new(DispatchDemand::Ignore)),
        DispatchDemand::TupleFields(BTreeMap::from([(0, DispatchDemand::Class)])),
    ];
    for ty in [a, a_or_b, atom, pair, atoms] {
        for demand in &demands {
            for recursive in [false, true] {
                let arrow = t.arrow(&[ty], int);
                let mask = slice::from_ref(demand);
                let key = KeyDemand {
                    local: mask,
                    forwarded: mask,
                    returned: &[],
                    consumes_callable_identity: false,
                };
                let once = t.activation_key_arrow(arrow, recursive, &key);
                let twice = t.activation_key_arrow(once, recursive, &key);
                assert_eq!(
                    once,
                    twice,
                    "{} keyed under {demand:?} (recursive: {recursive}) is not its own key",
                    t.display(&ty)
                );
            }
        }
    }
}

/// A key is a pure function of its arrow and demand, and the same question is
/// asked of every activation that reaches it: the second ask is answered from
/// the memo and mints nothing.
#[test]
fn a_key_asked_twice_is_answered_from_the_memo() {
    let mut t = Types::new();
    let int = t.int();
    let a = t.atom_lit("a");
    let pair = t.tuple(&[a, int]);
    let arrow = t.arrow(&[pair], int);
    let mask = [DispatchDemand::Class];
    for recursive in [false, true] {
        let key = KeyDemand {
            local: &mask,
            forwarded: &mask,
            returned: &[],
            consumes_callable_identity: false,
        };
        let first = t.activation_key_arrow(arrow, recursive, &key);
        let interned = t.interned_tys().len();
        assert_eq!(t.activation_key_arrow(arrow, recursive, &key), first);
        assert_eq!(t.interned_tys().len(), interned, "the memoized ask interns nothing");
    }
    let other = [DispatchDemand::Whole];
    let whole = KeyDemand {
        local: &other,
        forwarded: &other,
        returned: &[],
        consumes_callable_identity: false,
    };
    let literal_blind = KeyDemand {
        local: &mask,
        forwarded: &mask,
        returned: &[],
        consumes_callable_identity: false,
    };
    assert_ne!(
        t.activation_key_arrow(arrow, false, &whole),
        t.activation_key_arrow(arrow, false, &literal_blind),
        "a different demand is a different question"
    );
}

/// A closure of a lambda inside the captures of a closure of the same lambda
/// folds to the callable top, however deep the nesting; different lambdas
/// nest freely; and folding twice is folding once.
#[test]
fn folding_self_nested_closures_cuts_a_lambda_out_of_itself_and_is_idempotent() {
    let mut t = Types::new();
    let int = t.int();
    let callable = t.intern(Descr::fun_top());
    let lambda = ClosureTarget(3);
    let other = ClosureTarget(4);

    let once = t.closure_lit(lambda, vec![int], 2);
    let twice = t.closure_lit(lambda, vec![once], 2);
    let thrice = t.closure_lit(lambda, vec![twice], 2);

    let folded_once = t.fold_self_nested_closures(&once);
    assert!(t.is_equivalent(&folded_once, &once), "one closure has nothing to fold");
    assert_eq!(folded_once, once);

    let folded_thrice = t.fold_self_nested_closures(&thrice);
    let expected = t.closure_lit(lambda, vec![callable], 2);
    assert_eq!(folded_thrice, expected, "L(L(L(R))) is L(callable)");
    let folded_twice = t.fold_self_nested_closures(&twice);
    assert_eq!(folded_twice, expected, "L(L(R)) is L(callable)");
    assert!(
        t.is_subtype(&thrice, &folded_thrice),
        "the fold only widens, so every nesting is inside its fold"
    );

    let inner = t.closure_lit(other, vec![int], 2);
    let mixed = t.closure_lit(lambda, vec![inner], 2);
    assert_eq!(
        t.fold_self_nested_closures(&mixed),
        mixed,
        "L(M(R)) names two lambdas, so neither is inside itself"
    );
    let ladder = t.closure_lit(other, vec![mixed], 2);
    let cut_ladder = {
        let cut = t.closure_lit(lambda, vec![callable], 2);
        t.closure_lit(other, vec![cut], 2)
    };
    assert_eq!(
        t.fold_self_nested_closures(&ladder),
        cut_ladder,
        "M(L(M(R))) holds M inside M with L between, so the inner M is the one cut"
    );

    let tupled = t.tuple(&[int, thrice]);
    let folded_tuple = t.fold_self_nested_closures(&tupled);
    let expected_tuple = t.tuple(&[int, expected]);
    assert_eq!(
        folded_tuple, expected_tuple,
        "the fold reaches closures held in a captured structure"
    );

    for ty in [thrice, mixed, tupled, ladder] {
        let folded = t.fold_self_nested_closures(&ty);
        assert_eq!(t.fold_self_nested_closures(&folded), folded, "folding is idempotent");
    }
}

#[test]
fn a_closure_literals_own_arrow_variables_are_not_open() {
    let mut t = Types::new();
    let int = t.int();
    let closure = t.closure_lit(ClosureTarget(7), vec![int], 2);
    let tuple = t.tuple(&[int, closure]);
    let list = t.list(closure);
    let nested = t.list(tuple);

    assert!(
        t.has_vars(&closure),
        "the arrow of a closure literal mentions its binder variables"
    );
    assert!(!t.has_open_vars(&closure), "a closure literal's binder owns them");
    assert!(!t.has_open_vars(&list), "a closure that is a list element is a value");
    assert!(!t.has_open_vars(&nested), "and so is one inside a tuple inside a list");
    assert!(!t.key_has_open_vars(&[int, closure, list]));
}

#[test]
fn a_variable_a_closure_captures_is_open() {
    let mut t = Types::new();
    let var = t.type_var(TypeVarId(0));
    let captures_var = t.closure_lit(ClosureTarget(7), vec![var], 1);
    let captures_a_list_of_var = {
        let list = t.list(var);
        t.closure_lit(ClosureTarget(7), vec![list], 1)
    };

    assert!(t.has_open_vars(&captures_var));
    assert!(t.has_open_vars(&captures_a_list_of_var));
    assert!(t.has_open_vars(&var));
    let list_of_var = t.list(var);
    assert!(
        t.has_open_vars(&list_of_var),
        "an ordinary list over a variable is still a template"
    );
    assert!(t.key_has_open_vars(&[var]));
}

#[test]
fn a_callable_column_is_distinguished_from_a_container_of_callables() {
    let mut t = Types::new();
    let closure = t.closure_lit(ClosureTarget(7), vec![], 1);
    let list = t.list(closure);
    let int = t.int();
    let tuple = t.tuple(&[closure]);

    assert!(t.is_pure_callable(&closure));
    assert!(!t.is_pure_callable(&list));
    assert!(!t.is_pure_callable(&tuple));
    assert!(!t.is_pure_callable(&int));
}

#[test]
fn only_a_known_non_callable_part_makes_a_position_mixed() {
    let mut t = Types::new();
    let closure = t.closure_lit(ClosureTarget(7), vec![], 1);
    let int = t.int();
    let closure_or_int = t.union(closure, int);
    let var = t.type_var(TypeVarId(0));
    let closure_or_var = t.union(closure, var);
    let any = t.any();

    assert!(t.admits_non_callable(&closure_or_int));
    assert!(t.admits_non_callable(&any));
    assert!(!t.admits_non_callable(&closure));
    assert!(
        !t.admits_non_callable(&var),
        "a variable is not known to be anything, so it is not a non-callable"
    );
    assert!(!t.admits_non_callable(&closure_or_var));
}

#[test]
fn a_kept_key_leaf_holding_a_closure_stays_the_ground_type() {
    let mut t = Types::new();
    let int = t.int();
    let closure = t.closure_lit(ClosureTarget(7), vec![int], 2);
    let tag_f = t.atom_lit("f");
    let tag_g = t.atom_lit("g");
    let with_closure = t.tuple(&[tag_f, closure]);
    let with_int = t.tuple(&[tag_g, int]);
    let element = t.union(with_closure, with_int);

    let kept = t.convergence_class_at(&element, &[], ClassReach::Demanded, KeyCollapse::Recursive);

    assert!(
        t.is_equivalent(&kept, &element),
        "a demanded element that is ground except for a closure's own arrow is the key's meaning, \
         not a position to be replaced by an address variable"
    );
}

/// The struct modules of many roots are found in one walk: a type that
/// several roots reach is visited once, so asking about the same root fifty
/// times allocates what asking once does.
#[test]
fn struct_modules_of_many_roots_walk_each_type_once() {
    let mut t = Types::new();
    let int = t.int();
    let foo = t.struct_map(&module_name("Pkg.Foo"), &[(MapKey::Atom("value".to_string()), int)]);
    let bar = t.struct_map(&module_name("Pkg.Bar"), &[(MapKey::Atom("value".to_string()), foo)]);
    let root = t.tuple(&[bar, int]);

    let (once, allocations_once) = allocations_during(|| t.struct_modules([root]));
    let (many, allocations_many) = allocations_during(|| t.struct_modules([root; 50]));

    assert_eq!(
        once,
        [module_name("Pkg.Bar"), module_name("Pkg.Foo")].into_iter().collect()
    );
    assert_eq!(many, once, "a repeated root names no new module");
    assert_eq!(
        allocations_many, allocations_once,
        "a root whose types are already seen is not walked again"
    );
}

#[test]
fn interning_a_new_descriptor_stores_it_once() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let descr = Descr::tuple_of(vec![int, atom]);
    let probe = descr.clone();
    // Room for one more entry, so what is counted is the entry and not the
    // stores growing at whatever size the core inventory left them.
    let interner = &mut t.interner;
    interner.arena.reserve(1);
    interner.attrs.reserve(1);
    let (arena, hasher) = (&interner.arena, &interner.hasher);
    interner.index.reserve(1, |ty| hasher.hash_one(&arena[ty.0 as usize]));

    // A debug build checks the descriptor's clauses on the way in, and that
    // check allocates; it is all a new entry may cost beyond its room.
    #[cfg(debug_assertions)]
    let (_, checking) = allocations_during(|| t.interner.debug_assert_dnf_axes_hygienic(&descr));
    #[cfg(not(debug_assertions))]
    let checking = 0;

    let (ty, allocations) = allocations_during(|| t.interner.intern(probe));

    assert_eq!(t.descr(&ty), &descr);
    assert_eq!(
        allocations, checking,
        "the descriptor moves into the arena and no copy of it is made"
    );
}

mod subtype_without_a_difference {
    use super::*;

    /// A spread of descriptors over every axis: scalars, atoms, a type variable,
    /// brands, tuples, lists, a resource, an arrow, a map, and joins and meets
    /// of them, including bottoms of every shape.
    fn corpus(t: &mut Types) -> Vec<Ty> {
        let (int, float, bin) = (t.int(), t.float(), t.str_t());
        let (any, none, nil, atom) = (t.any(), t.none(), t.nil(), t.atom());
        let (ok, error) = (t.atom_lit("ok"), t.atom_lit("error"));
        let ok_or_error = t.union(ok, error);
        let number = t.union(int, float);
        let var = t.type_var(TypeVarId(7));
        let meters = t.mint_brand(int, "Meters");
        let feet = t.mint_brand(int, "Feet");
        let utf8 = t.mint_brand(bin, "utf8");
        let kinds_meet = t.intersect(int, bin);
        let brands_meet = t.intersect(meters, feet);
        let pair = t.tuple(&[int, atom]);
        let wide_pair = t.tuple(&[number, atom]);
        let ok_pair = t.tuple(&[int, ok]);
        let empty_pair = t.tuple(&[int, none]);
        let triple = t.tuple(&[int, int, int]);
        let pairs_or_triples = t.union(pair, triple);
        let ints = t.list(int);
        let numbers = t.list(number);
        let nothings = t.list(none);
        let cell = t.resource(int);
        let arrow = t.arrow(&[int], int);
        let wide_arrow = t.arrow(&[number], number);
        let map = t.map(&[(MapKey::Atom("k".into()), int)]);
        let mixed = t.union(pairs_or_triples, ints);
        let not_ok = t.difference(atom, ok);
        let not_pair = t.difference(wide_pair, pair);
        vec![
            any,
            none,
            nil,
            int,
            float,
            bin,
            atom,
            ok,
            ok_or_error,
            number,
            var,
            meters,
            feet,
            utf8,
            kinds_meet,
            brands_meet,
            pair,
            wide_pair,
            ok_pair,
            empty_pair,
            triple,
            pairs_or_triples,
            ints,
            numbers,
            nothings,
            cell,
            arrow,
            wide_arrow,
            map,
            mixed,
            not_ok,
            not_pair,
        ]
    }

    /// The subtype test and the emptiness of the difference are one question:
    /// the first answers it without building the difference.
    #[test]
    fn a_subtype_test_agrees_with_the_emptiness_of_the_difference() {
        let mut t = Types::new();
        let tys = corpus(&mut t);
        let cx = t.ctx();
        for a in &tys {
            for b in &tys {
                let (da, db) = (t.descr(a), t.descr(b));
                assert_eq!(
                    da.is_subtype(cx, db),
                    da.diff(db).is_empty(cx),
                    "{} <: {}",
                    t.display(a),
                    t.display(b)
                );
            }
        }
    }

    /// A question about scalar kinds is a handful of set tests: the descriptor
    /// it is asked of is read, and nothing is built.
    #[test]
    fn a_scalar_kind_test_allocates_nothing() {
        let mut t = Types::new();
        let int = t.int();
        let float = t.float();
        let number = t.union(int, float);
        let ok = t.atom_lit("ok");
        let nil = t.nil();
        for ty in [int, float, number, ok, nil] {
            let (answers, allocations) = allocations_during(|| {
                [
                    t.is_integer(&ty),
                    t.is_floating(&ty),
                    t.is_nil(&ty),
                    t.is_atom_type(&ty),
                ]
            });
            assert_eq!(allocations, 0, "{} allocated {allocations} times", t.display(&ty));
            assert_eq!(
                answers,
                [ty == int, ty == float, ty == nil, ty == ok || ty == nil],
                "{}",
                t.display(&ty)
            );
        }
    }
}

#[test]
fn a_projection_that_names_an_existing_type_returns_it_without_interning() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let list = t.list(int);
    let tuple = t.tuple(&[int, atom]);

    let before = t.interning_work_stats();
    assert_eq!(t.list_element_type(&list), int);
    assert_eq!(t.tuple_projections(&tuple, 2), vec![int, atom]);
    assert_eq!(
        t.interning_work_stats(),
        before,
        "a one-clause projection is an id inside the input; it must not build or probe a descriptor"
    );
}

#[test]
fn a_multi_clause_projection_is_the_union_of_its_clauses() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let lists = {
        let (a, b) = (t.list(int), t.list(atom));
        t.union(a, b)
    };
    let int_atom = t.tuple(&[int, atom]);
    let atom_int = t.tuple(&[atom, int]);
    let tuples = t.union(int_atom, atom_int);
    let int_or_atom = t.union(int, atom);

    assert_eq!(t.list_element_type(&lists), int_or_atom);
    assert_eq!(t.tuple_projections(&tuples, 2), vec![int_or_atom, int_or_atom]);
}

#[test]
fn instantiating_a_list_of_variables_substitutes_through_nested_slots() {
    let mut t = Types::new();
    let int = t.int();
    let atom = t.atom();
    let var = t.type_var(TypeVarId(0));
    let nested = {
        let inner = t.list(var);
        t.tuple(&[inner, atom])
    };
    let mut sigma = Sigma::default();
    sigma.insert(TypeVarId(0), int);

    let expected = {
        let inner = t.list(int);
        t.tuple(&[inner, atom])
    };
    assert_eq!(t.instantiate(&nested, &sigma), expected);
}

#[test]
fn each_bitstring_bit_and_their_union_display_as_elixir_spells_them() {
    let mut t = Types::new();
    let binary = t.str_t();
    let partial = t.bitstring_no_binary();
    let bitstring = t.bitstring();
    let int = t.int();
    assert_eq!(t.display(&binary), "binary");
    assert_eq!(t.display(&partial), "bitstring and not binary");
    assert_eq!(t.display(&bitstring), "bitstring");
    let both = t.union(binary, partial);
    assert_eq!(t.display(&both), "bitstring");
    let int_or_partial = t.union(int, partial);
    assert_eq!(t.display(&int_or_partial), "int | bitstring and not binary");
}

#[test]
fn a_binary_is_a_bitstring_and_a_bitstring_is_not_always_a_binary() {
    let mut t = Types::new();
    let binary = t.str_t();
    let partial = t.bitstring_no_binary();
    let bitstring = t.bitstring();
    assert!(t.is_subtype(&binary, &bitstring));
    assert!(t.is_subtype(&partial, &bitstring));
    assert!(!t.is_subtype(&bitstring, &binary));
    assert!(t.is_disjoint(&binary, &partial), "the two bits share no value");
    assert!(t.is_bitstring(&binary) && t.is_bitstring(&partial) && t.is_bitstring(&bitstring));
    let int = t.int();
    assert!(!t.is_bitstring(&int));
}

#[test]
fn a_bitstring_without_its_binaries_is_the_bitstring_that_is_not_a_binary() {
    let mut t = Types::new();
    let binary = t.str_t();
    let bitstring = t.bitstring();
    let partial = t.bitstring_no_binary();
    assert_eq!(t.difference(bitstring, binary), partial);
    assert_eq!(t.difference(bitstring, partial), binary);
}

#[test]
fn a_bit_length_types_the_bitstring_built_to_it() {
    let mut t = Types::new();
    let binary = t.str_t();
    let partial = t.bitstring_no_binary();
    let bitstring = t.bitstring();
    assert_eq!(t.bitstring_of_len(Some(0)), binary);
    assert_eq!(t.bitstring_of_len(Some(24)), binary);
    assert_eq!(t.bitstring_of_len(Some(3)), partial);
    assert_eq!(t.bitstring_of_len(Some(12)), partial);
    assert_eq!(t.bitstring_of_len(None), bitstring);
}

#[test]
fn the_runtime_test_of_each_bitstring_type_asks_exactly_its_bit_lengths() {
    let mut t = Types::new();
    let binary = t.str_t();
    let partial = t.bitstring_no_binary();
    let bitstring = t.bitstring();
    assert_eq!(
        t.runtime_type_predicate(&binary).bitstrings,
        BitstringAlignment::WHOLE_BYTES
    );
    assert_eq!(
        t.runtime_type_predicate(&partial).bitstrings,
        BitstringAlignment::PARTIAL_BYTE
    );
    assert_eq!(t.runtime_type_predicate(&bitstring).bitstrings, BitstringAlignment::ANY);
}

/// A list ends in its terminator: `[]` for a proper list, any other value for
/// an improper one such as `[1 | :end]`. List types carry it as Elixir's do.
mod terminators {
    use super::*;

    #[test]
    fn a_cons_onto_a_non_list_is_an_improper_list_and_not_a_proper_one() {
        let mut t = Types::new();
        let int = t.int();
        let end = t.atom_lit("end");
        let improper = t.cons(int, end);
        let proper = t.list(int);
        assert!(!t.is_empty(&improper), "`[1 | :end]` is a value");
        assert!(
            !t.is_subtype(&improper, &proper),
            "an improper list is not a list(int): its tail is not a list"
        );
        let any_list = t.any_list();
        assert!(t.is_subtype(&improper, &any_list), "but it is a list");
        assert_eq!(t.list_element_type(&improper), int);
        assert_eq!(t.list_terminator_type(&improper), end);
        assert_eq!(t.display(&improper), "[int, ... | :end]", "a cons cell is never empty");
    }

    #[test]
    fn a_cons_onto_a_proper_list_is_a_non_empty_proper_list() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let ints = t.list(int);
        let consed = t.cons(atom, ints);
        let int_or_atom = t.union(int, atom);
        assert_eq!(
            t.list_element_type(&consed),
            int_or_atom,
            "`[x | xs]` keeps every element: {}",
            t.display(&consed)
        );
        assert_eq!(t.list_head_type(&consed), atom, "and its first cell is `x`");
        let non_empty = t.non_empty_list(int_or_atom);
        assert!(t.is_subtype(&consed, &non_empty), "it is never `[]`");
    }

    /// A tail's own lists add their elements and their terminators: consing
    /// onto `[1 | :end]` still ends in `:end`.
    #[test]
    fn a_cons_onto_an_improper_list_keeps_its_terminator() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let end = t.atom_lit("end");
        let inner = t.cons(int, end);
        let outer = t.cons(atom, inner);
        let int_or_atom = t.union(int, atom);
        let homogeneous = t.cons(int_or_atom, end);
        assert!(t.is_subtype(&outer, &homogeneous), "{}", t.display(&outer));
        assert_eq!(t.list_element_type(&outer), int_or_atom);
        assert_eq!(t.list_head_type(&outer), atom);
        assert_eq!(t.list_terminator_type(&outer), end);
    }

    /// A list type whose tail is the type being defined or a binary ends in
    /// `[]` or the binary however deep the lists go: the fold follows the
    /// terminators through the definition in one application, so the
    /// definition and its hand-folded spelling are one type, and folding that
    /// type again changes nothing.
    #[test]
    fn a_tail_that_leads_back_through_its_own_definition_folds_in_one_application() {
        let mut t = Types::new();
        let (int, nil, bin) = (t.int(), t.empty_list(), t.str_t());
        let defined = t.recursive(1, |t, me| {
            let tail = t.union(me[0], bin);
            let non_empty = t.cons(int, tail);
            vec![t.union(nil, non_empty)]
        })[0];
        let ends = t.union(bin, nil);
        let non_empty = t.cons(int, ends);
        let spelled = t.union(nil, non_empty);
        assert_eq!(defined, spelled, "{} vs {}", t.display(&defined), t.display(&spelled));
        let d = t.descr(&defined).clone();
        assert_eq!(t.normal_form(d.clone()), d, "{}", t.display(&defined));
    }

    /// A tail that may or may not be a list ends the list in either way.
    #[test]
    fn a_tail_that_may_be_a_list_or_not_splits_into_elements_and_terminator() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let ints = t.list(int);
        let tail = t.union(ints, atom);
        let consed = t.cons(int, tail);
        let empty = t.empty_list();
        let ends = t.union(atom, empty);
        assert_eq!(consed, t.cons(int, ends), "{}", t.display(&consed));
        assert_eq!(t.list_terminator_type(&consed), ends);
    }

    /// The tail of a cell is the rest of the list or the terminator.
    #[test]
    fn the_tail_of_an_improper_list_is_the_rest_or_the_terminator() {
        let mut t = Types::new();
        let int = t.int();
        let end = t.atom_lit("end");
        let improper = t.cons(int, end);
        let tail = t.list_tail_type(&improper);
        let rest_or_end = t.union(improper, end);
        assert_eq!(tail, rest_or_end, "{}", t.display(&tail));

        let ints = t.list(int);
        assert_eq!(
            t.list_tail_type(&ints),
            ints,
            "a proper list's tail is the same proper list"
        );
    }

    /// Every list over `int` that ends in `:a` or `:b` is one of the lists
    /// ending in `:a` or one ending in `:b`: two subtractions whose elements
    /// cover the fragment take their terminators out between them.
    #[test]
    fn subtractions_that_cover_the_elements_share_out_the_terminators() {
        let mut t = Types::new();
        let int = t.int();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let a_or_b = t.union(a, b);
        let either = t.cons(int, a_or_b);
        let ends_a = t.cons(int, a);
        let ends_b = t.cons(int, b);
        let without_a = t.difference(either, ends_a);
        assert_eq!(without_a, ends_b, "{}", t.display(&without_a));
        let without_both = t.difference(without_a, ends_b);
        assert!(t.is_empty(&without_both), "{}", t.display(&without_both));
        let split = t.union(ends_a, ends_b);
        assert!(t.is_equivalent(&split, &either));
    }

    /// A subtraction over a smaller element leaves the lists that hold an
    /// element outside it, whatever they end in.
    #[test]
    fn a_subtraction_over_fewer_elements_leaves_lists_that_escape_it() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let end = t.atom_lit("end");
        let int_or_atom = t.union(int, atom);
        let wide = t.cons(int_or_atom, end);
        let narrow = t.cons(int, end);
        let rest = t.difference(wide, narrow);
        assert!(!t.is_empty(&rest), "`[1, :x | :end]` is left");
        let atoms = t.cons(atom, end);
        let met = t.intersect(rest, atoms);
        assert!(
            t.is_equivalent(&met, &atoms),
            "so is every list of atoms ending in :end"
        );
    }

    #[test]
    fn a_proper_list_is_a_list_that_may_be_improper() {
        let mut t = Types::new();
        let int = t.int();
        let end = t.atom_lit("end");
        let empty = t.empty_list();
        let ends = t.union(end, empty);
        let proper = t.non_empty_list(int);
        let maybe = t.cons(int, ends);
        assert!(t.is_subtype(&proper, &maybe));
        assert!(!t.is_subtype(&maybe, &proper));
        let improper = t.cons(int, end);
        let joined = t.union(proper, improper);
        assert!(t.is_equivalent(&joined, &maybe), "{}", t.display(&joined));
    }

    /// A run-time list test reads cells and never reaches what a list ends
    /// in, so what it narrows a value to keeps every terminator.
    #[test]
    fn a_run_time_list_test_proves_nothing_about_the_terminator() {
        let mut t = Types::new();
        let int = t.int();
        let ints = t.list(int);
        let tested = t.runtime_type_test_envelope(ints);
        let end = t.atom_lit("end");
        let improper = t.cons(int, end);
        assert!(
            t.is_subtype(&improper, &tested),
            "`[1 | :end]` passes the test for list(int): {}",
            t.display(&tested)
        );
    }

    /// A terminator variable that a substitution fills with a list type adds
    /// that list's elements, exactly as building the cons directly does.
    #[test]
    fn substituting_a_list_into_a_terminator_folds_it_as_cons_does() {
        let mut t = Types::new();
        let int = t.int();
        let atom = t.atom();
        let var = t.type_var(TypeVarId(0));
        let template = t.cons(int, var);
        let atoms = t.list(atom);
        let sigma: Sigma<Ty> = [(TypeVarId(0), atoms)].into_iter().collect();
        let substituted = t.instantiate(&template, &sigma);
        assert_eq!(substituted, t.cons(int, atoms), "{}", t.display(&substituted));
    }

    /// Elixir's spellings of the lists that carry a terminator.
    #[test]
    fn the_three_terminated_list_names_differ_only_in_empty_and_proper_ends() {
        let mut t = Types::new();
        let int = t.int();
        let end = t.atom_lit("end");
        let empty = t.empty_list();
        let ends = t.union(end, empty);
        let non_empty_maybe = t.cons(int, ends);
        let maybe = t.possibly_empty_cons(int, ends);
        let improper = t.cons(int, end);
        assert_eq!(t.union(non_empty_maybe, empty), maybe);
        assert!(t.is_subtype(&improper, &non_empty_maybe));
        let proper = t.non_empty_list(int);
        let overlap = t.intersect(improper, proper);
        assert!(t.is_empty(&overlap), "an improper list is never proper");
    }
}

// Every open map known to be no struct carries `not(%{__struct__ => atom})`, so a union of n of them negates to
// 2^n clauses unless the intersection drops the clauses another clause covers. Sixteen members finish at once, and each
// stays its own clause: they differ in a field, so none covers another.
// The 2^n clause count itself is pinned in dnf_test.rs; this test keeps the union exact end to end.
#[test]
fn a_union_of_sixteen_four_field_maps_interns_as_sixteen_clauses() {
    let mut t = Types::new();
    let plain_map = t.plain_map();
    let (low, high) = (t.atom_lit("a"), t.atom_lit("b"));
    let mut union = t.none();
    for member in 0..16usize {
        let fields: Vec<(MapKey, Ty)> = (0..4)
            .map(|i| {
                (
                    MapKey::Atom(format!("f{i}")),
                    if member >> i & 1 == 1 { high } else { low },
                )
            })
            .collect();
        let open = t.map(&fields);
        let map = t.intersect(open, plain_map);
        union = t.union(union, map);
    }
    let any = t.any();
    assert!(t.is_subtype(&union, &any));
    assert_eq!(t.descr(&union).maps.len(), 16);
}

mod a_union_with_a_contained_type {
    use super::*;

    /// The leaves of 01199's return: `int | :a | {int} | {:{}, [], [int]} |
    /// {int, int, int}`.
    fn leaves(t: &mut Types) -> Ty {
        let int = t.int();
        let a = t.atom_lit("a");
        let curly = t.atom_lit("{}");
        let nil = t.empty_list();
        let ints = t.list(int);
        let quoted = t.tuple(&[curly, nil, ints]);
        let triple = t.tuple(&[int, int, int]);
        let single = t.tuple(&[int]);
        let mut acc = t.union(int, a);
        for leaf in [single, quoted, triple] {
            acc = t.union(acc, leaf);
        }
        acc
    }

    /// `μt. leaves | {t, t} | lists`, where `lists` builds the list
    /// alternatives from the binder.
    fn tree(t: &mut Types, lists: impl FnOnce(&mut Types, Ty) -> Ty) -> Ty {
        let leaves = leaves(t);
        t.recursive(1, |t, me| {
            let pair = t.tuple(&[me[0], me[0]]);
            let listed = lists(t, me[0]);
            let branches = t.union(pair, listed);
            vec![t.union(leaves, branches)]
        })[0]
    }

    /// A fixpoint asks "did the join grow?" by comparing ids. 01199's
    /// standing return joined with evidence it already holds must keep its
    /// id, whichever side the evidence is on. Joined as descriptors, the
    /// standing type's `[t]` comes back as a copy of the whole μ, `[μu. ...]`:
    /// the same set under a new id, which reads as growth on every round.
    #[test]
    fn answers_with_the_recursive_type_that_holds_the_other() {
        let mut t = Types::new();
        let standing = tree(&mut t, |t, me| t.list(me));
        let evidence = tree(&mut t, |t, _| {
            let int = t.int();
            let a = t.atom_lit("a");
            let single = t.tuple(&[int]);
            let keyed = t.tuple(&[a, single]);
            let keyed_list = t.list(keyed);
            let triple = t.tuple(&[int, int, int]);
            let inner = t.union(int, triple);
            let inner = t.union(inner, keyed_list);
            let inner_list = t.list(inner);
            t.union(keyed_list, inner_list)
        });
        assert!(
            t.is_subtype(&evidence, &standing),
            "{} ⊑ {}",
            t.display(&evidence),
            t.display(&standing)
        );
        assert!(!t.is_subtype(&standing, &evidence));
        let after = t.union(standing, evidence);
        assert_eq!(after, standing, "standing ∪ evidence = {}", t.display(&after));
        let before = t.union(evidence, standing);
        assert_eq!(before, standing, "evidence ∪ standing = {}", t.display(&before));
    }
    /// A non-recursive union keeps an alternative another one subsumes. As
    /// sets `closure(f, [int]) | closure(f, [any])` is `closure(f, [any])`, but
    /// the narrower alternative is a case split a call site compiles its own
    /// path for, so the join does not absorb it.
    #[test]
    fn keeps_a_subsumed_closure_alternative_when_nothing_is_recursive() {
        let mut t = Types::new();
        let int = t.int();
        let any = t.any();
        let over_int = t.closure_lit(ClosureTarget(66), vec![int], 2);
        let over_any = t.closure_lit(ClosureTarget(66), vec![any], 2);
        assert!(t.is_subtype(&over_int, &over_any));
        let joined = t.union(over_int, over_any);
        assert_ne!(
            joined,
            over_any,
            "the [int] alternative was absorbed: {}",
            t.display(&joined)
        );
        assert!(t.is_equivalent(&joined, &over_any));
        let captures = t
            .callable_clauses(&joined)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|clause| clause.closure.map(|closure| closure.captures))
            .collect::<Vec<_>>();
        assert!(
            captures.contains(&vec![int]) && captures.contains(&vec![any]),
            "{captures:?}"
        );
    }
}

/// A map type holds, for each kind of key, the type its map clauses wrote
/// there: `any` for a clause with no positive, and the join over several clauses.
#[test]
fn a_kind_of_key_reads_what_the_map_clauses_wrote() {
    let mut t = Types::new();
    let (any, int, float) = (t.any(), t.int(), t.float());
    let (every_map, none) = (t.map_top(), t.none());
    let atom_int = t.map_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Atom),
        optional: true,
        value: int,
    }]);
    // A shape lists the kinds it writes; every other kind holds nothing.
    let cases = [
        ("any", any, any, any),
        ("the every-map type", every_map, any, any),
        ("an atom-kind shape", atom_int, int, none),
    ];
    for (name, ty, atom_kind, other_kinds) in cases {
        for domain in MapDomain::ALL {
            let expected = match domain {
                MapDomain::Atom => atom_kind,
                _ => other_kinds,
            };
            assert_eq!(
                t.map_slot_ty(&ty, &MapTypeKey::Domain(domain)),
                expected,
                "{name}: the {domain:?} kind holds what the clause wrote there"
            );
        }
    }

    let atom_float = t.map_of_entries(&[MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Atom),
        optional: true,
        value: float,
    }]);
    let two_clauses = t.union(atom_int, atom_float);
    let joined = t.union(int, float);
    assert_eq!(
        t.map_slot_ty(&two_clauses, &MapTypeKey::Domain(MapDomain::Atom)),
        joined,
        "a type of several map clauses still answers the join of what they wrote"
    );
}

/// What a sole shape wrote for a kind of key is answered as that very type:
/// the same id, not an equal type found again. Ids are compared by readers, so
/// this holds for a type that is every value without being `any`, for a type
/// that holds itself, and with another shape subtracted from the clause.
#[test]
fn a_kind_of_key_holds_the_very_type_its_sole_shape_wrote() {
    let mut t = Types::new();
    let (any, int) = (t.any(), t.int());
    let function = t.arrow(&[int], int);
    let everything_else = t.difference(any, function);
    let every_value_written_otherwise = t.union(function, everything_else);
    assert_ne!(
        every_value_written_otherwise, any,
        "a function type beside everything it is not is every value under another id"
    );
    let atom_keys = |t: &mut Types, value: Ty| {
        t.map_of_entries(&[MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Atom),
            optional: true,
            value,
        }])
    };
    let holds_itself = t.recursive(1, |t, me| {
        let value = t.union(me[0], int);
        vec![atom_keys(t, value)]
    })[0];
    let list_of_itself = t.list(holds_itself);
    let subtracted = atom_keys(&mut t, int);
    let written = [
        ("every value under another id", every_value_written_otherwise),
        ("a map that holds itself", holds_itself),
        ("a list of a map that holds itself", list_of_itself),
    ];
    for (name, value) in written {
        let shape = atom_keys(&mut t, value);
        let minus_a_shape = t.difference(shape, subtracted);
        for (form, map) in [("alone", shape), ("minus another shape", minus_a_shape)] {
            assert_eq!(
                t.map_slot_ty(&map, &MapTypeKey::Domain(MapDomain::Atom)),
                value,
                "{name}, {form}: atom keys hold the id the shape wrote"
            );
        }
    }
}

#[test]
fn a_ground_arrow_contract_stays_in_its_input_position() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    let any = types.any();
    let integer_arrow = types.arrow(&[int], any);
    let atom_arrow = types.arrow(&[atom], any);
    let source = types.tuple(&[integer_arrow, atom_arrow]);
    let swapped = types.tuple(&[atom_arrow, integer_arrow]);
    assert!(types.is_subtype(&source, &swapped));
    assert!(!types.row_column_dominates(&source, &swapped));
    let accepted = types.union(source, swapped);
    assert!(types.row_column_dominates(&source, &accepted));
    assert!(types.row_column_dominates(&swapped, &accepted));
}

#[test]
fn list_row_fusion_preserves_ground_arrows_in_their_cell_positions() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom();
    let any = types.any();
    let tag = types.atom_lit("tag");
    let integer_arrow = types.arrow(&[int], any);
    let atom_arrow = types.arrow(&[atom], any);
    let build = |types: &mut Types, first, second| {
        let end = types.empty_list();
        let tail = types.cons_cell(second, end);
        let tail = types.cons_cell(first, tail);
        types.cons_cell(tag, tail)
    };
    let original = build(&mut types, integer_arrow, atom_arrow);
    let swapped = build(&mut types, atom_arrow, integer_arrow);

    assert!(!types.row_column_dominates(&original, &swapped));
    assert!(!types.row_column_dominates(&swapped, &original));
    assert!(
        types.fuse_list_rows(&[original], &[swapped], true).is_none(),
        "matching list projections do not preserve which cell has which arrow contract",
    );
}

/// `is_function(g, 1)` narrows a value to every one-argument function, which
/// is spelled `none -> any`. Beside a closure literal it is a callable of its
/// own: a call through the union may reach a function no literal names, so a
/// reader must see that arrow, not only the literal's.
#[test]
fn every_function_of_an_arity_is_a_callable_clause_beside_a_closure_literal() {
    let mut t = Types::new();
    let every_unary = t.fun_of_arity(1);
    let literal = t.closure_lit(ClosureTarget(7), vec![], 1);
    let either = t.union(every_unary, literal);
    let clauses = t.callable_clauses(&either).unwrap_or_default();
    let unnamed = clauses.iter().filter(|clause| clause.closure.is_none()).count();
    let named = clauses.iter().filter(|clause| clause.closure.is_some()).count();
    assert_eq!((unnamed, named), (1, 1), "{} reads as {clauses:?}", t.display(&either));
}

/// A list test reads a tail the type names exactly: `[int | []]` is one cell
/// and `[int | [int]]` is two or more, so they ask the same head and DISJOINT
/// tails. That is a separation a seat may claim, and the narrower length is
/// still inside a type that admits both.
#[test]
fn a_list_test_reads_a_tail_the_type_names_exactly() {
    let mut t = Types::new();
    let int = t.int();
    let empty = t.empty_list();
    let one_cell = t.cons_cell(int, empty);
    let more = t.non_empty_list(int);
    let two_or_more = t.cons_cell(int, more);
    let either = t.union(one_cell, two_or_more);
    let ask = |t: &mut Types, ty: Ty| {
        let envelope = t.runtime_type_test_envelope(ty);
        t.runtime_type_predicate(&envelope)
    };
    let (one_ask, more_ask, either_ask) = (ask(&mut t, one_cell), ask(&mut t, two_or_more), ask(&mut t, either));
    assert!(
        one_ask.lists.cells().iter().all(|cell| cell.tail.is_some()),
        "a cell whose tail the type names carries a tail question, through the envelope too",
    );
    assert!(
        !one_ask.overlaps(&more_ask) && !one_ask.overlaps_on_an_erasing_axis(&more_ask),
        "one cell and two or more share every head and no tail, so no list passes both tests",
    );
    assert!(
        one_ask.contained_in(&either_ask) && more_ask.contained_in(&either_ask),
        "each length's test lies inside the test of a type admitting both",
    );
    let list_ask = ask(&mut t, more);
    assert!(
        list_ask.lists.cells().iter().all(|cell| cell.tail.is_none()),
        "a list that names no tail asks only its head, as it always did",
    );
}

/// `fun_of_arity(n)` is every function of `n` arguments, so a function type
/// that subtracts it holds no function of that arity, and the run-time test
/// of the type passes every function but those.
#[test]
fn a_function_type_that_excludes_one_arity_is_tested_as_excluding_it() {
    let mut t = Types::new();
    let functions = t.fun_top();
    let pairs = t.fun_of_arity(2);
    let all_but_pairs = t.difference(functions, pairs);

    assert_eq!(
        t.runtime_type_predicate(&all_but_pairs).callables.arities(),
        &FiniteSet::cofinite([2]),
        "the test passes every function but those of two arguments"
    );
}

/// `not is_function(f, 2)` asks the complement of the functions of two
/// arguments. Its run-time test asks exactly that type, so a type question
/// can stand for it.
#[test]
fn the_complement_of_one_arity_is_a_type_its_run_time_test_asks_exactly() {
    let mut t = Types::new();
    let pairs = t.fun_of_arity(2);
    let complement = t
        .runtime_complement(pairs)
        .expect("every value but the pairs is a runtime type");

    let asked = t.runtime_type_test_envelope(complement);

    assert!(
        t.is_equivalent(&asked, &complement),
        "the test of `{}` asks `{}`",
        t.display(&complement),
        t.display(&asked)
    );
}

/// Subtracting the functions from `int` to `int` leaves functions of one
/// argument that map some integer elsewhere, and a run-time test cannot tell
/// those apart, so the test still passes every arity.
#[test]
fn a_function_type_that_excludes_a_narrower_arrow_is_tested_at_every_arity() {
    let mut t = Types::new();
    let int = t.int();
    let functions = t.fun_top();
    let int_to_int = t.arrow(&[int], int);
    let rest = t.difference(functions, int_to_int);

    assert!(t.runtime_type_predicate(&rest).callables.arities().is_any());
}

/// Small types from every list and tuple constructor, with type variables and
/// recursive lists among them: the shapes a union merges clause by clause.
fn union_sweep_types(t: &mut Types) -> Vec<Ty> {
    let (int, binary, nil) = (t.int(), t.str_t(), t.empty_list());
    let (object, seed) = (t.atom_lit("object"), t.atom_lit("seed"));
    let alpha = t.type_var(TypeVarId(0));
    let leaves = [int, binary, nil, object, seed, alpha];
    let mut tails = vec![nil, alpha];
    tails.push(t.list(int));
    tails.push(t.cons_cell(seed, nil));
    tails.push(
        t.recursive(1, |t, me| {
            let cell = t.cons_cell(object, me[0]);
            let nil = t.empty_list();
            vec![t.union(nil, cell)]
        })[0],
    );
    let mut types = leaves.to_vec();
    for &head in &leaves {
        types.push(t.list(head));
        types.push(t.non_empty_list(head));
        types.push(t.tuple(&[head, seed]));
        for &tail in &tails {
            types.push(t.cons_cell(head, tail));
            types.push(t.cons(head, tail));
        }
    }
    types.extend(tails);
    types
}

/// A union holds both of its operands. The list axis drops a clause another
/// clause covers, so the rule it covers by must agree with subtyping, or the
/// join loses the dropped clause's values.
#[test]
fn a_union_holds_both_of_its_operands() {
    let mut t = Types::new();
    let types = union_sweep_types(&mut t);
    let mut lost = Vec::new();
    for &a in &types {
        for &b in &types {
            let joined = t.union(a, b);
            if !t.is_subtype(&a, &joined) || !t.is_subtype(&b, &joined) {
                lost.push(format!(
                    "{} ∪ {} = {}",
                    t.display(&a),
                    t.display(&b),
                    t.display(&joined)
                ));
            }
        }
    }
    assert!(lost.is_empty(), "unions that lose an operand:\n{}", lost.join("\n"));
}

/// A capture of a closure that may be either of two literals of one lambda
/// holds what either literal holds there; a callable that names no literal
/// has no capture a type names.
#[test]
fn a_closure_capture_holds_what_each_literal_it_may_be_holds() {
    let mut t = Types::new();
    let (int, float) = (t.int(), t.float());
    let ints = t.closure_lit(ClosureTarget(5), vec![int], 1);
    let floats = t.closure_lit(ClosureTarget(5), vec![float], 1);
    let either = t.union(ints, floats);
    let number = t.union(int, float);

    assert_eq!(t.closure_capture(&ints, 0), Some(int));
    assert_eq!(t.closure_capture(&either, 0), Some(number));
    assert_eq!(t.closure_capture(&either, 1), None, "no literal has a second capture");
    let nil = t.nil();
    let surface = t.arrow(&[int], nil);
    let beside = t.union(ints, surface);
    assert_eq!(t.closure_capture(&beside, 0), None, "a surface names no capture");
}

// What a map type says about one key has one written form, the key's field, so
// a difference, a union and a direct spelling of one set intern to one
// identity.
mod map_axis_normal_form {
    use super::*;

    fn atom_key(name: &str) -> MapKey {
        MapKey::Atom(name.into())
    }

    #[test]
    fn a_difference_at_one_named_field_is_the_map_of_that_fields_difference() {
        let mut t = Types::new();
        let int = t.int();
        let x = t.atom_lit("x");
        let int_or_x = t.union(int, x);
        let held = t.map(&[(atom_key("a"), int_or_x)]);
        let taken = t.map(&[(atom_key("a"), int)]);

        let through_difference = t.difference(held, taken);
        let direct = t.map(&[(atom_key("a"), x)]);

        assert_eq!(
            through_difference,
            direct,
            "%{{a: int | :x}} less %{{a: int}} is %{{a: :x}}, got {}",
            t.display(&through_difference)
        );
    }

    #[test]
    fn a_plain_map_folds_a_field_cut_beside_its_struct_cut() {
        let mut t = Types::new();
        let int = t.int();
        let x = t.atom_lit("x");
        let int_or_x = t.union(int, x);
        let held = t.map_literal(&[(atom_key("a"), int_or_x)]);
        let taken = t.map(&[(atom_key("a"), int)]);

        let through_difference = t.difference(held, taken);
        let direct = t.map_literal(&[(atom_key("a"), x)]);

        assert_eq!(
            through_difference,
            direct,
            "a plain %{{a: int | :x}} less %{{a: int}} is a plain %{{a: :x}}, got {}",
            t.display(&through_difference)
        );
    }

    /// A key the positive may lack and the negative requires is absent in
    /// the difference wherever the negative takes every value there.
    #[test]
    fn an_optional_field_less_a_required_one_of_its_type_is_absent() {
        let mut t = Types::new();
        let int = t.int();
        let none = t.none();
        let entry = |optional, value| MapTypeEntry {
            key: MapTypeKey::Literal(atom_key("a")),
            optional,
            value,
        };
        let held = t.map_of_entries(&[entry(true, int)]);
        let taken = t.map(&[(atom_key("a"), int)]);

        let through_difference = t.difference(held, taken);
        let direct = t.map_of_entries(&[entry(true, none)]);

        assert_eq!(
            through_difference,
            direct,
            "an optional int field less a required one is the field absent, got {}",
            t.display(&through_difference)
        );
    }

    /// Two cut fields are no single map: the negative stays, and the set is
    /// unchanged.
    #[test]
    fn a_difference_at_two_fields_keeps_its_negative() {
        let mut t = Types::new();
        let int = t.int();
        let x = t.atom_lit("x");
        let y = t.atom_lit("y");
        let int_or_x = t.union(int, x);
        let int_or_y = t.union(int, y);
        let held = t.map(&[(atom_key("a"), int_or_x), (atom_key("b"), int_or_y)]);
        let taken = t.map(&[(atom_key("a"), int), (atom_key("b"), int)]);

        let difference = t.difference(held, taken);

        assert!(
            t.descr(&difference).maps.iter().any(|clause| !clause.neg.is_empty()),
            "a cut at two fields stays a negative, got {}",
            t.display(&difference)
        );
        let a_x = t.map(&[(atom_key("a"), x), (atom_key("b"), int_or_y)]);
        assert!(t.is_subtype(&a_x, &difference), "the maps whose a is :x remain");
        assert!(
            t.is_disjoint(&taken, &difference),
            "the maps the negative takes are gone"
        );
    }

    /// Every map less `%{status: :ok}` is the maps whose `status` is absent
    /// or holds anything else: one field, and no negative.
    #[test]
    fn a_cut_at_a_key_the_positive_does_not_name_is_that_keys_optional_field() {
        let mut t = Types::new();
        let any = t.any();
        let ok = t.atom_lit("ok");
        let not_ok = t.difference(any, ok);
        let every_map = t.map_top();
        let taken = t.map(&[(atom_key("status"), ok)]);

        let through_difference = t.difference(every_map, taken);
        let direct = t.map_of_entries(&[optional("status", not_ok)]);

        assert_eq!(
            through_difference,
            direct,
            "map less %{{status: :ok}} is one optional field, got {}",
            t.display(&through_difference)
        );
    }

    fn optional(name: &str, value: Ty) -> MapTypeEntry {
        MapTypeEntry {
            key: MapTypeKey::Literal(atom_key(name)),
            optional: true,
            value,
        }
    }

    /// The maps that miss `%{k: :v}` arrive as the maps without `k` and the
    /// maps whose `k` holds something else. Together they are one clause, so
    /// misses of different keys do not multiply.
    #[test]
    fn misses_of_different_keys_are_one_clause() {
        let mut t = Types::new();
        let any = t.any();
        let mut held = t.map_top();
        for at in 0..6 {
            let key = atom_key(&format!("k{at}"));
            let value = t.atom_lit(&format!("v{at}"));
            let other_value = t.difference(any, value);
            let with_key = t.map(&[(key.clone(), any)]);
            let without = t.difference(held, with_key);
            let other = t.map(&[(key, other_value)]);
            let holds_other = t.intersect(held, other);
            held = t.union(without, holds_other);
        }

        let clauses = &t.descr(&held).maps;
        assert_eq!(clauses.len(), 1, "got {}", t.display(&held));
        assert!(clauses[0].neg.is_empty(), "got {}", t.display(&held));
    }

    /// An optional field that holds all its key's kind holds says nothing, so
    /// it is not written.
    #[test]
    fn a_field_that_limits_nothing_is_not_written() {
        let mut t = Types::new();
        let any = t.any();
        let with_key = t.map(&[(atom_key("k"), any)]);
        let every_map = t.map_top();
        let without = t.difference(every_map, with_key);

        assert_eq!(t.union(without, with_key), every_map);
        assert_eq!(t.map_of_entries(&[optional("k", any)]), every_map);
    }

    /// A field that takes something from every map is displayed as what it
    /// takes, and one that states a type is displayed as that type.
    #[test]
    fn a_field_cut_from_every_map_displays_as_the_maps_it_excludes() {
        let mut t = Types::new();
        let [any, int, ok] = [t.any(), t.int(), t.atom_lit("ok")];
        let every_map = t.map_top();
        let taken = t.map(&[(atom_key("status"), ok)]);
        let with_key = t.map(&[(atom_key("status"), any)]);

        let without_ok = t.difference(every_map, taken);
        let without_key = t.difference(every_map, with_key);
        let open = t.map(&[(atom_key("a"), int)]);
        let plain_map = t.plain_map();
        let plain = t.intersect(open, plain_map);
        let stated = t.map_of_entries(&[optional("a", int)]);

        assert_eq!(t.display(&without_ok), "not(%{:status: :ok})");
        assert_eq!(t.display(&without_key), "not(%{:status: any})");
        assert_eq!(t.display(&plain), "%{:a: int} & not(%{:__struct__: atom})");
        assert_eq!(t.display(&stated), "%{optional(:a) => int}");
    }

    /// Two maps that hold different values under a key both require stay two
    /// clauses: a union of structs still lists each struct.
    #[test]
    fn maps_that_both_hold_the_key_stay_apart() {
        let mut t = Types::new();
        let int = t.int();
        let [a, b] = ["A", "B"].map(|name| t.struct_map(&module_name(name), &[(atom_key("x"), int)]));
        let either = t.union(a, b);

        assert_eq!(
            t.listed_structs(&either),
            Some(vec![module_name("A"), module_name("B")])
        );
    }
}
