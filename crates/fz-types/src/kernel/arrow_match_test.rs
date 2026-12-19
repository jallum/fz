#[cfg(test)]
mod tests {
    use super::super::super::MapKey;
    use super::super::*;
    use crate::fast_hash::HashMap;

    fn no_bounds() -> HashMap<TypeVarId, Ty> {
        HashMap::default()
    }

    #[test]
    fn the_domain_envelope_covers_each_bounded_instantiation_in_both_arrow_positions() {
        let mut t = Types::new();
        let id = TypeVarId(41);
        let var = t.type_var(id);
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let bound = t.union(a, b);
        let bounds = [(id, bound)].into_iter().collect();
        let pattern = t.arrow(&[var], var);
        let row = t.clause_domain_row(&[var, pattern], &bounds);
        let bounded_arrow = t.arrow(&[bound], bound);
        assert_eq!(row, [bound, bounded_arrow]);

        let envelope = t.clause_domain_at_every_instantiation(&[var, pattern], &bounds);
        assert_eq!(envelope[0], bound);
        for atom in [a, b] {
            let concrete = t.arrow(&[atom], atom);
            assert!(t.is_subtype(&concrete, &envelope[1]));
        }
        let none = t.none();
        let expected = t.arrow(&[none], bound);
        assert!(t.is_equivalent(&envelope[1], &expected));
    }

    // Behavior 1: the Known / Underconstrained / Invalid trichotomy.
    #[test]
    fn grounded_argument_yields_known() {
        // (a) -> a applied to (int) grounds a = int.
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        match t.match_arrow(&[a], &a, &no_bounds(), &[int]) {
            ArrowMatch::Known { result, .. } => assert_eq!(result, int),
            other => panic!("expected Known, got {other:?}"),
        }
    }

    #[test]
    fn variable_argument_yields_underconstrained() {
        // (a) -> a applied to a still-free variable leaves the result free.
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let free = t.type_var(TypeVarId(999));
        match t.match_arrow(&[a], &a, &no_bounds(), &[free]) {
            ArrowMatch::Underconstrained { .. } => {}
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    #[test]
    fn arity_mismatch_yields_invalid() {
        // Behavior 3: structural mismatch -> Invalid (arrow arity).
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        assert_eq!(
            t.match_arrow(&[a], &a, &no_bounds(), &[int, str_t]),
            ArrowMatch::Invalid
        );
    }

    // Behavior 2: union-on-rebind when one variable binds several witnesses.
    #[test]
    fn repeated_variable_unions_its_witnesses() {
        // (a, a) -> a applied to (int, str) binds a = int | str, not just int.
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let expected = t.union(int, str_t);
        match t.match_arrow(&[a, a], &a, &no_bounds(), &[int, str_t]) {
            ArrowMatch::Known { result, .. } => {
                assert!(t.is_equivalent(&result, &expected), "a must bind int | str");
            }
            other => panic!("expected Known with unioned result, got {other:?}"),
        }
    }

    // Behavior 4: tuple-arity mismatch -> Invalid. Tuples width-match, so the
    // mismatch is a witness NARROWER than the pattern: a 3-field pattern cannot
    // accept a ground 2-tuple.
    #[test]
    fn tuple_arity_mismatch_yields_invalid() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let pat = t.tuple(&[a, a, a]);
        let int = t.int();
        let two = t.tuple(&[int, int]);
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[two]), ArrowMatch::Invalid);
    }

    // Behavior 4 (map-key presence): a pattern key absent from a ground witness map -> Invalid.
    #[test]
    fn missing_map_key_yields_invalid() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let key = MapKey::Atom("k".to_string());
        let other = MapKey::Atom("other".to_string());
        let pat = t.map(&[(key, a)]);
        let int = t.int();
        let witness = t.map(&[(other, int)]);
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[witness]), ArrowMatch::Invalid);
    }

    // A variable that IS the argument is bound to the argument, and `[]` is no
    // exception. `f(a) :: a` at `[]` -- the shape of `dbg([])` -- observes the
    // whole empty list at a bare variable, so `a = []` is a fact about the
    // call and the result is `[]`, not `any` and not free.
    //
    // The retired fz-f98.16 cleaner dropped exactly this binding, reasoning
    // that `[]` is a member of every list type so a binding it pins is noise.
    // The reasoning describes a DIFFERENT shape -- `[a]` observing `[]`, where
    // the collectors bind nothing at all because `[]` has no element (see
    // `an_empty_list_pins_nothing_through_a_list_pattern`) -- and there the
    // cleaner had nothing to drop. Its only reach was here, where the binding
    // is evidence (fz-kdt.120).
    #[test]
    fn empty_list_binding_is_a_fact() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let empty = t.empty_list();
        match t.match_arrow(&[a], &a, &no_bounds(), &[empty]) {
            ArrowMatch::Known { result, .. } => {
                assert!(
                    t.is_equivalent(&result, &empty),
                    "a bare variable observing `[]` is bound to `[]`"
                );
            }
            other => panic!("expected Known [] for an empty-list binding, got {other:?}"),
        }
    }

    // The other half of the same fact, and the reason no cleaner was ever
    // needed for it: through a LIST PATTERN, `[]` pins the BOTTOM of the
    // lower-bound lattice. `[]`'s element reads as `none`, so `[a]` at `[]`
    // binds `a = none` -- the least solution, and a true one: `[none]` IS the
    // empty list. A bottom lower bound is absorbed the instant any other
    // occurrence contributes, which is why `([a], [a])` at `([int], [])`
    // answers `[int]` with no veto in sight (the sibling pin below).
    #[test]
    fn an_empty_list_pins_the_bottom_element_through_a_list_pattern() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let empty = t.empty_list();
        match t.match_arrow(&[list_a], &a, &no_bounds(), &[empty]) {
            ArrowMatch::Known { params, result } => {
                assert!(t.is_empty(&result), "`[]`'s element is the bottom lower bound");
                assert!(
                    t.is_equivalent(&params[0], &empty),
                    "and instantiating `[a]` with it gives back the empty list"
                );
            }
            other => panic!("expected Known none for `[a]` at `[]`, got {other:?}"),
        }
    }

    // fz-f98.16's own shape, and the JOIN is what answers it.
    // `List.reverse/2` is spec'd `([a], [a]) :: [a]`, so
    // `List.reverse([1, 2, 3], [])` bounds `a` from below at `int` from the
    // first parameter and at `none` from the second, and `join(int, none)` is
    // `int`. The empty-list position must not throw away what the other
    // position proved: when the fz-f98.16 cleaner vetoed `a` for the whole
    // position, `[a]` collapsed to `[]` and the caller's good `[int]` argument
    // was narrowed to the empty list.
    #[test]
    fn a_bottom_bound_from_an_empty_list_is_absorbed_by_the_join() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let int = t.int();
        let list_int = t.list(int);
        let empty = t.empty_list();
        match t.match_arrow(&[list_a, list_a], &list_a, &no_bounds(), &[list_int, empty]) {
            ArrowMatch::Known { params, result } => {
                assert_eq!(params, vec![list_int, list_int], "both parameters instantiate to [int]");
                assert_eq!(result, list_int, "the result instantiates to [int]");
            }
            other => panic!("expected Known with a = int, got {other:?}"),
        }
    }

    // A union-of-tuples pattern whose alternatives have DIFFERENT arities must
    // match a ground witness against the alternative of the witness's own
    // arity, not demand the widest arity of the union. This is the
    // `Enum.reduce_finish` shape: `{:done, a} | {:halted, a} | {:suspended, a,
    // () -> any}` applied to `{:done, int}` grounds a = int.
    #[test]
    fn mixed_arity_tuple_union_pattern_matches_by_alternative_arity() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let done = t.atom_lit("done");
        let halted = t.atom_lit("halted");
        let suspended = t.atom_lit("suspended");
        let any = t.any();
        let continuation = t.arrow(&[], any);
        let done_pat = t.tuple(&[done, a]);
        let halted_pat = t.tuple(&[halted, a]);
        let suspended_pat = t.tuple(&[suspended, a, continuation]);
        let pat = t.union(done_pat, halted_pat);
        let pat = t.union(pat, suspended_pat);
        let int = t.int();
        let witness = t.tuple(&[done, int]);
        match t.match_arrow(&[pat], &a, &no_bounds(), &[witness]) {
            ArrowMatch::Known { result, .. } => assert_eq!(result, int),
            other => panic!("expected Known with a = int, got {other:?}"),
        }
    }

    // The same shape must still reject a witness no alternative accepts.
    #[test]
    fn mixed_arity_tuple_union_pattern_rejects_uncovered_witness() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let done = t.atom_lit("done");
        let suspended = t.atom_lit("suspended");
        let any = t.any();
        let continuation = t.arrow(&[], any);
        let done_pat = t.tuple(&[done, a]);
        let suspended_pat = t.tuple(&[suspended, a, continuation]);
        let pat = t.union(done_pat, suspended_pat);
        let other_tag = t.atom_lit("other");
        let int = t.int();
        let witness = t.tuple(&[other_tag, int]);
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[witness]), ArrowMatch::Invalid);
    }

    // A pattern that unions ACROSS kinds (`:first | {:acc, a}`) accepts a
    // witness through its non-tuple member: the tuple collector must not veto
    // the signature for a witness the atom member covers. This is the
    // `Enum.reduce_first_acc` shape: applied to `:first` the signature fits
    // and `a` stays free.
    #[test]
    fn cross_kind_union_pattern_accepts_a_non_tuple_witness() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let first = t.atom_lit("first");
        let acc_tag = t.atom_lit("acc");
        let acc_pat = t.tuple(&[acc_tag, a]);
        let pat = t.union(first, acc_pat);
        match t.match_arrow(&[pat], &a, &no_bounds(), &[first]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the :first member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    // The same cross-kind union nested inside a tuple field: `{:done, :first |
    // {:acc, a}}` applied to `{:done, :first}` (the `reduce_first_finish`
    // shape) fits with `a` free.
    #[test]
    fn cross_kind_union_nested_in_a_tuple_field_accepts_the_atom_member() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let done = t.atom_lit("done");
        let first = t.atom_lit("first");
        let acc_tag = t.atom_lit("acc");
        let acc_pat = t.tuple(&[acc_tag, a]);
        let state_pat = t.union(first, acc_pat);
        let pat = t.tuple(&[done, state_pat]);
        let witness_field = t.atom_lit("first");
        let witness = t.tuple(&[done, witness_field]);
        match t.match_arrow(&[pat], &a, &no_bounds(), &[witness]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the {{:done, :first}} member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    // A cross-kind union still rejects a TUPLE witness that no tuple member
    // accepts: `{:other, int}` cannot be `:first` (kind-disjoint) and matches
    // no tuple alternative.
    #[test]
    fn cross_kind_union_pattern_rejects_an_uncovered_tuple_witness() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let first = t.atom_lit("first");
        let acc_tag = t.atom_lit("acc");
        let acc_pat = t.tuple(&[acc_tag, a]);
        let pat = t.union(first, acc_pat);
        let other_tag = t.atom_lit("other");
        let int = t.int();
        let witness = t.tuple(&[other_tag, int]);
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[witness]), ArrowMatch::Invalid);
    }

    // The veto question is whether the WITNESS lands in the pattern's
    // other-kind content, not whether such content exists: `:third` is
    // accepted by neither `:first` nor `{:acc, a}`, so the signature is
    // Invalid even though the pattern is a cross-kind union.
    #[test]
    fn cross_kind_union_pattern_rejects_a_witness_no_member_accepts() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let first = t.atom_lit("first");
        let acc_tag = t.atom_lit("acc");
        let acc_pat = t.tuple(&[acc_tag, a]);
        let pat = t.union(first, acc_pat);
        let third = t.atom_lit("third");
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[third]), ArrowMatch::Invalid);
    }

    // The same acceptance question per kind collector: a cross-kind union
    // whose non-<kind> member does not accept the witness is Invalid; one
    // whose non-<kind> member does accept it defers with the variable free.
    #[test]
    fn cross_kind_union_with_list_member_vetoes_by_witness_acceptance() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_pat = t.list(a);
        let empty_tag = t.atom_lit("empty");
        let pat = t.union(list_pat, empty_tag);
        let third = t.atom_lit("third");
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[third]), ArrowMatch::Invalid);
        let empty_witness = t.atom_lit("empty");
        match t.match_arrow(&[pat], &a, &no_bounds(), &[empty_witness]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the :empty member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    #[test]
    fn cross_kind_union_with_resource_member_vetoes_by_witness_acceptance() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let resource_pat = t.resource(a);
        let none_tag = t.atom_lit("none");
        let pat = t.union(resource_pat, none_tag);
        let third = t.atom_lit("third");
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[third]), ArrowMatch::Invalid);
        let none_witness = t.atom_lit("none");
        match t.match_arrow(&[pat], &a, &no_bounds(), &[none_witness]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the :none member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    #[test]
    fn cross_kind_union_with_map_member_vetoes_by_witness_acceptance() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let key = MapKey::Atom("k".to_string());
        let map_pat = t.map(&[(key, a)]);
        let none_tag = t.atom_lit("none");
        let pat = t.union(map_pat, none_tag);
        let third = t.atom_lit("third");
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[third]), ArrowMatch::Invalid);
        let none_witness = t.atom_lit("none");
        match t.match_arrow(&[pat], &a, &no_bounds(), &[none_witness]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the :none member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    #[test]
    fn cross_kind_union_with_arrow_member_vetoes_by_witness_acceptance() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let arrow_pat = t.arrow(&[a], a);
        let none_tag = t.atom_lit("none");
        let pat = t.union(arrow_pat, none_tag);
        let third = t.atom_lit("third");
        assert_eq!(t.match_arrow(&[pat], &a, &no_bounds(), &[third]), ArrowMatch::Invalid);
        let none_witness = t.atom_lit("none");
        match t.match_arrow(&[pat], &a, &no_bounds(), &[none_witness]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(t.has_vars(&result), "a must stay free for the :none member");
            }
            other => panic!("expected Underconstrained, got {other:?}"),
        }
    }

    // Bounds: a witness violating a variable's bound -> Invalid.
    #[test]
    fn bound_violation_yields_invalid() {
        // (a) -> a  when a: int, applied to (str) violates the bound.
        let mut t = Types::new();
        let v = TypeVarId(7);
        let a = t.type_var(v);
        let int = t.int();
        let str_t = t.str_t();
        let mut bounds = HashMap::default();
        bounds.insert(v, int);
        assert_eq!(t.match_arrow(&[a], &a, &bounds, &[str_t]), ArrowMatch::Invalid);
    }

    #[test]
    fn dependent_rhs_only_bound_closes_before_validation() {
        let mut t = Types::new();
        let outer = TypeVarId(7);
        let inner = TypeVarId(3);
        let outer_ty = t.type_var(outer);
        let inner_ty = t.type_var(inner);
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let domain = t.union(a, b);
        let mut bounds = HashMap::default();
        bounds.insert(outer, inner_ty);
        bounds.insert(inner, domain);

        match t.match_arrow(&[outer_ty], &outer_ty, &bounds, &[a]) {
            ArrowMatch::Known { result, .. } => assert_eq!(result, a),
            other => panic!("expected known dependent-bound match, got {other:?}"),
        }
    }

    #[test]
    fn a_parameter_without_a_type_variable_is_not_walked_whatever_it_holds() {
        // A parameter with no type variable has nothing to bind, so matching
        // an argument against it reads the same descriptors whether the
        // parameter is a scalar, every value, or a tuple of a list of maps and
        // an arrow.
        let mut t = Types::new();
        let int = t.int();
        let float = t.float();
        let number = t.union(int, float);
        let callback = t.arrow(&[int], int);
        let [witness, rich] = [int, number].map(|value| {
            let record = t.map(&[(MapKey::Atom("k".to_string()), value)]);
            let records = t.list(record);
            t.tuple(&[records, callback])
        });
        let parameters = [int, t.any(), rich];
        assert!(!t.is_empty(&witness));
        for parameter in parameters {
            let answer = t.match_arrow(&[parameter], &int, &no_bounds(), &[witness]);
            assert_eq!(
                answer,
                ArrowMatch::Known {
                    params: vec![parameter],
                    result: int
                }
            );
        }

        let reads = parameters.map(|parameter| {
            let before = t.descr_reads();
            t.match_arrow(&[parameter], &int, &no_bounds(), &[witness]);
            t.descr_reads() - before
        });
        assert_eq!(
            reads, [reads[0]; 3],
            "reads for a scalar, every value, and a structured parameter"
        );
    }
}

// ---------------------------------------------------------------------------
// PINNED VERDICTS. The adversarial constructions the fz-kdt.120, fz-kdt.184
// and fz-kdt.192 reviews built to attack this calculator, promoted from
// throwaway probes to named tests that assert the verdict it gives them.
// A pin is a fact, not an endorsement: several record answers that are wrong
// and say so, naming the ticket that must move them. None of them may move
// without an argument written here.
// ---------------------------------------------------------------------------
#[cfg(test)]
mod pinned_verdicts {
    use super::super::super::MapKey;
    use super::super::*;
    use crate::fast_hash::HashMap;

    fn no_bounds() -> HashMap<TypeVarId, Ty> {
        HashMap::default()
    }

    /// The verdict as the pin table records it.
    fn render(t: &Types, v: &ArrowMatch) -> String {
        match v {
            ArrowMatch::Known { params, result } => {
                let ps: Vec<String> = params.iter().map(|p| t.display(p)).collect();
                format!("Known params=[{}] result={}", ps.join(", "), t.display(result))
            }
            ArrowMatch::Underconstrained { params, result } => {
                let ps: Vec<String> = params.iter().map(|p| t.display(p)).collect();
                format!(
                    "Underconstrained params=[{}] result={}",
                    ps.join(", "),
                    t.display(result)
                )
            }
            ArrowMatch::Invalid => "Invalid".to_string(),
        }
    }

    // R0. Is an INTERSECTION of arrows (an overloaded callable) even
    // representable, and does `callable_clauses` hand the matcher two clauses?
    #[test]
    fn r0_overload_representation() {
        let mut t = Types::new();
        let int = t.int();
        let str_t = t.str_t();
        let f1 = t.arrow(&[int], int);
        let f2 = t.arrow(&[str_t], str_t);
        let and = t.intersect(f1, f2);
        let or = t.union(f1, f2);
        assert_eq!(
            t.display(&and),
            "(int | binary -> none)",
            "an intersection of arrows collapses to one clause"
        );
        assert_eq!(t.callable_clauses(&and).map(|c| c.len()), Some(1));
        assert_eq!(t.display(&or), "(binary -> binary) | (int -> int)");
        assert_eq!(t.callable_clauses(&or).map(|c| c.len()), Some(2));
        assert!(!t.is_empty(&and));
    }

    // R1. An OVERLOADED (intersection) callable argument. `map([a], (a) -> b)
    // :: [b]` at `([int], ((int)->int) and ((binary)->binary))`. The call is
    // legal: the overload accepts ints. If the upper bounds of the two clauses
    // are MET, `a`'s upper is `int ∩ binary = none` and the lower `int` escapes
    // it — a FALSE Invalid.
    //
    // `b = none` makes the result `[none]`, which is the empty list and is
    // stored and rendered as one.
    #[test]
    fn r1_overloaded_callable_argument() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let f1 = t.arrow(&[int], int);
        let f2 = t.arrow(&[str_t], str_t);
        let overloaded = t.intersect(f1, f2);
        let list_a = t.list(a);
        let mapper = t.arrow(&[a], b);
        let list_b = t.list(b);
        let list_int = t.list(int);
        let v = t.match_arrow(&[list_a, mapper], &list_b, &no_bounds(), &[list_int, overloaded]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], (int -> none)] result=[]",
            "R1 overloaded"
        );
    }

    // R2. MOVED, and the move is a FIX. A UNION-of-arrows callable argument:
    // `(int)->int | (binary)->binary` guarantees nothing about which clause
    // you hold, so the only safe domain is `int ∩ binary = none` and Invalid
    // is the honest answer. The pattern-derived witness restated the argument
    // as the pattern and reported `Known [int | binary]` -- an unsound accept
    // reached with no polarity machinery at all, just by asking what the call
    // supplied.
    #[test]
    fn r2_union_of_arrows_argument() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let f1 = t.arrow(&[int], int);
        let f2 = t.arrow(&[str_t], str_t);
        let either = t.union(f1, f2);
        let list_a = t.list(a);
        let mapper = t.arrow(&[a], b);
        let list_b = t.list(b);
        let list_int = t.list(int);
        let v = t.match_arrow(&[list_a, mapper], &list_b, &no_bounds(), &[list_int, either]);
        assert_eq!(render(&t, &v), "Invalid", "R2 union-of-arrows");
    }

    // R3. A variable in a MAP VALUE under an arrow parameter: is the map field
    // covariant, and does the flip reach through it?
    // `f([a], ({k: a}) -> nil) :: [a]` at `([int], ({k: any}) -> nil)`.
    #[test]
    fn r3_map_field_under_an_arrow_parameter() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let key = MapKey::Atom("k".to_string());
        let int = t.int();
        let any = t.any();
        let nil = t.nil();
        let pat_map = t.map(&[(key.clone(), a)]);
        let wit_map = t.map(&[(key, any)]);
        let pat_fn = t.arrow(&[pat_map], nil);
        let wit_fn = t.arrow(&[wit_map], nil);
        let list_a = t.list(a);
        let list_int = t.list(int);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, wit_fn]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], (%{:k: int} -> :nil)] result=[int]",
            "R3 map-under-param"
        );
    }

    // R4. The same through a RESOURCE payload — the lattice's other
    // single-field carrier. If a resource payload were INVARIANT, neither a
    // lower nor an upper bound would be the whole story.
    #[test]
    fn r4_resource_payload_under_an_arrow_parameter() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let nil = t.nil();
        let pat_res = t.resource(a);
        let wit_res = t.resource(any);
        let pat_fn = t.arrow(&[pat_res], nil);
        let wit_fn = t.arrow(&[wit_res], nil);
        let list_a = t.list(a);
        let list_int = t.list(int);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, wit_fn]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], (resource(int) -> :nil)] result=[int]",
            "R4 resource-under-param"
        );
        // And covariantly, for contrast: `resource(any)` at `resource(a)`. A
        // resource over every payload IS every resource, so the axis holds its
        // top, which display renders back as the `resource(any)` a user writes.
        let v2 = t.match_arrow(&[pat_res], &a, &no_bounds(), &[wit_res]);
        assert_eq!(
            render(&t, &v2),
            "Known params=[resource(any)] result=any",
            "R4 resource-covariant"
        );
    }

    // R5. A PARTIALLY GROUND callable argument — the state a closure passes
    // through while the fixpoint is still running. `map([a], (a) -> b) :: [b]`
    // at `([int | binary], (int) -> b999)`. The closure's parameter is already
    // ground and NARROWER than the list the call also supplies.
    #[test]
    fn r5_partially_ground_closure_narrower_than_the_list() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let mixed = t.union(int, str_t);
        let list_mixed = t.list(mixed);
        let list_a = t.list(a);
        let mapper = t.arrow(&[a], b);
        let list_b = t.list(b);
        let ret_var = t.type_var(TypeVarId(999));
        let half = t.arrow(&[int], ret_var);
        let v = t.match_arrow(&[list_a, mapper], &list_b, &no_bounds(), &[list_mixed, half]);
        assert_eq!(
            render(&t, &v),
            "Underconstrained params=[[int | binary], (int | binary -> a1)] result=[a1]",
            "R5 half-ground closure"
        );
    }

    // R6. THREE parameter descents: `f((((a) -> nil) -> nil) -> nil) :: [a]`
    // at the same shape with `int` at the leaf. An odd number of flips is an
    // UPPER bound, so `a` must stay free.
    #[test]
    fn r6_three_deep_arrow_is_still_an_upper_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let nil = t.nil();
        let int = t.int();
        let p1 = t.arrow(&[a], nil);
        let p2 = t.arrow(&[p1], nil);
        let p3 = t.arrow(&[p2], nil);
        let w1 = t.arrow(&[int], nil);
        let w2 = t.arrow(&[w1], nil);
        let w3 = t.arrow(&[w2], nil);
        let list_a = t.list(a);
        let v = t.match_arrow(&[p3], &list_a, &no_bounds(), &[w3]);
        assert_eq!(
            render(&t, &v),
            "Underconstrained params=[(((a0 -> :nil) -> :nil) -> :nil)] result=[a0]",
            "R6 three-deep"
        );
    }

    // R7. An arrow RESULT whose parameter is a TUPLE carrying the variable:
    // `f(a, ({a, int} -> nil)) :: ({a, int} -> nil)` at `(int, ({any, int}) ->
    // nil)`. The published result must use the LOWER bound.
    #[test]
    fn r7_tuple_inside_a_contravariant_result() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let nil = t.nil();
        let pat_pair = t.tuple(&[a, int]);
        let pat_fn = t.arrow(&[pat_pair], nil);
        let wit_pair = t.tuple(&[any, int]);
        let wit_fn = t.arrow(&[wit_pair], nil);
        let v = t.match_arrow(&[a, pat_fn], &pat_fn, &no_bounds(), &[int, wit_fn]);
        assert_eq!(
            render(&t, &v),
            "Known params=[int, ({int, int} -> :nil)] result=({int, int} -> :nil)",
            "R7 tuple-in-contravariant-result"
        );
    }

    // R8. A DECLARED bound meeting an observed upper bound.
    // `f(a, (a) -> nil) :: a when a: int | float` at `(int, (float) -> nil)`.
    // The lower bound is `int`, the upper `float`: no solution exists.
    #[test]
    fn r8_declared_bound_meets_an_upper_bound() {
        let mut t = Types::new();
        let v = TypeVarId(7);
        let tv = t.type_var(v);
        let int = t.int();
        let float = t.float();
        let nil = t.nil();
        let dom = t.union(int, float);
        let mut bounds = HashMap::default();
        bounds.insert(v, dom);
        let pat_fn = t.arrow(&[tv], nil);
        let wit_fn = t.arrow(&[float], nil);
        let verdict = t.match_arrow(&[tv, pat_fn], &tv, &bounds, &[int, wit_fn]);
        assert_eq!(render(&t, &verdict), "Invalid", "R8 bound-vs-upper");
    }

    // R9. `any` and `none` on both sides of a parameter arrow.
    #[test]
    fn r9_any_and_none_witnesses() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let none = t.none();
        let nil = t.nil();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let pat_fn = t.arrow(&[a], nil);
        let none_fn = t.arrow(&[none], nil);
        let any_fn = t.arrow(&[any], nil);
        let v1 = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, none_fn]);
        assert_eq!(render(&t, &v1), "Invalid", "R9 (none)->nil argument");
        let v2 = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, any_fn]);
        assert_eq!(
            render(&t, &v2),
            "Known params=[[int], (int -> :nil)] result=[int]",
            "R9 (any)->nil argument"
        );
        // `any` as the covariant witness of the element itself. A list over
        // every element is every list, so the axis holds its top, which display
        // renders back as the `[any]` a user writes.
        let list_any = t.list(any);
        let v3 = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_any, any_fn]);
        assert_eq!(
            render(&t, &v3),
            "Known params=[[any], (any -> :nil)] result=[any]",
            "R9 [any] + (any)->nil"
        );
    }

    // R10. A callable argument with MORE parameters than the pattern declares.
    #[test]
    fn r10_arity_mismatch_under_contravariance() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let pat_fn = t.arrow(&[a], nil);
        let wide = t.arrow(&[int, int], nil);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, wide]);
        assert_eq!(render(&t, &v), "Invalid", "R10 wide callable");
    }

    // R11. The report's headline off-corpus case, and this ticket's own
    // reproducer: `reduce([a], b, (a, b) -> b) :: b` at
    // `([int], int, (binary, int) -> int)`. The third position OBSERVES
    // `(binary, int) -> int`; a pattern-derived witness restated it as
    // `(a, int) -> int` as soon as `a` failed to bind there, and `binary` --
    // the whole reason the call is illegal -- was unrecoverable from it. The
    // verdict is `Invalid` either way (the polluted union reached it by
    // another route), so what this pins is the ARGUMENT'S survival, not a
    // changed answer; the discriminating cases are the two structural-gate
    // tests below.
    #[test]
    fn r11_reduce_with_a_binary_reducer() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let reducer = t.arrow(&[a, b], b);
        let bad = t.arrow(&[str_t, int], int);
        let v = t.match_arrow(&[list_a, b, reducer], &b, &no_bounds(), &[list_int, int, bad]);
        assert_eq!(render(&t, &v), "Invalid", "R11 reduce/binary reducer");
    }

    // R12. A FREE VARIABLE inside the upper bound: `f([a], (a) -> nil) :: [a]`
    // at `([int], (c) -> nil)` where `c` is some other variable. `is_subtype`
    // over a var-carrying upper bound is where a solvability gate would be
    // most likely to misjudge.
    #[test]
    fn r12_free_variable_inside_the_upper_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let c = t.type_var(TypeVarId(4242));
        let list_a = t.list(a);
        let list_int = t.list(int);
        let pat_fn = t.arrow(&[a], nil);
        let var_fn = t.arrow(&[c], nil);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, var_fn]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], (int -> :nil)] result=[int]",
            "R12 var upper bound"
        );
    }

    // R13. TWO callable arguments bounding the same variable from above with
    // disjoint domains: the meet is `none` and every lower bound escapes it.
    #[test]
    fn r13_two_disjoint_upper_bounds() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let nil = t.nil();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let pat_fn = t.arrow(&[a], nil);
        let int_fn = t.arrow(&[int], nil);
        let str_fn = t.arrow(&[str_t], nil);
        let v = t.match_arrow(
            &[list_a, pat_fn, pat_fn],
            &list_a,
            &no_bounds(),
            &[list_int, int_fn, str_fn],
        );
        assert_eq!(render(&t, &v), "Invalid", "R13 two disjoint uppers");
    }

    // R14. The A2 question with the variable ALSO in a covariant result:
    // `each([a], (a) -> any) :: :ok` has no `a` in the result at all, but
    // `f((a) -> nil) :: [a]` does. Does anything downstream want `[any]`?
    #[test]
    fn r14_only_upper_bounded_variable_in_the_result() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let nil = t.nil();
        let any = t.any();
        let int = t.int();
        let pat_fn = t.arrow(&[a], nil);
        let list_a = t.list(a);
        let any_fn = t.arrow(&[any], nil);
        let int_fn = t.arrow(&[int], nil);
        let v1 = t.match_arrow(&[pat_fn], &list_a, &no_bounds(), &[any_fn]);
        assert_eq!(
            render(&t, &v1),
            "Underconstrained params=[(a0 -> :nil)] result=[a0]",
            "R14 only-upper (any)"
        );
        let v2 = t.match_arrow(&[pat_fn], &list_a, &no_bounds(), &[int_fn]);
        assert_eq!(
            render(&t, &v2),
            "Underconstrained params=[(a0 -> :nil)] result=[a0]",
            "R14 only-upper (int)"
        );
    }

    // R15. An `[]` witness UNDER an arrow parameter, where the polarity flip
    // makes it an UPPER bound. `f([a], (a) -> nil) :: [a]` at
    // `([int], ([]) -> nil)`.
    #[test]
    fn r15_empty_list_under_an_arrow_parameter() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let empty = t.empty_list();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let pat_fn = t.arrow(&[a], nil);
        let empty_fn = t.arrow(&[empty], nil);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, empty_fn]);
        assert_eq!(render(&t, &v), "Invalid", "R15 [] under a parameter");
        // And the shape where the `[]` is the parameter itself:
        // `f([a], ([a]) -> nil) :: [a]` at `([int], ([]) -> nil)`.
        let list_a_inner = t.list(a);
        let pat_fn2 = t.arrow(&[list_a_inner], nil);
        let v2 = t.match_arrow(&[list_a, pat_fn2], &list_a, &no_bounds(), &[list_int, empty_fn]);
        assert_eq!(render(&t, &v2), "Invalid", "R15 [] as the parameter itself");
    }

    // R16. Both polarities of the SAME variable in the result:
    // `f(a, (a) -> nil) :: {a, (a) -> nil}` at `(int, (any) -> nil)`.
    #[test]
    fn r16_both_polarities_in_the_result() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let nil = t.nil();
        let pat_fn = t.arrow(&[a], nil);
        let res = t.tuple(&[a, pat_fn]);
        let wit_fn = t.arrow(&[any], nil);
        let v = t.match_arrow(&[a, pat_fn], &res, &no_bounds(), &[int, wit_fn]);
        assert_eq!(
            render(&t, &v),
            "Known params=[int, (int -> :nil)] result={int, (int -> :nil)}",
            "R16 both polarities"
        );
    }

    // R17. A variable whose only LOWER bound arrives through an arrow's RETURN
    // while an arrow PARAMETER bounds it from above with something disjoint:
    // `f((int) -> a, (a) -> nil) :: [a]` at `((int) -> int, (binary) -> nil)`.
    #[test]
    fn r17_lower_from_a_return_upper_from_a_parameter() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let nil = t.nil();
        let producer_pat = t.arrow(&[int], a);
        let consumer_pat = t.arrow(&[a], nil);
        let producer = t.arrow(&[int], int);
        let consumer = t.arrow(&[str_t], nil);
        let list_a = t.list(a);
        let v = t.match_arrow(
            &[producer_pat, consumer_pat],
            &list_a,
            &no_bounds(),
            &[producer, consumer],
        );
        assert_eq!(render(&t, &v), "Invalid", "R17 return-lower vs param-upper");
    }

    // R18. `[]` observed at a CONTRAVARIANT position, where it bounds from
    // ABOVE. `f([a], ([a]) -> nil) :: [a]` at `([int], ([]) -> nil)` reads
    // `a >= int` from the list and `a <= none` from the callable the caller
    // supplied, no `a` satisfies both, and the row is `Invalid`. R19 is the
    // same law one level up and R20 the same law with a tuple around it.
    #[test]
    fn r18_empty_list_as_a_contravariant_witness() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let empty = t.empty_list();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let inner = t.list(a);
        let pat_fn = t.arrow(&[inner], nil);
        let empty_fn = t.arrow(&[empty], nil);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_int, empty_fn]);
        assert_eq!(render(&t, &v), "Invalid", "R18 [] at a callable's list parameter");
    }

    // R19. The same one level up: the callable takes the ELEMENT and the list
    // is a list of lists, so `a`'s lower bound is `[int]` and its upper is the
    // `[]` the callable was observed to take.
    #[test]
    fn r19_empty_list_as_the_contravariant_element() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let empty = t.empty_list();
        let list_int = t.list(int);
        let list_list_int = t.list(list_int);
        let list_a = t.list(a);
        let pat_fn = t.arrow(&[a], nil);
        let empty_fn = t.arrow(&[empty], nil);
        let v = t.match_arrow(&[list_a, pat_fn], &list_a, &no_bounds(), &[list_list_int, empty_fn]);
        assert_eq!(render(&t, &v), "Invalid", "R19 [] as the contravariant element");
    }

    // R20. One TUPLE parameter carrying both a lower-bound list and a `[]`
    // under an arrow's PARAMETER, which is the solvability check's own shape.
    // The first field gives `a >= int`; the second reverses polarity, so
    // `([a]) -> :nil` accepting a `([]) -> :nil` needs `[a] <: []`, i.e.
    // `a <= none`. `int` is not a subtype of `none`, no `a` satisfies both,
    // and the row is `Invalid` -- consistent with R18 and R19, which state
    // the same law without a tuple around it.
    //
    // The veto had MASKED it: it dropped the position's lower binding
    // whenever an exact `[]` appeared anywhere inside, so `a` had no lower
    // bound left for the check to compare and the contradiction went
    // unreported (fz-kdt.120).
    #[test]
    fn r20_a_contravariant_empty_list_contradicts_a_covariant_lower_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let empty = t.empty_list();
        let list_a = t.list(a);
        let inner = t.list(a);
        let pat_fn = t.arrow(&[inner], nil);
        let pat = t.tuple(&[list_a, pat_fn]);
        let list_int = t.list(int);
        let empty_fn = t.arrow(&[empty], nil);
        let arg = t.tuple(&[list_int, empty_fn]);
        let v = t.match_arrow(&[pat], &list_a, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &v),
            "Invalid",
            "R20 contravariant [] against a covariant lower bound"
        );
    }

    // --- A-series (fz-kdt.120 cold review) -------------------------------------

    /// An arrow whose every leaf is a distinct free variable: the shape a
    /// callable argument has before its body has been analyzed.
    fn unanalyzed_arrow(t: &mut Types, arity: usize) -> Ty {
        let args: Vec<Ty> = (0..arity).map(|i| t.type_var(TypeVarId(900 + i as u32))).collect();
        let ret = t.type_var(TypeVarId(999));
        t.arrow(&args, ret)
    }

    // A1. Two arrow-parameter descents restore the original direction:
    // `f(((a) -> int) -> nil) :: [a]` at `(((binary) -> int) -> nil)`.
    #[test]
    fn a1_nested_arrow_parameters() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let nil = t.nil();
        let str_t = t.str_t();
        let inner_pat = t.arrow(&[a], int);
        let pat = t.arrow(&[inner_pat], nil);
        let list_a = t.list(a);
        let inner_wit = t.arrow(&[str_t], int);
        let wit = t.arrow(&[inner_wit], nil);
        let v = t.match_arrow(&[pat], &list_a, &no_bounds(), &[wit]);
        assert_eq!(
            render(&t, &v),
            "Known params=[((binary -> int) -> :nil)] result=[binary]",
            "A1"
        );
    }

    // A2. A variable occurring ONLY under an arrow parameter.
    #[test]
    fn a2_only_negative_occurrence() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let nil = t.nil();
        let any = t.any();
        let pat = t.arrow(&[a], nil);
        let list_a = t.list(a);
        let wit = t.arrow(&[any], nil);
        let v = t.match_arrow(&[pat], &list_a, &no_bounds(), &[wit]);
        assert_eq!(
            render(&t, &v),
            "Underconstrained params=[(a0 -> :nil)] result=[a0]",
            "A2"
        );
    }

    // A3. The reducer shape: `reduce([a], b, (a, b) -> b) :: b` at
    // `([int], [], (any, [int]) -> [int])`.
    //
    // `b` has TWO readable covariant occurrences here -- the seed `[]` and the
    // GROUND reducer's result `[int]` -- so the join is complete. Because `[]`
    // contributes no values beyond `list(int)`, the intern boundary absorbs
    // that clause and the answer has the existing `[int]` identity. Before
    // fz-kdt.120 the veto dropped `b`'s `[]` occurrence; the same display then
    // hid that the inference had ignored real evidence.
    #[test]
    fn a3_reducer_parameter_widening() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let list_a = t.list(a);
        let reducer = t.arrow(&[a, b], b);
        let int = t.int();
        let any = t.any();
        let list_int = t.list(int);
        let empty = t.empty_list();
        let ground = t.arrow(&[any, list_int], list_int);
        let v = t.match_arrow(&[list_a, b, reducer], &b, &no_bounds(), &[list_int, empty, ground]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], [int], (int, [int] -> [int])] result=[int]",
            "A3"
        );
        let ArrowMatch::Known { result, .. } = &v else {
            unreachable!("A3 answers Known");
        };
        assert_eq!(*result, list_int, "the complete join must reuse the one list identity");
    }

    // A4. A variable in a CONTRAVARIANT spot of the RESULT:
    // `f(a, (a -> nil)) :: (a -> nil)` at `(int, (any) -> nil)`.
    #[test]
    fn a4_contravariant_result_position() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let nil = t.nil();
        let any = t.any();
        let int = t.int();
        let arrow_pat = t.arrow(&[a], nil);
        let result_pat = t.arrow(&[a], nil);
        let wit = t.arrow(&[any], nil);
        let v = t.match_arrow(&[a, arrow_pat], &result_pat, &no_bounds(), &[int, wit]);
        assert_eq!(
            render(&t, &v),
            "Known params=[int, (int -> :nil)] result=(int -> :nil)",
            "A4"
        );
    }

    // A5. The same join read by the BOUND check:
    // `f(a, (a) -> nil) :: a when a: int` at `(int, (any) -> nil)`.
    #[test]
    fn a5_negative_occurrence_and_a_declared_bound() {
        let mut t = Types::new();
        let v = TypeVarId(7);
        let a = t.type_var(v);
        let nil = t.nil();
        let any = t.any();
        let int = t.int();
        let arrow_pat = t.arrow(&[a], nil);
        let mut bounds = HashMap::default();
        bounds.insert(v, int);
        let wit = t.arrow(&[any], nil);
        let verdict = t.match_arrow(&[a, arrow_pat], &a, &bounds, &[int, wit]);
        assert_eq!(
            render(&t, &verdict),
            "Known params=[int, (int -> :nil)] result=int",
            "A5"
        );
    }

    // A6. A variable inside a TUPLE inside an arrow RETURN, unanalyzed then ground.
    #[test]
    fn a6_variable_in_an_arrow_return() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let c = t.param_alpha(2);
        let list_a = t.list(a);
        let pair = t.tuple(&[b, c]);
        let fn_pat = t.arrow(&[a], pair);
        let list_b = t.list(b);
        let int = t.int();
        let list_int = t.list(int);
        let str_t = t.str_t();
        let nil = t.nil();
        let unanalyzed = unanalyzed_arrow(&mut t, 1);
        let v1 = t.match_arrow(&[list_a, fn_pat], &list_b, &no_bounds(), &[list_int, unanalyzed]);
        assert_eq!(
            render(&t, &v1),
            "Underconstrained params=[[int], (int -> {a1, a2})] result=[a1]",
            "A6 unanalyzed"
        );
        let ground_ret = t.tuple(&[str_t, nil]);
        let ground = t.arrow(&[int], ground_ret);
        let v2 = t.match_arrow(&[list_a, fn_pat], &list_b, &no_bounds(), &[list_int, ground]);
        assert_eq!(
            render(&t, &v2),
            "Known params=[[int], (int -> {binary, :nil})] result=[binary]",
            "A6 ground"
        );
    }

    // A7. `f(a, a) :: a` at `(int, <unanalyzed arrow>)`. `a` is owed two terms
    // of its join and gets one: the second position's witness carries
    // variables, so what `a` becomes there is unread. `int` is a sound LOWER
    // bound, but the result cannot claim the call returns an `int` when the
    // unread term may be an arrow (fz-kdt.210), and the second parameter,
    // which read nothing of `a`, keeps `a` free rather than claiming `int`.
    #[test]
    fn a7_var_carrying_argument_contributes_no_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let unanalyzed = unanalyzed_arrow(&mut t, 1);
        let v = t.match_arrow(&[a, a], &a, &no_bounds(), &[int, unanalyzed]);
        assert_eq!(render(&t, &v), "Underconstrained params=[int, a0] result=int", "A7");
    }

    /// fz-kdt.210. The fold shape, as `List.reduce_cont/3` declares it: the
    /// accumulator variable occurs covariantly TWICE -- at the seed, and
    /// inside the reducer arrow's RESULT, which is the occurrence that says
    /// what the accumulator BECOMES. Hand the reducer over unanalyzed and only
    /// the seed is read. `{:done, seed}` would be a claim that the fold
    /// returns what it started with, so the verdict withholds the result.
    ///
    /// Structural throughout (fz-kdt.209): the verdict is matched, and the
    /// parameter surface -- which a partial lower bound is still allowed to
    /// refine -- is compared with the calculator.
    #[test]
    fn a_partially_joined_variable_does_not_make_the_result_a_fact() {
        let mut t = Types::new();
        let acc = t.param_alpha(0);
        let seed = t.atom_lit(":a");
        let done = t.atom_lit(":done");
        let reducer = t.arrow(&[acc], acc);
        let result = t.tuple(&[done, acc]);
        let opaque = unanalyzed_arrow(&mut t, 1);

        match t.match_arrow(&[acc, reducer], &result, &no_bounds(), &[seed, opaque]) {
            ArrowMatch::Underconstrained { params, .. } => {
                assert!(t.is_equivalent(&params[0], &seed), "the seed still refines the surface");
            }
            other => panic!("a partial join must withhold the result, got {}", render(&t, &other)),
        }

        // The control: an observed reducer determines the second occurrence,
        // and the result is a fact again.
        let b = t.atom_lit(":b");
        let grown = t.union(seed, b);
        let observed = t.arrow(&[grown], grown);
        match t.match_arrow(&[acc, reducer], &result, &no_bounds(), &[seed, observed]) {
            ArrowMatch::Known { result, .. } => {
                let expected_payload = t.union(seed, grown);
                let expected = t.tuple(&[done, expected_payload]);
                assert!(t.is_equivalent(&result, &expected), "a full join is a fact");
            }
            other => panic!("a determined variable is a fact, got {}", render(&t, &other)),
        }
    }

    /// fz-kdt.210. `Underconstrained` is not free, and this is the shape that
    /// pays for it. `behavior/mailbox_closure_reduce` folds a
    /// `non_empty_list(int)` from a `0` seed with a reducer that arrives from
    /// `receive` as an opaque `any`, so the accumulator's second covariant
    /// occurrence is unreadable. Before this rule the contract answered
    /// `{:done, int}` -- read from the seed and from nothing else -- and
    /// `refine_call_return` carved the observed `{:done, any}` down to it, so
    /// `Enum.reduce/3[non_empty_list(int), int, any]` published `int` with a
    /// `return_layout` of `reprs=[RawInt]`. It now publishes `any` with
    /// `reprs=[ValueRef]`. That is a real physical de-optimisation on a corpus
    /// fixture, and it is the honest answer: nothing in the call said the fold
    /// returns an `int`.
    #[test]
    fn an_opaque_fold_keeps_its_observed_return_at_the_cost_of_a_raw_lane() {
        let mut t = Types::new();
        let acc = t.param_alpha(0);
        let int = t.int();
        let done = t.atom_lit(":done");
        let reducer = t.arrow(&[acc], acc);
        let result = t.tuple(&[done, acc]);
        let opaque = unanalyzed_arrow(&mut t, 1);
        match t.match_arrow(&[acc, reducer], &result, &no_bounds(), &[int, opaque]) {
            ArrowMatch::Underconstrained { params, .. } => {
                assert!(t.is_equivalent(&params[0], &int), "the seed still refines the surface");
            }
            other => panic!(
                "a ground seed alone is not the fold's return, got {}",
                render(&t, &other)
            ),
        }
    }

    /// fz-kdt.210. Marking mirrors the collectors' POLARITY: an occurrence
    /// reached through an arrow's PARAMETERS is bounded from above and gives
    /// no term of any join, so an unreadable node never names it.
    /// `each([a], (a) -> any) :: [a]` at `([int], <opaque>)` reads `a` at
    /// parameter 0 and owes it nothing at parameter 1, and the result is a
    /// fact.
    #[test]
    fn a_contravariant_only_occurrence_is_not_marked() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let each = t.arrow(&[a], any);
        let opaque = unanalyzed_arrow(&mut t, 1);
        match t.match_arrow(&[list_a, each], &list_a, &no_bounds(), &[list_int, opaque]) {
            ArrowMatch::Known { result, .. } => {
                assert!(
                    t.is_equivalent(&result, &list_int),
                    "a contravariant occurrence owes no term"
                );
            }
            other => panic!(
                "a contravariant-only occurrence must not be marked, got {}",
                render(&t, &other)
            ),
        }
    }

    /// fz-kdt.210. An unreadable node marks the variables BENEATH it and no
    /// others, and the verdict then turns on what the RESULT names.
    /// `f(a, b, (b) -> b)` at `(int, binary, <opaque>)` marks `b` alone: a
    /// result naming `a` is still a fact, a result naming `b` is not.
    #[test]
    fn marking_is_scoped_to_the_unreadable_subtree() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let arrow_b = t.arrow(&[b], b);
        let opaque = unanalyzed_arrow(&mut t, 1);
        match t.match_arrow(&[a, b, arrow_b], &a, &no_bounds(), &[int, str_t, opaque]) {
            ArrowMatch::Known { result, .. } => {
                assert!(t.is_equivalent(&result, &int), "`a` was read at its only occurrence");
            }
            other => panic!("an unmarked result variable is a fact, got {}", render(&t, &other)),
        }
        match t.match_arrow(&[a, b, arrow_b], &b, &no_bounds(), &[int, str_t, opaque]) {
            ArrowMatch::Underconstrained { .. } => {}
            other => panic!("the marked variable withholds the result, got {}", render(&t, &other)),
        }
    }

    /// fz-kdt.210, the load-bearing exception at its exact boundary. A
    /// variable the walk MARKED but never bound is not in `Sigma`, so
    /// `close_bounds` fills it from its DECLARED bound: a declaration is not a
    /// partial observation. `f(a, (any) -> a) :: a when a: binary` at two
    /// opaque arrows marks `a` at BOTH occurrences and binds it at neither.
    #[test]
    fn a_marked_variable_that_never_entered_sigma_keeps_its_declared_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let any = t.any();
        let str_t = t.str_t();
        let a_id = t.param_alpha_id(0);
        let arrow = t.arrow(&[any], a);
        let opaque1 = unanalyzed_arrow(&mut t, 1);
        let opaque2 = unanalyzed_arrow(&mut t, 1);
        let mut bounds = HashMap::default();
        bounds.insert(a_id, str_t);
        match t.match_arrow(&[a, arrow], &a, &bounds, &[opaque1, opaque2]) {
            ArrowMatch::Known { result, .. } => {
                assert!(
                    t.is_equivalent(&result, &str_t),
                    "a declared bound survives the marking"
                );
            }
            other => panic!(
                "an unobserved variable keeps its declaration, got {}",
                render(&t, &other)
            ),
        }
    }

    /// fz-kdt.210. The same exception with no argument occurrence at all:
    /// `only_bound(integer) :: a when a: binary`. `a` never enters `Sigma`, so
    /// nothing about the call can contradict the declaration.
    #[test]
    fn a_result_only_variable_with_a_declared_bound_is_a_fact() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let a_id = t.param_alpha_id(0);
        let mut bounds = HashMap::default();
        bounds.insert(a_id, str_t);
        match t.match_arrow(&[int], &a, &bounds, &[int]) {
            ArrowMatch::Known { result, .. } => {
                assert!(t.is_equivalent(&result, &str_t), "a declared bound is a fact");
            }
            other => panic!(
                "a result-only variable is its declared bound, got {}",
                render(&t, &other)
            ),
        }
    }

    /// fz-kdt.210, the DELIBERATE coarseness. The marking site reads a node's
    /// MERGED outcome, so an unreadable node names every covariant variable
    /// beneath it -- including one another position already determined.
    /// `f(a, ((any) -> int) | ((any, any) -> a)) :: a` at `(int, (any) -> int)`
    /// has `a` fully determined at position 0, and the arity-2 clause is a
    /// branch the unary witness can never select, yet the node reads as
    /// unreadable and the result stops being a fact. Precision, never
    /// soundness; see [`Types::result_variables_are_determined`] for what the
    /// whole class costs.
    #[test]
    fn an_uninhabited_arrow_clause_still_marks() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let any = t.any();
        let unary = t.arrow(&[any], int);
        let binary_clause = t.arrow(&[any, any], a);
        let pattern = t.union(unary, binary_clause);
        let witness = t.arrow(&[any], int);
        match t.match_arrow(&[a, pattern], &a, &no_bounds(), &[int, witness]) {
            ArrowMatch::Underconstrained { .. } => {}
            other => panic!("per-node marking is coarse by construction, got {}", render(&t, &other)),
        }
    }

    /// fz-kdt.210, KNOWN-WRONG. `collect_map_match` skips a pattern key the
    /// witness does not name -- and raises no `Invalid` when the witness
    /// carries variables, precisely the case where the key might yet appear --
    /// WITHOUT recursing. A sibling key that IS read leaves the node's merged
    /// outcome `Known`, so the one marking site never fires and `a` reaches a
    /// `Known` result on a join that is missing its `:missing` term.
    ///
    /// `f(a, %{:k => c, :missing => a}) :: a` at `(int, α | %{:k => int})`
    /// answers `Known int`. It SHOULD withhold the result. The hole is latent:
    /// no `@spec` in the shipped runtime library declares a map-typed
    /// parameter, so nothing on the corpus reaches it. fz-kdt.218 owns it.
    #[test]
    fn p5_a_skipped_map_key_is_a_partial_join_the_node_rule_misses() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let c = t.param_alpha(2);
        let int = t.int();
        let pattern_map = t.map(&[
            (MapKey::Atom("k".to_string()), c),
            (MapKey::Atom("missing".to_string()), a),
        ]);
        let witness_map = t.map(&[(MapKey::Atom("k".to_string()), int)]);
        let free = t.type_var(TypeVarId(901));
        let witness = t.union(witness_map, free);
        match t.match_arrow(&[a, pattern_map], &a, &no_bounds(), &[int, witness]) {
            ArrowMatch::Known { result, .. } => {
                assert!(
                    t.is_equivalent(&result, &int),
                    "known-wrong: the `:missing` term was never read"
                );
            }
            other => panic!(
                "the known-wrong hole has closed -- re-cut this pin, got {}",
                render(&t, &other)
            ),
        }
    }

    /// fz-kdt.210, KNOWN-WRONG, the same hole in a second collector.
    /// `collect_arrow_match` skips a pattern clause no witness clause matches
    /// on arity without recursing, so that clause's covariant result variable
    /// gets no term and no mark; a sibling clause that DID match keeps the
    /// node `Known`.
    ///
    /// `f(c, ((any) -> b) | ((any, any) -> c)) :: c` at `(int, (any) -> int)`
    /// answers `Known int`. Weaker than the map case -- the skipped clause is
    /// uninhabited by this witness, so the skip is arguably principled -- and
    /// latent for the same reason: the shipped library declares no
    /// multi-clause `@spec`. fz-kdt.218 owns it.
    #[test]
    fn p10_a_skipped_arrow_clause_is_a_partial_join_the_node_rule_misses() {
        let mut t = Types::new();
        let b = t.param_alpha(1);
        let c = t.param_alpha(2);
        let int = t.int();
        let any = t.any();
        let unary = t.arrow(&[any], b);
        let binary_clause = t.arrow(&[any, any], c);
        let pattern = t.union(unary, binary_clause);
        let witness = t.arrow(&[any], int);
        match t.match_arrow(&[c, pattern], &c, &no_bounds(), &[int, witness]) {
            ArrowMatch::Known { result, .. } => {
                assert!(
                    t.is_equivalent(&result, &int),
                    "known-wrong: the arity-2 clause was never read"
                );
            }
            other => panic!(
                "the known-wrong hole has closed -- re-cut this pin, got {}",
                render(&t, &other)
            ),
        }
    }

    /// The "observed nowhere" exception means exactly that, and `[]` is an
    /// observation like any other. `each([a], (a) -> a) :: [a] when a: binary`
    /// at `([], <opaque>)` DID observe `a`: the empty list's element pins the
    /// bottom bound, so `a` is in `Sigma` at `none`. The opaque reducer's
    /// return is an occurrence the walk cannot read, so the join is partial and
    /// the verdict is `Underconstrained` -- the declared `binary` does not step
    /// in, because a declared bound answers only where the call said nothing.
    ///
    /// This pin USED to answer `Known [binary]`, and only because the
    /// fz-f98.16 veto had removed the `[]` binding from `Sigma`, routing an
    /// observed variable into the exception for unobserved ones. That is the
    /// interaction that made the veto's deletion (fz-kdt.120) wait for this
    /// rule (fz-kdt.210) rather than the other way round.
    ///
    /// The reported PARAMETER surface clamps the reducer to `(none) -> none`,
    /// which is a partial join instantiating the clause domain. That half is
    /// KNOWN-WRONG and fz-kdt.216 owns it; the RESULT half, which is what
    /// `FunctionContract::apply` publishes, is correct here.
    #[test]
    fn an_observed_empty_list_does_not_fall_back_to_a_declared_bound() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let str_t = t.str_t();
        let a_id = t.param_alpha_id(0);
        let empty = t.empty_list();
        let list_a = t.list(a);
        let list_str = t.list(str_t);
        let arrow_a = t.arrow(&[a], a);
        let opaque = unanalyzed_arrow(&mut t, 1);
        let mut bounds = HashMap::default();
        bounds.insert(a_id, str_t);
        match t.match_arrow(&[list_a, arrow_a], &list_a, &bounds, &[empty, opaque]) {
            ArrowMatch::Underconstrained { result, .. } => {
                assert!(
                    !t.is_equivalent(&result, &list_str),
                    "the declared bound must not answer for a variable the call observed"
                );
                assert!(
                    t.is_equivalent(&result, &empty),
                    "what it observed was the empty list's bottom element"
                );
            }
            other => panic!(
                "an observed `[]` still routes into the observed-nowhere exception, got {}",
                render(&t, &other)
            ),
        }
    }

    // A8. `f(a, a, a) :: a` at `(int, [], <unanalyzed arrow>)`. This was a
    // FALSE `Invalid`, and deleting the veto FIXES it: the veto dropped the
    // second position's `a = []`, leaving `a = int`, and then the structural
    // gate asked `[] <: int` about an argument the call really supplied and
    // ruled the legal row out. With both observations kept, `a` joins to
    // `int | []` and every position passes the gate. The third position is an
    // unanalyzed arrow the walk cannot read, so the join is partial and the
    // verdict is honestly `Underconstrained` (fz-kdt.210) rather than `Known`.
    // That third parameter read nothing of `a`, so it keeps `a` free.
    #[test]
    fn a8_three_positions_one_variable() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let empty = t.empty_list();
        let unanalyzed = unanalyzed_arrow(&mut t, 1);
        let v = t.match_arrow(&[a, a, a], &a, &no_bounds(), &[int, empty, unanalyzed]);
        assert_eq!(
            render(&t, &v),
            "Underconstrained params=[int | [], int | [], a0] result=int | []",
            "A8"
        );
    }

    // A9. A declared bound answering a var-carrying argument: `dbg(t) :: t when t: any`.
    #[test]
    fn a9_declared_bound_answers_a_var_carrying_argument() {
        let mut t = Types::new();
        let v = TypeVarId(7);
        let tv = t.type_var(v);
        let any = t.any();
        let mut bounds = HashMap::default();
        bounds.insert(v, any);
        let unanalyzed = unanalyzed_arrow(&mut t, 1);
        let verdict = t.match_arrow(&[tv], &tv, &bounds, &[unanalyzed]);
        assert_eq!(render(&t, &verdict), "Known params=[any] result=any", "A9");
    }

    // A10. `f(t) :: t when t: int | float` at `[]`.
    #[test]
    fn a10_empty_list_against_a_numeric_bound() {
        let mut t = Types::new();
        let v = TypeVarId(7);
        let tv = t.type_var(v);
        let int = t.int();
        let float = t.float();
        let dom = t.union(int, float);
        let mut bounds = HashMap::default();
        bounds.insert(v, dom);
        let empty = t.empty_list();
        let verdict = t.match_arrow(&[tv], &tv, &bounds, &[empty]);
        assert_eq!(render(&t, &verdict), "Invalid", "A10");
    }

    // A11. The fz-f98.16 shape with the empty list FIRST.
    #[test]
    fn a11_empty_list_position_may_come_first() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let int = t.int();
        let list_int = t.list(int);
        let empty = t.empty_list();
        let v = t.match_arrow(&[list_a, list_a], &list_a, &no_bounds(), &[empty, list_int]);
        assert_eq!(render(&t, &v), "Known params=[[int], [int]] result=[int]", "A11");
    }

    // A12. A union pattern with a top-level variable member: `f(a | int) :: [a]` at `int`.
    #[test]
    fn a12_union_pattern_member_covers_the_witness() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let pat = t.union(a, int);
        let list_a = t.list(a);
        let v = t.match_arrow(&[pat], &list_a, &no_bounds(), &[int]);
        assert_eq!(render(&t, &v), "Underconstrained params=[int | a0] result=[a0]", "A12");
    }

    // A13. `filter`'s shape: `(t(a), (a) -> any) :: [a]` at `([int], (any) -> bool)`.
    #[test]
    fn a13_predicate_with_an_any_parameter() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let any = t.any();
        let pred_pat = t.arrow(&[a], any);
        let int = t.int();
        let list_int = t.list(int);
        let bool_t = t.bool();
        let ground_pred = t.arrow(&[any], bool_t);
        let v = t.match_arrow(&[list_a, pred_pat], &list_a, &no_bounds(), &[list_int, ground_pred]);
        assert_eq!(render(&t, &v), "Known params=[[int], (int -> any)] result=[int]", "A13");
    }

    // A14. `none` at a bare variable.
    #[test]
    fn a14_none_argument() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let none = t.none();
        let v = t.match_arrow(&[a], &a, &no_bounds(), &[none]);
        assert_eq!(render(&t, &v), "Invalid", "A14");
    }

    // A15 (fz-kdt.182). `union([], [int])` adds no values to `[int]`, so both
    // arrival orders reuse the existing interned identity.
    #[test]
    fn a15_empty_list_union_reuses_the_list_identity() {
        let mut t = Types::new();
        let int = t.int();
        let list_int = t.list(int);
        let empty = t.empty_list();
        assert_eq!(t.union(empty, list_int), list_int);
        assert_eq!(t.union(list_int, empty), list_int);
    }

    // A16 (pre-existing, fz-kdt.181). `intersect` DELETES a union member whose
    // surface carries a free variable.
    #[test]
    fn a16_intersect_deletes_a_var_carrying_union_member() {
        let mut t = Types::new();
        let int = t.int();
        let list_int = t.list(int);
        let payload = t.tuple(&[list_int, int]);
        let cont = t.atom_lit("cont");
        let halt = t.atom_lit("halt");
        let cont_ground = t.tuple(&[cont, payload]);
        let halt_ground = t.tuple(&[halt, payload]);
        let observed = t.union(cont_ground, halt_ground);
        let c = t.param_alpha(2);
        let halt_var = t.tuple(&[halt, c]);
        let surface = t.union(cont_ground, halt_var);
        let refined = t.intersect(observed, surface);
        assert_eq!(t.display(&refined), "{:cont, {[int], int}}");
    }

    // ---------------------------------------------------------------------
    // A witness is the OBSERVATION. `match_arrow` binds the signature's
    // variables from the row it is given and answers the result they
    // determine; it does not judge whether a witness fits its parameter. A
    // caller narrows the row to the clause's domain first
    // (`FunctionContract::apply`), which is where a row outside the domain
    // is refused.
    // ---------------------------------------------------------------------

    /// `{int, a}` applied to `{int | binary, str}` binds `a := binary` from
    /// the second field and answers `binary`. The first field's `binary`
    /// member is outside the pattern's `int`; narrowing it away is the
    /// caller's step, so the walk answers for the row as given.
    #[test]
    fn a_ground_pattern_field_binds_from_the_row_it_is_given() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let mixed = t.union(int, str_t);
        let pat = t.tuple(&[int, a]);
        let arg = t.tuple(&[mixed, str_t]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Known params=[{int, binary}] result=binary");
    }

    /// The same through a list element rather than a tuple field.
    #[test]
    fn a_ground_pattern_element_binds_from_the_row_it_is_given() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let mixed = t.union(int, str_t);
        let pat_pair = t.tuple(&[int, a]);
        let pat = t.list(pat_pair);
        let arg_pair = t.tuple(&[mixed, str_t]);
        let arg = t.list(arg_pair);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Known params=[[{int, binary}]] result=binary");
    }

    // -----------------------------------------------------------------------
    // Adversarial constructions (X1-X8), recorded as the verdict the walk
    // gives the row it is handed. Whether a row fits its clause is
    // `FunctionContract::apply`'s verdict, pinned in `contract_test`.
    // -----------------------------------------------------------------------

    // X1. A ground pattern field observing a STRICT SUPERTYPE:
    // `({int, a}) :: a` at `{int | binary, int}` binds `a := int`. Narrowing
    // the first field to the clause's `int` is the caller's step;
    // `contract_test`'s C1 is this shape at `FunctionContract::apply`, and it
    // is satisfied.
    #[test]
    fn x1_ground_field_supertype_argument_binds_from_the_row() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let mixed = t.union(int, str_t);
        let pat = t.tuple(&[int, a]);
        let arg = t.tuple(&[mixed, int]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Known params=[{int, int}] result=int", "X1");
    }

    // X2. A union-of-arrows argument one of whose members still carries a FREE
    // variable. The mapper's `a` occurs ONLY under the arrow's parameter, so it
    // is an upper bound with no lower bound, and a var-carrying argument does
    // not arm the check besides -- so `a` stays free and the verdict is
    // Underconstrained. Before fz-kdt.184 the parameter observation polluted the
    // lower solution and the calculator claimed a runtime FACT (`Known`) from an
    // observation that is not ground (fz-kdt.197); the polarity split withholds
    // that fact instead. The result `b` is still read from one clause of the
    // union, but it is no longer published as Known, and the parameter keeps
    // `b` free: the free member's result is unread, so `int` is not what the
    // column observed.
    #[test]
    fn x2_var_carrying_union_member_is_ignored_and_the_verdict_is_underconstrained() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let free = t.type_var(TypeVarId(999));
        let ground_clause = t.arrow(&[int], int);
        let free_clause = t.arrow(&[free], free);
        let arg = t.union(ground_clause, free_clause);
        let pat = t.arrow(&[a], b);
        assert!(t.has_vars(&arg), "the argument is NOT ground");
        let v = t.match_arrow(&[pat], &b, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Underconstrained params=[(a0 -> a1)] result=int", "X2");
    }

    // X2B. The same shape one level up: the argument's free member has a
    // DIFFERENT domain from the ground member. `a` is still only an upper bound
    // from a var-carrying argument, so the verdict is Underconstrained and the
    // which-member-did-we-read hazard never reaches a published fact or the
    // parameter, which keeps `b` free.
    #[test]
    fn x2b_var_carrying_union_member_with_a_wider_domain() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let str_t = t.str_t();
        let free = t.type_var(TypeVarId(999));
        let widened = t.union(free, str_t);
        let ground_clause = t.arrow(&[int], int);
        let free_clause = t.arrow(&[widened], widened);
        let arg = t.union(ground_clause, free_clause);
        let pat = t.arrow(&[a], b);
        let v = t.match_arrow(&[pat], &b, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Underconstrained params=[(a0 -> a1)] result=int", "X2B");
    }

    // X3. An uninhabited argument at a POLYMORPHIC pattern: `none` is a row
    // no call can supply, so no clause applies. Whether the CALL is legal is
    // the clause set's question -- C3 says it is.
    #[test]
    fn x3_none_argument_at_a_polymorphic_pattern() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let none = t.none();
        let v = t.match_arrow(&[list_a], &a, &no_bounds(), &[none]);
        assert_eq!(render(&t, &v), "Invalid", "X3");
    }

    // X3B. An uninhabited argument in ONE position of a multi-argument row
    // whose other positions are perfectly good.
    #[test]
    fn x3b_none_in_one_position_invalidates_the_whole_row() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let b = t.param_alpha(1);
        let int = t.int();
        let none = t.none();
        let v = t.match_arrow(&[a, b], &a, &no_bounds(), &[int, none]);
        assert_eq!(render(&t, &v), "Invalid", "X3B");
    }

    // X4. The `{:done, []}` rung through a MIXED-ARITY tuple union. `a`
    // occupies the union's payload field and the argument supplies exactly
    // `[]` there, so `a = []` is what THIS call observed and `Known []` is the
    // least solution. It agrees with its same-arity control X4B.
    //
    // This is the rung whose published `{:done, []}` used to reach a fold's
    // return, and it was never this verdict that was wrong: read on its own,
    // the row says only what the argument said. What was wrong was
    // `refine_call_return` MEETING a contract return derived from a rung whose
    // reducer arrow the walk could not read into an already-observed return.
    // The partial-join rule (fz-kdt.210) marks that unreadable occurrence at
    // the fold's own row, so this row no longer needs a veto standing in for
    // it; the veto is gone (fz-kdt.120).
    #[test]
    fn x4_mixed_arity_tuple_union_binds_the_payload_the_argument_supplied() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let done = t.atom_lit("done");
        let halted = t.atom_lit("halted");
        let suspended = t.atom_lit("suspended");
        let any = t.any();
        let continuation = t.arrow(&[], any);
        let done_pat = t.tuple(&[done, a]);
        let halted_pat = t.tuple(&[halted, a]);
        let suspended_pat = t.tuple(&[suspended, a, continuation]);
        let pat = t.union(done_pat, halted_pat);
        let pat = t.union(pat, suspended_pat);
        let empty = t.empty_list();
        let arg = t.tuple(&[done, empty]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &v),
            "Known params=[{:done | :halted, []} | {:suspended, [], (-> any)}] result=[]",
            "X4"
        );
    }

    // X4B. The SAME question with a SAME-arity tuple union, which the arity
    // projection could always descend: X4's control. The two must agree. Both
    // arms bind the payload to the same `[]`, so the two rectangles they carve
    // are one rectangle over the union of their tags.
    #[test]
    fn x4b_same_arity_tuple_union_binds_the_payload_the_argument_supplied() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let done = t.atom_lit("done");
        let halted = t.atom_lit("halted");
        let done_pat = t.tuple(&[done, a]);
        let halted_pat = t.tuple(&[halted, a]);
        let pat = t.union(done_pat, halted_pat);
        let empty = t.empty_list();
        let arg = t.tuple(&[done, empty]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(render(&t, &v), "Known params=[{:done | :halted, []}] result=[]", "X4B");
    }

    // X5. A BRANDED argument at a ground pattern field is ACCEPTED, and that
    // is the refinement law reaching the structural gate.
    // `.agents/docs/set-theoretic-types.md` ("Brands carry their inner"):
    // a brand narrows the `brands` slot of its inner and nothing else, so
    // `Meters(int) <: int` while `int` is NOT a `Meters(int)`. A witness that
    // is the ARGUMENT is what puts that law under the gate: the gate asks
    // `arg <: sigma(P)` with the argument the call really supplied, and a
    // refinement passes a position declared at its inner. The reported
    // parameter surface is the pattern the clause declares, `{int, binary}` --
    // the clause promises no more than `int` at that field, and the caller's
    // narrower `Meters(int)` is not published back as the clause's domain.
    // Compare X5B, the other direction.
    #[test]
    fn x5_branded_argument_at_a_ground_pattern_field() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let branded = t.mint_brand(int, "Meters");
        assert_eq!(t.display(&branded), "Meters(int)", "a brand refines its inner");
        assert!(t.is_subtype(&branded, &int), "a branded int IS a subtype of int");
        assert!(!t.is_subtype(&int, &branded), "a bare int is NOT a branded int");
        let pat = t.tuple(&[int, a]);
        let arg = t.tuple(&[branded, str_t]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &v),
            "Known params=[{int, binary}] result=binary",
            "X5 branded argument at a ground int field"
        );
    }

    // X5B. A BARE int at a `Meters(int)` pattern field binds `a := binary` like
    // any other row: the walk does not judge fit. Nothing about a plain `int`
    // says which brand it carries, so the refusal is `FunctionContract::apply`'s, through
    // the runtime reading of the domain; see `contract_test`'s
    // `a_bare_inner_is_refused_at_a_brand_inside_a_tuple_domain`.
    #[test]
    fn x5b_bare_argument_at_a_branded_pattern_field_binds_from_the_row() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let branded = t.mint_brand(int, "Meters");
        let pat = t.tuple(&[branded, a]);
        let arg = t.tuple(&[int, str_t]);
        let v = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &v),
            "Known params=[{Meters(int), binary}] result=binary",
            "X5B"
        );
    }

    // X6. ONE TUPLE PARAMETER carrying the same variable twice, one field
    // observing `[]` and the other `[int]`. It now AGREES with its
    // two-parameter control X6B, and the disagreement was the veto's: its
    // scope was the POSITION, so one `[]` anywhere inside a tuple threw away
    // what a sibling field had proved. Nothing replaces it, because the
    // lattice never needed it -- `join(none, int) = int` (fz-kdt.120).
    #[test]
    fn x6_one_tuple_parameter_two_fields() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let empty = t.empty_list();
        let pat = t.tuple(&[list_a, list_a]);
        let arg = t.tuple(&[empty, list_int]);
        let v = t.match_arrow(&[pat], &pat, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &v),
            "Known params=[{[int], [int]}] result={[int], [int]}",
            "X6 one tuple parameter"
        );
    }

    // X6B. TWO PARAMETERS carrying the same variable, same observations. X6's
    // control: the same constraint written two ways must give one answer, and
    // since fz-kdt.120 it does.
    #[test]
    fn x6b_two_parameters_same_constraint() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let list_a = t.list(a);
        let list_int = t.list(int);
        let empty = t.empty_list();
        let v = t.match_arrow(&[list_a, list_a], &list_a, &no_bounds(), &[empty, list_int]);
        assert_eq!(
            render(&t, &v),
            "Known params=[[int], [int]] result=[int]",
            "X6B two parameters"
        );
    }

    // X7. `[]` one level down: `[[a]]` at `[[]]`. The inner `[]` reads its
    // element as `none`, so `a = none` -- the BOTTOM lower bound, and the
    // least solution, since instantiating the pattern with it gives back
    // `[[]]`, the argument itself. Sound, and absorbed by the join the moment
    // any other occurrence contributes. A list over `none` holds no non-empty
    // list, so it IS `[]`, and the rendering says so.
    #[test]
    fn x7_empty_list_one_level_down() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let list_a = t.list(a);
        let list_list_a = t.list(list_a);
        let empty = t.empty_list();
        let list_empty = t.list(empty);
        let v = t.match_arrow(&[list_list_a], &list_a, &no_bounds(), &[list_empty]);
        assert_eq!(render(&t, &v), "Known params=[[[]]] result=[]", "X7");
        let ArrowMatch::Known { params, .. } = &v else {
            unreachable!("X7 answers Known");
        };
        assert!(
            t.is_equivalent(&params[0], &list_empty),
            "the least solution instantiates the pattern back to the argument"
        );
    }

    // X8. A map field observing a strict supertype under a ground sibling
    // key -- the map form of X1: the walk binds `a := int` from the row.
    #[test]
    fn x8_map_ground_field_supertype_argument_binds_from_the_row() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let str_t = t.str_t();
        let mixed = t.union(int, str_t);
        let k = MapKey::Atom("k".to_string());
        let v_key = MapKey::Atom("v".to_string());
        let pat = t.map(&[(k.clone(), int), (v_key.clone(), a)]);
        let arg = t.map(&[(k, mixed), (v_key, int)]);
        let verdict = t.match_arrow(&[pat], &a, &no_bounds(), &[arg]);
        assert_eq!(
            render(&t, &verdict),
            "Known params=[%{:k: int, :v: int}] result=int",
            "X8"
        );
    }

    /// A one-variable fold at an opaque reducer: the seed binds `a` to `[]`,
    /// and the reducer column, whose result says what `a` becomes, is never
    /// read. The seed column still refines from its own reading, but the
    /// reducer column keeps `a` free, so no caller narrows the reducer to one
    /// that only ever sees and returns `[]`. The result stays withheld.
    #[test]
    fn an_unread_reducer_column_keeps_its_accumulator_variable() {
        let mut t = Types::new();
        let a = t.param_alpha(0);
        let int = t.int();
        let list_int = t.list(int);
        let (cont, halt, done, halted) = (
            t.atom_lit("cont"),
            t.atom_lit("halt"),
            t.atom_lit("done"),
            t.atom_lit("halted"),
        );
        let cont_a = t.tuple(&[cont, a]);
        let halt_a = t.tuple(&[halt, a]);
        let step = t.union(cont_a, halt_a);
        let reducer = t.arrow(&[int, a], step);
        let done_a = t.tuple(&[done, a]);
        let halted_a = t.tuple(&[halted, a]);
        let result = t.union(done_a, halted_a);
        let empty = t.empty_list();
        let seed = t.tuple(&[cont, empty]);
        let opaque = unanalyzed_arrow(&mut t, 2);
        let v = t.match_arrow(
            &[list_int, step, reducer],
            &result,
            &no_bounds(),
            &[list_int, seed, opaque],
        );
        assert_eq!(
            render(&t, &v),
            "Underconstrained params=[[int], {:cont | :halt, []}, (int, a0 -> {:cont | :halt, a0})] \
             result={:done | :halted, []}",
        );
    }
}
