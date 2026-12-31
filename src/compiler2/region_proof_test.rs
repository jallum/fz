use super::*;
use crate::ast::{BitType, Pattern, Spanned, Var};
use crate::dispatch_matrix::pattern::{PatternRow, RowTarget, SourcePatternRows, pattern_dispatch_from_source};
use crate::dispatch_matrix::{
    BitstringShape, DispatchNode, GuardId, IntegerSet, PinnedValueId, RegionPredicate, SubjectId,
};

fn proof(types: &mut Types, region: Region<Ty>) -> RegionProof {
    region.proves(types, None, &mut NoOperands)
}

/// A reader holding one pinned value and one earlier subject, each at `held`.
struct Held(Ty);

impl EqualityOperands for Held {
    fn pinned(&mut self, _: &mut Types, _: PinnedValueId) -> Option<Ty> {
        Some(self.0)
    }

    fn subject(&mut self, _: &mut Types, _: SubjectId) -> Option<Ty> {
        Some(self.0)
    }
}

fn held_proof(types: &mut Types, region: &Region<Ty>, held: Ty) -> RegionProof {
    region.proves(types, None, &mut Held(held))
}

fn variable_equalities() -> [Region<Ty>; 2] {
    [
        Region::Equal(ComparisonValue::Pinned(PinnedValueId(0))),
        Region::Equal(ComparisonValue::Subject(SubjectId(0))),
    ]
}

fn assert_exactly(types: &mut Types, region: Region<Ty>, expected: Ty) {
    let proof = proof(types, region.clone());
    assert_eq!(proof.hit(), Some(expected), "{region:?} passes only values of the type");
    assert_eq!(
        proof.miss(),
        Some(expected),
        "{region:?} fails every value outside the type, so the miss edge takes it away"
    );
}

fn assert_holders(types: &mut Types, region: Region<Ty>, expected: Ty) {
    let proof = proof(types, region.clone());
    assert_eq!(proof.hit(), Some(expected), "{region:?} passes only values of the type");
    assert_eq!(
        proof.miss(),
        None,
        "{region:?} may fail a value of the type, so the miss edge takes nothing away"
    );
}

#[test]
fn a_type_question_passes_exactly_the_values_of_its_type() {
    let mut types = Types::new();
    let int = types.int();
    assert_exactly(&mut types, Region::Type(int), int);
}

#[test]
fn an_atom_boolean_or_nil_literal_passes_exactly_its_singleton() {
    let mut types = Types::new();
    let ok = types.atom_lit("ok");
    let truth = types.bool_lit(true);
    let nil = types.nil();
    for (literal, singleton) in [
        (GroundValue::Atom("ok".to_string()), ok),
        (GroundValue::Bool(true), truth),
        (GroundValue::Nil, nil),
    ] {
        assert_exactly(&mut types, Region::Equal(ComparisonValue::Const(literal)), singleton);
    }
}

/// The lattice has no numeric or binary singletons, so failing `x == 3` says
/// nothing about whether `x` is an integer.
#[test]
fn a_number_or_binary_literal_proves_its_kind_only_where_it_matched() {
    let mut types = Types::new();
    let int = types.int();
    let float = types.float();
    let binary = types.str_t();
    for (literal, kind) in [
        (GroundValue::Int(3), int),
        (GroundValue::Float(1.5f64.to_bits()), float),
        (GroundValue::Utf8Binary(b"abc".to_vec()), binary),
        (GroundValue::Binary(b"abc".to_vec()), binary),
    ] {
        assert_holders(&mut types, Region::Equal(ComparisonValue::Const(literal)), kind);
    }
}

/// A pinned value or an earlier subject is typed like a literal: one atom is
/// the whole of its type, so the miss edge takes it away.
#[test]
fn a_variable_equality_to_a_value_of_one_atom_passes_exactly_that_atom() {
    let mut types = Types::new();
    let ok = types.atom_lit("ok");
    for region in variable_equalities() {
        let proof = held_proof(&mut types, &region, ok);
        assert_eq!(
            proof,
            RegionProof::exactly(ok),
            "{region:?} against a value held at :ok"
        );
    }
}

#[test]
fn a_variable_equality_to_a_value_of_a_wider_type_proves_that_type_only_where_it_matched() {
    let mut types = Types::new();
    let int = types.int();
    for region in variable_equalities() {
        let proof = held_proof(&mut types, &region, int);
        assert_eq!(
            proof,
            RegionProof::holders(int),
            "{region:?} against a value held at int"
        );
    }
}

/// A brand is a typing fact the running program cannot see, so a value of
/// one branded type may equal a value of another brand over the same atom.
#[test]
fn a_variable_equality_to_a_branded_value_proves_the_type_the_program_reads() {
    let mut types = Types::new();
    let same = types.atom_lit("same");
    let left = types.mint_brand(same, "left");
    for region in variable_equalities() {
        let proof = held_proof(&mut types, &region, left);
        assert_eq!(
            proof,
            RegionProof::exactly(same),
            "{region:?} against a value held at a branded :same"
        );
    }
}

#[test]
fn a_variable_equality_whose_value_the_reader_does_not_hold_and_a_residual_guard_prove_nothing() {
    let mut types = Types::new();
    let [pinned, subject] = variable_equalities();
    for region in [pinned, subject, Region::Guard(GuardId(0))] {
        assert_eq!(proof(&mut types, region.clone()), RegionProof::nothing(), "{region:?}");
    }
}

#[test]
fn a_tuple_arity_question_passes_exactly_the_tuples_of_that_arity() {
    let mut types = Types::new();
    let any = types.any();
    let pair = types.tuple(&[any, any]);
    assert_exactly(&mut types, Region::TupleArity(2), pair);
}

#[test]
fn a_list_question_passes_exactly_the_empty_list_or_every_non_empty_one() {
    let mut types = Types::new();
    let any = types.any();
    let empty = types.empty_list();
    let cons = types.cons(any, any);
    assert_exactly(&mut types, Region::List(ListRegion::Empty), empty);
    assert_exactly(&mut types, Region::List(ListRegion::Cons), cons);
}

/// `%{}` matches a struct too, so the map test passes every map.
#[test]
fn a_map_question_passes_exactly_the_maps() {
    let mut types = Types::new();
    let map = types.map_top();
    assert_exactly(&mut types, Region::MapKind, map);
}

/// `%{a: _}` passes exactly the maps that hold `a`, a struct included: a
/// struct type holds a field only where something proved it.
#[test]
fn a_map_key_question_passes_exactly_the_maps_that_hold_the_key() {
    let mut types = Types::new();
    let any = types.any();
    let holders = types.map(&[(MapKey::Atom("a".to_string()), any)]);
    let key = ComparisonValue::Const(GroundValue::Atom("a".to_string()));
    assert_exactly(&mut types, Region::MapKeyPresent { key }, holders);
}

/// `%{^k => _}` with `k` held at `:a` asks what `%{a: _}` asks.
#[test]
fn a_pinned_key_of_one_atom_proves_what_that_literal_key_proves() {
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let pinned = Region::MapKeyPresent {
        key: ComparisonValue::Pinned(PinnedValueId(0)),
    };
    let literal = Region::MapKeyPresent {
        key: ComparisonValue::Const(GroundValue::Atom("a".to_string())),
    };
    let literal = proof(&mut types, literal);
    assert_eq!(held_proof(&mut types, &pinned, a), literal);
}

/// A key known only by its type names no field, so finding it proves a map
/// and missing it proves nothing.
#[test]
fn a_key_known_only_by_its_type_proves_only_a_map() {
    let mut types = Types::new();
    let map = types.map_top();
    let atoms = types.atom();
    for key in [
        Region::MapKeyPresent {
            key: ComparisonValue::Const(GroundValue::Float(1.5f64.to_bits())),
        },
        Region::MapKeyPresent {
            key: ComparisonValue::Pinned(PinnedValueId(0)),
        },
    ] {
        let proof = held_proof(&mut types, &key, atoms);
        assert_eq!(proof.hit(), Some(map), "{key:?}");
        assert_eq!(proof.miss(), None, "{key:?}");
    }
}

#[test]
fn an_arity_question_passes_exactly_the_functions_of_that_arity() {
    let mut types = Types::new();
    let binary_functions = types.fun_of_arity(2);
    assert_exactly(&mut types, Region::Arity(2), binary_functions);
}

/// No type says how many entries a map has or how many bytes hold a
/// bitstring, so a map of another size fails the question and stays a map.
#[test]
fn a_size_question_proves_its_kind_only_where_it_matched() {
    let mut types = Types::new();
    let map = types.map_top();
    let bitstring = types.bitstring();
    assert_holders(&mut types, Region::MapSize(1), map);
    assert_holders(&mut types, Region::ByteSize(1), bitstring);
}

fn bit_field(name: &str, ty: BitType, bits: Option<u32>) -> crate::ast::PatternField {
    use crate::ast::{BitFieldSpec, PatternBitSize};
    let value = if name == "_" {
        Pattern::Wildcard
    } else {
        Pattern::Var(Var::user(name))
    };
    crate::ast::BitField {
        value: Spanned::dummy(value),
        spec: BitFieldSpec {
            ty,
            size: bits.map(PatternBitSize::Literal),
            ..BitFieldSpec::default()
        },
    }
}

/// What the last bitstring question of `<<fields...>>` proves of its subject.
fn last_bitstring_hit(types: &mut Types, fields: Vec<crate::ast::PatternField>) -> Option<Ty> {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![PatternRow {
            patterns: vec![Spanned::dummy(Pattern::Bitstring(fields))],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(0),
        }],
    ))
    .expect("a bitstring pattern compiles");
    let last = plan
        .graph
        .nodes
        .iter()
        .rev()
        .find_map(|node| match node {
            DispatchNode::Test {
                predicate:
                    RegionPredicate {
                        region: region @ Region::Bitstring(BitstringShape { require_done: true, .. }),
                        ..
                    },
                ..
            } => Some(region.clone()),
            _ => None,
        })
        .expect("the pattern ends in a question that asks the bitstring is done");
    let proof = last.proves(types, Some(&plan), &mut NoOperands);
    assert_eq!(proof.miss(), None, "a bitstring that fails may still be of the type");
    proof.hit()
}

/// Elixir's alignment rule: a pattern whose fields each say how many bits they
/// span past a whole byte fixes whether its subject is a binary.
#[test]
fn a_bitstring_question_that_ends_the_pattern_proves_binary_or_not_by_its_fields() {
    let mut types = Types::new();
    let binary = types.str_t();
    let not_binary = types.bitstring_no_binary();
    let bitstring = types.bitstring();
    let whole = vec![
        bit_field("_", BitType::Integer, Some(8)),
        bit_field("rest", BitType::Binary, None),
    ];
    let partial = vec![
        bit_field("_", BitType::Integer, Some(3)),
        bit_field("rest", BitType::Binary, None),
    ];
    let unknown = vec![
        bit_field("_", BitType::Integer, Some(8)),
        bit_field("rest", BitType::Bits, None),
    ];
    assert_eq!(last_bitstring_hit(&mut types, whole), Some(binary));
    assert_eq!(last_bitstring_hit(&mut types, partial), Some(not_binary));
    assert_eq!(last_bitstring_hit(&mut types, unknown), Some(bitstring));
}

/// A guard being unfolded has no plan yet to read the fields from.
#[test]
fn a_bitstring_question_read_without_its_plan_proves_only_a_bitstring() {
    let mut types = Types::new();
    let bitstring = types.bitstring();
    let shape = BitstringShape {
        start: None,
        fields: Vec::new(),
        require_done: true,
    };
    assert_holders(&mut types, Region::Bitstring(shape), bitstring);
}

/// A run-time type test can ask for every atom but one, for a list that is
/// empty or not, and for every function but those of one arity, so these exact
/// questions have a complement.
#[test]
fn an_exact_question_on_atoms_lists_tuples_maps_or_arities_has_a_complement_a_type_test_asks() {
    let mut types = Types::new();
    for region in [
        Region::Equal(ComparisonValue::Const(GroundValue::Atom("a".to_string()))),
        Region::Equal(ComparisonValue::Const(GroundValue::Nil)),
        Region::List(ListRegion::Cons),
        Region::List(ListRegion::Empty),
        Region::TupleArity(2),
        Region::MapKind,
        Region::MapKeyPresent {
            key: ComparisonValue::Const(GroundValue::Atom("a".to_string())),
        },
        Region::Arity(2),
    ] {
        let proof = proof(&mut types, region.clone());
        let complement = proof
            .complement(&mut types)
            .unwrap_or_else(|| panic!("{region:?} has a complement"));
        let hit = proof.hit().expect("an exact question has a hit");
        assert!(types.is_disjoint(&complement, &hit), "{region:?}");
        let either = types.union(complement, hit);
        let top = types.runtime_value_top();
        assert!(types.is_subtype(&top, &either), "{region:?}: the two cover every value");
    }
}

#[test]
fn a_question_that_only_narrows_where_it_matched_has_no_complement() {
    let mut types = Types::new();
    for region in [
        Region::Equal(ComparisonValue::Const(GroundValue::Int(3))),
        Region::MapSize(0),
    ] {
        let proof = proof(&mut types, region.clone());
        assert_eq!(proof.complement(&mut types), None, "{region:?}");
    }
}

#[test]
fn a_literal_fails_a_question_whose_hit_it_is_not_in() {
    let mut types = Types::new();
    let three = GroundValue::Int(3);
    for region in [
        Region::TupleArity(1),
        Region::MapKind,
        Region::Arity(0),
        Region::MapSize(0),
        Region::ByteSize(0),
        Region::Equal(ComparisonValue::Const(GroundValue::Atom("a".to_string()))),
    ] {
        let proof = proof(&mut types, region.clone());
        assert_eq!(proof.at_literal(&mut types, &three), Some(false), "{region:?}");
    }
}

/// A binary literal is a `binary`, the one type every reader gives it.
#[test]
fn a_literal_holds_an_exact_question_whose_hit_it_is_in() {
    let mut types = Types::new();
    let bitstring = types.bitstring();
    let binary_test = proof(&mut types, Region::Type(bitstring));
    assert_eq!(
        binary_test.at_literal(&mut types, &GroundValue::Utf8Binary(b"a".to_vec())),
        Some(true)
    );
    let nil = proof(&mut types, Region::Equal(ComparisonValue::Const(GroundValue::Nil)));
    assert_eq!(nil.at_literal(&mut types, &GroundValue::Nil), Some(true));
}

/// `x == 3` at `4`: both are integers, so only comparing the values decides.
#[test]
fn a_literal_in_the_hit_of_a_question_that_only_narrows_is_undecided_by_type() {
    let mut types = Types::new();
    let equal_three = proof(&mut types, Region::Equal(ComparisonValue::Const(GroundValue::Int(3))));
    assert_eq!(equal_three.at_literal(&mut types, &GroundValue::Int(4)), None);
}

/// `is_function(f, 2)` asks `f` two questions: that it is a function, and that
/// it takes two arguments. Both are exact, so asking both passes exactly the
/// functions of two arguments, and their complement is one type test.
#[test]
fn two_exact_questions_of_one_subject_pass_exactly_where_both_types_meet() {
    let mut types = Types::new();
    let functions = types.fun_top();
    let pairs = types.fun_of_arity(2);
    let both = proof(&mut types, Region::Type(functions)).and(proof(&mut types, Region::Arity(2)), &mut types);

    let hit = both
        .hit()
        .expect("a value that passes both is a function of two arguments");
    assert!(types.is_equivalent(&hit, &pairs));
    assert_eq!(both.miss(), both.hit(), "failing either is lying outside both");
    assert!(both.complement(&mut types).is_some());
}

/// `x == 3` may fail an integer, so asking it beside `is_integer(x)` still
/// passes only integers but may fail one, and has no complement.
#[test]
fn a_question_that_only_narrows_leaves_its_conjunction_without_a_miss() {
    let mut types = Types::new();
    let int = types.int();
    let three = Region::Equal(ComparisonValue::Const(GroundValue::Int(3)));
    let both = proof(&mut types, Region::Type(int)).and(proof(&mut types, three), &mut types);

    assert_eq!(both.hit(), Some(int));
    assert_eq!(both.miss(), None);
    assert_eq!(both.complement(&mut types), None);
}

/// What a sample of a `Region` variant proves, stated as the existing helpers
/// state it, and the sample of the next variant.
struct Statement {
    proves: Proves,
    next: Option<Region<Ty>>,
}

enum Proves {
    Exactly(Ty),
    Holders(Ty),
    Nothing,
}

/// The statement for one sample of each `Region` variant. The match has no
/// wildcard arm over `Region`, `ComparisonValue` or `ListRegion`, so a new
/// variant does not compile until it states its hit and miss here, and each
/// arm names the sample that follows it, so the walk from the first sample
/// reaches every variant that has an arm wired in.
fn statement_for(region: &Region<Ty>, types: &mut Types) -> Statement {
    let any = types.any();
    match region {
        Region::Type(ty) => Statement {
            proves: Proves::Exactly(*ty),
            next: Some(Region::Equal(ComparisonValue::Const(GroundValue::Atom(
                "ok".to_string(),
            )))),
        },
        Region::Equal(ComparisonValue::Const(GroundValue::Atom(_))) => Statement {
            proves: Proves::Exactly(types.atom_lit("ok")),
            next: Some(Region::Equal(ComparisonValue::Const(GroundValue::Int(3)))),
        },
        Region::Equal(ComparisonValue::Const(_)) => Statement {
            proves: Proves::Holders(types.int()),
            next: Some(Region::IntegerIn(IntegerSet::new([3, 4]))),
        },
        Region::IntegerIn(_) => Statement {
            proves: Proves::Holders(types.int()),
            next: Some(Region::Equal(ComparisonValue::Pinned(PinnedValueId(0)))),
        },
        Region::Equal(ComparisonValue::Pinned(_)) => Statement {
            proves: Proves::Nothing,
            next: Some(Region::Equal(ComparisonValue::Subject(SubjectId(0)))),
        },
        Region::Equal(ComparisonValue::Subject(_)) => Statement {
            proves: Proves::Nothing,
            next: Some(Region::Guard(GuardId(0))),
        },
        Region::Guard(_) => Statement {
            proves: Proves::Nothing,
            next: Some(Region::TupleArity(2)),
        },
        Region::TupleArity(arity) => Statement {
            proves: Proves::Exactly({
                let fields = types.repeat(any, *arity as usize);
                types.tuple(&fields)
            }),
            next: Some(Region::List(ListRegion::Empty)),
        },
        Region::List(ListRegion::Empty) => Statement {
            proves: Proves::Exactly(types.empty_list()),
            next: Some(Region::List(ListRegion::Cons)),
        },
        Region::List(ListRegion::Cons) => Statement {
            proves: Proves::Exactly(types.cons(any, any)),
            next: Some(Region::MapKind),
        },
        Region::MapKind => Statement {
            proves: Proves::Exactly(types.map_top()),
            next: Some(Region::MapKeyPresent {
                key: ComparisonValue::Const(GroundValue::Atom("a".to_string())),
            }),
        },
        Region::MapKeyPresent { .. } => Statement {
            proves: Proves::Exactly(types.map(&[(MapKey::Atom("a".to_string()), any)])),
            next: Some(Region::MapSize(1)),
        },
        Region::MapSize(_) => Statement {
            proves: Proves::Holders(types.map_top()),
            next: Some(Region::Arity(2)),
        },
        Region::Arity(arity) => Statement {
            proves: Proves::Exactly(types.fun_of_arity(*arity as usize)),
            next: Some(Region::ByteSize(1)),
        },
        Region::ByteSize(_) => Statement {
            proves: Proves::Holders(types.bitstring()),
            next: Some(Region::Bitstring(BitstringShape {
                start: None,
                fields: Vec::new(),
                require_done: true,
            })),
        },
        Region::Bitstring(_) => Statement {
            proves: Proves::Holders(types.bitstring()),
            next: None,
        },
    }
}

/// A new `Region` variant must say what it proves on a hit and on a miss:
/// `statement_for` matches `Region` with no wildcard arm, and this walks the
/// samples it chains together.
#[test]
fn every_region_variant_states_what_its_hit_and_miss_edges_prove() {
    let mut types = Types::new();
    let mut sample = Some(Region::Type(types.int()));
    let mut walked = Vec::new();
    while let Some(region) = sample {
        assert!(
            !walked.contains(&region),
            "{region:?} is sampled twice, so the chain loops"
        );
        let statement = statement_for(&region, &mut types);
        match statement.proves {
            Proves::Exactly(ty) => assert_exactly(&mut types, region.clone(), ty),
            Proves::Holders(ty) => assert_holders(&mut types, region.clone(), ty),
            Proves::Nothing => assert_eq!(proof(&mut types, region.clone()), RegionProof::nothing(), "{region:?}"),
        }
        walked.push(region);
        sample = statement.next;
    }
    assert_eq!(
        walked.len(),
        16,
        "one sample for each variant and each payload that proves differently"
    );
}
