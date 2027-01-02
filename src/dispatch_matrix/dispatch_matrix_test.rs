use super::*;
use crate::ast::{BitField, BitFieldSpec, BitType, Endian, Expr, Pattern, PatternBitSize, Spanned, Var};
use crate::compiler2::{Ty, Types};
use crate::dispatch_matrix::demand::DispatchDemand;
use crate::dispatch_matrix::pattern::{PatternBodyId, PatternRow, PatternSubjectRef, RowTarget, SourcePatternRows};
use std::collections::BTreeMap;
use std::path::Path;

#[test]
fn builder_mints_stable_subject_and_arm_ids() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let first_subject = builder.add_input_subject();
    let projected_subject = builder
        .add_projected_subject(first_subject, ProjectionKind::ListTail)
        .expect("projection source exists");
    let second_subject = builder.add_input_subject();
    let first_outcome = builder.add_outcome(OutcomeMultiplicity::Unique);
    let second_outcome = builder.add_outcome(OutcomeMultiplicity::Unique);

    let first_arm = builder
        .add_arm_questions(
            vec![RegionQuestion::new(RegionPredicate::new(
                first_subject,
                Region::List(ListRegion::Cons),
            ))],
            EdgeEvidence::empty(),
            first_outcome,
        )
        .expect("first arm should be accepted");
    let second_arm = builder
        .add_arm_questions(
            vec![RegionQuestion::new(RegionPredicate::new(
                second_subject,
                Region::List(ListRegion::Empty),
            ))],
            EdgeEvidence::empty(),
            second_outcome,
        )
        .expect("second arm should be accepted");

    let matrix = builder.build().expect("source order is always valid");

    assert_eq!(first_subject, SubjectId(0));
    assert_eq!(projected_subject, SubjectId(1));
    assert_eq!(second_subject, SubjectId(2));
    assert_eq!(first_arm, ArmId(0));
    assert_eq!(second_arm, ArmId(1));
    assert_eq!(matrix.subjects[first_subject.0 as usize].id, first_subject);
    assert!(matches!(
        matrix.subjects[second_subject.0 as usize].source,
        SubjectSource::Input { ordinal: 1 }
    ));
    assert_eq!(
        matrix.arms[second_arm.0 as usize].target,
        ArmTarget::Outcome(second_outcome)
    );
}

#[test]
fn unique_outcome_cannot_be_routed_from_multiple_arms() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let subject = builder.add_input_subject();
    let unique = builder.add_outcome(OutcomeMultiplicity::Unique);

    builder
        .add_arm_questions(
            vec![RegionQuestion::new(RegionPredicate::new(
                subject,
                Region::Equal(ComparisonValue::Const(GroundValue::Nil)),
            ))],
            EdgeEvidence::empty(),
            unique,
        )
        .expect("first use of a unique outcome is valid");

    let err = builder
        .add_arm_questions(
            vec![RegionQuestion::new(RegionPredicate::new(
                subject,
                Region::Equal(ComparisonValue::Const(GroundValue::Nil)),
            ))],
            EdgeEvidence::empty(),
            unique,
        )
        .expect_err("second use of a unique outcome must be rejected");

    assert_eq!(err, DispatchMatrixError::UniqueOutcomeReused(unique));
}

#[test]
fn shared_outcome_is_the_one_outcome_every_arm_that_routes_to_it_reaches() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let subject = builder.add_input_subject();
    let shared = builder.add_outcome(OutcomeMultiplicity::Shared);
    for constant in [GroundValue::Nil, GroundValue::Bool(true)] {
        builder
            .add_arm_questions(
                vec![RegionQuestion::new(RegionPredicate::new(
                    subject,
                    Region::Equal(ComparisonValue::Const(constant)),
                ))],
                EdgeEvidence::empty(),
                shared,
            )
            .expect("a shared outcome takes every arm that routes to it");
    }

    let matrix = builder.build().expect("the matrix builds");
    assert_eq!(matrix.arms.len(), 2);
    assert_eq!(matrix.outcomes.len(), 1);
    assert!(matrix.arms.iter().all(|arm| arm.target == ArmTarget::Outcome(shared)));
}

#[test]
fn edge_evidence_reveals_only_existing_projected_subjects() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let source = builder.add_input_subject();
    let outcome = builder.add_outcome(OutcomeMultiplicity::Unique);
    for subject in [source, SubjectId(99)] {
        let evidence = EdgeEvidence::empty().with_projection(subject);
        assert!(
            builder.add_arm_questions(Vec::new(), evidence, outcome).is_err(),
            "revealed subjects must already denote a projection in the owning plan"
        );
    }
}

#[test]
fn edge_evidence_keeps_proofs_and_projections_branch_local() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let list = builder.add_input_subject();
    let head = builder
        .add_projected_subject(list, ProjectionKind::ListHead)
        .expect("projection source exists");
    let outcome = builder.add_outcome(OutcomeMultiplicity::Unique);
    let predicate = RegionPredicate::new(list, Region::List(ListRegion::Cons));
    let evidence = EdgeEvidence {
        proofs: vec![Proof {
            predicate: predicate.clone(),
            sense: ProofSense::Holds,
        }],
        projections: vec![head],
    };

    let arm = builder
        .add_arm_questions(vec![RegionQuestion::new(predicate)], evidence.clone(), outcome)
        .expect("evidence references known subjects");
    let matrix = builder.build().expect("source order is valid");

    assert_eq!(matrix.arms[arm.0 as usize].evidence, evidence);
    assert!(matches!(
        matrix.subjects[head.0 as usize].source,
        SubjectSource::Projection(SubjectProjection {
            source,
            kind: ProjectionKind::ListHead,
        }) if source == list
    ));
}

#[test]
fn map_key_presence_question_produces_value_or_absent_evidence() {
    let map = SubjectId(0);
    let value = SubjectId(1);
    let key = ComparisonValue::Const(GroundValue::Atom("id".to_string()));

    let question: RegionQuestion<Ty> = RegionQuestion::map_key_present(map, key.clone(), value);

    assert_eq!(
        question.predicate,
        RegionPredicate::new(map, Region::MapKeyPresent { key })
    );
    assert_eq!(
        question.match_evidence.proofs,
        vec![Proof {
            predicate: question.predicate.clone(),
            sense: ProofSense::Holds,
        }]
    );
    assert_eq!(question.match_evidence.projections, vec![value]);
    assert_eq!(
        question.miss_evidence,
        EdgeEvidence::from_proof(question.predicate.clone(), ProofSense::DoesNotHold)
    );
}

#[test]
fn present_nil_map_value_is_value_equality_after_presence() {
    let map = SubjectId(0);
    let value = SubjectId(1);
    let presence: RegionQuestion<Ty> =
        RegionQuestion::map_key_present(map, ComparisonValue::Const(GroundValue::Int(7)), value);
    let nil_value: RegionQuestion<Ty> = RegionQuestion::equality(value, ComparisonValue::Const(GroundValue::Nil));

    assert!(matches!(
        presence.predicate.region,
        Region::MapKeyPresent {
            key: ComparisonValue::Const(GroundValue::Int(7))
        }
    ));
    assert_eq!(
        nil_value.predicate,
        RegionPredicate::new(value, Region::Equal(ComparisonValue::Const(GroundValue::Nil)))
    );
}

#[test]
fn map_miss_is_not_source_level_vocabulary() {
    let dispatch_matrix_source = include_str!("mod.rs");
    assert!(!dispatch_matrix_source.contains("IsMapMiss"));
}

#[test]
fn retired_stale_dispatch_paths_stay_retired() {
    assert!(
        !Path::new(concat!("src/ir_planner/", "switch_dispatch", ".rs")).exists(),
        "protocol dispatch must not revive the retired switch-dispatch module"
    );

    let pattern_analysis = include_str!("pattern/source.rs");
    for needle in ["MatcherNode", "has_reachable_fail_in_matcher"] {
        assert!(
            !pattern_analysis.contains(needle),
            "pattern diagnostics should traverse DispatchGraph, not stale Matcher analysis: {needle}"
        );
    }
}

#[test]
fn list_shape_questions_preserve_empty_cons_and_non_list_distinctions() {
    let list = SubjectId(0);
    let head = SubjectId(1);
    let tail = SubjectId(2);

    let empty: RegionQuestion<Ty> = RegionQuestion::list_empty(list);
    let cons: RegionQuestion<Ty> = RegionQuestion::list_cons(list, head, tail);

    assert_eq!(
        empty.match_evidence,
        EdgeEvidence::from_proof(empty.predicate.clone(), ProofSense::Holds)
    );
    assert_eq!(
        empty.miss_evidence,
        EdgeEvidence::from_proof(empty.predicate.clone(), ProofSense::DoesNotHold)
    );
    assert_eq!(cons.match_evidence.projections, vec![head, tail]);
    assert_eq!(
        cons.miss_evidence,
        EdgeEvidence::from_proof(cons.predicate.clone(), ProofSense::DoesNotHold)
    );
}

#[test]
fn type_shape_and_equality_questions_share_graph_branch_shape() {
    let subject = SubjectId(0);
    let on_match = GraphNodeId(1);
    let on_miss = GraphNodeId(2);
    let mut types = Types::new();

    let questions = vec![
        RegionQuestion::type_region(subject, types.int()),
        RegionQuestion::list_empty(subject),
        RegionQuestion::equality(subject, ComparisonValue::Const(GroundValue::Int(42))),
        RegionQuestion::equality(subject, ComparisonValue::Pinned(PinnedValueId(0))),
    ];

    for question in questions {
        let predicate = question.predicate.clone();
        let node = question.into_test_node(on_match, on_miss);
        let DispatchNode::Test {
            predicate: node_predicate,
            on_match: match_edge,
            on_miss: miss_edge,
        } = node
        else {
            panic!("region question should lower to one graph branch");
        };
        assert_eq!(node_predicate, predicate);
        assert_eq!(match_edge.target, on_match);
        assert_eq!(miss_edge.target, on_miss);
        assert_eq!(
            match_edge.evidence,
            EdgeEvidence::from_proof(predicate.clone(), ProofSense::Holds)
        );
        assert_eq!(
            miss_edge.evidence,
            EdgeEvidence::from_proof(predicate, ProofSense::DoesNotHold)
        );
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TestValue {
    Int(i64),
    Nil,
    EmptyList,
    Cons,
}

fn eval_graph(graph: &DispatchGraph<Ty>, subject: SubjectId, value: TestValue) -> Option<OutcomeId> {
    let mut values = BTreeMap::new();
    values.insert(subject, value);
    eval_node(graph, graph.root, &values)
}

fn eval_node(
    graph: &DispatchGraph<Ty>,
    node: GraphNodeId,
    values: &BTreeMap<SubjectId, TestValue>,
) -> Option<OutcomeId> {
    match graph.node(node).expect("node exists") {
        DispatchNode::Fail => None,
        DispatchNode::Outcome { outcome, .. } => Some(*outcome),
        DispatchNode::Test {
            predicate,
            on_match,
            on_miss,
        } => {
            let edge = if eval_predicate(predicate, values) {
                on_match
            } else {
                on_miss
            };
            eval_node(graph, edge.target, values)
        }
    }
}

fn eval_predicate(predicate: &RegionPredicate<Ty>, values: &BTreeMap<SubjectId, TestValue>) -> bool {
    let Some(value) = values.get(&predicate.subject) else {
        return false;
    };
    match (&predicate.region, value) {
        (Region::Equal(ComparisonValue::Const(GroundValue::Int(expected))), TestValue::Int(actual)) => {
            *expected == *actual
        }
        (Region::Equal(ComparisonValue::Const(GroundValue::Nil)), TestValue::Nil) => true,
        (Region::List(ListRegion::Empty), TestValue::EmptyList) => true,
        (Region::List(ListRegion::Cons), TestValue::Cons) => true,
        _ => false,
    }
}

#[test]
fn test_graph_evaluator_covers_non_int_fixture_values() {
    let subject = SubjectId(0);
    for (value, region) in [
        (TestValue::Nil, Region::Equal(ComparisonValue::Const(GroundValue::Nil))),
        (TestValue::EmptyList, Region::List(ListRegion::Empty)),
        (TestValue::Cons, Region::List(ListRegion::Cons)),
    ] {
        let mut values = BTreeMap::new();
        values.insert(subject, value);
        assert!(eval_predicate(&RegionPredicate::new(subject, region), &values));
    }
}

fn matrix_with_subject() -> (DispatchMatrixBuilder<Ty>, SubjectId) {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let subject = builder.add_input_subject();
    (builder, subject)
}

#[test]
fn compile_source_order_uses_first_matching_arm() {
    let (mut builder, subject) = matrix_with_subject();
    let one = builder.add_outcome(OutcomeMultiplicity::Unique);
    let fallback = builder.add_outcome(OutcomeMultiplicity::Unique);

    builder
        .add_arm_questions(
            vec![RegionQuestion::equality(
                subject,
                ComparisonValue::Const(GroundValue::Int(1)),
            )],
            EdgeEvidence::empty(),
            one,
        )
        .expect("specific arm");
    builder
        .add_arm_questions(Vec::new(), EdgeEvidence::empty(), fallback)
        .expect("source fallback arm");
    let matrix = builder.build().expect("matrix");

    let compiled = compile_dispatch_matrix(matrix, one_input()).expect("compile");

    assert_eq!(eval_graph(&compiled.graph, subject, TestValue::Int(1)), Some(one));
    assert_eq!(eval_graph(&compiled.graph, subject, TestValue::Int(2)), Some(fallback));
}

#[test]
fn compile_orthogonal_arms_in_deterministic_source_order() {
    let (mut builder, subject) = matrix_with_subject();
    let two = builder.add_outcome(OutcomeMultiplicity::Unique);
    let one = builder.add_outcome(OutcomeMultiplicity::Unique);

    builder
        .add_arm_questions(
            vec![RegionQuestion::equality(
                subject,
                ComparisonValue::Const(GroundValue::Int(2)),
            )],
            EdgeEvidence::empty(),
            two,
        )
        .expect("first orthogonal arm");
    builder
        .add_arm_questions(
            vec![RegionQuestion::equality(
                subject,
                ComparisonValue::Const(GroundValue::Int(1)),
            )],
            EdgeEvidence::empty(),
            one,
        )
        .expect("second orthogonal arm");
    let matrix = builder.build().expect("matrix");

    let compiled = compile_dispatch_matrix(matrix, one_input()).expect("compile");
    let Some(DispatchNode::Test { predicate, .. }) = compiled.graph.node(compiled.graph.root) else {
        panic!("expected root test");
    };

    assert_eq!(
        predicate.region,
        Region::Equal(ComparisonValue::Const(GroundValue::Int(2)))
    );
    assert_eq!(eval_graph(&compiled.graph, subject, TestValue::Int(2)), Some(two));
    assert_eq!(eval_graph(&compiled.graph, subject, TestValue::Int(1)), Some(one));
}

#[test]
fn compile_shares_consecutive_common_prefix_tests() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let list = builder.add_input_subject();
    let head = builder
        .add_projected_subject(list, ProjectionKind::ListHead)
        .expect("head subject");
    let tail = builder
        .add_projected_subject(list, ProjectionKind::ListTail)
        .expect("tail subject");
    let first = builder.add_outcome(OutcomeMultiplicity::Unique);
    let second = builder.add_outcome(OutcomeMultiplicity::Unique);
    let cons = RegionQuestion::list_cons(list, head, tail);

    builder
        .add_arm_questions(
            vec![
                cons.clone(),
                RegionQuestion::equality(head, ComparisonValue::Const(GroundValue::Int(1))),
            ],
            EdgeEvidence::empty(),
            first,
        )
        .expect("first cons arm");
    builder
        .add_arm_questions(
            vec![
                cons.clone(),
                RegionQuestion::equality(head, ComparisonValue::Const(GroundValue::Int(2))),
            ],
            EdgeEvidence::empty(),
            second,
        )
        .expect("second cons arm");
    let matrix = builder.build().expect("matrix");

    let compiled = compile_dispatch_matrix(matrix, one_input()).expect("compile");
    let Some(DispatchNode::Test { predicate, .. }) = compiled.graph.node(compiled.graph.root) else {
        panic!("expected shared root test");
    };

    assert_eq!(*predicate, cons.predicate);
    assert_eq!(compiled.stats.shared_prefix_tests, 1);
    assert_eq!(compiled.stats.test_nodes, 3);
}

/// An arm that asks everything an earlier arm asks can never win, so its
/// questions are not asked at run time either.
#[test]
fn compile_asks_nothing_for_an_arm_an_earlier_arm_covers() {
    let (mut builder, subject) = matrix_with_subject();
    let outcomes = [1, 2, 1].map(|value| {
        let outcome = builder.add_outcome(OutcomeMultiplicity::Unique);
        let question = RegionQuestion::equality(subject, ComparisonValue::Const(GroundValue::Int(value)));
        builder
            .add_arm_questions(vec![question], EdgeEvidence::empty(), outcome)
            .expect("a literal arm");
        outcome
    });
    let matrix = builder.build().expect("matrix");

    let compiled = compile_dispatch_matrix(matrix, one_input()).expect("compile");

    assert_eq!(compiled.stats.test_nodes, 2);
    assert_eq!(
        outcomes.map(|outcome| compiled.graph.can_win(outcome)),
        [true, true, false]
    );
    assert_eq!(
        eval_graph(&compiled.graph, subject, TestValue::Int(1)),
        Some(outcomes[0])
    );
    assert_eq!(
        eval_graph(&compiled.graph, subject, TestValue::Int(2)),
        Some(outcomes[1])
    );
}

#[test]
fn compile_closed_residual_fails_unmatched_values() {
    let (mut builder, subject) = matrix_with_subject();
    let one = builder.add_outcome(OutcomeMultiplicity::Unique);
    builder
        .add_arm_questions(
            vec![RegionQuestion::equality(
                subject,
                ComparisonValue::Const(GroundValue::Int(1)),
            )],
            EdgeEvidence::empty(),
            one,
        )
        .expect("specific arm");
    let matrix = builder.build().expect("matrix");

    let closed = compile_dispatch_matrix(matrix, one_input()).expect("closed compile");

    assert_eq!(eval_graph(&closed.graph, subject, TestValue::Int(2)), None);
    assert_eq!(closed.stats.fail_nodes, 1);
}

#[test]
fn compile_places_projection_only_on_proven_edge() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let map = builder.add_input_subject();
    let value = builder
        .add_projected_subject(
            map,
            ProjectionKind::MapValue {
                key: ComparisonValue::Const(GroundValue::Atom("id".to_string())),
            },
        )
        .expect("map value subject");
    let matched = builder.add_outcome(OutcomeMultiplicity::Unique);
    let key = ComparisonValue::Const(GroundValue::Atom("id".to_string()));

    builder
        .add_arm_questions(
            vec![
                RegionQuestion::map_key_present(map, key.clone(), value),
                RegionQuestion::equality(value, ComparisonValue::Const(GroundValue::Nil)),
            ],
            EdgeEvidence::empty(),
            matched,
        )
        .expect("map presence arm");
    let matrix = builder.build().expect("matrix");

    let compiled = compile_dispatch_matrix(matrix, one_input()).expect("compile");
    let Some(DispatchNode::Test {
        predicate,
        on_match,
        on_miss,
    }) = compiled.graph.node(compiled.graph.root)
    else {
        panic!("expected map presence root");
    };

    assert_eq!(predicate.region, Region::MapKeyPresent { key });
    assert_eq!(on_match.evidence.projections, vec![value]);
    assert!(on_miss.evidence.projections.is_empty());
    assert!(matches!(
        compiled.graph.node(on_match.target),
        Some(DispatchNode::Test {
            predicate: RegionPredicate {
                subject,
                region: Region::Equal(ComparisonValue::Const(GroundValue::Nil)),
            },
            ..
        }) if *subject == value
    ));
}

#[test]
fn compiled_graph_keeps_the_matrix_subjects_after_consuming_it() {
    let mut builder = DispatchMatrixBuilder::<Ty>::typed();
    let map = builder.add_input_subject();
    let value = builder
        .add_projected_subject(
            map,
            ProjectionKind::MapValue {
                key: ComparisonValue::Const(GroundValue::Atom("id".to_string())),
            },
        )
        .expect("map value subject");
    let matched = builder.add_outcome(OutcomeMultiplicity::Unique);
    builder
        .add_arm_questions(
            vec![RegionQuestion::map_key_present(
                map,
                ComparisonValue::Const(GroundValue::Atom("id".to_string())),
                value,
            )],
            EdgeEvidence::empty(),
            matched,
        )
        .expect("map presence arm");

    let compiled = compile_dispatch_matrix(builder.build().expect("matrix"), one_input())
        .expect("compile consumes the source matrix");

    assert!(matches!(
        compiled.graph.subject(value).expect("retained projected subject").source,
        SubjectSource::Projection(SubjectProjection {
            source,
            kind: ProjectionKind::MapValue { .. },
        }) if source == map
    ));
}

#[test]
fn graph_builder_preserves_node_identity_and_validates_edges() {
    let subjects = vec![input_subject()];
    let mut builder = DispatchGraphBuilder::<Ty>::typed(subjects, one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let out = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });
    let test = builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(SubjectId(0), Region::Equal(ComparisonValue::Const(GroundValue::Nil))),
        on_match: DispatchEdge::new(out),
        on_miss: DispatchEdge::new(fail),
    });

    let graph = builder.build(test).expect("all node edges are valid");

    assert_eq!(fail, GraphNodeId(0));
    assert_eq!(out, GraphNodeId(1));
    assert_eq!(test, GraphNodeId(2));
    assert!(matches!(graph.node(graph.root), Some(DispatchNode::Test { .. })));
}

#[test]
fn graph_builder_rejects_unknown_root_or_edge_node() {
    let subjects = vec![input_subject()];
    let mut unknown_root = DispatchGraphBuilder::<Ty>::typed(subjects.clone(), one_input());
    unknown_root.add_node(DispatchNode::Fail);
    assert_eq!(
        unknown_root.build(GraphNodeId(9)).expect_err("root must exist"),
        DispatchGraphError::UnknownNode(GraphNodeId(9))
    );

    let mut unknown_edge = DispatchGraphBuilder::<Ty>::typed(subjects, one_input());
    let fail = unknown_edge.add_node(DispatchNode::Fail);
    let test = unknown_edge.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(SubjectId(0), Region::Equal(ComparisonValue::Const(GroundValue::Nil))),
        on_match: DispatchEdge::new(GraphNodeId(42)),
        on_miss: DispatchEdge::new(fail),
    });
    assert_eq!(
        unknown_edge.build(test).expect_err("edge target must exist"),
        DispatchGraphError::UnknownNode(GraphNodeId(42))
    );
}

fn asks_nil(builder: &mut DispatchGraphBuilder<'_, Ty>, on_match: GraphNodeId, on_miss: GraphNodeId) -> GraphNodeId {
    builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(SubjectId(0), Region::Equal(ComparisonValue::Const(GroundValue::Nil))),
        on_match: DispatchEdge::new(on_match),
        on_miss: DispatchEdge::new(on_miss),
    })
}

#[test]
fn a_node_two_reachable_edges_lead_to_is_a_join() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let out = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });
    let inner = asks_nil(&mut builder, out, fail);
    let outer = asks_nil(&mut builder, inner, fail);
    // Unreachable from the root: its edge into `out` must not make `out` a join.
    asks_nil(&mut builder, out, fail);
    let graph = builder.build(outer).expect("all node edges are valid");

    assert!(graph.is_join(fail), "both tests miss to the one fail");
    assert!(!graph.is_join(out), "only a reachable test leads to the outcome");
    assert!(!graph.is_join(inner) && !graph.is_join(outer));
}

#[test]
fn a_test_leading_to_one_node_by_both_edges_makes_it_a_join() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let root = asks_nil(&mut builder, fail, fail);
    let graph = builder.build(root).expect("all node edges are valid");

    assert!(graph.is_join(fail));
}

#[test]
fn a_trimmed_graph_names_the_joins_of_the_trimmed_nodes() {
    let (graph, [asks_nil, _]) = two_tests_sharing_a_fail();
    let trimmed = graph
        .trimmed(
            one_input(),
            &|node| {
                if node == asks_nil {
                    LiveEdges::Miss
                } else {
                    LiveEdges::Both
                }
            },
            &|_| false,
        )
        .expect("one test is narrowed");

    assert!(
        trimmed
            .nodes
            .iter()
            .enumerate()
            .all(|(index, _)| !trimmed.is_join(GraphNodeId(index as u32))),
        "the trimmed chain has no node with two edges in"
    );
}

#[test]
fn a_graph_whose_test_leads_to_a_node_added_after_it_is_rejected() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let test = asks_nil(&mut builder, GraphNodeId(1), GraphNodeId(1));
    let fail = builder.add_node(DispatchNode::Fail);
    assert_eq!(fail, GraphNodeId(1));

    assert_eq!(
        builder
            .build(test)
            .expect_err("a target must have a smaller id than its test"),
        DispatchGraphError::TargetNotBeforeTest {
            test,
            target: GraphNodeId(1)
        }
    );
}

#[test]
fn a_test_leading_to_itself_is_rejected() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let test = asks_nil(&mut builder, fail, GraphNodeId(1));

    assert_eq!(
        builder.build(test).expect_err("a test cannot lead to itself"),
        DispatchGraphError::TargetNotBeforeTest { test, target: test }
    );
}

/// Two tests ask `nil` of one input and then `true`, both missing to the one
/// shared fail: `nil -> o0`, `true -> o1`, anything else fails.
fn two_tests_sharing_a_fail() -> (DispatchGraph<Ty>, [GraphNodeId; 2]) {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let first = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });
    let second = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(1),
        evidence: EdgeEvidence::empty(),
    });
    let asks_true = builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(
            SubjectId(0),
            Region::Equal(ComparisonValue::Const(GroundValue::Bool(true))),
        ),
        on_match: DispatchEdge::new(second),
        on_miss: DispatchEdge::new(fail),
    });
    let asks_nil = builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(SubjectId(0), Region::Equal(ComparisonValue::Const(GroundValue::Nil))),
        on_match: DispatchEdge::new(first),
        on_miss: DispatchEdge::new(asks_true),
    });
    let graph = builder.build(asks_nil).expect("all node edges are valid");
    (graph, [asks_nil, asks_true])
}

#[test]
fn trimming_a_graph_nothing_narrows_returns_nothing_new() {
    let (graph, _) = two_tests_sharing_a_fail();

    assert_eq!(graph.trimmed(one_input(), &|_| LiveEdges::Both, &|_| false), None);
}

#[test]
fn a_test_that_never_matches_is_its_miss_child_and_the_arm_behind_it_goes() {
    let (graph, [asks_nil, _]) = two_tests_sharing_a_fail();

    let trimmed = graph
        .trimmed(
            one_input(),
            &|node| {
                if node == asks_nil {
                    LiveEdges::Miss
                } else {
                    LiveEdges::Both
                }
            },
            &|_| false,
        )
        .expect("one test is narrowed");

    assert_eq!(
        trimmed.nodes.len(),
        3,
        "the `nil` question and its outcome are gone: what is left is the outcome, the fail and `true`"
    );
    assert!(matches!(trimmed.node(trimmed.root), Some(DispatchNode::Test { .. })));
    assert_eq!(
        trimmed
            .reachable()
            .into_iter()
            .filter_map(|id| match trimmed.node(id) {
                Some(DispatchNode::Outcome { outcome, .. }) => Some(*outcome),
                _ => None,
            })
            .collect::<Vec<_>>(),
        [OutcomeId(1)],
        "outcome ids are the plan's own, so the surviving outcome keeps its id"
    );
    assert_eq!(trimmed.subjects, graph.subjects, "subject ids are kept");
}

#[test]
fn a_test_whose_two_answers_trim_to_one_node_asks_nothing() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let only = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });
    let ask = |builder: &mut DispatchGraphBuilder<Ty>, value| {
        builder.add_node(DispatchNode::Test {
            predicate: RegionPredicate::new(SubjectId(0), Region::Equal(ComparisonValue::Const(value))),
            on_match: DispatchEdge::new(only),
            on_miss: DispatchEdge::new(fail),
        })
    };
    let asks_true = ask(&mut builder, GroundValue::Bool(true));
    let asks_nil = ask(&mut builder, GroundValue::Nil);
    let root = builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(
            SubjectId(0),
            Region::Equal(ComparisonValue::Const(GroundValue::Bool(false))),
        ),
        on_match: DispatchEdge::new(asks_true),
        on_miss: DispatchEdge::new(asks_nil),
    });
    let graph = builder.build(root).expect("all node edges are valid");

    let trimmed = graph
        .trimmed(
            one_input(),
            &|node| {
                if node == root {
                    LiveEdges::Both
                } else {
                    LiveEdges::Match
                }
            },
            &|_| false,
        )
        .expect("two tests are narrowed");

    assert!(
        trimmed.is_outcome_at_root() && trimmed.test_count() == 0,
        "both answers reach the one outcome, so the question that told them apart is not asked"
    );
}

#[test]
fn a_fail_no_surviving_test_reaches_is_not_rebuilt() {
    let (graph, [_, asks_true]) = two_tests_sharing_a_fail();

    let trimmed = graph
        .trimmed(
            one_input(),
            &|node| {
                if node == asks_true {
                    LiveEdges::Match
                } else {
                    LiveEdges::Both
                }
            },
            &|_| false,
        )
        .expect("one test is narrowed");

    assert!(
        !trimmed.can_fail(),
        "`true` always matches, so nothing ends without an outcome"
    );
    assert!(graph.can_fail());
    assert_eq!(trimmed.test_count(), 1);
}

#[test]
fn a_trimmed_graph_asks_its_inputs_only_what_its_surviving_questions_ask() {
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], one_input());
    let fail = builder.add_node(DispatchNode::Fail);
    let outcome = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });
    let is_pair = builder.add_node(DispatchNode::Test {
        predicate: RegionPredicate::new(SubjectId(0), Region::TupleArity(2)),
        on_match: DispatchEdge::new(outcome),
        on_miss: DispatchEdge::new(fail),
    });
    let graph = builder.build(is_pair).expect("all node edges are valid");
    assert_eq!(graph.input_demand, [DispatchDemand::TupleFields(BTreeMap::new())]);

    let trimmed = graph
        .trimmed(one_input(), &|_| LiveEdges::Match, &|_| false)
        .expect("the one test is settled");

    assert_eq!(trimmed.input_demand, [DispatchDemand::Ignore]);
    assert!(trimmed.is_outcome_at_root());
}

#[test]
fn a_pinned_input_is_read_whether_or_not_a_question_survives_to_ask_it() {
    let pinned = [Some(1)];
    let inputs = PlanInputs {
        count: 2,
        pinned: &pinned,
        guard_leaves: &[],
        literal_blind: &|_| false,
    };
    let mut builder = DispatchGraphBuilder::<Ty>::typed(vec![input_subject()], inputs);
    let outcome = builder.add_node(DispatchNode::Outcome {
        outcome: OutcomeId(0),
        evidence: EdgeEvidence::empty(),
    });

    let graph = builder.build(outcome).expect("a lone outcome is a graph");

    assert_eq!(graph.input_demand, [DispatchDemand::Ignore, DispatchDemand::Whole]);
}

/// The non-subject inputs of a plan whose questions read one declared input
/// and neither pins nor guards.
fn one_input() -> PlanInputs<'static, Ty> {
    PlanInputs {
        count: 1,
        pinned: &[],
        guard_leaves: &[],
        literal_blind: &|_| false,
    }
}

/// The one subject a hand-assembled graph's nodes question.
fn input_subject() -> Subject {
    Subject {
        id: SubjectId(0),
        source: SubjectSource::Input { ordinal: 0 },
    }
}

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::dummy(node)
}

fn test_span(start: u32, end: u32) -> crate::source::Span {
    crate::source::Span::new(crate::source::SourceVersion::from_index(0), start, end)
}

fn pattern_row(patterns: Vec<Pattern>, body_id: PatternBodyId) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Body(body_id),
    }
}

fn pattern_row_with_guard_preconditions(
    patterns: Vec<Pattern>,
    body_id: PatternBodyId,
    guard: Expr,
    preconditions: Vec<(PatternSubjectRef, Ty)>,
) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: vec![preconditions],
        guard: Some(sp(guard)),
        target: RowTarget::Body(body_id),
    }
}

fn pattern_plan(source_patterns: SourcePatternRows<Ty>) -> pattern::PatternDispatchPlan<Ty> {
    pattern::pattern_dispatch_from_source(source_patterns).expect("pattern dispatch matrix")
}

fn plan_body_ids(plan: &pattern::PatternDispatchPlan<Ty>) -> Vec<PatternBodyId> {
    let mut ids = plan.outcomes.iter().map(|outcome| outcome.body_id).collect::<Vec<_>>();
    ids.sort();
    ids
}

fn outcome_for_body(
    plan: &pattern::PatternDispatchPlan<Ty>,
    body_id: PatternBodyId,
) -> (&DispatchNode<Ty>, &pattern::PatternDispatchOutcome) {
    let (outcome_index, outcome) = plan
        .outcomes
        .iter()
        .enumerate()
        .find(|(_, outcome)| outcome.body_id == body_id)
        .expect("body outcome exists");
    let node = plan
        .graph
        .nodes
        .iter()
        .find(
            |node| matches!(node, DispatchNode::Outcome { outcome: id, .. } if *id == OutcomeId(outcome_index as u32)),
        )
        .expect("compiled outcome node exists");
    (node, outcome)
}

fn has_region(plan: &pattern::PatternDispatchPlan<Ty>, pred: impl Fn(&Region<Ty>) -> bool) -> bool {
    plan.graph
        .nodes
        .iter()
        .any(|node| matches!(node, DispatchNode::Test { predicate, .. } if pred(&predicate.region)))
}

/// A lambda head is entered with its captures already bound, delivered as the
/// plan's leading inputs, so a pin there reads the input that carries its name.
#[test]
fn a_pin_resolves_to_the_input_that_delivers_its_name() {
    let rows = vec![PatternRow::<Ty> {
        patterns: vec![sp(Pattern::Var(Var::user("x"))), sp(Pattern::Pinned(Var::user("x")))],
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Body(0),
    }];

    let plan = pattern::pattern_dispatch_from_source(SourcePatternRows::entry(2, rows, vec![(Var::user("x"), 0)]))
        .expect("a lambda head may pin what it closed over");

    assert_eq!(plan.pinned.len(), 1);
    assert_eq!(plan.pinned[0].name.name, "x");
    assert_eq!(
        plan.pinned[0].input,
        Some(0),
        "the pin reads the input that delivers the capture"
    );
}

/// Matched inside a live scope, a pin names something no input carries. The
/// plan says so and leaves the name for the lowerer to look up.
#[test]
fn a_lexical_pin_carries_no_input() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(vec![Pattern::Pinned(Var::user("want"))], 0),
            pattern_row(vec![Pattern::Wildcard], 1),
        ],
    ));

    assert_eq!(plan.pinned[0].name.name, "want");
    assert_eq!(
        plan.pinned[0].input, None,
        "a lexical pin is resolved by name, not by ordinal"
    );
}

/// A pin is a name the row does not bind. A guard variable the row's own
/// patterns bind is an ordinary subject read.
#[test]
fn a_guard_variable_its_own_row_binds_is_not_a_pin() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![
            pattern_row_with_guard_preconditions(
                vec![Pattern::Var(Var::user("x"))],
                0,
                Expr::Var(Var::user("x")),
                Vec::new(),
            ),
            pattern_row(vec![Pattern::Wildcard], 1),
        ],
    ));

    assert!(plan.pinned.is_empty(), "the guard reads a name its own head binds");
    assert!(matches!(plan.guards[0], pattern::PatternGuardExpr::Subject(_)));
}

/// A `def` head is entered with nothing bound before it, so every name its
/// patterns reach for is undefined. All of them are reported at once, each at
/// the place that reached for it, the way Elixir reports a head.
#[test]
fn an_entry_pin_no_input_delivers_is_refused_with_every_undefined_name() {
    let pin_span = test_span(10, 12);
    let guard_span = test_span(20, 21);
    let rows = vec![PatternRow::<Ty> {
        patterns: vec![
            Spanned::new(Pattern::Pinned(Var::user("a")), pin_span),
            sp(Pattern::Var(Var::user("y"))),
        ],
        preconditions: Vec::new(),
        guard: Some(Spanned::new(Expr::Var(Var::user("b")), guard_span)),
        target: RowTarget::Body(0),
    }];

    let error = pattern::pattern_dispatch_from_source(SourcePatternRows::entry(2, rows, Vec::new()))
        .expect_err("a def head has nothing bound before its patterns");

    let pattern::PatternDispatchError::SourcePattern(pattern::SourcePatternError::UndefinedPins(pins)) = error else {
        panic!("undefined names in an entry head are refused as undefined pins, got {error:?}")
    };
    assert_eq!(
        pins.iter()
            .map(|pin| (pin.name.name.as_str(), pin.kind, pin.span))
            .collect::<Vec<_>>(),
        vec![
            ("a", pattern::PinnedKind::Pin, pin_span),
            ("b", pattern::PinnedKind::Variable, guard_span),
        ]
    );
}

#[test]
fn pattern_dispatch_matrix_preserves_literal_outcomes_and_default() {
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(vec![Pattern::Int(7)], 0),
            pattern_row(vec![Pattern::Atom("ok".to_string())], 1),
            pattern_row(vec![Pattern::Bool(false)], 2),
            pattern_row(vec![Pattern::Nil], 3),
            pattern_row(vec![Pattern::Binary(b"hi".to_vec())], 4),
            pattern_row(vec![Pattern::Wildcard], 5),
        ],
    );

    let plan = pattern_plan(source_patterns);

    assert_eq!(plan_body_ids(&plan), vec![0, 1, 2, 3, 4, 5]);
    assert!(matches!(
        plan.graph.node(plan.graph.root),
        Some(DispatchNode::Test { .. })
    ));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Int(7)))
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Atom(name))) if name == "ok"
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Bool(false)))
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Nil))
    )));
    // A string literal is the one-segment bitstring of its bytes: a size test,
    // then the bytes `0x6869` as one integer field.
    assert!(has_region(&plan, |region| matches!(region, Region::Bitstring(_))));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Int(0x6869)))
    )));

    let (fallback_node, fallback) = outcome_for_body(&plan, 5);
    assert!(matches!(fallback_node, DispatchNode::Outcome { .. }));
    assert!(fallback.bindings.is_empty());
}

#[test]
fn pattern_dispatch_matrix_preserves_tuple_list_projections_and_leaf_bindings() {
    let cons = Pattern::List(
        vec![sp(Pattern::Var(Var::user("h")))],
        Some(Box::new(sp(Pattern::Var(Var::user("t"))))),
    );
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(
                vec![Pattern::Tuple(vec![
                    sp(Pattern::Atom("ok".to_string())),
                    sp(Pattern::Var(Var::user("x"))),
                ])],
                0,
            ),
            pattern_row(vec![cons], 1),
            pattern_row(vec![Pattern::List(vec![], None)], 2),
            pattern_row(vec![Pattern::Wildcard], 3),
        ],
    );

    let plan = pattern_plan(source_patterns);

    assert!(has_region(&plan, |region| matches!(region, Region::TupleArity(2))));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Atom(name))) if name == "ok"
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::List(ListRegion::Cons)
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::List(ListRegion::Empty)
    )));

    let (_tuple_node, tuple_outcome) = outcome_for_body(&plan, 0);
    let x = tuple_outcome
        .bindings
        .iter()
        .find(|binding| binding.name.name == "x")
        .expect("x binding");
    assert!(matches!(
        plan.graph.subjects[x.source.0 as usize].source,
        SubjectSource::Projection(SubjectProjection {
            kind: ProjectionKind::TupleField(1),
            ..
        })
    ));

    let (_list_node, list_outcome) = outcome_for_body(&plan, 1);
    let h = list_outcome
        .bindings
        .iter()
        .find(|binding| binding.name.name == "h")
        .expect("h binding");
    let t = list_outcome
        .bindings
        .iter()
        .find(|binding| binding.name.name == "t")
        .expect("t binding");
    assert!(matches!(
        plan.graph.subjects[h.source.0 as usize].source,
        SubjectSource::Projection(SubjectProjection {
            kind: ProjectionKind::ListHead,
            ..
        })
    ));
    assert!(matches!(
        plan.graph.subjects[t.source.0 as usize].source,
        SubjectSource::Projection(SubjectProjection {
            kind: ProjectionKind::ListTail,
            ..
        })
    ));
}

#[test]
fn pattern_dispatch_matrix_preserves_map_presence_before_value_tests() {
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Map(vec![(
                sp(Pattern::Atom("id".to_string())),
                sp(Pattern::Nil),
            )])],
            0,
        )],
    );

    let plan = pattern_plan(source_patterns);

    assert_eq!(plan.prepared_keys, vec![GroundValue::Atom("id".to_string())]);
    assert!(has_region(&plan, |region| matches!(region, Region::MapKind)));
    let map_key_match = plan
        .graph
        .nodes
        .iter()
        .find_map(|node| match node {
            DispatchNode::Test {
                predicate:
                    RegionPredicate {
                        region:
                            Region::MapKeyPresent {
                                key: ComparisonValue::Const(GroundValue::Atom(name)),
                            },
                        ..
                    },
                on_match,
                ..
            } if name == "id" => Some(on_match),
            _ => None,
        })
        .expect("map-key-present test");
    assert!(map_key_match.evidence.projections.iter().any(|subject| {
        let SubjectSource::Projection(projection) = plan.subject(*subject) else {
            return false;
        };
        matches!(
            projection.kind,
            ProjectionKind::MapValue {
                key: ComparisonValue::Const(GroundValue::Atom(ref name)),
            } if name == "id"
        )
    }));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Const(GroundValue::Nil))
    )));
}

/// `%{^key => value}` asks the map for whatever the variable holds. The plan
/// carries the pin as the question's key, reads it as an input, and prepares no
/// constant for it.
#[test]
fn a_pinned_map_key_is_looked_up_by_the_pin_and_not_by_a_constant() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(
                vec![Pattern::Map(vec![(
                    sp(Pattern::Pinned(Var::user("key"))),
                    sp(Pattern::Var(Var::user("value"))),
                )])],
                0,
            ),
            pattern_row(vec![Pattern::Wildcard], 1),
        ],
    ));

    assert_eq!(plan.pinned.len(), 1);
    assert_eq!(plan.pinned[0].name.name, "key");
    assert!(plan.prepared_keys.is_empty());
    assert!(has_region(&plan, |region| matches!(region, Region::MapKind)));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::MapKeyPresent {
            key: ComparisonValue::Pinned(PinnedValueId(0))
        }
    )));
}

/// A pinned key and a literal key of one map are separate questions: at run
/// time they may or may not be the same key, so neither answers the other.
#[test]
fn a_pinned_key_and_a_literal_key_are_asked_separately() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(
                vec![Pattern::Map(vec![
                    (sp(Pattern::Pinned(Var::user("key"))), sp(Pattern::Wildcard)),
                    (sp(Pattern::Atom("b".to_string())), sp(Pattern::Wildcard)),
                ])],
                0,
            ),
            pattern_row(vec![Pattern::Wildcard], 1),
        ],
    ));

    assert!(has_region(&plan, |region| matches!(
        region,
        Region::MapKeyPresent {
            key: ComparisonValue::Pinned(_)
        }
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::MapKeyPresent {
            key: ComparisonValue::Const(GroundValue::Atom(name))
        } if name == "b"
    )));
}

/// A map key that is neither written out nor pinned has no value to look up.
#[test]
fn a_map_key_that_is_neither_a_literal_nor_a_pin_is_refused() {
    let refused = pattern::pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Map(vec![(
                sp(Pattern::Var(Var::user("key"))),
                sp(Pattern::Wildcard),
            )])],
            0,
        )],
    ));

    assert!(matches!(
        refused,
        Err(pattern::PatternDispatchError::SourcePattern(
            pattern::SourcePatternError::UnsupportedMapKey
        ))
    ));
}

#[test]
fn pattern_dispatch_matrix_preserves_bitstring_shape_and_dynamic_size_binding() {
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Bitstring(vec![
                BitField {
                    value: sp(Pattern::Var(Var::user("n"))),
                    spec: BitFieldSpec {
                        ty: BitType::Integer,
                        size: Some(PatternBitSize::Literal(8)),
                        endian: Endian::Little,
                        signed: true,
                        unit: Some(1),
                    },
                },
                BitField {
                    value: sp(Pattern::Var(Var::user("payload"))),
                    spec: BitFieldSpec {
                        ty: BitType::Binary,
                        size: Some(PatternBitSize::Var(Spanned::dummy(Var::user("n")))),
                        ..Default::default()
                    },
                },
            ])],
            0,
        )],
    );

    let plan = pattern_plan(source_patterns);
    let fields = bitstring_fields(&plan);

    assert_eq!(plan.bitstring_extraction(fields[0]).spec.kind, BitType::Integer);
    assert_eq!(
        plan.bitstring_extraction(fields[0]).spec.size,
        Some(BitstringFieldSize::Literal(8))
    );
    assert_eq!(plan.bitstring_extraction(fields[0]).spec.endian, Endian::Little);
    assert!(plan.bitstring_extraction(fields[0]).spec.signed);
    assert_eq!(plan.bitstring_extraction(fields[0]).spec.unit, Some(1));
    let Some(BitstringFieldSize::Binding(size_subject)) = plan.bitstring_extraction(fields[1]).spec.size else {
        panic!("expected dynamic size binding");
    };

    let (_node, outcome) = outcome_for_body(&plan, 0);
    let n = outcome
        .bindings
        .iter()
        .find(|binding| binding.name.name == "n")
        .expect("n binding");
    assert_eq!(size_subject, n.source);
    assert!(matches!(
        plan.graph.subjects[n.source.0 as usize].source,
        SubjectSource::Projection(SubjectProjection {
            kind: ProjectionKind::BitstringField(BitstringExtraction { previous: None, .. }),
            ..
        })
    ));
    assert!(outcome.bindings.iter().any(|binding| binding.name.name == "payload"));
}

/// A bitstring field is asked only by a question that reads its value: a later
/// field's size reads `n`, a literal comparison reads the tag, and nothing
/// reads the payload, so a decision never has to build it.
#[test]
fn a_bitstring_field_is_asked_only_when_a_question_reads_its_value() {
    let field = |value: Pattern, ty: BitType, size: Option<PatternBitSize>| BitField {
        value: sp(value),
        spec: BitFieldSpec {
            ty,
            size,
            ..Default::default()
        },
    };
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Bitstring(vec![
                field(Pattern::Int(1), BitType::Integer, None),
                field(Pattern::Var(Var::user("n")), BitType::Integer, None),
                field(
                    Pattern::Var(Var::user("payload")),
                    BitType::Binary,
                    Some(PatternBitSize::Var(Spanned::dummy(Var::user("n")))),
                ),
            ])],
            0,
        )],
    ));
    let fields = bitstring_fields(&plan);

    assert!(plan.graph.asks(fields[0]), "the literal comparison reads the tag");
    assert!(plan.graph.asks(fields[1]), "the size of the payload reads n");
    assert!(!plan.graph.asks(fields[2]), "no question reads the payload");
}

#[test]
fn pattern_dispatch_plan_carries_executable_payloads_directly() {
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(
                vec![Pattern::Bitstring(vec![
                    BitField {
                        value: sp(Pattern::Var(Var::user("n"))),
                        spec: BitFieldSpec {
                            ty: BitType::Integer,
                            size: Some(PatternBitSize::Literal(8)),
                            ..Default::default()
                        },
                    },
                    BitField {
                        value: sp(Pattern::Var(Var::user("payload"))),
                        spec: BitFieldSpec {
                            ty: BitType::Binary,
                            size: Some(PatternBitSize::Var(Spanned::dummy(Var::user("n")))),
                            ..Default::default()
                        },
                    },
                ])],
                0,
            ),
            pattern_row(
                vec![Pattern::Map(vec![(
                    sp(Pattern::Atom("id".to_string())),
                    sp(Pattern::Nil),
                )])],
                1,
            ),
            pattern_row_with_guard_preconditions(
                vec![Pattern::Pinned(Var::user("want"))],
                2,
                Expr::Var(Var::user("flag")),
                Vec::new(),
            ),
        ],
    );
    let plan = pattern_plan(source_patterns);

    assert_eq!(plan.prepared_keys, vec![GroundValue::Atom("id".to_string())]);
    assert_eq!(plan.pinned[0].name.name, "want");
    assert_eq!(plan_body_ids(&plan), vec![0, 1, 2]);
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::MapKeyPresent {
            key: ComparisonValue::Const(GroundValue::Atom(name)),
        } if name == "id"
    )));
    assert!(has_region(&plan, |region| matches!(
        region,
        Region::Equal(ComparisonValue::Pinned(PinnedValueId(0)))
    )));
    assert!(has_region(&plan, |region| matches!(region, Region::Guard(_))));
    let fields = bitstring_fields(&plan);
    assert_eq!(fields.len(), 2);
    assert_eq!(
        plan.bitstring_extraction(fields[0]).spec.size,
        Some(BitstringFieldSize::Literal(8))
    );
    let direct_names = plan
        .outcomes
        .iter()
        .flat_map(|outcome| &outcome.bindings)
        .map(|binding| binding.name.clone())
        .collect::<Vec<_>>();
    assert!(direct_names.contains(&Var::user("n")));
    assert!(direct_names.contains(&Var::user("payload")));
    assert!(matches!(
        plan.bitstring_extraction(fields[1]).spec.size,
        Some(BitstringFieldSize::Binding(_))
    ));
}

#[test]
fn pattern_dispatch_matrix_preserves_pins_guards_and_preconditions_as_questions() {
    let mut types = Types::new();
    let int = types.int();
    let source_patterns = SourcePatternRows::lexical(
        1,
        vec![
            pattern_row_with_guard_preconditions(
                vec![Pattern::Pinned(Var::user("want"))],
                0,
                Expr::Var(Var::user("flag")),
                vec![(PatternSubjectRef::Input(0), int)],
            ),
            pattern_row(vec![Pattern::Wildcard], 1),
        ],
    );

    let plan = pattern_plan(source_patterns);

    assert_eq!(plan.pinned[0].name.name, "want");
    assert_eq!(
        plan.guards.as_ref(),
        &[pattern::PatternGuardExpr::Pinned(PinnedValueId(1))]
    );
    assert!(has_region(&plan, |region| {
        matches!(region, Region::Equal(ComparisonValue::Pinned(PinnedValueId(0))))
    }));
    assert!(has_region(&plan, |region| *region == Region::Type(int)));
    assert!(has_region(&plan, |region| *region == Region::Guard(GuardId(0))));
}

#[test]
fn receive_policy_is_not_encoded_in_pattern_dispatch_matrix() {
    let source_patterns = SourcePatternRows::lexical(1, vec![pattern_row(vec![Pattern::Wildcard], 0)]);

    let plan = pattern_plan(source_patterns);

    assert_eq!(plan.outcomes.len(), 1);
    assert_eq!(plan.outcomes[0].body_id, 0);
    assert!(plan.guards.is_empty());
    assert!(matches!(
        plan.graph.node(plan.graph.root),
        Some(DispatchNode::Outcome { .. })
    ));
}

/// What a plan reads of its inputs is recorded while its graph is built, one
/// slot per declared input. These tests state what each kind of question
/// charges.
fn input_demand(plan: &pattern::PatternDispatchPlan<Ty>) -> Vec<DispatchDemand> {
    plan.input_demand().to_vec()
}

#[test]
fn a_literal_head_demands_the_input_it_compares_and_nothing_else() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        2,
        vec![
            pattern_row(vec![Pattern::Int(0), Pattern::Var(Var::user("acc"))], 0),
            pattern_row(vec![Pattern::Var(Var::user("n")), Pattern::Var(Var::user("acc"))], 1),
        ],
    ));

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::Class, DispatchDemand::Ignore],
        "the counter is compared, and an integer comparison cannot tell its literal apart; the accumulator is only bound"
    );
}

#[test]
fn a_guard_demands_what_it_reads_not_the_subject_that_carries_it() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        3,
        vec![pattern_row_with_guard_preconditions(
            vec![Pattern::Wildcard, Pattern::Wildcard, Pattern::Var(Var::user("value"))],
            0,
            Expr::Var(Var::user("value")),
            Vec::new(),
        )],
    ));

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::Ignore, DispatchDemand::Ignore, DispatchDemand::Whole],
        "a guard question rides input zero, but reads only the value it names"
    );
}

#[test]
fn a_pinned_head_demands_the_input_that_delivers_the_pin() {
    let plan = pattern::pattern_dispatch_from_source(SourcePatternRows::entry(
        2,
        vec![PatternRow::<Ty> {
            patterns: vec![sp(Pattern::Wildcard), sp(Pattern::Pinned(Var::user("x")))],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(0),
        }],
        vec![(Var::user("x"), 0)],
    ))
    .expect("a lambda head may pin what it closed over");

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::Whole, DispatchDemand::Whole],
        "the comparison reads the pinned capture as well as the value compared to it"
    );
}

#[test]
fn a_bitstring_head_demands_the_input_that_delivers_a_pinned_size() {
    let plan = pattern::pattern_dispatch_from_source(SourcePatternRows::entry(
        2,
        vec![PatternRow::<Ty> {
            patterns: vec![
                sp(Pattern::Wildcard),
                sp(Pattern::Bitstring(vec![BitField {
                    value: sp(Pattern::Var(Var::user("payload"))),
                    spec: BitFieldSpec {
                        ty: BitType::Binary,
                        size: Some(PatternBitSize::Var(Spanned::dummy(Var::user("n")))),
                        ..Default::default()
                    },
                }])),
            ],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(0),
        }],
        vec![(Var::user("n"), 0)],
    ))
    .expect("a size bound before the pattern arrives as a pin");

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::Whole, DispatchDemand::Whole],
        "reading the field needs the size the capture delivers"
    );
}

#[test]
fn a_head_after_a_catch_all_demands_nothing() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![
            pattern_row(vec![Pattern::Wildcard], 0),
            pattern_row(vec![Pattern::Int(0)], 1),
        ],
    ));

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::Ignore],
        "the catch-all decides every value, so the comparison below it is never asked"
    );
}

/// A demand travels back to the input through every projection between them,
/// and the order it nests in is the order the projections descend. The head
/// `{[{a} | _]}` asks its innermost arity of a subject two steps down: field 0
/// of the input, then the head of the list that field holds. So the input
/// records a TUPLE whose field 0 is a LIST whose head is a tuple -- the
/// opposite nesting would say the input is a list, which it is not.
#[test]
fn a_nested_projection_nests_the_demand_in_the_order_the_projections_descend() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Tuple(vec![sp(Pattern::List(
                vec![sp(Pattern::Tuple(vec![sp(Pattern::Var(Var::user("a")))]))],
                Some(Box::new(sp(Pattern::Wildcard))),
            ))])],
            0,
        )],
    ));

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::TupleFields(BTreeMap::from([(
            0,
            DispatchDemand::ListShape(Box::new(DispatchDemand::TupleFields(BTreeMap::new()))),
        )]))],
        "the input is a tuple whose field 0 is a list whose head is a tuple"
    );
}

#[test]
fn a_tuple_head_demands_the_shape_it_takes_apart() {
    let plan = pattern_plan(SourcePatternRows::lexical(
        1,
        vec![pattern_row(
            vec![Pattern::Tuple(vec![
                sp(Pattern::Var(Var::user("a"))),
                sp(Pattern::Var(Var::user("b"))),
            ])],
            0,
        )],
    ));

    assert_eq!(
        input_demand(&plan),
        vec![DispatchDemand::TupleFields(BTreeMap::new())],
        "the arity is the question; the fields are projected, not asked about"
    );
}

/// A question that cannot tell one literal from another reads its value at
/// `Class`; a question that can, or that reads more than a literal, needs the
/// value itself.
#[test]
fn a_question_that_cannot_tell_literals_apart_reads_its_value_at_class() {
    let mut types = Types::new();
    let int = types.int();
    let atom = types.atom_lit("a");
    let blind = |ty: &Ty| *ty == int;
    let demand = |region: Region<Ty>| demand_for_region(&region, &blind);

    let cases = [
        (
            "a type test on a type with no literal",
            Region::Type(int),
            DispatchDemand::Class,
        ),
        ("a type test on an atom", Region::Type(atom), DispatchDemand::Whole),
        (
            "equality against an atom",
            Region::Equal(ComparisonValue::Const(GroundValue::Atom("a".into()))),
            DispatchDemand::Whole,
        ),
        (
            "equality against nil",
            Region::Equal(ComparisonValue::Const(GroundValue::Nil)),
            DispatchDemand::Whole,
        ),
        (
            "equality against a boolean",
            Region::Equal(ComparisonValue::Const(GroundValue::Bool(true))),
            DispatchDemand::Whole,
        ),
        (
            "equality against an integer",
            Region::Equal(ComparisonValue::Const(GroundValue::Int(0))),
            DispatchDemand::Class,
        ),
        (
            "equality against a binary",
            Region::Equal(ComparisonValue::Const(GroundValue::Binary(vec![1]))),
            DispatchDemand::Class,
        ),
        (
            "a list shape question",
            Region::List(ListRegion::Cons),
            DispatchDemand::ListShape(Box::new(DispatchDemand::Ignore)),
        ),
        (
            "a tuple arity question",
            Region::TupleArity(2),
            DispatchDemand::TupleFields(BTreeMap::new()),
        ),
    ];
    for (what, region, expected) in cases {
        assert_eq!(demand(region), expected, "{what}");
    }
}

/// The fields the plan's bitstring questions ask, in the order the pattern
/// spells them: a bitstring pattern is one question per field.
fn bitstring_fields(plan: &super::pattern::PatternDispatchPlan<Ty>) -> Vec<SubjectId> {
    let mut fields: Vec<SubjectId> = plan
        .graph
        .nodes
        .iter()
        .filter_map(|node| match node {
            DispatchNode::Test {
                predicate:
                    RegionPredicate {
                        region: Region::Bitstring(shape),
                        ..
                    },
                ..
            } => Some(shape.fields.iter().copied()),
            _ => None,
        })
        .flatten()
        .collect();
    fields.sort();
    fields.dedup();
    fields
}
