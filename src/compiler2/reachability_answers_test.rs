use super::*;
use crate::ast::{Pattern, Spanned};
use crate::compiler2::World;
use crate::compiler2::identity::ModuleId;
use crate::dispatch_matrix::pattern::{PatternRow, SourcePatternRows, pattern_dispatch_from_source};

fn atom_plan() -> Rc<PatternDispatchPlan<Ty>> {
    let row = PatternRow {
        patterns: vec![Spanned::dummy(Pattern::Wildcard)],
        preconditions: Vec::new(),
        guard: None,
        body_id: 0,
    };
    Rc::new(pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row])).unwrap())
}

fn owners() -> (FunctionId, FunctionId) {
    let mut world = World::new();
    (
        world.reference_function(ModuleId::GLOBAL, "first", 0),
        world.reference_function(ModuleId::GLOBAL, "second", 0),
    )
}

#[test]
fn asking_the_same_question_twice_computes_it_once() {
    let mut types = Types::new();
    let (owner, _) = owners();
    let plan = atom_plan();
    let input = types.atom_lit("a");
    let mut answers = ReachabilityAnswers::default();
    let first = answers.ask(&mut types, owner, &plan, &[input], &[], &RowSupport::default());
    let second = answers.ask(&mut types, owner, &plan, &[input], &[], &RowSupport::default());
    assert!(Rc::ptr_eq(&first, &second), "a repeat returns the remembered answer");
    assert_eq!(
        answers.take_tally(),
        ReachabilityTally {
            asks: 2,
            repeats: 1,
            live: 1
        }
    );
}

#[test]
fn a_plan_is_named_by_identity_and_every_answer_equals_a_fresh_computation() {
    let mut types = Types::new();
    let (owner, _) = owners();
    let left = atom_plan();
    let right = atom_plan();
    assert_eq!(*left, *right, "the two plans have equal contents");
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let mut answers = ReachabilityAnswers::default();
    let mut live = 0;
    for plan in [&left, &right, &left, &right] {
        for input in [a, b] {
            let remembered = answers.ask(&mut types, owner, plan, &[input], &[], &RowSupport::default());
            let fresh = calculate_supported_dispatch(&mut types, plan, &[input], &[], &RowSupport::default());
            assert_eq!(*remembered, fresh);
        }
        live = answers.take_tally().live;
    }
    assert_eq!(live, 4, "two plans of equal contents and two inputs are four questions");
}

#[test]
fn forgetting_an_owner_drops_only_its_answers() {
    let mut types = Types::new();
    let (first, second) = owners();
    let plan = atom_plan();
    let input = types.atom_lit("a");
    let mut answers = ReachabilityAnswers::default();
    for function in [first, second] {
        answers.ask(&mut types, function, &plan, &[input], &[], &RowSupport::default());
    }
    answers.forget(first);
    assert_eq!(answers.take_tally().live, 1);
    answers.ask(&mut types, first, &plan, &[input], &[], &RowSupport::default());
    assert_eq!(
        answers.take_tally().repeats,
        0,
        "a forgotten question is computed again"
    );
}
