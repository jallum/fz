use std::rc::Rc;

use crate::ast::{Pattern, Spanned};
use crate::dispatch_matrix::pattern::{
    LastResort, PatternBodyId, PatternDispatchError, PatternDispatchPlan, PatternRow, PatternSubjectRef, RowTarget,
    SourcePatternRows, pattern_dispatch_from_source,
};
use crate::runtime_type_predicate::RuntimeTypePredicate;
use crate::source::Span;

use super::body::CallSiteId;
use super::call_arms::separating_order;
use super::semantic::{CallableFlowEdge, SettledCallSite, SettledTarget};
use super::types::{Ty, Types};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallSiteDispatch {
    pub(crate) plan: Rc<PatternDispatchPlan<Ty>>,
    pub(crate) targets: Vec<SettledTarget>,
}

/// Where one callsite's calls go.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallDestinations {
    pub(crate) callsite: CallSiteId,
    pub(crate) route: CallRoute,
}

/// What a callsite's settled targets amount to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CallRoute {
    /// The callsite named no target it could reach.
    None,
    /// One destination: an ordinary direct call, never a one-armed dispatch.
    Direct(SettledTarget),
    /// Several, which a dispatch tells apart.
    Dispatch(Box<CallSiteDispatch>),
}

pub(crate) fn call_destinations(
    types: &mut Types,
    callsite: CallSiteId,
    summary: &SettledCallSite,
) -> Result<CallDestinations, PatternDispatchError> {
    let route = call_route(types, summary)?;
    Ok(CallDestinations { callsite, route })
}

/// The route of a call to a named function or module. A call through a
/// callable value has none: the value it calls says which body runs.
pub(crate) fn call_route(types: &mut Types, summary: &SettledCallSite) -> Result<CallRoute, PatternDispatchError> {
    if !summary.is_decision() {
        return Ok(match summary.targets.first() {
            Some(target) => CallRoute::Direct(target.clone()),
            None => CallRoute::None,
        });
    }
    let surfaces = summary.targets.iter().map(target_surface).collect::<Vec<_>>();
    let order = separating_order(types, &slices(&surfaces));
    let plan = dispatch_plan(
        types,
        summary.arity(),
        &in_order(&surfaces, &order),
        summary.last_resort.as_ref(),
    )?;
    Ok(CallRoute::Dispatch(Box::new(CallSiteDispatch {
        plan: Rc::new(plan),
        targets: in_order(&summary.targets, &order),
    })))
}

/// What a target is chosen by: the module value, when the call is made on one,
/// and then its inputs.
fn target_surface(target: &SettledTarget) -> Vec<Ty> {
    target.selector.iter().chain(&target.surface_inputs).copied().collect()
}

/// The order a construction wrapper tests its members in, and the plan that
/// tests them: `None` where there is one member and so nothing to choose.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ConstructionSelection {
    pub(crate) members: Vec<usize>,
    pub(crate) plan: Option<Rc<PatternDispatchPlan<Ty>>>,
}

/// How a callable called through its value picks among the bodies it enters.
/// Selection row `i` is member `i`.
pub(crate) fn construction_member_selection(
    types: &mut Types,
    edges: &[CallableFlowEdge],
) -> Result<ConstructionSelection, PatternDispatchError> {
    let surfaces = edges.iter().map(|edge| edge.surface.inputs.clone()).collect::<Vec<_>>();
    let members = separating_order(types, &slices(&surfaces));
    let plan = match surfaces.as_slice() {
        [] | [_] => None,
        [first, ..] => Some(Rc::new(dispatch_plan(
            types,
            first.len(),
            &in_order(&surfaces, &members),
            None,
        )?)),
    };
    Ok(ConstructionSelection { members, plan })
}

fn slices(surfaces: &[Vec<Ty>]) -> Vec<&[Ty]> {
    surfaces.iter().map(Vec::as_slice).collect()
}

fn in_order<T: Clone>(items: &[T], order: &[usize]) -> Vec<T> {
    order.iter().map(|index| items[*index].clone()).collect()
}

/// The plan that tests `surfaces` in the order they are given: row `i` selects
/// surface `i`. A call that can miss tests its receiver, whether or not its
/// arms ask anything of it.
fn dispatch_plan(
    types: &mut Types,
    arity: usize,
    surfaces: &[Vec<Ty>],
    last_resort: Option<&LastResort>,
) -> Result<PatternDispatchPlan<Ty>, PatternDispatchError> {
    let observable = surfaces
        .iter()
        .map(|inputs| {
            inputs
                .iter()
                .map(|input| types.runtime_type_test_envelope(*input))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let questions = observable
        .iter()
        .map(|inputs| inputs.iter().map(|input| types.runtime_type_predicate(input)).collect())
        .collect::<Vec<Vec<_>>>();
    let mut columns = dispatch_columns(arity, &observable, &questions);
    if last_resort.is_some() && !columns.contains(&0) {
        columns.insert(0, 0);
    }
    let rows = observable
        .iter()
        .enumerate()
        .map(|(index, inputs)| dispatch_row(inputs, arity, &columns, index as PatternBodyId))
        .collect::<Vec<_>>();
    let mut source = SourcePatternRows::lexical(arity, rows);
    if let Some(last_resort) = last_resort {
        source = source.raising(last_resort.clone());
    }
    pattern_dispatch_from_source(source)
}

/// The inputs the plan asks about, in the order it asks them.
///
/// It asks only the inputs the arms do not all carry one type at: any other
/// admits the same values to every arm. An input that keeps some pair of arms
/// apart comes before one whose tests only overlap, so a value bound for a
/// later arm is turned away at the first question of each arm ahead of it. The
/// order of a row's questions decides how many a value answers and never where
/// it goes.
fn dispatch_columns(arity: usize, observable: &[Vec<Ty>], questions: &[Vec<RuntimeTypePredicate>]) -> Vec<usize> {
    let Some(first) = observable.first() else {
        return Vec::new();
    };
    let (separating, overlapping): (Vec<usize>, Vec<usize>) = (0..arity)
        .filter(|input| observable.iter().skip(1).any(|inputs| inputs[*input] != first[*input]))
        .partition(|input| separates_some_pair(questions, *input));
    separating.into_iter().chain(overlapping).collect()
}

/// Whether the test at this input keeps some pair of arms apart.
fn separates_some_pair(questions: &[Vec<RuntimeTypePredicate>], input: usize) -> bool {
    questions.iter().enumerate().any(|(rank, early)| {
        questions[rank + 1..]
            .iter()
            .any(|late| early[input] != late[input] && !early[input].overlaps(&late[input]))
    })
}

fn dispatch_row(observable_inputs: &[Ty], arity: usize, columns: &[usize], body_id: PatternBodyId) -> PatternRow<Ty> {
    let mut patterns = Vec::with_capacity(arity);
    patterns.resize_with(arity, || Spanned::new(Pattern::Wildcard, Span::DUMMY));
    PatternRow {
        patterns,
        preconditions: vec![
            columns
                .iter()
                .map(|input| (PatternSubjectRef::Input(*input as u32), observable_inputs[*input]))
                .collect(),
        ],
        guard: None,
        target: RowTarget::Body(body_id),
    }
}

#[cfg(test)]
#[path = "callsite_dispatch_test.rs"]
mod callsite_dispatch_test;
