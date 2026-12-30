use crate::fast_hash::HashSet;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::BitType;
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{
    BitstringShape, ComparisonValue, DispatchNode, GraphNodeId, ListRegion, LiveEdges, OutcomeId, PinnedValueId,
    ProjectionKind, ProofSense, Region, RegionPredicate, SubjectId, SubjectSource,
};
use crate::ground_value::{DispatchShape, GroundValue};

use super::semantic::ActivationInputRow;
use super::types::{KeyAt, MapKey, Ty, Types};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DispatchReachability {
    pub(crate) outcomes: Vec<OutcomeId>,
    pub(crate) outcome_inputs: Vec<(OutcomeId, Vec<Ty>)>,
    pub(crate) fail_reachable: bool,
    pub(crate) tests: BTreeMap<GraphNodeId, TestEdges>,
    #[cfg(test)]
    pub(crate) visited_states: usize,
    #[cfg(test)]
    pub(crate) max_root_slots: usize,
}

/// Tested coordinates where offers differ. A path through a joined row needs
/// a single original offer intersecting all of its refined coordinates.
#[derive(Default)]
pub(crate) struct RowSupport {
    slots: Vec<usize>,
    offers: Vec<Vec<Ty>>,
}

impl RowSupport {
    pub(crate) fn from_members(
        types: &mut Types,
        plan: &PatternDispatchPlan<Ty>,
        members: &[ActivationInputRow],
    ) -> Self {
        let Some((first, rest)) = members.split_first() else {
            return Self::default();
        };
        let slots: Vec<_> = (0..plan.input_count.min(first.columns().len()))
            .filter(|&slot| {
                plan.required_input(slot) && rest.iter().any(|row| row.columns()[slot] != first.columns()[slot])
            })
            .collect();
        // Joining a single varying coordinate is exactly its union.
        if slots.len() < 2 {
            return Self::default();
        }
        let offers = members
            .iter()
            .map(|row| {
                slots
                    .iter()
                    .map(|&slot| types.runtime_envelope(row.columns()[slot]))
                    .collect()
            })
            .collect();
        Self { slots, offers }
    }

    fn admits(&self, types: &mut Types, roots: &[Ty]) -> bool {
        self.offers.is_empty()
            || self.offers.iter().any(|row| {
                self.slots
                    .iter()
                    .zip(row)
                    .all(|(&slot, ty)| !types.is_disjoint(&roots[slot], ty))
            })
    }
}

pub(crate) fn calculate_dispatch_reachability(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
    scope_pins: &[Option<Ty>],
) -> DispatchReachability {
    calculate_supported_dispatch(types, plan, inputs, scope_pins, &RowSupport::default())
}

pub(crate) fn calculate_supported_dispatch(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
    scope_pins: &[Option<Ty>],
    support: &RowSupport,
) -> DispatchReachability {
    let any = types.any();
    // The runtime envelope answers "what could this be at runtime", which is
    // `any` for a type variable -- right for deciding reachability, since no
    // runtime test can test a variable. But these same roots are refined into
    // `outcome_inputs`, which TYPES each clause's parameters, and there a
    // variable means not-yet-known rather than "anything". Envelope only the
    // slots some test actually looks at: a slot no test names cannot change
    // any outcome, so passing it through unchanged keeps the fixpoint's
    // pending bindings intact (fz-f98.14.11).
    let roots = (0..plan.input_count)
        .map(|ordinal| {
            let input = inputs.get(ordinal).copied().unwrap_or(any);
            if plan.required_input(ordinal) {
                types.runtime_envelope(input)
            } else {
                input
            }
        })
        .collect::<Vec<_>>();
    let mut calculator = ReachabilityCalculator {
        support,
        types,
        plan,
        scope_pins,
        visited: HashSet::default(),
        outcomes: BTreeSet::new(),
        outcome_inputs: BTreeSet::new(),
        fail_reachable: false,
        tests: BTreeMap::new(),
        #[cfg(test)]
        max_root_slots: 0,
    };
    let list_shapes = vec![None; plan.graph.subjects.len()];
    calculator.visit(plan.graph.root, Cow::Owned(ReachabilityState { roots, list_shapes }));
    DispatchReachability {
        outcomes: calculator.outcomes.into_iter().collect(),
        outcome_inputs: calculator.outcome_inputs.into_iter().collect(),
        fail_reachable: calculator.fail_reachable,
        tests: calculator.tests,
        #[cfg(test)]
        visited_states: calculator.visited.len(),
        #[cfg(test)]
        max_root_slots: calculator.max_root_slots,
    }
}

/// Which edges of one test some visit could take.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct TestEdges {
    pub(crate) on_match: bool,
    pub(crate) on_miss: bool,
    /// Some visit of a bitstring test with a `binary` rest proved the rest ends
    /// on a byte boundary.
    rest_whole: bool,
    /// Some visit of that test could not prove it.
    rest_unproven: bool,
}

impl TestEdges {
    /// The test's `binary` rest is whole bytes in every visit that reached it.
    fn rest_is_whole(self) -> bool {
        self.rest_whole && !self.rest_unproven
    }

    /// A test no visit decided, or whose subject no visit could carry, says
    /// nothing about its edges, so both stay.
    fn live(self) -> LiveEdges {
        match (self.on_match, self.on_miss) {
            (true, false) => LiveEdges::Match,
            (false, true) => LiveEdges::Miss,
            _ => LiveEdges::Both,
        }
    }
}

/// The edges every visit of one dispatch plan could take in one activation.
///
/// An activation reaches a plan once per scope and per input row, each with
/// its own types, so what the activation can do is the union of what its
/// visits can. The plan this leaves is [`ReachedEdges::trimmed`].
#[derive(Debug, Clone)]
pub(crate) struct ReachedEdges {
    plan: Rc<PatternDispatchPlan<Ty>>,
    tests: BTreeMap<GraphNodeId, TestEdges>,
}

impl ReachedEdges {
    pub(crate) fn of(plan: Rc<PatternDispatchPlan<Ty>>) -> Self {
        Self {
            plan,
            tests: BTreeMap::new(),
        }
    }

    pub(crate) fn shared(&self) -> &Rc<PatternDispatchPlan<Ty>> {
        &self.plan
    }

    pub(crate) fn absorb(&mut self, reachability: &DispatchReachability) {
        for (node, edges) in &reachability.tests {
            let known = self.tests.entry(*node).or_default();
            known.on_match |= edges.on_match;
            known.on_miss |= edges.on_miss;
            known.rest_whole |= edges.rest_whole;
            known.rest_unproven |= edges.rest_unproven;
        }
    }

    /// The plan this activation's types leave: a test only one of whose edges
    /// is ever taken is its live child, and an arm or a fail nothing reaches is
    /// gone. A plan nothing narrows is the very `Rc` it started as.
    pub(crate) fn trimmed(&self, types: &Types) -> Rc<PatternDispatchPlan<Ty>> {
        let live = |node| self.tests.get(&node).copied().unwrap_or_default().live();
        let rest_whole = |node| self.tests.get(&node).copied().unwrap_or_default().rest_is_whole();
        match self.plan.trimmed(&live, &rest_whole, &|ty| types.is_literal_blind(ty)) {
            Some(trimmed) => Rc::new(trimmed),
            None => self.plan.clone(),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct ReachabilityState {
    roots: Vec<Ty>,
    list_shapes: Vec<Option<ListRegion>>,
}

struct ReachabilityCalculator<'a> {
    support: &'a RowSupport,
    types: &'a mut Types,
    plan: &'a PatternDispatchPlan<Ty>,
    scope_pins: &'a [Option<Ty>],
    visited: HashSet<(GraphNodeId, ReachabilityState)>,
    outcomes: BTreeSet<OutcomeId>,
    outcome_inputs: BTreeSet<(OutcomeId, Vec<Ty>)>,
    fail_reachable: bool,
    tests: BTreeMap<GraphNodeId, TestEdges>,
    #[cfg(test)]
    max_root_slots: usize,
}

impl ReachabilityCalculator<'_> {
    fn visit(&mut self, node_id: GraphNodeId, state: Cow<'_, ReachabilityState>) {
        #[cfg(test)]
        {
            self.max_root_slots = self.max_root_slots.max(state.roots.len());
        }
        if !self.visited.insert((node_id, state.as_ref().clone())) {
            return;
        }
        let Some(node) = self.plan.graph.node(node_id) else {
            return;
        };
        match node {
            DispatchNode::Fail => self.fail_reachable = true,
            DispatchNode::Outcome { outcome, .. } => {
                self.outcomes.insert(*outcome);
                self.record_bindings(*outcome, state.into_owned().roots);
            }
            DispatchNode::Test {
                predicate,
                on_match,
                on_miss,
            } => {
                self.record_rest_proof(node_id, predicate, &state);
                let matched = self.apply_proofs(&state, &on_match.evidence.proofs);
                let missed = self.apply_proofs(&state, &on_miss.evidence.proofs);
                let edges = self.tests.entry(node_id).or_default();
                edges.on_match |= matched.is_some();
                edges.on_miss |= missed.is_some();
                if let Some(next) = matched {
                    self.visit(on_match.target, next);
                }
                if let Some(next) = missed {
                    self.visit(on_miss.target, next);
                }
            }
        }
    }

    /// Give sibling bindings the same constructor alternative to project.
    /// Splitting after the decision leaves its reachable edges unchanged.
    fn record_bindings(&mut self, outcome: OutcomeId, roots: Vec<Ty>) {
        let bindings = &self
            .plan
            .outcome(outcome)
            .expect("a reachable outcome has bindings")
            .bindings;
        if bindings.len() < 2 {
            self.outcome_inputs.insert((outcome, roots));
            return;
        }
        let mut rows = vec![roots];
        for (parent, bindings) in binding_groups(self.plan, bindings.iter().map(|binding| binding.source)) {
            if bindings.first().map(|pair| pair.0) == bindings.last().map(|pair| pair.0) {
                continue;
            }
            let ordinal = subject_input(self.plan, parent).expect("binding group starts from an input");
            rows = rows
                .into_iter()
                .flat_map(|row| self.split_bindings(row, ordinal, parent, &bindings))
                .collect();
        }
        self.outcome_inputs.extend(rows.into_iter().map(|row| (outcome, row)));
    }

    fn split_bindings(
        &mut self,
        roots: Vec<Ty>,
        ordinal: usize,
        parent: SubjectId,
        bindings: &BTreeSet<(SubjectId, SubjectId)>,
    ) -> Vec<Vec<Ty>> {
        let subject = project_subject(self.types, self.plan, &roots, self.scope_pins, parent);
        if self.types.has_list_shape(&subject)
            && (!self.types.has_finite_spine(subject) || self.types.has_single_spine(subject))
        {
            return vec![roots];
        }
        let alternatives = self.types.projection_alternatives(subject);
        if alternatives.len() < 2 {
            return vec![roots];
        }
        let alternatives = if matches!(self.plan.subject(parent), SubjectSource::Input { .. }) {
            alternatives
        } else {
            let lifted = alternatives
                .into_iter()
                .map(|alternative| {
                    let (_, constraint) = lift_projection_constraint(
                        self.types,
                        self.plan,
                        &roots,
                        self.scope_pins,
                        parent,
                        alternative,
                        ProjectionLift::Binding,
                    )?;
                    Some(self.types.intersect(roots[ordinal], constraint))
                })
                .collect::<Option<Vec<_>>>();
            let Some(lifted) = lifted else { return vec![roots] };
            lifted.into_iter().filter(|ty| !self.types.is_empty(ty)).collect()
        };
        if alternatives.len() < 2 || !self.two_bindings_vary(&roots, ordinal, &alternatives, bindings.iter().copied()) {
            return vec![roots];
        }
        alternatives
            .into_iter()
            .map(|alternative| {
                let mut row = roots.clone();
                row[ordinal] = alternative;
                row
            })
            .collect()
    }

    /// To warrant extra rows, choices must change two distinct binding paths.
    fn two_bindings_vary(
        &mut self,
        roots: &[Ty],
        ordinal: usize,
        alternatives: &[Ty],
        bindings: impl IntoIterator<Item = (SubjectId, SubjectId)>,
    ) -> bool {
        let mut probe = roots.to_vec();
        let mut varying_field = None;
        for (field, binding) in bindings {
            if varying_field == Some(field) {
                continue;
            }
            probe[ordinal] = alternatives[0];
            let first = project_subject(self.types, self.plan, &probe, self.scope_pins, binding);
            let varies = alternatives[1..].iter().any(|&alternative| {
                probe[ordinal] = alternative;
                project_subject(self.types, self.plan, &probe, self.scope_pins, binding) != first
            });
            if varies {
                if varying_field.is_some() {
                    return true;
                }
                varying_field = Some(field);
            }
        }
        false
    }

    /// A bitstring test whose last field is an unsized `binary` rest records
    /// whether this visit proves the rest whole bytes: the subject is a binary
    /// and every field before the rest spans whole bytes.
    fn record_rest_proof(&mut self, node: GraphNodeId, predicate: &RegionPredicate<Ty>, state: &ReachabilityState) {
        let Region::Bitstring(shape) = &predicate.region else {
            return;
        };
        let Some(last) = shape.fields.last() else {
            return;
        };
        let rest = &self.plan.bitstring_extraction(*last).spec;
        if rest.kind != BitType::Binary || rest.size.is_some() {
            return;
        }
        let prefix_whole = self.fields_before_span_whole_bytes(*last);
        let binary = self.types.str_t();
        let subject = project_subject(self.types, self.plan, &state.roots, self.scope_pins, predicate.subject);
        let proven = prefix_whole && self.types.is_subtype(&subject, &binary);
        let edges = self.tests.entry(node).or_default();
        edges.rest_whole |= proven;
        edges.rest_unproven |= !proven;
    }

    /// Whether every field of the bitstring that precedes `field` spans whole
    /// bytes. The fields before it were asked by earlier questions, so they are
    /// found by following where each one started.
    fn fields_before_span_whole_bytes(&self, field: SubjectId) -> bool {
        let mut before = self.plan.bitstring_extraction(field).previous;
        while let Some(previous) = before {
            let extraction = self.plan.bitstring_extraction(previous);
            if !extraction.spec.spans_whole_bytes() {
                return false;
            }
            before = extraction.previous;
        }
        true
    }

    fn apply_proofs<'s>(
        &mut self,
        state: &'s ReachabilityState,
        proofs: &[crate::dispatch_matrix::Proof<Ty>],
    ) -> Option<Cow<'s, ReachabilityState>> {
        let mut refined = Cow::Borrowed(state);
        for proof in proofs {
            refined = self.apply_proof(refined, &proof.predicate, proof.sense)?;
        }
        if matches!(refined, Cow::Owned(_)) && !self.support.admits(self.types, &refined.roots) {
            return None;
        }
        Some(refined)
    }

    fn apply_proof<'s>(
        &mut self,
        mut state: Cow<'s, ReachabilityState>,
        predicate: &RegionPredicate<Ty>,
        sense: ProofSense,
    ) -> Option<Cow<'s, ReachabilityState>> {
        let subject = predicate.subject;
        if let Region::Equal(ComparisonValue::Subject(earlier)) = predicate.region {
            let Some((ordinal, equal)) = self.sibling_equality(&state, subject, earlier) else {
                return Some(state);
            };
            let root = state.roots[ordinal];
            let selected = match sense {
                ProofSense::Holds => self.types.intersect(root, equal),
                ProofSense::DoesNotHold => self.types.difference(root, equal),
            };
            if self.types.is_empty(&selected) {
                return None;
            }
            if selected != root {
                state.to_mut().roots[ordinal] = selected;
            }
            return Some(state);
        }
        self.record_list_shape(&mut state, predicate, subject, sense)?;
        if sense == ProofSense::Holds && self.key_present_holds_nothing(&state, predicate) {
            return None;
        }
        let Some(target) = self.target_of(&state, &predicate.region) else {
            return Some(state);
        };
        let ordinal = subject_input(self.plan, subject)?;
        let root = *state.roots.get(ordinal)?;
        let alternatives = self.types.projection_alternatives(root);
        let mut matched = None;
        let mut missed = None;
        let mut row = state.roots.clone();
        for alternative in alternatives {
            row[ordinal] = alternative;
            let projected = project_subject(self.types, self.plan, &row, self.scope_pins, subject);
            let mut target = target;
            if target.kind == TargetKind::StatedOfPlainMaps {
                let plain = self.types.plain_map();
                if !self.types.is_subtype(&projected, &plain) {
                    matched = join_optional(self.types, matched, alternative);
                    missed = join_optional(self.types, missed, alternative);
                    continue;
                }
                target.kind = TargetKind::Stated;
            }
            let overlap = self.types.intersect(projected, target.ty);
            if self.types.is_empty(&overlap) {
                missed = join_optional(self.types, missed, alternative);
                continue;
            }
            if target.kind == TargetKind::Narrows {
                let narrowed = if exact_projection_path(self.plan, subject) {
                    lift_projection_constraint(
                        self.types,
                        self.plan,
                        &row,
                        self.scope_pins,
                        subject,
                        target.ty,
                        ProjectionLift::LimitToMaximumArity,
                    )
                    .map(|(_, lifted)| self.types.intersect(alternative, lifted))
                } else {
                    None
                };
                matched = join_optional(self.types, matched, narrowed.unwrap_or(alternative));
                missed = join_optional(self.types, missed, alternative);
                continue;
            }
            if self.types.is_subtype(&projected, &target.ty) {
                matched = join_optional(self.types, matched, alternative);
                continue;
            }
            if target.kind == TargetKind::Exact
                && exact_projection_path(self.plan, subject)
                && let Some((lifted_ordinal, lifted)) = lift_projection_constraint(
                    self.types,
                    self.plan,
                    &row,
                    self.scope_pins,
                    subject,
                    target.ty,
                    ProjectionLift::LimitToMaximumArity,
                )
            {
                debug_assert_eq!(lifted_ordinal, ordinal);
                let match_alternative = self.types.intersect(alternative, lifted);
                if !self.types.is_empty(&match_alternative) {
                    matched = join_optional(self.types, matched, match_alternative);
                }
                let miss_alternative = self.types.difference(alternative, lifted);
                if !self.types.is_empty(&miss_alternative) {
                    missed = join_optional(self.types, missed, miss_alternative);
                }
                continue;
            }
            // A positional or value-only projection is not representable in
            // the root type. Retain the original alternative on both edges.
            matched = join_optional(self.types, matched, alternative);
            missed = join_optional(self.types, missed, alternative);
        }
        let selected = match sense {
            ProofSense::Holds => matched,
            ProofSense::DoesNotHold => missed,
        }?;
        if selected != root {
            state.to_mut().roots[ordinal] = selected;
        }
        Some(state)
    }

    fn sibling_equality(
        &mut self,
        state: &ReachabilityState,
        left: SubjectId,
        right: SubjectId,
    ) -> Option<(usize, Ty)> {
        let (SubjectSource::Projection(left), SubjectSource::Projection(right)) =
            (self.plan.subject(left), self.plan.subject(right))
        else {
            return None;
        };
        let (ProjectionKind::TupleField(left_field), ProjectionKind::TupleField(right_field)) =
            (&left.kind, &right.kind)
        else {
            return None;
        };
        let parent = left.source;
        if right.source != parent || !exact_projection_path(self.plan, parent) {
            return None;
        }
        let parent_ty = project_subject(self.types, self.plan, &state.roots, self.scope_pins, parent);
        let arity = self.types.exact_tuple_arity(&parent_ty)?;
        let (left_field, right_field) = (*left_field as usize, *right_field as usize);
        if left_field >= arity || right_field >= arity {
            return None;
        }
        let any = self.types.any();
        let fields = self.types.repeat(any, arity);
        let equal = self
            .types
            .tuple_with_equal_fields(&fields, &[(left_field, right_field)]);
        lift_projection_constraint(
            self.types,
            self.plan,
            &state.roots,
            self.scope_pins,
            parent,
            equal,
            ProjectionLift::ExactArity,
        )
    }

    /// What passing a bitstring question proves, by Elixir's alignment rule:
    /// every field reads bits, so the subject is a bitstring; a question that
    /// ends the pattern (the last field, or an unsized `binary` rest, which
    /// takes whatever remains) fixes the subject's length, so when each field
    /// says how many bits it spans past a whole byte, the subject is a binary
    /// if they sum to whole bytes and a bitstring that is not a binary if not.
    fn bitstring_target(&mut self, shape: &BitstringShape) -> PredicateTarget {
        let ty = match self.bits_past_whole_bytes(shape) {
            Some(0) => self.types.str_t(),
            Some(_) => self.types.bitstring_no_binary(),
            None => self.types.bitstring(),
        };
        narrows(ty)
    }

    /// The bits the whole bitstring spans past a whole byte, when this question
    /// ends the pattern and every field up to it says how many it spans.
    fn bits_past_whole_bytes(&self, shape: &BitstringShape) -> Option<u64> {
        let Some(last) = shape.fields.last() else {
            return shape.require_done.then_some(0);
        };
        let rest = &self.plan.bitstring_extraction(*last).spec;
        let takes_the_rest = rest.kind == BitType::Binary && rest.size.is_none();
        if !(shape.require_done || takes_the_rest) {
            return None;
        }
        let mut past = 0;
        let mut field = Some(*last);
        while let Some(current) = field {
            let extraction = self.plan.bitstring_extraction(current);
            past += extraction.spec.remainder()?;
            field = extraction.previous;
        }
        Some(past % 8)
    }

    /// The type a question tests its subject against. A key a pinned variable
    /// holds as one atom is asked as that atom would be written.
    fn target_of(&mut self, state: &ReachabilityState, region: &Region<Ty>) -> Option<PredicateTarget> {
        if let Region::Bitstring(shape) = region {
            return Some(self.bitstring_target(shape));
        }
        let Region::MapKeyPresent {
            key: key @ ComparisonValue::Pinned(_),
        } = region
        else {
            return predicate_target(self.types, region);
        };
        let Some(KeyAt::Exact(key @ MapKey::Atom(_))) =
            map_value_key(self.types, self.plan, &state.roots, self.scope_pins, key)
        else {
            return None;
        };
        let any = self.types.any();
        Some(PredicateTarget {
            ty: self.types.map(&[(key, any)]),
            kind: TargetKind::StatedOfPlainMaps,
        })
    }

    /// A key found present binds the value the map holds there, and a map that
    /// can hold nothing at the key has no such value: the edge that finds the
    /// key is dead. A key written as an atom already says so through its
    /// target type (`%{a => any}` meets no map whose `a` is `none`); a key
    /// known only by type, a binary or a pinned variable's, has no target
    /// type, so the question is asked of the value the map holds at it.
    fn key_present_holds_nothing(&mut self, state: &ReachabilityState, predicate: &RegionPredicate<Ty>) -> bool {
        let Region::MapKeyPresent { key } = &predicate.region else {
            return false;
        };
        let Some(key_at) = map_value_key(self.types, self.plan, &state.roots, self.scope_pins, key) else {
            return false;
        };
        let map = project_subject(self.types, self.plan, &state.roots, self.scope_pins, predicate.subject);
        let held = self.types.value_at(&map, &key_at);
        self.types.is_empty(&held)
    }

    fn record_list_shape(
        &mut self,
        state: &mut Cow<'_, ReachabilityState>,
        predicate: &RegionPredicate<Ty>,
        subject: SubjectId,
        sense: ProofSense,
    ) -> Option<()> {
        let Region::List(region) = predicate.region else {
            return Some(());
        };
        let known = match sense {
            ProofSense::Holds => region,
            ProofSense::DoesNotHold => {
                let projected = project_subject(self.types, self.plan, &state.roots, self.scope_pins, subject);
                let any_list = self.types.any_list();
                if !self.types.is_subtype(&projected, &any_list) {
                    return Some(());
                }
                match region {
                    ListRegion::Empty => ListRegion::Cons,
                    ListRegion::Cons => ListRegion::Empty,
                }
            }
        };
        match state.list_shapes.get(predicate.subject.0 as usize)? {
            Some(previous) if *previous != known => None,
            Some(_) => Some(()),
            None => {
                state.to_mut().list_shapes[predicate.subject.0 as usize] = Some(known);
                Some(())
            }
        }
    }
}

/// The type a question tests a subject against, and how well that type says
/// what the question asks.
#[derive(Clone, Copy)]
struct PredicateTarget {
    ty: Ty,
    kind: TargetKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TargetKind {
    /// The question holds of exactly the values of the type.
    Exact,
    /// Every value that holds the question is of the type, and a value of the
    /// type may or may not hold it: a type whose values have no map of the
    /// asked size in them is refused, one that does is left open.
    Narrows,
    /// Every value of the type holds the question, and a value outside the
    /// type may hold it too, so the type cannot be taken away on the miss edge.
    Stated,
    /// `Stated`, for the values of the type that are plain maps only. A struct
    /// type's required field is a fact about the struct as built, not about
    /// every value of the type, so a struct holds no such proof.
    StatedOfPlainMaps,
}

impl PredicateTarget {
    fn exact(ty: Ty) -> Self {
        Self {
            ty,
            kind: TargetKind::Exact,
        }
    }
}

fn narrows(ty: Ty) -> PredicateTarget {
    PredicateTarget {
        ty,
        kind: TargetKind::Narrows,
    }
}

fn predicate_target(types: &mut Types, region: &Region<Ty>) -> Option<PredicateTarget> {
    let ty = match region {
        Region::Type(ty) => *ty,
        Region::Equal(ComparisonValue::Const(value)) => match value.as_dispatch_shape()? {
            DispatchShape::Atom(name) => types.atom_lit(name),
            DispatchShape::Bool(value) => types.bool_lit(value),
            DispatchShape::Nil => types.nil(),
            DispatchShape::Int(_) => return Some(narrows(types.int())),
            DispatchShape::Float(_) => return Some(narrows(types.float())),
            DispatchShape::Utf8Binary(_) => return Some(narrows(types.str_t())),
        },
        // A bitstring question reads the fields its plan holds, which only
        // `ReachabilityWalk::target_of` can reach.
        Region::Equal(ComparisonValue::Pinned(_) | ComparisonValue::Subject(_))
        | Region::Guard(_)
        | Region::Bitstring(_) => return None,
        Region::TupleArity(arity) => {
            let any = types.any();
            let fields = types.repeat(any, *arity as usize);
            types.tuple(&fields)
        }
        Region::List(ListRegion::Empty) => types.empty_list(),
        // The cons test reads one cell, so it passes every non-empty list,
        // proper or not.
        Region::List(ListRegion::Cons) => {
            let any = types.any();
            types.cons(any, any)
        }
        Region::MapKind => types.map_top(),
        Region::MapKeyPresent { key } => {
            let map_key = match key.as_const()? {
                GroundValue::Atom(name) => crate::ground_value::MapKey::Atom(name.clone()),
                GroundValue::Nil => crate::ground_value::MapKey::Atom("nil".to_string()),
                GroundValue::Int(_)
                | GroundValue::Float(_)
                | GroundValue::Bool(_)
                | GroundValue::Binary(_)
                | GroundValue::Utf8Binary(_) => return None,
            };
            let any = types.any();
            return Some(PredicateTarget {
                ty: types.map(&[(map_key, any)]),
                kind: TargetKind::Stated,
            });
        }
        Region::Arity(arity) => types.fun_of_arity(*arity as usize),
        Region::MapSize(_) => {
            return Some(PredicateTarget {
                ty: types.map_top(),
                kind: TargetKind::Narrows,
            });
        }
        Region::ByteSize(_) => {
            return Some(PredicateTarget {
                ty: types.bitstring(),
                kind: TargetKind::Narrows,
            });
        }
    };
    Some(PredicateTarget::exact(ty))
}

fn subject_input(plan: &PatternDispatchPlan<Ty>, subject: SubjectId) -> Option<usize> {
    match plan.subject(subject) {
        SubjectSource::Input { ordinal } => Some(*ordinal as usize),
        SubjectSource::Projection(projection) => subject_input(plan, projection.source),
    }
}

/// At each possible split, associate each binding with its first projection below it.
fn binding_groups(
    plan: &PatternDispatchPlan<Ty>,
    bindings: impl IntoIterator<Item = SubjectId>,
) -> BTreeMap<SubjectId, BTreeSet<(SubjectId, SubjectId)>> {
    let mut groups: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    for binding in bindings {
        let mut field = binding;
        let mut path = smallvec::SmallVec::<[_; 4]>::new();
        while let SubjectSource::Projection(projection) = plan.subject(field) {
            if !matches!(
                projection.kind,
                ProjectionKind::TupleField(_) | ProjectionKind::ListHead | ProjectionKind::ListTail
            ) {
                break;
            }
            path.push((projection.source, field));
            field = projection.source;
        }
        if !path.is_empty() && matches!(plan.subject(field), SubjectSource::Input { .. }) {
            groups.entry(binding).or_default().insert((binding, binding));
            for (parent, field) in path {
                groups.entry(parent).or_default().insert((field, binding));
            }
        }
    }
    groups
}

fn exact_projection_path(plan: &PatternDispatchPlan<Ty>, subject: SubjectId) -> bool {
    match plan.subject(subject) {
        SubjectSource::Input { .. } => true,
        SubjectSource::Projection(projection) => {
            matches!(
                projection.kind,
                ProjectionKind::TupleField(_)
                    | ProjectionKind::StructField(_)
                    | ProjectionKind::ListHead
                    | ProjectionKind::ListTail
            ) && exact_projection_path(plan, projection.source)
        }
    }
}

/// The type of `subject`, projected from the types of the plan's inputs.
pub(crate) fn project_subject(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    subject: SubjectId,
) -> Ty {
    project_subject_from(types, plan, roots, scope_pins, &|_| None, subject)
}

/// The type of `subject`, projected from the nearest subject on its path whose
/// type `known` gives, or from the plan's input types where none does.
pub(crate) fn project_subject_from(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    known: &dyn Fn(SubjectId) -> Option<Ty>,
    subject: SubjectId,
) -> Ty {
    if let Some(ty) = known(subject) {
        return ty;
    }
    let SubjectSource::Projection(projection) = plan.subject(subject) else {
        let SubjectSource::Input { ordinal } = plan.subject(subject) else {
            unreachable!()
        };
        return roots.get(*ordinal as usize).copied().unwrap_or_else(|| types.any());
    };
    let source = project_subject_from(types, plan, roots, scope_pins, known, projection.source);
    match &projection.kind {
        ProjectionKind::TupleField(index) => types.tuple_field_type(&source, *index as usize),
        ProjectionKind::StructField(field) => types.value_at(&source, &KeyAt::Exact(MapKey::Atom(field.clone()))),
        ProjectionKind::ListHead => types.list_head_type(&source),
        ProjectionKind::ListTail => types.list_tail_type(&source),
        ProjectionKind::MapValue { key } => match map_value_key(types, plan, roots, scope_pins, key) {
            Some(key) => types.value_at(&source, &key),
            None => types.any(),
        },
        ProjectionKind::BitstringField(extraction) => bit_field_ty(types, extraction.spec.kind),
    }
}

/// The type of what a bitstring field of `kind` reads.
pub(crate) fn bit_field_ty(types: &mut Types, kind: BitType) -> Ty {
    match kind {
        BitType::Integer | BitType::Utf8 | BitType::Utf16 | BitType::Utf32 => types.int(),
        BitType::Float => types.float(),
        BitType::Binary => types.str_t(),
        BitType::Bits => types.bitstring(),
    }
}

/// The key a map pattern reads: an atom or integer the source wrote, a pinned
/// variable whose type is exactly one atom, else the type of key it is (a
/// binary, a float, a pinned variable's). A key the plan cannot type is not
/// read.
fn map_value_key(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    key: &ComparisonValue,
) -> Option<KeyAt> {
    match key {
        ComparisonValue::Const(value) => match value {
            GroundValue::Binary(_) | GroundValue::Utf8Binary(_) => Some(KeyAt::OfType(types.str_t())),
            GroundValue::Float(_) => Some(KeyAt::OfType(types.float())),
            other => other.as_map_key().map(KeyAt::Exact),
        },
        ComparisonValue::Pinned(pin) => {
            let key = pinned_ty(plan, roots, scope_pins, *pin)?;
            Some(match types.as_atom_singleton(&key) {
                Some(name) => KeyAt::Exact(MapKey::Atom(name)),
                None => KeyAt::OfType(key),
            })
        }
        ComparisonValue::Subject(_) => None,
    }
}

/// The type of one pinned value: the input that delivers it when the rows
/// carry a prematch, else the type the enclosing scope holds it at.
pub(crate) fn pinned_ty(
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    pin: PinnedValueId,
) -> Option<Ty> {
    match plan.pinned.get(pin.0 as usize)?.input {
        Some(input) => roots.get(input as usize).copied(),
        None => scope_pins.get(pin.0 as usize).copied().flatten(),
    }
}

#[derive(Clone, Copy)]
enum ProjectionLift {
    LimitToMaximumArity,
    ExactArity,
    Binding,
}

fn lift_projection_constraint(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    subject: SubjectId,
    constraint: Ty,
    lift: ProjectionLift,
) -> Option<(usize, Ty)> {
    match plan.subject(subject) {
        SubjectSource::Input { ordinal } => Some((*ordinal as usize, constraint)),
        SubjectSource::Projection(projection) => {
            let source = projection.source;
            let source_ty = project_subject(types, plan, roots, scope_pins, source);
            let constrained = match &projection.kind {
                ProjectionKind::StructField(field) => {
                    types.refine_map_field(&source_ty, &crate::types::MapKey::Atom(field.clone()), &constraint)
                }
                ProjectionKind::TupleField(index) => {
                    let arity = match lift {
                        ProjectionLift::LimitToMaximumArity => types.max_tuple_arity(&source_ty),
                        ProjectionLift::ExactArity | ProjectionLift::Binding => types.exact_tuple_arity(&source_ty)?,
                    };
                    if *index as usize >= arity {
                        return None;
                    }
                    let any = types.any();
                    let mut fields = types.repeat(any, arity);
                    fields[*index as usize] = constraint;
                    types.tuple(&fields)
                }
                ProjectionKind::ListTail
                    if matches!(lift, ProjectionLift::Binding) || types.has_constructed_prefix(&source_ty) =>
                {
                    let any = types.any();
                    types.cons_cell(any, constraint)
                }
                ProjectionKind::ListHead => {
                    if matches!(lift, ProjectionLift::Binding) {
                        let any = types.any();
                        types.cons_cell(constraint, any)
                    } else {
                        let any_list = types.any_list();
                        types.cons(constraint, any_list)
                    }
                }
                _ => return None,
            };
            lift_projection_constraint(types, plan, roots, scope_pins, source, constrained, lift)
        }
    }
}

fn join_optional(types: &mut Types, current: Option<Ty>, next: Ty) -> Option<Ty> {
    Some(match current {
        Some(current) => types.union(current, next),
        None => next,
    })
}

#[cfg(test)]
#[path = "dispatch_reachability_test.rs"]
mod dispatch_reachability_test;
