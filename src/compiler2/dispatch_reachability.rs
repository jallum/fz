use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::BitType;
use crate::dispatch_matrix::joins::{ArrivalState, DispatchJoins};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{
    ComparisonValue, DispatchNode, GraphNodeId, ListRegion, LiveEdges, OutcomeId, PinnedValueId, ProjectionKind,
    ProofSense, Region, RegionPredicate, SubjectId, SubjectSource,
};
use crate::ground_value::GroundValue;

use super::region_proof::EqualityOperands;
use super::semantic::ActivationInputRow;
use super::types::{KeyAt, MapKey, Ty, Types};

/// What one calculation over a dispatch plan found: the outcomes some input
/// reaches, the input rows each is reached with, the input rows that reach no
/// outcome, and which edges of each question some input takes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DispatchReachability {
    pub(crate) outcomes: Vec<OutcomeId>,
    pub(crate) outcome_inputs: Vec<(OutcomeId, Vec<Ty>)>,
    pub(crate) fail_inputs: Vec<Vec<Ty>>,
    pub(crate) tests: BTreeMap<GraphNodeId, TestEdges>,
}

impl DispatchReachability {
    /// Whether some input reaches no outcome.
    pub(crate) fn fail_reachable(&self) -> bool {
        !self.fail_inputs.is_empty()
    }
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

    fn admits(&self, types: &mut Types, inputs: &[Ty]) -> bool {
        self.offers.is_empty()
            || self.offers.iter().any(|row| {
                self.slots
                    .iter()
                    .zip(row)
                    .all(|(&slot, ty)| !types.is_disjoint(&inputs[slot], ty))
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
    // Every value a test reads -- a subject's input, a pin -- enters at its
    // runtime envelope, which answers "what could this be at runtime": `any`
    // for a type variable, since no runtime test can test a variable. A pin
    // held at a variable may equal any subject, so it proves nothing.
    //
    // But the inputs are also refined into `outcome_inputs`, which TYPES each
    // clause's parameters, and there a variable means not-yet-known rather
    // than "anything". Envelope only the input slots some test actually looks
    // at: a slot no test names cannot change any outcome, so passing it
    // through unchanged keeps the fixpoint's pending bindings intact
    // (fz-f98.14.11). A pin types no parameter, so every pin is enveloped.
    let inputs = (0..plan.input_count)
        .map(|ordinal| {
            let input = inputs.get(ordinal).copied().unwrap_or(any);
            if plan.required_input(ordinal) {
                types.runtime_envelope(input)
            } else {
                input
            }
        })
        .collect::<Vec<_>>();
    let scope_pins = scope_pins
        .iter()
        .map(|pin| pin.map(|ty| types.runtime_envelope(ty)))
        .collect::<Vec<_>>();
    let mut calculator = ReachabilityCalculator {
        support,
        types,
        plan,
        scope_pins: &scope_pins,
        joins: DispatchJoins::default(),
        outcomes: BTreeSet::new(),
        outcome_inputs: BTreeSet::new(),
        fail_inputs: BTreeSet::new(),
        tests: BTreeMap::new(),
    };
    let list_shapes = vec![None; plan.graph.subjects.len()];
    calculator.flow(FlowRow { inputs, list_shapes });
    DispatchReachability {
        outcomes: calculator.outcomes.into_iter().collect(),
        outcome_inputs: calculator.outcome_inputs.into_iter().collect(),
        fail_inputs: calculator.fail_inputs.into_iter().collect(),
        tests: calculator.tests,
    }
}

/// Which edges of one test some row that reached it could take.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct TestEdges {
    pub(crate) on_match: bool,
    pub(crate) on_miss: bool,
    /// Some row asked a bitstring test with a `binary` rest proved the rest
    /// ends on a byte boundary.
    rest_whole: bool,
    /// Some row asked that test could not prove it.
    rest_unproven: bool,
}

impl TestEdges {
    /// The test's `binary` rest is whole bytes in every row that reached it.
    fn rest_is_whole(self) -> bool {
        self.rest_whole && !self.rest_unproven
    }

    /// A test no row decided, or whose subject no row could carry, says
    /// nothing about its edges, so both stay.
    fn live(self) -> LiveEdges {
        match (self.on_match, self.on_miss) {
            (true, false) => LiveEdges::Match,
            (false, true) => LiveEdges::Miss,
            _ => LiveEdges::Both,
        }
    }
}

/// The edges every calculation over one dispatch plan could take in one
/// activation.
///
/// An activation reaches a plan once per scope and per input row, each with
/// its own types, so what the activation can do is the union of what its
/// calculations can. The plan this leaves is [`ReachedEdges::trimmed`].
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

/// One rectangle of a plan's inputs: a type per input, every combination of
/// whose values may reach a node, with the list shapes the questions on its
/// way proved of each subject, which a type cannot state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FlowRow {
    inputs: Vec<Ty>,
    list_shapes: Vec<Option<ListRegion>>,
}

impl FlowRow {
    /// Keeps only the list shapes `other` proved too: a join reached by both
    /// knows only what both know.
    fn keep_shapes_shared_with(&mut self, other: &FlowRow) {
        for (shape, theirs) in self.list_shapes.iter_mut().zip(&other.list_shapes) {
            if shape != theirs {
                *shape = None;
            }
        }
    }
}

/// The rows that reach one node: a join holds every row of every arrival,
/// with rows that differ in one input merged. Merging rows that differ in two
/// inputs would hold pairs no arrival holds: `(:b, :x)` and `(:a, :y)` are not
/// `(:a | :b, :x | :y)`.
impl ArrivalState for Vec<FlowRow> {
    type Ctx = Types;

    fn meet(arrivals: Vec<Self>, types: &mut Types) -> Self {
        merge_rows(types, arrivals.into_iter().flatten().collect())
    }
}

/// Merges rows that differ in at most one input, into their union there,
/// until no two do. Rows are taken in order of their inputs, so the merge
/// does not depend on the order they arrived in. A merged row keeps the list
/// shapes both rows proved.
fn merge_rows(types: &mut Types, mut rows: Vec<FlowRow>) -> Vec<FlowRow> {
    rows.sort_by(|a, b| b.inputs.cmp(&a.inputs));
    let mut merged: Vec<FlowRow> = Vec::with_capacity(rows.len());
    while let Some(mut row) = rows.pop() {
        let Some((at, differing)) = (merged.iter().enumerate())
            .find_map(|(at, kept)| merge_point(types, kept, &row).map(|differing| (at, differing)))
        else {
            merged.push(row);
            continue;
        };
        let kept = merged.remove(at);
        if let Some(input) = differing {
            row.inputs[input] = types.union(kept.inputs[input], row.inputs[input]);
        }
        row.keep_shapes_shared_with(&kept);
        rows.push(row);
    }
    merged
}

/// Whether two rows merge, and the one input they differ in, if any. The
/// union there is exact when both carry the same brand; across two brands it
/// would widen to any brand, so those rows stay apart.
fn merge_point(types: &Types, a: &FlowRow, b: &FlowRow) -> Option<Option<usize>> {
    let mut differing = (0..a.inputs.len()).filter(|&input| a.inputs[input] != b.inputs[input]);
    match (differing.next(), differing.next()) {
        (None, _) => Some(None),
        (Some(input), None) => types
            .brands_agree(&a.inputs[input], &b.inputs[input])
            .then_some(Some(input)),
        _ => None,
    }
}

struct ReachabilityCalculator<'a> {
    support: &'a RowSupport,
    types: &'a mut Types,
    plan: &'a PatternDispatchPlan<Ty>,
    scope_pins: &'a [Option<Ty>],
    joins: DispatchJoins<(), Vec<FlowRow>>,
    outcomes: BTreeSet<OutcomeId>,
    outcome_inputs: BTreeSet<(OutcomeId, Vec<Ty>)>,
    fail_inputs: BTreeSet<Vec<Ty>>,
    tests: BTreeMap<GraphNodeId, TestEdges>,
}

impl ReachabilityCalculator<'_> {
    /// One pass over the graph from its root. A node one edge leads to is
    /// reached where that edge stands; a join waits until every edge into it
    /// has arrived. Every edge leads to a smaller id, so the pending join with
    /// the largest id has seen all of its arrivals. A `none` input is no
    /// value, so its row reaches nothing.
    fn flow(&mut self, seed: FlowRow) {
        if seed.inputs.iter().any(|ty| self.types.is_empty(ty)) {
            return;
        }
        self.reach(self.plan.graph.root, vec![seed]);
        while let Some(join) = self.joins.next(self.types) {
            self.reach(join.node, join.state);
        }
    }

    fn reach(&mut self, node: GraphNodeId, rows: Vec<FlowRow>) {
        let plan = self.plan;
        match plan.graph.node(node) {
            None => {}
            Some(DispatchNode::Fail) => self.fail_inputs.extend(rows.into_iter().map(|row| row.inputs)),
            Some(DispatchNode::Outcome { outcome, .. }) => {
                self.outcomes.insert(*outcome);
                for row in rows {
                    self.record_bindings(*outcome, row.inputs);
                }
            }
            Some(DispatchNode::Test { .. }) => self.ask(node, rows),
        }
    }

    /// Hands `rows` along an edge to `target`.
    fn send(&mut self, target: GraphNodeId, rows: Vec<FlowRow>) {
        if rows.is_empty() {
            return;
        }
        let graph = &self.plan.graph;
        if graph.is_join(target) {
            self.joins.arrive(graph, target, || rows, || ());
        } else {
            self.reach(target, rows);
        }
    }

    /// Asks `rows` the question at `node` and hands each edge what took it.
    fn ask(&mut self, node: GraphNodeId, rows: Vec<FlowRow>) {
        let Some(DispatchNode::Test {
            predicate,
            on_match,
            on_miss,
        }) = self.plan.graph.node(node)
        else {
            unreachable!("only a question is asked")
        };
        let mut matched_rows = Vec::with_capacity(rows.len());
        let mut missed_rows = Vec::new();
        for row in rows {
            self.record_rest_proof(node, predicate, &row);
            let matched = self.apply_proofs(&row, &on_match.evidence.proofs).map(Cow::into_owned);
            let missed = self.apply_proofs(&row, &on_miss.evidence.proofs).map(Cow::into_owned);
            let edges = self.tests.entry(node).or_default();
            edges.on_match |= matched.is_some();
            edges.on_miss |= missed.is_some();
            matched_rows.extend(matched);
            missed_rows.extend(missed);
        }
        self.send(on_match.target, matched_rows);
        self.send(on_miss.target, missed_rows);
    }

    /// Give sibling bindings the same constructor alternative to project.
    /// Splitting after the decision leaves its reachable edges unchanged.
    fn record_bindings(&mut self, outcome: OutcomeId, inputs: Vec<Ty>) {
        let bindings = &self
            .plan
            .outcome(outcome)
            .expect("a reachable outcome has bindings")
            .bindings;
        if bindings.len() < 2 {
            self.outcome_inputs.insert((outcome, inputs));
            return;
        }
        let mut rows = vec![inputs];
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
        inputs: Vec<Ty>,
        ordinal: usize,
        parent: SubjectId,
        bindings: &BTreeSet<(SubjectId, SubjectId)>,
    ) -> Vec<Vec<Ty>> {
        let subject = project_subject(self.types, self.plan, &inputs, self.scope_pins, parent);
        if self.types.has_list_shape(&subject)
            && (!self.types.has_finite_spine(subject) || self.types.has_single_spine(subject))
        {
            return vec![inputs];
        }
        let alternatives = self.types.projection_alternatives(subject);
        if alternatives.len() < 2 {
            return vec![inputs];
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
                        &inputs,
                        self.scope_pins,
                        parent,
                        alternative,
                        ProjectionLift::Binding,
                    )?;
                    Some(self.types.intersect(inputs[ordinal], constraint))
                })
                .collect::<Option<Vec<_>>>();
            let Some(lifted) = lifted else { return vec![inputs] };
            lifted.into_iter().filter(|ty| !self.types.is_empty(ty)).collect()
        };
        if alternatives.len() < 2 || !self.two_bindings_vary(&inputs, ordinal, &alternatives, bindings.iter().copied())
        {
            return vec![inputs];
        }
        alternatives
            .into_iter()
            .map(|alternative| {
                let mut row = inputs.clone();
                row[ordinal] = alternative;
                row
            })
            .collect()
    }

    /// To warrant extra rows, choices must change two distinct binding paths.
    fn two_bindings_vary(
        &mut self,
        inputs: &[Ty],
        ordinal: usize,
        alternatives: &[Ty],
        bindings: impl IntoIterator<Item = (SubjectId, SubjectId)>,
    ) -> bool {
        let mut probe = inputs.to_vec();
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
    /// whether this row proves the rest whole bytes: the subject is a binary
    /// and every field before the rest spans whole bytes.
    fn record_rest_proof(&mut self, node: GraphNodeId, predicate: &RegionPredicate<Ty>, row: &FlowRow) {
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
        let prefix_whole = self.plan.bits_before(*last) == Some(0);
        let binary = self.types.str_t();
        let subject = project_subject(self.types, self.plan, &row.inputs, self.scope_pins, predicate.subject);
        let proven = prefix_whole && self.types.is_subtype(&subject, &binary);
        let edges = self.tests.entry(node).or_default();
        edges.rest_whole |= proven;
        edges.rest_unproven |= !proven;
    }

    /// The row an edge's proofs leave, or `None` when no value takes the
    /// edge, with the part of the asked input the edge alone takes.
    fn apply_proofs<'s>(
        &mut self,
        row: &'s FlowRow,
        proofs: &[crate::dispatch_matrix::Proof<Ty>],
    ) -> Option<Cow<'s, FlowRow>> {
        let mut refined = Cow::Borrowed(row);
        for proof in proofs {
            refined = self.apply_proof(refined, &proof.predicate, proof.sense)?;
        }
        if matches!(refined, Cow::Owned(_)) && !self.support.admits(self.types, &refined.inputs) {
            return None;
        }
        Some(refined)
    }

    fn apply_proof<'s>(
        &mut self,
        mut row: Cow<'s, FlowRow>,
        predicate: &RegionPredicate<Ty>,
        sense: ProofSense,
    ) -> Option<Cow<'s, FlowRow>> {
        let subject = predicate.subject;
        self.record_list_shape(&mut row, predicate, subject, sense)?;
        if sense == ProofSense::Holds && self.key_present_holds_nothing(&row, predicate) {
            return None;
        }
        if let Region::MapKeyPresent { key } = &predicate.region {
            return self.select_by_map_key(row, subject, key, sense);
        }
        let row = self.narrow_by(row, subject, &predicate.region, sense)?;
        let Region::Equal(ComparisonValue::Subject(earlier)) = predicate.region else {
            return Some(row);
        };
        // Equality is symmetric: the earlier subject equals this one too.
        let row = self.narrow_by(row, earlier, &Region::Equal(ComparisonValue::Subject(subject)), sense)?;
        self.link_equal_siblings(row, subject, earlier, sense)
    }

    /// Narrows `subject` by what `region` proves of it on the `sense` edge.
    fn narrow_by<'s>(
        &mut self,
        mut row: Cow<'s, FlowRow>,
        subject: SubjectId,
        region: &Region<Ty>,
        sense: ProofSense,
    ) -> Option<Cow<'s, FlowRow>> {
        let mut operands = HeldOperands {
            plan: self.plan,
            inputs: &row.inputs,
            scope_pins: self.scope_pins,
        };
        let proof = region.proves(self.types, Some(self.plan), &mut operands);
        let Some(hit) = proof.hit() else {
            return Some(row);
        };
        let ordinal = subject_input(self.plan, subject)?;
        let input = *row.inputs.get(ordinal)?;
        let alternatives = self.types.projection_alternatives(input);
        let mut matched = None;
        let mut missed = None;
        let mut probe = row.inputs.clone();
        for alternative in alternatives {
            probe[ordinal] = alternative;
            let projected = project_subject(self.types, self.plan, &probe, self.scope_pins, subject);
            if self.types.is_disjoint(&projected, &hit) {
                missed = join_optional(self.types, missed, alternative);
                continue;
            }
            if proof.miss().is_some() && self.types.is_subtype(&projected, &hit) {
                matched = join_optional(self.types, matched, alternative);
                continue;
            }
            let lifted = if exact_projection_path(self.plan, subject) {
                lift_projection_constraint(
                    self.types,
                    self.plan,
                    &probe,
                    self.scope_pins,
                    subject,
                    hit,
                    ProjectionLift::LimitToMaximumArity,
                )
            } else {
                None
            };
            // A positional or value-only projection is not representable in
            // the root type. Retain the original alternative on both edges.
            let Some((lifted_ordinal, lifted)) = lifted else {
                matched = join_optional(self.types, matched, alternative);
                missed = join_optional(self.types, missed, alternative);
                continue;
            };
            debug_assert_eq!(lifted_ordinal, ordinal);
            let match_alternative = self.types.intersect(alternative, lifted);
            if !self.types.is_empty(&match_alternative) {
                matched = join_optional(self.types, matched, match_alternative);
            }
            let miss_alternative = match proof.miss() {
                Some(_) => self.types.difference(alternative, lifted),
                None => alternative,
            };
            if !self.types.is_empty(&miss_alternative) {
                missed = join_optional(self.types, missed, miss_alternative);
            }
        }
        let selected = match sense {
            ProofSense::Holds => matched,
            ProofSense::DoesNotHold => missed,
        }?;
        if selected != input {
            row.to_mut().inputs[ordinal] = selected;
        }
        Some(row)
    }

    /// What a map-key question selects, until fz-ugf.5 decides what finding a
    /// key proves of a struct: a whole alternative every value of which holds
    /// the key takes only the edge that finds it, one no value of which can
    /// hold it takes only the other, and every other alternative takes both
    /// unnarrowed. The key is a literal the source wrote that names a map key, or one a pinned
    /// variable holds as exactly one atom; a pinned key selects among plain
    /// maps only, since a struct type's required field is a fact about the
    /// struct as built and not about every value of the type.
    fn select_by_map_key<'s>(
        &mut self,
        mut row: Cow<'s, FlowRow>,
        subject: SubjectId,
        key: &ComparisonValue,
        sense: ProofSense,
    ) -> Option<Cow<'s, FlowRow>> {
        let key_atom = match key {
            ComparisonValue::Const(value) => match value.as_map_key() {
                Some(key) => key,
                None => return Some(row),
            },
            ComparisonValue::Pinned(_) => {
                match map_value_key(self.types, self.plan, &row.inputs, self.scope_pins, key) {
                    Some(KeyAt::Exact(key @ MapKey::Atom(_))) => key,
                    _ => return Some(row),
                }
            }
            ComparisonValue::Subject(_) => return Some(row),
        };
        let of_plain_maps_only = matches!(key, ComparisonValue::Pinned(_));
        let any = self.types.any();
        let holders = self.types.map(&[(key_atom, any)]);
        let ordinal = subject_input(self.plan, subject)?;
        let input = *row.inputs.get(ordinal)?;
        let alternatives = self.types.projection_alternatives(input);
        let mut matched = None;
        let mut missed = None;
        let mut probe = row.inputs.clone();
        for alternative in alternatives {
            probe[ordinal] = alternative;
            let projected = project_subject(self.types, self.plan, &probe, self.scope_pins, subject);
            let plain = self.types.plain_map();
            let selects = !of_plain_maps_only || self.types.is_subtype(&projected, &plain);
            if selects && self.types.is_disjoint(&projected, &holders) {
                missed = join_optional(self.types, missed, alternative);
            } else if selects && self.types.is_subtype(&projected, &holders) {
                matched = join_optional(self.types, matched, alternative);
            } else {
                matched = join_optional(self.types, matched, alternative);
                missed = join_optional(self.types, missed, alternative);
            }
        }
        let selected = match sense {
            ProofSense::Holds => matched,
            ProofSense::DoesNotHold => missed,
        }?;
        if selected != input {
            row.to_mut().inputs[ordinal] = selected;
        }
        Some(row)
    }

    /// Two fields of one tuple that are equal are linked in the tuple's type,
    /// the one shape the lattice can state two equal positions in: on the
    /// edge that matches the tuple keeps the pairs whose fields agree, and on
    /// the other the pairs whose fields differ.
    fn link_equal_siblings<'s>(
        &mut self,
        mut row: Cow<'s, FlowRow>,
        left: SubjectId,
        right: SubjectId,
        sense: ProofSense,
    ) -> Option<Cow<'s, FlowRow>> {
        let Some((ordinal, equal)) = self.sibling_equality(&row, left, right) else {
            return Some(row);
        };
        let input = row.inputs[ordinal];
        let selected = match sense {
            ProofSense::Holds => self.types.intersect(input, equal),
            ProofSense::DoesNotHold => self.types.difference(input, equal),
        };
        if self.types.is_empty(&selected) {
            return None;
        }
        if selected != input {
            row.to_mut().inputs[ordinal] = selected;
        }
        Some(row)
    }

    fn sibling_equality(&mut self, row: &FlowRow, left: SubjectId, right: SubjectId) -> Option<(usize, Ty)> {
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
        let parent_ty = project_subject(self.types, self.plan, &row.inputs, self.scope_pins, parent);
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
            &row.inputs,
            self.scope_pins,
            parent,
            equal,
            ProjectionLift::ExactArity,
        )
    }

    /// A key found present binds the value the map holds there, and a map that
    /// can hold nothing at the key has no such value: the edge that finds the
    /// key is dead. A key written as an atom already says so through its
    /// target type (`%{a => any}` meets no map whose `a` is `none`); a key
    /// known only by type, a binary or a pinned variable's, has no target
    /// type, so the question is asked of the value the map holds at it.
    fn key_present_holds_nothing(&mut self, row: &FlowRow, predicate: &RegionPredicate<Ty>) -> bool {
        let Region::MapKeyPresent { key } = &predicate.region else {
            return false;
        };
        let Some(key_at) = map_value_key(self.types, self.plan, &row.inputs, self.scope_pins, key) else {
            return false;
        };
        let map = project_subject(self.types, self.plan, &row.inputs, self.scope_pins, predicate.subject);
        let held = self.types.value_at(&map, &key_at);
        self.types.is_empty(&held)
    }

    fn record_list_shape(
        &mut self,
        row: &mut Cow<'_, FlowRow>,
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
                let projected = project_subject(self.types, self.plan, &row.inputs, self.scope_pins, subject);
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
        match row.list_shapes.get(predicate.subject.0 as usize)? {
            Some(previous) if *previous != known => None,
            Some(_) => Some(()),
            None => {
                row.to_mut().list_shapes[predicate.subject.0 as usize] = Some(known);
                Some(())
            }
        }
    }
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
                ProjectionKind::TupleField(_)
                    | ProjectionKind::StructField(_)
                    | ProjectionKind::MapValue { .. }
                    | ProjectionKind::ListHead
                    | ProjectionKind::ListTail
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
    inputs: &[Ty],
    scope_pins: &[Option<Ty>],
    subject: SubjectId,
) -> Ty {
    project_subject_from(types, plan, inputs, scope_pins, &|_| None, subject)
}

/// The type of `subject`, projected from the nearest subject on its path whose
/// type `known` gives, or from the plan's input types where none does.
pub(crate) fn project_subject_from(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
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
        return inputs[*ordinal as usize];
    };
    let source = project_subject_from(types, plan, inputs, scope_pins, known, projection.source);
    match &projection.kind {
        ProjectionKind::TupleField(index) => types.tuple_field_type(&source, *index as usize),
        ProjectionKind::StructField(field) => types.value_at(&source, &KeyAt::Exact(MapKey::Atom(field.clone()))),
        ProjectionKind::ListHead => types.list_head_type(&source),
        ProjectionKind::ListTail => types.list_tail_type(&source),
        ProjectionKind::MapValue { key } => match map_value_key(types, plan, inputs, scope_pins, key) {
            Some(key) => types.value_at(&source, &key),
            None => types.any(),
        },
        ProjectionKind::BitstringField(extraction) => {
            bit_field_ty(types, extraction.spec.kind, extraction.spec.remainder())
        }
    }
}

/// The type of what a bitstring field of `kind` reads: a `binary` or `bits`
/// field is typed by the bits it spans past a whole byte, `remainder`.
pub(crate) fn bit_field_ty(types: &mut Types, kind: BitType, remainder: Option<u64>) -> Ty {
    match kind {
        BitType::Integer | BitType::Utf8 | BitType::Utf16 | BitType::Utf32 => types.int(),
        BitType::Float => types.float(),
        BitType::Binary | BitType::Bits => types.bitstring_of_len(remainder),
    }
}

/// The key a map pattern reads: a literal the source wrote that names a map
/// key (`GroundValue::as_map_key`), a pinned
/// variable whose type is exactly one atom, else the type of key it is (a
/// binary, a float, a pinned variable's). A key the plan cannot type is not
/// read.
fn map_value_key(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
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
            let key = pinned_ty(plan, inputs, scope_pins, *pin)?;
            Some(match types.as_atom_singleton(&key) {
                Some(name) => KeyAt::Exact(MapKey::Atom(name)),
                None => KeyAt::OfType(key),
            })
        }
        ComparisonValue::Subject(_) => None,
    }
}

/// The values an equality question compares with, at the types a row's
/// inputs give them.
struct HeldOperands<'a> {
    plan: &'a PatternDispatchPlan<Ty>,
    inputs: &'a [Ty],
    scope_pins: &'a [Option<Ty>],
}

impl EqualityOperands for HeldOperands<'_> {
    fn pinned(&mut self, _: &mut Types, pin: PinnedValueId) -> Option<Ty> {
        pinned_ty(self.plan, self.inputs, self.scope_pins, pin)
    }

    fn subject(&mut self, types: &mut Types, subject: SubjectId) -> Option<Ty> {
        Some(project_subject(types, self.plan, self.inputs, self.scope_pins, subject))
    }
}

/// The type of one pinned value: the input that delivers it when the rows
/// carry a prematch, else the type the enclosing scope holds it at.
pub(crate) fn pinned_ty(
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
    scope_pins: &[Option<Ty>],
    pin: PinnedValueId,
) -> Option<Ty> {
    match plan.pinned.get(pin.0 as usize)?.input {
        Some(input) => inputs.get(input as usize).copied(),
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
    inputs: &[Ty],
    scope_pins: &[Option<Ty>],
    subject: SubjectId,
    constraint: Ty,
    lift: ProjectionLift,
) -> Option<(usize, Ty)> {
    match plan.subject(subject) {
        SubjectSource::Input { ordinal } => Some((*ordinal as usize, constraint)),
        SubjectSource::Projection(projection) => {
            let source = projection.source;
            let source_ty = project_subject(types, plan, inputs, scope_pins, source);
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
            lift_projection_constraint(types, plan, inputs, scope_pins, source, constrained, lift)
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
