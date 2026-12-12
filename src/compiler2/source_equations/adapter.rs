//! Finite symbolic operands and witness-local constructor evidence for lowered transfers.
use super::lower::{Edge, Guard, GuardAnswer, OperandPlace, StackProofFailure, Value, ground_type, runtime_literal};
use super::stack::data::{self, DataError, DataLabel, Primitive, SiteOperand, SiteRecord};
use super::stack::{
    ArgumentSlot, CellIndex, EquationId, FiniteGraph, FiniteLanguages, FiniteSeed, Function,
    FunctionId as FiniteFunction, LabelId, MatchCell, OperandFilter, SignedPrefix, Term, Transfer, TransferIndex,
};
use crate::compiler2::{ControlEntryId, FunctionId, Ty, Types, World};
use crate::dispatch_matrix::{ComparisonValue, ListRegion, Region};
use crate::fast_hash::HashMap;
use crate::ground_value::GroundValue;
use crate::telemetry::{Telemetry, TelemetryExt as _};

/// A stack root the solver dropped because a label it needs did not
/// materialize: `(the function the solve starts from, the blocking label)`.
const STACK_ROOT_DROPPED: &[&str] = &["fz", "compiler2", "stack_root", "dropped"];
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

#[derive(Clone, Debug)]
pub(super) struct Entry {
    pub function: FunctionId,
    pub operands: Vec<Value>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum SiteKind {
    /// A tuple of this many fields.
    Tuple(usize),
    Cons,
    Map,
    /// A library operation the solver follows, over its one operand.
    Primitive(Primitive),
}

/// What a stack cell holds, as the solver names it: a value, a kind of
/// value, or a constructor site whose operands are labels of their own.
#[derive(Clone, Debug)]
pub(crate) enum StackLabel {
    Ground(GroundValue),
    Empty,
    Kind(Ty),
    Callable(Ty),
    EmptyMap,
    Site(SiteKind),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::compiler2) struct TypedStackRow {
    pub operands: Vec<(ArgumentSlot, Option<Ty>)>,
    pub stack: Option<Ty>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct RoutedStackRow {
    pub operands: Vec<(ArgumentSlot, Option<Ty>)>,
    pub stack: Ty,
    pub partitions: Vec<Ty>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::compiler2) struct PublishingSite {
    pub source: FunctionId,
    pub entry: ControlEntryId,
    pub destination: FunctionId,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct PublishedStackRow {
    pub source_operands: Vec<(ArgumentSlot, Option<Ty>)>,
    pub destination: TypedStackRow,
    pub written: usize,
    pub popped: usize,
}

pub(super) struct StackRelation {
    pub(super) routes: super::routes::Routes,
    pub(super) native: Option<std::rc::Rc<Adapted>>,
    pub scalars: super::lower::ScalarBounds,
    /// An empty vector is a covered site with no productive transition.
    /// An absent key provides no publishing-site evidence.
    pub sites: BTreeMap<PublishingSite, Vec<PublishedStackRow>>,
}

/// One label's materialized type, the decline that left it without one, or
/// `None` when the solve did not ask for it.
type LabelAnswer = Option<Result<Ty, DataError>>;

struct StackSupport {
    labels: Rc<[LabelAnswer]>,
    alternatives: BTreeMap<EquationId, Vec<Ty>>,
    states: Rc<[Ty]>,
}

type WitnessLayout = Vec<(LabelId, Vec<SiteOperand>)>;

#[derive(Debug, Eq, Hash, PartialEq)]
struct LabelMaterialization {
    requested: Vec<LabelId>,
    witnesses: Vec<WitnessLayout>,
}

type StackLabelTables = HashMap<Vec<Ty>, Rc<[Ty]>>;

#[derive(Debug, Default)]
struct MaterializedTypes {
    data: HashMap<LabelMaterialization, Rc<[LabelAnswer]>>,
    stacks: HashMap<Vec<super::stack::Equation>, StackLabelTables>,
}

#[derive(Clone, Debug)]
struct Recipe {
    label: LabelId,
    operands: Vec<Term>,
}

#[derive(Debug)]
pub(super) struct Adapted {
    graph: FiniteGraph,
    functions: Vec<FunctionId>,
    labels: Vec<StackLabel>,
    widths: Vec<usize>,
    recipes: Vec<Vec<Recipe>>,
    sites_by_transfer: Vec<PublishingSite>,
    known_sites: BTreeSet<PublishingSite>,
    materialized: RefCell<MaterializedTypes>,
}

impl Adapted {
    pub(super) fn solve_activated(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        start: &crate::compiler2::ActivationKey,
        links: &BTreeSet<super::Route>,
    ) -> Result<super::ReceiverRows, StackProofFailure> {
        let mut nodes = vec![start.clone()];
        let mut positions = BTreeMap::from([(start.clone(), FiniteFunction(0))]);
        let mut at = 0;
        while let Some(node) = nodes.get(at).cloned() {
            at += 1;
            for (source, _, target) in links {
                if *source == node && !positions.contains_key(target) {
                    positions.insert(target.clone(), FiniteFunction(nodes.len()));
                    nodes.push(target.clone());
                }
            }
        }
        let original = |function| self.functions.binary_search(&function).expect("known static function");
        let mut graph = FiniteGraph {
            labels: self.graph.labels,
            functions: nodes
                .iter()
                .map(|node| self.graph.functions[original(node.function)].clone())
                .collect(),
            seed: FiniteSeed {
                function: FiniteFunction(0),
                ..self.graph.seed.clone()
            },
            transfers: Vec::new(),
        };
        let mut widths = Vec::new();
        let mut transfers = Vec::new();
        for (from, entry, to) in links {
            let (Some(&source), Some(&target)) = (positions.get(from), positions.get(to)) else {
                continue;
            };
            let found = self.sites_by_transfer.iter().enumerate().filter(|(_, site)| {
                site.source == from.function && site.destination == to.function && site.entry == *entry
            });
            for (index, _) in found {
                let transfer = self.graph.transfers[index].clone();
                graph.transfers.push(Transfer {
                    from: source,
                    to: target,
                    ..transfer
                });
                widths.push(self.widths[index]);
                transfers.push(TransferIndex(index));
            }
        }
        let result = graph
            .solve_with_observed_cells(&widths)
            .map_err(StackProofFailure::Stack)?;
        let roots = result.stacks.entries.iter().copied().flatten().collect();
        let labels = result
            .controls
            .iter()
            .flat_map(|control| control.operands.iter().copied())
            .collect();
        let witnesses = self.site_witnesses(&result, |index| transfers[index.0]);
        let support = self.stack_support(world, tel, start.function, &result, roots, labels, witnesses)?;
        let mut rows = super::ReceiverRows::new();
        for (control, root) in result.controls.iter().zip(&result.stacks.entries) {
            let Some(root) = root else { continue };
            let original_function = FiniteFunction(original(nodes[control.function.0].function));
            let operands = self.typed_operands(original_function, &control.operands, &support);
            let next = rows.entry(nodes[control.function.0].clone()).or_default();
            if let Some(parts) = support.alternatives.get(root) {
                next.insert(RoutedStackRow {
                    operands,
                    stack: support.states[root.0],
                    partitions: parts.clone(),
                });
            }
        }
        Ok(rows)
    }

    fn site_witnesses(
        &self,
        result: &FiniteLanguages,
        transfer_index: impl Fn(TransferIndex) -> TransferIndex,
    ) -> Vec<WitnessLayout> {
        result
            .reached
            .iter()
            .map(|hit| {
                let source = &result.controls[hit.source.0];
                let index = transfer_index(hit.transfer);
                let slots = &self.graph.functions[self.graph.transfers[index.0].from.0].live;
                let recipes = &self.recipes[index.0];
                recipes
                    .iter()
                    .map(|recipe| {
                        let operands = recipe
                            .operands
                            .iter()
                            .enumerate()
                            .map(|(index, term)| {
                                if let Some(previous) = recipe.operands[..index]
                                    .iter()
                                    .position(|other| reads_same_value(*other, *term))
                                {
                                    return SiteOperand::SameValue(previous);
                                }
                                match *term {
                                    Term::Label(label) if recipes.iter().any(|r| r.label == label) => {
                                        SiteOperand::Local(label)
                                    }
                                    Term::Label(label) => SiteOperand::Label(label),
                                    Term::Argument(index) => {
                                        SiteOperand::Label(source.operands[slots.binary_search(&index).unwrap()])
                                    }
                                    Term::Cell(index) => SiteOperand::Label(hit.heads[index.0]),
                                }
                            })
                            .collect();
                        (recipe.label, operands)
                    })
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
            })
            .filter(|layout| !layout.is_empty())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    fn materialize_label_support(
        &self,
        tel: &impl Telemetry,
        world: &mut World,
        witnesses: Vec<WitnessLayout>,
        candidates: BTreeSet<LabelId>,
    ) -> Result<Rc<[LabelAnswer]>, StackProofFailure> {
        let key = LabelMaterialization {
            requested: candidates.into_iter().collect(),
            witnesses,
        };
        if let Some(answer) = self.materialized.borrow().data.get(&key) {
            return Ok(answer.clone());
        }

        let labels = self
            .labels
            .iter()
            .map(|label| match label {
                StackLabel::Ground(_) => DataLabel::Ground(category(world.types_mut(), label).unwrap()),
                StackLabel::Kind(ty) => DataLabel::WholeKind(*ty),
                StackLabel::Empty => DataLabel::Empty,
                StackLabel::EmptyMap => DataLabel::EmptyMap,
                StackLabel::Site(SiteKind::Cons) => DataLabel::Cons,
                StackLabel::Site(SiteKind::Tuple(_)) => DataLabel::Tuple,
                StackLabel::Site(SiteKind::Primitive(operation)) => DataLabel::Primitive(*operation),
                StackLabel::Site(SiteKind::Map) => DataLabel::Map,
                StackLabel::Callable(ty) => DataLabel::WholeKind(*ty),
            })
            .collect::<Vec<_>>();
        let records = witness_records(&key.witnesses);
        let data = data::materialize_with_optional(tel, world.types_mut(), &labels, &records, &[], &key.requested)
            .map_err(StackProofFailure::Data)?;
        let answer: Rc<[_]> = (0..self.labels.len())
            .map(|id| data.get(&LabelId(id)).copied())
            .collect();
        self.materialized.borrow_mut().data.insert(key, answer.clone());
        Ok(answer)
    }

    pub(super) fn solve(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        from: FunctionId,
    ) -> Result<StackRelation, StackProofFailure> {
        let targets = (0..self.functions.len()).map(FiniteFunction).collect::<Vec<_>>();
        let languages = self
            .graph
            .solve_with_publications(&self.widths, &targets)
            .map_err(StackProofFailure::Stack)?;
        self.typed_publications(world, tel, from, &languages)
    }

    fn typed_publications(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        from: FunctionId,
        result: &FiniteLanguages,
    ) -> Result<StackRelation, StackProofFailure> {
        let publications = &result.publications;
        let roots = publications.iter().map(|publication| publication.root).collect();
        let optional = publications
            .iter()
            .flat_map(|publication| {
                [
                    &result.controls[publication.source.0],
                    &result.controls[publication.target.0],
                ]
            })
            .flat_map(|control| control.operands.iter().copied())
            .collect();
        let witnesses = self.site_witnesses(result, |index| index);
        let support = self.stack_support(world, tel, from, result, roots, optional, witnesses)?;

        let mut sites = self
            .known_sites
            .iter()
            .map(|&site| (site, BTreeSet::new()))
            .collect::<BTreeMap<_, _>>();
        for publication in publications {
            let site = self.sites_by_transfer[publication.transfer.0];
            // An unavailable type for a saved stack element does not erase
            // the finite control's scalar operands or its reachability.
            let stacks = support.alternatives.get(&publication.root);
            let source = &result.controls[publication.source.0];
            let target = &result.controls[publication.target.0];
            let source_operands = self.typed_operands(source.function, &source.operands, &support);
            let operands = self.typed_operands(target.function, &target.operands, &support);
            let written = self.graph.transfers[publication.transfer.0].prefix.len();
            let available_stacks = stacks.into_iter().flatten().copied().map(Some);
            let fallback = stacks.is_none().then_some(None);
            sites
                .get_mut(&site)
                .unwrap()
                .extend(available_stacks.chain(fallback).map(|stack| PublishedStackRow {
                    source_operands: source_operands.clone(),
                    destination: TypedStackRow {
                        operands: operands.clone(),
                        stack,
                    },
                    written,
                    popped: self.graph.transfers[publication.transfer.0].retain,
                }));
        }
        Ok(StackRelation {
            routes: Default::default(),
            native: None,
            scalars: Default::default(),
            sites: sites
                .into_iter()
                .map(|(site, rows)| (site, rows.into_iter().collect()))
                .collect(),
        })
    }

    fn typed_operands(
        &self,
        function: FiniteFunction,
        operands: &[LabelId],
        support: &StackSupport,
    ) -> Vec<(ArgumentSlot, Option<Ty>)> {
        self.graph.functions[function.0]
            .live
            .iter()
            .copied()
            .zip(
                operands
                    .iter()
                    .map(|label| support.labels[label.0].and_then(Result::ok)),
            )
            .collect()
    }

    /// Each root whose labels do not all materialize is dropped and reported
    /// as `stack_root.dropped`, lending the function the solve starts from,
    /// the decline that left the first of its labels without a type, and the
    /// label table that decline indexes.
    #[allow(clippy::too_many_arguments)]
    fn stack_support(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        from: FunctionId,
        result: &FiniteLanguages,
        site_roots: BTreeSet<EquationId>,
        mut optional: BTreeSet<LabelId>,
        witnesses: Vec<WitnessLayout>,
    ) -> Result<StackSupport, StackProofFailure> {
        let site_labels = site_roots
            .into_iter()
            .map(|root| {
                let mut labels = BTreeSet::new();
                stack_labels(result, std::iter::once(root), &mut labels);
                optional.extend(labels.iter().copied());
                (root, labels)
            })
            .collect::<Vec<_>>();
        let labels = self.materialize_label_support(tel, world, witnesses, optional)?;
        let roots = site_labels
            .into_iter()
            .filter(
                |(_, needed)| match needed.iter().find_map(|label| declined(&labels, *label)) {
                    None => true,
                    Some(decline) => {
                        tel.raw_event3(STACK_ROOT_DROPPED, &from, decline, &self.labels);
                        false
                    }
                },
            )
            .map(|(root, _)| root);
        let types = world.types_mut();
        let none = types.none();
        let table = labels
            .iter()
            .map(|answer| answer.and_then(Result::ok).unwrap_or(none))
            .collect::<Vec<_>>();
        let cached = self
            .materialized
            .borrow()
            .stacks
            .get(result.stacks.equations.as_slice())
            .and_then(|inputs| inputs.get(table.as_slice()))
            .cloned();
        let states = match cached {
            Some(states) => states,
            None => {
                let states: Rc<[_]> = result
                    .stacks
                    .materialize_equations(types, &table)
                    .map_err(StackProofFailure::Stack)?
                    .into();
                self.materialized
                    .borrow_mut()
                    .stacks
                    .entry(result.stacks.equations.clone())
                    .or_default()
                    .insert(table.clone(), states.clone());
                states
            }
        };
        let empty = types.empty_list();
        let alternatives = roots
            .map(|root| {
                let equation = &result.stacks.equations[root.0];
                let mut parts = Vec::new();
                if equation.empty {
                    parts.push(empty);
                }
                parts.extend(
                    equation
                        .cells
                        .iter()
                        .map(|&(label, tail)| types.cons_cell(table[label.0], states[tail.0])),
                );
                (root, parts)
            })
            .collect();
        Ok(StackSupport {
            labels,
            alternatives,
            states,
        })
    }
}

fn reads_same_value(left: Term, right: Term) -> bool {
    match (left, right) {
        (Term::Argument(a), Term::Argument(b)) => a == b,
        (Term::Cell(a), Term::Cell(b)) => a == b,
        _ => false,
    }
}

fn stack_labels(result: &FiniteLanguages, roots: impl Iterator<Item = EquationId>, requested: &mut BTreeSet<LabelId>) {
    let mut pending = roots.collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    while let Some(eq) = pending.pop() {
        if seen.insert(eq) {
            for &(label, next) in &result.stacks.equations[eq.0].cells {
                requested.insert(label);
                pending.push(next);
            }
        }
    }
}

/// The refusal for an operand whose value has no label.
fn unlabeled(place: OperandPlace, value: &Value) -> StackProofFailure {
    StackProofFailure::UnsupportedFiniteOperand {
        place,
        value: value.clone(),
    }
}

fn witness_records(layouts: &[WitnessLayout]) -> Vec<SiteRecord> {
    layouts
        .iter()
        .enumerate()
        .flat_map(|(witness, rows)| {
            rows.iter().map(move |(label, operands)| SiteRecord {
                witness,
                label: *label,
                operands: operands.clone(),
            })
        })
        .collect()
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Site {
    function: FunctionId,
    entry: ControlEntryId,
    path: Vec<usize>,
}

impl Site {
    fn operand(&self, index: usize) -> Self {
        let mut path = self.path.clone();
        path.push(index);
        Self {
            function: self.function,
            entry: self.entry,
            path,
        }
    }
}

struct Symbols {
    sites: HashMap<(Site, SiteKind), LabelId>,
    labels: Vec<StackLabel>,
    ordinary: HashMap<Value, LabelId>,
}

impl Symbols {
    fn push(&mut self, label: StackLabel) -> LabelId {
        let id = LabelId(self.labels.len());
        self.labels.push(label);
        id
    }

    /// The label of a value that is not a constructor site, when the solver
    /// has one for it.
    fn ordinary(&mut self, value: &Value) -> Option<LabelId> {
        let normalized;
        let value = if let Value::Literal(g) = value {
            normalized = Value::Literal(runtime_literal(g));
            &normalized
        } else {
            value
        };
        if let Some(&id) = self.ordinary.get(value) {
            return Some(id);
        }
        let label = match value {
            Value::Literal(g) => StackLabel::Ground(g.clone()),
            Value::Kind(ty) => StackLabel::Kind(*ty),
            Value::Empty => StackLabel::Empty,
            Value::Map(entries) if entries.is_empty() => StackLabel::EmptyMap,
            Value::Callable(_, _, ty) => StackLabel::Callable(*ty),
            _ => return None,
        };
        let id = self.push(label);
        self.ordinary.insert(value.clone(), id);
        Some(id)
    }

    fn term(&mut self, value: &Value, site: Site, recipes: &mut Vec<Recipe>) -> Result<Term, StackProofFailure> {
        let (kind, values) = match value {
            Value::Argument(index) => return Ok(Term::Argument(*index)),
            Value::Cell(index) => return Ok(Term::Cell(*index)),
            Value::Tuple(fields) => (SiteKind::Tuple(fields.len()), fields.iter().collect::<Vec<_>>()),
            Value::Cons(pair) => (SiteKind::Cons, vec![&pair.0, &pair.1]),
            Value::Map(fields) if !fields.is_empty() => (
                SiteKind::Map,
                fields.iter().flat_map(|(key, value)| [key, value]).collect(),
            ),
            Value::Primitive(operation, arg) => (SiteKind::Primitive(*operation), vec![arg.as_ref()]),
            _ => {
                return self.ordinary(value).map(Term::Label).ok_or_else(|| {
                    unlabeled(
                        OperandPlace::Call {
                            function: site.function,
                            entry: site.entry,
                            path: site.path,
                        },
                        value,
                    )
                });
            }
        };
        let operands = values
            .into_iter()
            .enumerate()
            .map(|(index, value)| self.term(value, site.operand(index), recipes))
            .collect::<Result<_, _>>()?;
        let key = (site, kind);
        let label = match self.sites.get(&key) {
            Some(&label) => label,
            None => {
                let label = self.push(StackLabel::Site(kind));
                self.sites.insert(key, label);
                label
            }
        };
        recipes.push(Recipe { label, operands });
        Ok(Term::Label(label))
    }
}

fn field(operands: &[Value], slot: ArgumentSlot) -> Result<&Value, StackProofFailure> {
    operands.get(slot.0).ok_or(StackProofFailure::OperandIndexOutOfRange)
}

fn stack_parts(mut value: &Value) -> (Vec<&Value>, &Value) {
    let mut heads = Vec::new();
    while let Value::Cons(pair) = value {
        heads.push(&pair.0);
        value = &pair.1;
    }
    (heads, value)
}

fn arguments(value: &Value, live: &mut BTreeSet<ArgumentSlot>) {
    match value {
        Value::Argument(index) => {
            live.insert(*index);
        }
        Value::Tuple(fields) => fields.iter().for_each(|value| arguments(value, live)),
        Value::Cons(pair) => {
            arguments(&pair.0, live);
            arguments(&pair.1, live);
        }
        Value::Map(fields) => fields.iter().for_each(|(key, value)| {
            arguments(key, live);
            arguments(value, live);
        }),
        Value::Primitive(_, value) => arguments(value, live),
        _ => {}
    }
}

fn liveness(
    carriers: &BTreeMap<FunctionId, ArgumentSlot>,
    edges: &[Edge],
    observe: &[(FunctionId, ArgumentSlot)],
) -> Result<BTreeMap<FunctionId, BTreeSet<ArgumentSlot>>, StackProofFailure> {
    let mut live = carriers
        .keys()
        .map(|&function| (function, BTreeSet::new()))
        .collect::<BTreeMap<_, _>>();
    for &(function, index) in observe {
        live.get_mut(&function)
            .ok_or(StackProofFailure::ObservedFunctionOutsideGraph)?
            .insert(index);
    }
    for edge in edges {
        if !carriers.contains_key(&edge.destination) {
            return Err(StackProofFailure::EdgeDestinationOutsideGraph);
        }
        let source = live
            .get_mut(&edge.source)
            .ok_or(StackProofFailure::EdgeSourceOutsideGraph)?;
        for Guard(subject, _, _) in &edge.tests {
            if let (Value::Argument(index), _) = tested_place(subject) {
                source.insert(*index);
            }
        }
    }
    loop {
        let mut changed = false;
        for edge in edges {
            let target = &live[&edge.destination];
            let mut reads = BTreeSet::new();
            for index in target.iter().copied().chain([carriers[&edge.destination]]) {
                arguments(field(&edge.operands, index)?, &mut reads);
            }
            let source = live.get_mut(&edge.source).unwrap();
            let before = source.len();
            source.extend(reads);
            changed |= source.len() != before;
        }
        if !changed {
            break;
        }
    }
    if live.iter().any(|(function, slots)| slots.contains(&carriers[function])) {
        return Err(StackProofFailure::CarrierInFiniteControl);
    }
    Ok(live)
}

fn category(types: &mut Types, label: &StackLabel) -> Option<Ty> {
    Some(match label {
        StackLabel::Ground(value) => ground_type(types, value),
        StackLabel::Empty => types.empty_list(),
        StackLabel::Kind(ty) => *ty,
        StackLabel::Callable(ty) => *ty,
        StackLabel::EmptyMap | StackLabel::Site(SiteKind::Map) => types.map_top(),
        StackLabel::Site(SiteKind::Primitive(operation)) => return operation.image_kind(types),
        StackLabel::Site(SiteKind::Cons) => {
            let any = types.any();
            types.cons_cell(any, any)
        }
        StackLabel::Site(SiteKind::Tuple(arity)) => tuple_of(types, *arity),
    })
}

/// Every tuple of `arity` fields.
fn tuple_of(types: &mut Types, arity: usize) -> Ty {
    let any = types.any();
    types.tuple(&vec![any; arity])
}

fn verdict(types: &mut Types, label: &StackLabel, region: &Region<Ty>) -> GuardAnswer {
    match region {
        Region::Type(guard) => category(types, label)
            .map(|ty| GuardAnswer::of_type(types, &ty, guard))
            .unwrap_or(GuardAnswer::Unknown),
        Region::Equal(ComparisonValue::Const(value)) => match label {
            StackLabel::Ground(actual) => GuardAnswer::proven(*actual == runtime_literal(value)),
            StackLabel::Site(_) | StackLabel::Empty | StackLabel::EmptyMap | StackLabel::Callable(..) => {
                GuardAnswer::Fails
            }
            StackLabel::Kind(_) => category(types, label)
                .zip(category(types, &StackLabel::Ground(value.clone())))
                .filter(|(actual, singleton)| types.is_disjoint(actual, singleton))
                .map_or(GuardAnswer::Unknown, |_| GuardAnswer::Fails),
        },
        Region::List(kind) => match label {
            StackLabel::Empty => GuardAnswer::proven(matches!(kind, ListRegion::Empty)),
            StackLabel::Site(SiteKind::Cons) => GuardAnswer::proven(matches!(kind, ListRegion::Cons)),
            StackLabel::Kind(_) => GuardAnswer::Unknown,
            StackLabel::Site(SiteKind::Primitive(operation)) => operation
                .image_kind(types)
                .filter(|image| {
                    let lists = types.any_list();
                    types.is_disjoint(image, &lists)
                })
                .map_or(GuardAnswer::Unknown, |_| GuardAnswer::Fails),
            _ => GuardAnswer::Fails,
        },
        Region::TupleArity(arity) => category(types, label)
            .map(|ty| {
                let tuples = tuple_of(types, *arity as usize);
                GuardAnswer::of_type(types, &ty, &tuples)
            })
            .unwrap_or(GuardAnswer::Unknown),
        _ => GuardAnswer::Unknown,
    }
}

/// The decline that left `label` without a type, if it has none. A root's
/// labels are all asked for, so an unasked label here is a solver fault.
fn declined(answers: &[LabelAnswer], label: LabelId) -> Option<&DataError> {
    answers[label.0]
        .as_ref()
        .expect("every label a root needs is asked for")
        .as_ref()
        .err()
}

/// The cycle's labels and, for each constructor site, the operands of every
/// construction of it. One site can be reached with different operands, so
/// what it writes is known only by all of its constructions together.
struct Written<'a> {
    labels: &'a [StackLabel],
    constructions: Vec<Vec<&'a [Term]>>,
}

impl<'a> Written<'a> {
    fn new(labels: &'a [StackLabel], recipes: impl Iterator<Item = &'a Recipe>) -> Self {
        let mut constructions = vec![Vec::new(); labels.len()];
        for recipe in recipes {
            constructions[recipe.label.0].push(recipe.operands.as_slice());
        }
        Self { labels, constructions }
    }

    /// What `region` says of the value `path` leads to inside `label`: the
    /// label itself for an empty path, otherwise the field of a tuple site
    /// that every construction of it writes as a label with one answer.
    fn verdict(&self, types: &mut Types, label: LabelId, path: &[usize], region: &Region<Ty>) -> GuardAnswer {
        let Some((field, rest)) = path.split_first() else {
            return verdict(types, &self.labels[label.0], region);
        };
        if !matches!(self.labels[label.0], StackLabel::Site(SiteKind::Tuple(_))) {
            return GuardAnswer::Unknown;
        }
        let mut answers = self.constructions[label.0]
            .iter()
            .map(|fields| match fields.get(*field) {
                Some(Term::Label(written)) => self.verdict(types, *written, rest, region),
                _ => GuardAnswer::Unknown,
            });
        let first = answers.next().unwrap_or(GuardAnswer::Unknown);
        if answers.all(|answer| answer == first) {
            first
        } else {
            GuardAnswer::Unknown
        }
    }

    /// The labels a place may hold on the branch taken when the test of
    /// `region` at `path` inside it comes out as `pass`.
    fn permitted(&self, types: &mut Types, path: &[usize], region: &Region<Ty>, pass: bool) -> Vec<LabelId> {
        (0..self.labels.len())
            .map(LabelId)
            .filter(|label| !self.verdict(types, *label, path, region).rules_out(pass))
            .collect()
    }
}

/// The value a guard's subject reads and the fields it follows inside it.
fn tested_place(mut subject: &Value) -> (&Value, Vec<usize>) {
    let mut path = Vec::new();
    while let Value::Primitive(Primitive::Field(field), whole) = subject {
        path.push(*field);
        subject = whole;
    }
    path.reverse();
    (subject, path)
}

fn present(offset: usize) -> SignedPrefix {
    SignedPrefix {
        offset,
        cells: vec![MatchCell::Any],
        exact: false,
        positive: true,
    }
}

fn guards(
    types: &mut Types,
    written: &Written,
    tests: &[Guard],
    mut transfer: Transfer,
) -> Result<Vec<Transfer>, StackProofFailure> {
    let labels = written.labels;
    let mut cells = BTreeMap::<CellIndex, (Vec<LabelId>, bool)>::new();
    for Guard(subject, region, pass) in tests {
        let (place, path) = tested_place(subject);
        match place {
            Value::Stack(offset) if path.is_empty() => {
                let mut test = present(offset.0);
                test.positive = *pass;
                match region {
                    Region::List(ListRegion::Empty) => {
                        test.cells.clear();
                        test.exact = true;
                    }
                    Region::List(ListRegion::Cons) => {}
                    _ => return Err(StackProofFailure::UnsupportedStackGuard),
                }
                transfer.stack.push(test);
            }
            Value::Argument(argument) => transfer.operands.push(OperandFilter {
                argument: *argument,
                permitted: written.permitted(types, &path, region, *pass),
            }),
            Value::Cell(index) => {
                let allowed = written.permitted(types, &path, region, *pass);
                // Most projected questions fail if the cell cannot be
                // resolved. A general guard can read other subjects.
                let admits_absence = !pass || matches!(region, Region::Guard(_));
                cells
                    .entry(*index)
                    .and_modify(|(previous, can_be_absent)| {
                        previous.retain(|label| allowed.binary_search(label).is_ok());
                        *can_be_absent &= admits_absence;
                    })
                    .or_insert((allowed, admits_absence));
            }
            _ => return Err(StackProofFailure::UnsupportedGuardSubject),
        }
    }
    let required_length = transfer
        .stack
        .iter()
        .filter(|test| test.positive)
        .filter_map(|test| test.offset.checked_add(test.cells.len()))
        .max()
        .unwrap_or(0);
    let last_required_cell = cells
        .iter()
        .rev()
        .find_map(|(&offset, (_, admits_absence))| (!admits_absence).then_some(offset));
    let mut alternatives = vec![transfer];
    let mut missing = Vec::new();
    for (offset, (allowed, admits_absence)) in cells {
        // Once this cell is absent, every later cell is absent as well.
        if admits_absence && offset.0 >= required_length && last_required_cell.is_none_or(|required| required < offset)
        {
            missing.extend(alternatives.iter().cloned().map(|mut branch| {
                branch.stack.push(SignedPrefix {
                    positive: false,
                    ..present(offset.0)
                });
                branch
            }));
        }
        if allowed.len() == labels.len() {
            for transfer in &mut alternatives {
                transfer.stack.push(present(offset.0));
            }
        } else {
            alternatives = alternatives
                .into_iter()
                .flat_map(|transfer| {
                    allowed.iter().map(move |label| {
                        let mut transfer = transfer.clone();
                        transfer.stack.push(SignedPrefix {
                            cells: vec![MatchCell::Exact(*label)],
                            ..present(offset.0)
                        });
                        transfer
                    })
                })
                .collect();
        }
    }
    alternatives.extend(missing);
    Ok(alternatives)
}

pub(super) fn build(
    world: &mut World,
    carriers: &BTreeMap<FunctionId, ArgumentSlot>,
    edges: &[Edge],
    entry: &Entry,
    observe: &[(FunctionId, ArgumentSlot)],
) -> Result<Adapted, StackProofFailure> {
    let live = liveness(carriers, edges, observe)?;
    if edges
        .iter()
        .any(|edge| edge.operands.len() != world.function_arity(edge.destination))
        || !carriers.contains_key(&entry.function)
        || entry.operands.len() != world.function_arity(entry.function)
    {
        return Err(StackProofFailure::OperandCountDiffersFromArity);
    }
    let functions = carriers.keys().copied().collect::<Vec<_>>();
    for (&function, &carrier) in carriers {
        let arity = world.function_arity(function);
        if carrier.0 >= arity || live[&function].iter().any(|&index| index.0 >= arity) {
            return Err(StackProofFailure::OperandOutsideArity);
        }
    }
    let ids = functions
        .iter()
        .enumerate()
        .map(|(index, &f)| (f, FiniteFunction(index)))
        .collect::<BTreeMap<_, _>>();
    let mut symbols = Symbols {
        sites: HashMap::default(),
        labels: Vec::new(),
        ordinary: HashMap::default(),
    };
    let carrier = *carriers
        .get(&entry.function)
        .ok_or(StackProofFailure::EntryOutsideGraph)?;
    let (heads, tail) = stack_parts(field(&entry.operands, carrier)?);
    if *tail != Value::Empty {
        return Err(StackProofFailure::EntryStackNotFiniteList);
    }
    let seed = FiniteSeed {
        function: ids[&entry.function],
        operands: live[&entry.function]
            .iter()
            .map(|&i| {
                let value = field(&entry.operands, i)?;
                symbols
                    .ordinary(value)
                    .ok_or_else(|| unlabeled(OperandPlace::SeedArgument(i), value))
            })
            .collect::<Result<_, _>>()?,
        stack: heads
            .into_iter()
            .enumerate()
            .map(|(depth, head)| {
                symbols
                    .ordinary(head)
                    .ok_or_else(|| unlabeled(OperandPlace::SeedCell(depth), head))
            })
            .collect::<Result<_, _>>()?,
    };
    let mut pending = Vec::new();
    let mut constructions = Vec::new();
    for edge in edges {
        let carrier = carriers[&edge.destination];
        let (heads, tail) = stack_parts(field(&edge.operands, carrier)?);
        let Value::Stack(CellIndex(retain)) = *tail else {
            return Err(StackProofFailure::OutgoingStackReplacesSuffix);
        };
        let mut recipes = Vec::new();
        let site = Site {
            function: edge.source,
            entry: edge.site,
            path: Vec::new(),
        };
        let prefix = heads
            .into_iter()
            .enumerate()
            .map(|(index, head)| symbols.term(head, site.operand(carrier.0).operand(index), &mut recipes))
            .collect::<Result<_, _>>()?;
        let destination = live[&edge.destination]
            .iter()
            .map(|&i| symbols.term(field(&edge.operands, i)?, site.operand(i.0), &mut recipes))
            .collect::<Result<_, _>>()?;
        let read_cells = recipes
            .iter()
            .flat_map(|recipe| &recipe.operands)
            .filter_map(|term| {
                if let Term::Cell(index) = term {
                    Some(*index)
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
        let width = read_cells.last().map_or(0, |index| index.0 + 1);
        let stack = read_cells.into_iter().map(|index| present(index.0)).collect();
        pending.push((
            edge,
            Transfer {
                from: ids[&edge.source],
                to: ids[&edge.destination],
                operands: Vec::new(),
                stack,
                destination,
                prefix,
                retain,
            },
            width,
        ));
        constructions.push(recipes);
    }

    let written = Written::new(&symbols.labels, constructions.iter().flatten());
    let mut recipes_by_transfer = Vec::new();
    let mut sites_by_transfer = Vec::new();
    let mut known_sites = BTreeSet::new();
    let mut widths = Vec::new();
    let mut transfers = Vec::new();
    for ((edge, transfer, width), recipes) in pending.into_iter().zip(&constructions) {
        let site = PublishingSite {
            source: edge.source,
            entry: edge.site,
            destination: edge.destination,
        };
        known_sites.insert(site);
        for transfer in guards(world.types_mut(), &written, &edge.tests, transfer)? {
            transfers.push(transfer);
            sites_by_transfer.push(site);
            widths.push(width);
            recipes_by_transfer.push(recipes.clone());
        }
    }
    let graph = FiniteGraph {
        labels: symbols.labels.len(),
        functions: functions
            .iter()
            .map(|f| Function {
                live: live[f].iter().copied().collect(),
            })
            .collect(),
        seed,
        transfers,
    };
    Ok(Adapted {
        materialized: Default::default(),
        graph,
        functions,
        labels: symbols.labels,
        widths,
        recipes: recipes_by_transfer,
        sites_by_transfer,
        known_sites,
    })
}

#[cfg(test)]
#[path = "adapter_test.rs"]
mod adapter_test;
