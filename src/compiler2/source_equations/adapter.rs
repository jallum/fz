//! Finite symbolic operands and witness-local constructor evidence for lowered transfers.
use super::lower::{Edge, Guard, GuardAnswer, SolverPrimitive, StackProofFailure, Value, runtime_literal};
use super::stack::data::{self, DataLabel, SiteOperand, SiteRecord};
use super::stack::{
    EquationId, FiniteGraph, FiniteLanguages, FiniteSeed, Function, FunctionId as FiniteFunction, LabelId, MatchCell,
    OperandFilter, SeedIndex, SignedPrefix, Term, Transfer, TransferIndex,
};
use crate::compiler2::{ControlEntryId, FunctionId, Ty, World};
use crate::dispatch_matrix::{ComparisonValue, ListRegion, Region};
use crate::fast_hash::HashMap;
use crate::ground_value::GroundValue;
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
enum SiteKind {
    Tuple,
    Cons,
    Map,
    Reverse,
    FromList,
}

#[derive(Clone, Debug)]
enum Label {
    Ground(GroundValue),
    Empty,
    Kind(Ty),
    Callable(usize),
    EmptyMap,
    Site(SiteKind),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::compiler2) struct TypedStackRow {
    pub operands: Vec<(usize, Option<Ty>)>,
    pub stack: Option<Ty>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::compiler2) struct RoutedStackRow {
    pub operands: Vec<(usize, Option<Ty>)>,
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
    pub source_operands: Vec<(usize, Option<Ty>)>,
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

struct StackSupport {
    labels: Rc<[Option<Ty>]>,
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
    data: HashMap<LabelMaterialization, Rc<[Option<Ty>]>>,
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
    labels: Vec<Label>,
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
        start: &crate::compiler2::ActivationKey,
        links: &BTreeSet<(
            crate::compiler2::ActivationKey,
            ControlEntryId,
            crate::compiler2::ActivationKey,
        )>,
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
            seeds: vec![FiniteSeed {
                function: FiniteFunction(0),
                ..self.graph.seeds[0].clone()
            }],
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
        let witnesses = self.site_witnesses(&result, |index| transfers[index.0], SeedIndex(0));
        let support = self.stack_support(world, &result, roots, labels, witnesses)?;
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
        seed: SeedIndex,
    ) -> Vec<WitnessLayout> {
        result
            .reached
            .iter()
            .filter(|hit| result.controls[hit.source.0].seed == seed)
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
                                    Term::Cell(index) => SiteOperand::Label(hit.heads[index]),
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
        world: &mut World,
        witnesses: Vec<WitnessLayout>,
        candidates: BTreeSet<LabelId>,
    ) -> Result<Rc<[Option<Ty>]>, StackProofFailure> {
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
                Label::Ground(_) => DataLabel::Ground(category(world, label).unwrap()),
                Label::Kind(ty) => DataLabel::WholeKind(*ty),
                Label::Empty => DataLabel::Empty,
                Label::EmptyMap => DataLabel::EmptyMap,
                Label::Site(SiteKind::Cons) => DataLabel::Cons,
                Label::Site(SiteKind::Tuple) => DataLabel::Tuple,
                Label::Site(SiteKind::Reverse) => DataLabel::Reverse,
                Label::Site(SiteKind::FromList) => DataLabel::FromList,
                Label::Site(SiteKind::Map) | Label::Callable(..) => DataLabel::Unsupported,
            })
            .collect::<Vec<_>>();
        let records = witness_records(&key.witnesses, SeedIndex(0));
        let data =
            data::materialize_with_optional(world.types_mut(), &labels, &records, SeedIndex(0), &[], &key.requested)
                .map_err(StackProofFailure::Data)?;
        let answer: Rc<[_]> = (0..self.labels.len())
            .map(|id| data.get(&LabelId(id)).copied())
            .collect();
        self.materialized.borrow_mut().data.insert(key, answer.clone());
        Ok(answer)
    }

    pub(super) fn solve(&self, world: &mut World) -> Result<Vec<StackRelation>, StackProofFailure> {
        let targets = (0..self.functions.len()).map(FiniteFunction).collect::<Vec<_>>();
        let languages = self
            .graph
            .solve_with_publications(&self.widths, &targets)
            .map_err(StackProofFailure::Stack)?;
        (0..self.graph.seeds.len())
            .map(|seed| self.typed_publications(world, &languages, SeedIndex(seed)))
            .collect()
    }

    fn typed_publications(
        &self,
        world: &mut World,
        result: &FiniteLanguages,
        seed: SeedIndex,
    ) -> Result<StackRelation, StackProofFailure> {
        let publications = result
            .publications
            .iter()
            .filter(|publication| result.controls[publication.source.0].seed == seed)
            .collect::<Vec<_>>();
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
        let witnesses = self.site_witnesses(result, |index| index, seed);
        let support = self.stack_support(world, result, roots, optional, witnesses)?;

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
    ) -> Vec<(usize, Option<Ty>)> {
        self.graph.functions[function.0]
            .live
            .iter()
            .copied()
            .zip(operands.iter().map(|label| support.labels[label.0]))
            .collect()
    }

    fn stack_support(
        &self,
        world: &mut World,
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
        let labels = self.materialize_label_support(world, witnesses, optional)?;
        let roots = site_labels
            .into_iter()
            .filter(|(_, needed)| needed.iter().all(|label| labels[label.0].is_some()))
            .map(|(root, _)| root);
        let types = world.types_mut();
        let none = types.none();
        let table = labels.iter().map(|value| value.unwrap_or(none)).collect::<Vec<_>>();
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
        (Term::Argument(a), Term::Argument(b)) | (Term::Cell(a), Term::Cell(b)) => a == b,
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

fn witness_records(layouts: &[WitnessLayout], seed: SeedIndex) -> Vec<SiteRecord> {
    layouts
        .iter()
        .enumerate()
        .flat_map(|(witness, rows)| {
            rows.iter().map(move |(label, operands)| SiteRecord {
                seed,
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
    labels: Vec<Label>,
    ordinary: HashMap<Value, LabelId>,
}

impl Symbols {
    fn push(&mut self, label: Label) -> LabelId {
        let id = LabelId(self.labels.len());
        self.labels.push(label);
        id
    }

    fn ordinary(&mut self, value: &Value) -> Result<LabelId, StackProofFailure> {
        let normalized;
        let value = if let Value::Literal(g) = value {
            normalized = Value::Literal(runtime_literal(g));
            &normalized
        } else {
            value
        };
        if let Some(&id) = self.ordinary.get(value) {
            return Ok(id);
        }
        let label = match value {
            Value::Literal(g) => Label::Ground(g.clone()),
            Value::Kind(ty) => Label::Kind(*ty),
            Value::Empty => Label::Empty,
            Value::Map(entries) if entries.is_empty() => Label::EmptyMap,
            Value::Callable(_, arity) => Label::Callable(*arity),
            _ => return Err(StackProofFailure::UnsupportedFiniteOperand),
        };
        let id = self.push(label);
        self.ordinary.insert(value.clone(), id);
        Ok(id)
    }

    fn term(&mut self, value: &Value, site: Site, recipes: &mut Vec<Recipe>) -> Result<Term, StackProofFailure> {
        let (kind, values) = match value {
            Value::Argument(index) => return Ok(Term::Argument(*index)),
            Value::Cell(index) => return Ok(Term::Cell(*index)),
            Value::Tuple(fields) => (SiteKind::Tuple, fields.iter().collect::<Vec<_>>()),
            Value::Cons(pair) => (SiteKind::Cons, vec![&pair.0, &pair.1]),
            Value::Map(fields) if !fields.is_empty() => (
                SiteKind::Map,
                fields.iter().flat_map(|(key, value)| [key, value]).collect(),
            ),
            Value::Primitive(SolverPrimitive::Reverse, arg) => (SiteKind::Reverse, vec![arg.as_ref()]),
            Value::Primitive(SolverPrimitive::FromList, arg) => (SiteKind::FromList, vec![arg.as_ref()]),
            _ => return self.ordinary(value).map(Term::Label),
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
                let label = self.push(Label::Site(kind));
                self.sites.insert(key, label);
                label
            }
        };
        recipes.push(Recipe { label, operands });
        Ok(Term::Label(label))
    }
}

fn field(operands: &[Value], index: usize) -> Result<&Value, StackProofFailure> {
    operands.get(index).ok_or(StackProofFailure::OperandIndexOutOfRange)
}

fn stack_parts(mut value: &Value) -> (Vec<&Value>, &Value) {
    let mut heads = Vec::new();
    while let Value::Cons(pair) = value {
        heads.push(&pair.0);
        value = &pair.1;
    }
    (heads, value)
}

fn arguments(value: &Value, live: &mut BTreeSet<usize>) {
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
    carriers: &BTreeMap<FunctionId, usize>,
    edges: &[Edge],
    observe: &[(FunctionId, usize)],
) -> Result<BTreeMap<FunctionId, BTreeSet<usize>>, StackProofFailure> {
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
            if let Value::Argument(index) = subject {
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

fn category(world: &mut World, label: &Label) -> Option<Ty> {
    let types = world.types_mut();
    Some(match label {
        Label::Ground(GroundValue::Int(_)) => types.int(),
        Label::Ground(GroundValue::Float(_)) => types.float(),
        Label::Ground(GroundValue::Atom(name)) => types.atom_lit(name),
        Label::Ground(GroundValue::Bool(value)) => types.bool_lit(*value),
        Label::Ground(GroundValue::Nil) => types.nil(),
        Label::Ground(GroundValue::Binary(_) | GroundValue::Utf8Binary(_)) => types.str_t(),
        Label::Empty => types.empty_list(),
        Label::Kind(ty) => *ty,
        Label::Callable(arity) => types.fun_of_arity(*arity),
        Label::EmptyMap | Label::Site(SiteKind::Map | SiteKind::FromList) => types.map_top(),
        Label::Site(SiteKind::Cons) => {
            let any = types.any();
            types.cons_cell(any, any)
        }
        Label::Site(SiteKind::Tuple | SiteKind::Reverse) => return None,
    })
}

fn verdict(world: &mut World, label: &Label, region: &Region<Ty>) -> GuardAnswer {
    match region {
        Region::Type(guard) => category(world, label)
            .map(|ty| {
                let types = world.types_mut();
                if types.is_subtype(&ty, guard) {
                    GuardAnswer::Holds
                } else if types.is_disjoint(&ty, guard) {
                    GuardAnswer::Fails
                } else {
                    GuardAnswer::Unknown
                }
            })
            .unwrap_or(GuardAnswer::Unknown),
        Region::Equal(ComparisonValue::Const(value)) => match label {
            Label::Ground(actual) => GuardAnswer::proven(*actual == runtime_literal(value)),
            Label::Site(SiteKind::Tuple | SiteKind::Cons | SiteKind::Map | SiteKind::Reverse | SiteKind::FromList)
            | Label::Empty
            | Label::EmptyMap
            | Label::Callable(..) => GuardAnswer::Fails,
            Label::Kind(_) => category(world, label)
                .zip(category(world, &Label::Ground(value.clone())))
                .filter(|(actual, singleton)| world.types_mut().is_disjoint(actual, singleton))
                .map_or(GuardAnswer::Unknown, |_| GuardAnswer::Fails),
        },
        Region::List(kind) => match label {
            Label::Empty => GuardAnswer::proven(matches!(kind, ListRegion::Empty)),
            Label::Site(SiteKind::Cons) => GuardAnswer::proven(matches!(kind, ListRegion::Cons)),
            Label::Kind(_) | Label::Site(SiteKind::Reverse) => GuardAnswer::Unknown,
            _ => GuardAnswer::Fails,
        },
        _ => GuardAnswer::Unknown,
    }
}

fn permitted(world: &mut World, labels: &[Label], region: &Region<Ty>, pass: bool) -> Vec<LabelId> {
    labels
        .iter()
        .enumerate()
        .filter_map(|(i, label)| (!verdict(world, label, region).rules_out(pass)).then_some(LabelId(i)))
        .collect()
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
    world: &mut World,
    labels: &[Label],
    tests: &[Guard],
    mut transfer: Transfer,
) -> Result<Vec<Transfer>, StackProofFailure> {
    let mut cells = BTreeMap::<usize, (Vec<LabelId>, bool)>::new();
    for Guard(subject, region, pass) in tests {
        match subject {
            Value::Stack(offset) => {
                let mut test = present(*offset);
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
                permitted: permitted(world, labels, region, *pass),
            }),
            Value::Cell(index) => {
                let allowed = permitted(world, labels, region, *pass);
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
        if admits_absence && offset >= required_length && last_required_cell.is_none_or(|required| required < offset) {
            missing.extend(alternatives.iter().cloned().map(|mut branch| {
                branch.stack.push(SignedPrefix {
                    positive: false,
                    ..present(offset)
                });
                branch
            }));
        }
        if allowed.len() == labels.len() {
            for transfer in &mut alternatives {
                transfer.stack.push(present(offset));
            }
        } else {
            alternatives = alternatives
                .into_iter()
                .flat_map(|transfer| {
                    allowed.iter().map(move |label| {
                        let mut transfer = transfer.clone();
                        transfer.stack.push(SignedPrefix {
                            cells: vec![MatchCell::Exact(*label)],
                            ..present(offset)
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
    carriers: &BTreeMap<FunctionId, usize>,
    edges: &[Edge],
    entries: &[Entry],
    observe: &[(FunctionId, usize)],
) -> Result<Adapted, StackProofFailure> {
    if entries.is_empty() {
        return Err(StackProofFailure::MissingEntryEvidence);
    }
    let live = liveness(carriers, edges, observe)?;
    if edges
        .iter()
        .any(|edge| edge.operands.len() != world.function_arity(edge.destination))
        || entries.iter().any(|entry| {
            !carriers.contains_key(&entry.function) || entry.operands.len() != world.function_arity(entry.function)
        })
    {
        return Err(StackProofFailure::OperandCountDiffersFromArity);
    }
    let functions = carriers.keys().copied().collect::<Vec<_>>();
    for (&function, &carrier) in carriers {
        let arity = world.function_arity(function);
        if carrier >= arity || live[&function].iter().any(|&index| index >= arity) {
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
    let mut seeds = Vec::new();
    for entry in entries {
        let function = entry.function;
        let carrier = *carriers.get(&function).ok_or(StackProofFailure::EntryOutsideGraph)?;
        let (heads, tail) = stack_parts(field(&entry.operands, carrier)?);
        if *tail != Value::Empty {
            return Err(StackProofFailure::EntryStackNotFiniteList);
        }
        seeds.push(FiniteSeed {
            function: ids[&function],
            operands: live[&function]
                .iter()
                .map(|&i| symbols.ordinary(field(&entry.operands, i)?))
                .collect::<Result<_, _>>()?,
            stack: heads
                .into_iter()
                .map(|head| symbols.ordinary(head))
                .collect::<Result<_, _>>()?,
        });
    }
    let mut pending = Vec::new();
    for edge in edges {
        let carrier = carriers[&edge.destination];
        let (heads, tail) = stack_parts(field(&edge.operands, carrier)?);
        let Value::Stack(retain) = *tail else {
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
            .map(|(index, head)| symbols.term(head, site.operand(carrier).operand(index), &mut recipes))
            .collect::<Result<_, _>>()?;
        let destination = live[&edge.destination]
            .iter()
            .map(|&i| symbols.term(field(&edge.operands, i)?, site.operand(i), &mut recipes))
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
        let width = read_cells.last().map_or(0, |index| index + 1);
        let stack = read_cells.into_iter().map(present).collect();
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
            recipes,
            width,
        ));
    }

    let mut recipes_by_transfer = Vec::new();
    let mut sites_by_transfer = Vec::new();
    let mut known_sites = BTreeSet::new();
    let mut widths = Vec::new();
    let mut transfers = Vec::new();
    for (edge, transfer, recipes, width) in pending {
        let site = PublishingSite {
            source: edge.source,
            entry: edge.site,
            destination: edge.destination,
        };
        known_sites.insert(site);
        for transfer in guards(world, &symbols.labels, &edge.tests, transfer)? {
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
        seeds,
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
