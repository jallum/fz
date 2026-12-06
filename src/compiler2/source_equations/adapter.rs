//! Finite symbolic operands and witness-local constructor evidence for lowered transfers.
use super::lower::{Edge, Guard, Value, runtime_literal};
use super::stack::data::{self, DataLabel, SiteOperand, SiteRecord};
use super::stack::{
    FiniteGraph, FiniteLanguages, FiniteSeed, Function, FunctionId as FiniteFunction, LabelId, MatchCell,
    OperandFilter, SignedPrefix, Term, Transfer,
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
    alternatives: BTreeMap<usize, Vec<Ty>>,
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

#[derive(Debug)]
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
    ) -> Result<super::ReceiverRows, String> {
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
                transfers.push(index);
            }
        }
        let result = graph
            .solve_with_observed_cells(&widths)
            .map_err(|error| error.to_string())?;
        let roots = result.stacks.entries.iter().copied().flatten().collect();
        let labels = result
            .controls
            .iter()
            .flat_map(|control| control.operands.iter().copied())
            .collect();
        let witnesses = self.site_witnesses(&result, |index| transfers[index], 0);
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
                    stack: support.states[*root],
                    partitions: parts.clone(),
                });
            }
        }
        Ok(rows)
    }

    fn site_witnesses(
        &self,
        result: &FiniteLanguages,
        transfer_index: impl Fn(usize) -> usize,
        seed: usize,
    ) -> Vec<WitnessLayout> {
        result
            .reached
            .iter()
            .filter(|hit| result.controls[hit.source.0].seed == seed)
            .map(|hit| {
                let source = &result.controls[hit.source.0];
                let index = transfer_index(hit.transfer);
                let slots = &self.graph.functions[self.graph.transfers[index].from.0].live;
                let recipes = &self.recipes[index];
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
    ) -> Result<Rc<[Option<Ty>]>, String> {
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
        let records = witness_records(&key.witnesses, 0);
        let data = data::materialize_with_optional(world.types_mut(), &labels, &records, 0, &[], &key.requested)
            .map_err(|error| format!("finite data equation: {error:?}"))?;
        let answer: Rc<[_]> = (0..self.labels.len())
            .map(|id| data.get(&LabelId(id)).copied())
            .collect();
        self.materialized.borrow_mut().data.insert(key, answer.clone());
        Ok(answer)
    }

    pub(super) fn solve(&self, world: &mut World) -> Result<Vec<StackRelation>, String> {
        let targets = (0..self.functions.len()).map(FiniteFunction).collect::<Vec<_>>();
        let languages = self
            .graph
            .solve_with_publications(&self.widths, &targets)
            .map_err(|error| error.to_string())?;
        (0..self.graph.seeds.len())
            .map(|seed| self.typed_publications(world, &languages, seed))
            .collect()
    }

    fn typed_publications(
        &self,
        world: &mut World,
        result: &FiniteLanguages,
        seed: usize,
    ) -> Result<StackRelation, String> {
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
            let site = self.sites_by_transfer[publication.transfer];
            // An unavailable type for a saved stack element does not erase
            // the finite control's scalar operands or its reachability.
            let stacks = support.alternatives.get(&publication.root);
            let source = &result.controls[publication.source.0];
            let target = &result.controls[publication.target.0];
            let source_operands = self.typed_operands(source.function, &source.operands, &support);
            let operands = self.typed_operands(target.function, &target.operands, &support);
            let written = self.graph.transfers[publication.transfer].prefix.len();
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
                    popped: self.graph.transfers[publication.transfer].retain,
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
        site_roots: BTreeSet<usize>,
        mut optional: BTreeSet<LabelId>,
        witnesses: Vec<WitnessLayout>,
    ) -> Result<StackSupport, String> {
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
                    .map_err(|error| error.to_string())?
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
                let equation = &result.stacks.equations[root];
                let mut parts = Vec::new();
                if equation.empty {
                    parts.push(empty);
                }
                parts.extend(
                    equation
                        .cells
                        .iter()
                        .map(|&(label, tail)| types.cons_cell(table[label.0], states[tail])),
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

fn stack_labels(result: &FiniteLanguages, roots: impl Iterator<Item = usize>, requested: &mut BTreeSet<LabelId>) {
    let mut pending = roots.collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    while let Some(eq) = pending.pop() {
        if seen.insert(eq) {
            for &(label, next) in &result.stacks.equations[eq].cells {
                requested.insert(label);
                pending.push(next);
            }
        }
    }
}

fn witness_records(layouts: &[WitnessLayout], seed: usize) -> Vec<SiteRecord> {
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

    fn ordinary(&mut self, value: &Value) -> Result<LabelId, &'static str> {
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
            _ => return Err("unsupported finite seed or scalar"),
        };
        let id = self.push(label);
        self.ordinary.insert(value.clone(), id);
        Ok(id)
    }

    fn term(&mut self, value: &Value, site: Site, recipes: &mut Vec<Recipe>) -> Result<Term, &'static str> {
        let (kind, values) = match value {
            Value::Argument(index) => return Ok(Term::Argument(*index)),
            Value::Cell(index) => return Ok(Term::Cell(*index)),
            Value::Tuple(fields) => (SiteKind::Tuple, fields.iter().collect::<Vec<_>>()),
            Value::Cons(pair) => (SiteKind::Cons, vec![&pair.0, &pair.1]),
            Value::Map(fields) if !fields.is_empty() => (
                SiteKind::Map,
                fields.iter().flat_map(|(key, value)| [key, value]).collect(),
            ),
            Value::Primitive("reverse", arg) => (SiteKind::Reverse, vec![arg.as_ref()]),
            Value::Primitive("from_list", arg) => (SiteKind::FromList, vec![arg.as_ref()]),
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

fn field(operands: &[Value], index: usize) -> Result<&Value, &'static str> {
    operands.get(index).ok_or("finite operand index out of range")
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
) -> Result<BTreeMap<FunctionId, BTreeSet<usize>>, &'static str> {
    let mut live = carriers
        .keys()
        .map(|&function| (function, BTreeSet::new()))
        .collect::<BTreeMap<_, _>>();
    for &(function, index) in observe {
        live.get_mut(&function)
            .ok_or("observed function outside stack graph")?
            .insert(index);
    }
    for edge in edges {
        if !carriers.contains_key(&edge.destination) {
            return Err("edge destination outside stack graph");
        }
        let source = live.get_mut(&edge.source).ok_or("edge source outside stack graph")?;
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
        return Err("stack carrier appears in finite operand control");
    }
    Ok(live)
}

fn category(world: &mut World, label: &Label) -> Option<Ty> {
    let types = world.types_mut();
    Some(match label {
        Label::Ground(GroundValue::Int(_)) => types.int(),
        Label::Ground(GroundValue::Float(_)) => types.float(),
        Label::Ground(GroundValue::Atom(name)) => types.atom_lit(name),
        Label::Ground(GroundValue::Bool(value)) => types.atom_lit(if *value { "true" } else { "false" }),
        Label::Ground(GroundValue::Nil) => types.atom_lit("nil"),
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

fn verdict(world: &mut World, label: &Label, region: &Region<Ty>) -> Result<Option<bool>, &'static str> {
    Ok(match region {
        Region::Type(guard) => category(world, label).and_then(|ty| {
            let types = world.types_mut();
            if types.is_subtype(&ty, guard) {
                Some(true)
            } else if types.is_disjoint(&ty, guard) {
                Some(false)
            } else {
                None
            }
        }),
        Region::Equal(ComparisonValue::Const(value)) => match label {
            Label::Ground(actual) => Some(*actual == runtime_literal(value)),
            Label::Site(SiteKind::Tuple | SiteKind::Cons | SiteKind::Map | SiteKind::Reverse | SiteKind::FromList)
            | Label::Empty
            | Label::EmptyMap
            | Label::Callable(..) => Some(false),
            Label::Kind(_) => category(world, label)
                .zip(category(world, &Label::Ground(value.clone())))
                .and_then(|(actual, singleton)| world.types_mut().is_disjoint(&actual, &singleton).then_some(false)),
        },
        Region::List(kind) => match label {
            Label::Empty => Some(matches!(kind, ListRegion::Empty)),
            Label::Site(SiteKind::Cons) => Some(matches!(kind, ListRegion::Cons)),
            Label::Kind(_) | Label::Site(SiteKind::Reverse) => None,
            _ => Some(false),
        },
        _ => None,
    })
}

fn permitted(
    world: &mut World,
    labels: &[Label],
    region: &Region<Ty>,
    pass: bool,
) -> Result<Vec<LabelId>, &'static str> {
    labels
        .iter()
        .enumerate()
        .filter_map(|(i, label)| match verdict(world, label, region) {
            Ok(Some(value)) if value != pass => None,
            Ok(_) => Some(Ok(LabelId(i))),
            Err(error) => Some(Err(error)),
        })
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
) -> Result<Vec<Transfer>, &'static str> {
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
                    _ => return Err("unsupported guard on whole stack suffix"),
                }
                transfer.stack.push(test);
            }
            Value::Argument(argument) => transfer.operands.push(OperandFilter {
                argument: *argument,
                permitted: permitted(world, labels, region, *pass)?,
            }),
            Value::Cell(index) => {
                let allowed = permitted(world, labels, region, *pass)?;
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
            _ => return Err("unsupported guarded expression"),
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
) -> Result<Adapted, &'static str> {
    if entries.is_empty() {
        return Err("stack graph requires external entry evidence");
    }
    let live = liveness(carriers, edges, observe)?;
    if edges
        .iter()
        .any(|edge| edge.operands.len() != world.function_arity(edge.destination))
        || entries.iter().any(|entry| {
            !carriers.contains_key(&entry.function) || entry.operands.len() != world.function_arity(entry.function)
        })
    {
        return Err("transfer or entry operand count differs from function arity");
    }
    let functions = carriers.keys().copied().collect::<Vec<_>>();
    for (&function, &carrier) in carriers {
        let arity = world.function_arity(function);
        if carrier >= arity || live[&function].iter().any(|&index| index >= arity) {
            return Err("stack or finite operand outside declared function arity");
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
        let carrier = *carriers.get(&function).ok_or("entry outside stack graph")?;
        let (heads, tail) = stack_parts(field(&entry.operands, carrier)?);
        if *tail != Value::Empty {
            return Err("entry stack must be a finite proper list");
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
            return Err("outgoing stack replaces the preserved suffix");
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
            recipes_by_transfer.push(
                recipes
                    .iter()
                    .map(|recipe| Recipe {
                        label: recipe.label,
                        operands: recipe.operands.clone(),
                    })
                    .collect(),
            );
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
mod tests {
    use super::super::lower::{ProofReads, templates};
    use super::*;
    use crate::compiler2::drive_harness::{FunctionCapture, assert_resolved, function_id};
    use crate::compiler2::{CodeSubmission, Compiler2, Job};
    use crate::telemetry::ConfiguredTelemetry;

    fn atom(name: &str) -> Value {
        Value::Literal(GroundValue::Atom(name.to_owned()))
    }

    #[test]
    fn guard_labels_respect_runtime_atom_equality_and_binary_alignment() {
        let mut world = World::new();
        let mut symbols = Symbols {
            sites: HashMap::default(),
            labels: Vec::new(),
            ordinary: HashMap::default(),
        };
        let truth = symbols.ordinary(&atom("true")).unwrap();
        let named_truth = symbols.ordinary(&Value::Literal(GroundValue::Bool(true))).unwrap();
        assert_eq!(truth, named_truth);
        let bytes = symbols
            .ordinary(&Value::Literal(GroundValue::Binary(vec![48])))
            .unwrap();
        let typed_bytes = symbols
            .ordinary(&Value::Literal(GroundValue::Utf8Binary(vec![48])))
            .unwrap();
        assert_eq!(bytes, typed_bytes);
        let types = world.types_mut();
        let binary = types.str_t();
        let broad_bits = types.bitstring();
        let partial_byte = types.bitstring_of_len(Some(1));
        let by_type = Region::Type(binary);
        assert_eq!(
            verdict(&mut world, &symbols.labels[bytes.0], &by_type).unwrap(),
            Some(true)
        );
        assert_eq!(
            verdict(&mut world, &Label::Kind(partial_byte), &by_type).unwrap(),
            Some(false)
        );
        assert_eq!(verdict(&mut world, &Label::Kind(broad_bits), &by_type).unwrap(), None);
        assert!(symbols.ordinary(&Value::Opaque).is_err());
    }

    #[test]
    fn a_negative_projected_test_also_accepts_a_missing_cell() {
        let mut world = World::new();
        let from = FiniteFunction(0);
        let to = FiniteFunction(1);
        let labels = [
            Label::Ground(GroundValue::Atom("wanted".into())),
            Label::Ground(GroundValue::Atom("other".into())),
        ];
        let transfers = guards(
            &mut world,
            &labels,
            &[Guard(
                Value::Cell(0),
                Region::Equal(ComparisonValue::Const(GroundValue::Atom("wanted".into()))),
                false,
            )],
            Transfer {
                from,
                to,
                operands: Vec::new(),
                stack: Vec::new(),
                destination: Vec::new(),
                prefix: Vec::new(),
                retain: 0,
            },
        )
        .unwrap();
        let graph = FiniteGraph {
            labels: labels.len(),
            functions: vec![Function { live: Vec::new() }, Function { live: Vec::new() }],
            seeds: [vec![], vec![LabelId(0)], vec![LabelId(1)]]
                .into_iter()
                .map(|stack| FiniteSeed {
                    function: from,
                    operands: Vec::new(),
                    stack,
                })
                .collect(),
            transfers,
        };
        let result = graph
            .solve_with_publications(&vec![0; graph.transfers.len()], &[to])
            .unwrap();
        let admitted = result
            .publications
            .iter()
            .map(|publication| result.controls[publication.target.0].seed)
            .collect::<BTreeSet<_>>();
        assert_eq!(admitted, BTreeSet::from([0, 2]));
    }

    #[test]
    fn typed_stack_rows_keep_control_operands_and_preserve_an_opaque_column() {
        let mut world = World::new();
        let function = FunctionId::from_coordinate(1);
        let f = FiniteFunction(0);
        let [initial, short, long, frame, opaque] = [0, 1, 2, 3, 4].map(LabelId);
        let labels = vec![
            Label::Ground(GroundValue::Atom("initial".into())),
            Label::Ground(GroundValue::Atom("short".into())),
            Label::Ground(GroundValue::Atom("long".into())),
            Label::Ground(GroundValue::Atom("frame".into())),
            Label::Callable(0),
        ];
        let transfer = |destination, length| Transfer {
            from: f,
            to: f,
            operands: vec![OperandFilter {
                argument: 1,
                permitted: vec![initial],
            }],
            stack: Vec::new(),
            destination: vec![Term::Label(destination), Term::Argument(3)],
            prefix: vec![Term::Label(frame); length],
            retain: 0,
        };
        let graph = FiniteGraph {
            labels: labels.len(),
            functions: vec![Function { live: vec![1, 3] }],
            seeds: vec![FiniteSeed {
                function: f,
                operands: vec![initial, opaque],
                stack: Vec::new(),
            }],
            transfers: vec![transfer(short, 1), transfer(long, 2)],
        };
        let adapted = Adapted {
            materialized: Default::default(),
            graph,
            functions: vec![function],
            labels,
            widths: vec![0, 0],
            recipes: vec![Vec::new(), Vec::new()],
            sites_by_transfer: [1, 2]
                .map(|site| PublishingSite {
                    source: function,
                    entry: ControlEntryId::from_u32(site),
                    destination: function,
                })
                .to_vec(),
            known_sites: [1, 2]
                .map(|site| PublishingSite {
                    source: function,
                    entry: ControlEntryId::from_u32(site),
                    destination: function,
                })
                .into_iter()
                .collect(),
        };
        let typed = adapted.solve(&mut world).unwrap();
        let rows = &typed[0].sites;
        let types = world.types_mut();
        let short = types.atom_lit("short");
        let long = types.atom_lit("long");
        let frame = types.atom_lit("frame");
        let nil = types.empty_list();
        let one = types.cons_cell(frame, nil);
        let two = types.cons_cell(frame, one);
        assert_eq!(rows.len(), 2);
        for (site, tag, expected, wrong) in [(1, short, one, two), (2, long, two, one)] {
            let site = PublishingSite {
                source: function,
                entry: ControlEntryId::from_u32(site),
                destination: function,
            };
            let [row] = rows[&site].as_slice() else {
                panic!("expected one reached site row");
            };
            assert_eq!(row.destination.operands, [(1, Some(tag)), (3, None)]);
            assert!(types.is_equivalent(&row.destination.stack.unwrap(), &expected));
            assert!(types.is_disjoint(&row.destination.stack.unwrap(), &wrong));
        }
    }

    #[test]
    fn publishing_sites_keep_sibling_stacks_separate_at_one_target_control() {
        let mut world = World::new();
        let source = FunctionId::from_coordinate(1);
        let destination = FunctionId::from_coordinate(2);
        let sites = [1, 2, 3, 4].map(|entry| PublishingSite {
            source,
            entry: ControlEntryId::from_u32(entry),
            destination,
        });
        let [input, output, frame, opaque] = [0, 1, 2, 3].map(LabelId);
        let transfer = |prefix| Transfer {
            from: FiniteFunction(0),
            to: FiniteFunction(1),
            operands: Vec::new(),
            stack: Vec::new(),
            destination: vec![Term::Label(output)],
            prefix,
            retain: 0,
        };
        let adapted = Adapted {
            materialized: Default::default(),
            graph: FiniteGraph {
                labels: 4,
                functions: vec![Function { live: vec![1] }, Function { live: vec![0] }],
                seeds: vec![FiniteSeed {
                    function: FiniteFunction(0),
                    operands: vec![input],
                    stack: Vec::new(),
                }],
                transfers: vec![
                    transfer(vec![Term::Label(frame)]),
                    transfer(vec![Term::Label(frame); 2]),
                    transfer(vec![Term::Label(opaque)]),
                    Transfer {
                        destination: vec![Term::Label(opaque)],
                        ..transfer(vec![Term::Label(opaque)])
                    },
                ],
            },
            functions: vec![source, destination],
            labels: vec![
                Label::Ground(GroundValue::Atom("input".into())),
                Label::Ground(GroundValue::Atom("output".into())),
                Label::Ground(GroundValue::Atom("frame".into())),
                Label::Callable(0),
            ],
            widths: vec![0; 4],
            recipes: vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            sites_by_transfer: vec![sites[0], sites[1], sites[3], sites[3]],
            known_sites: sites.into_iter().collect(),
        };
        // The aggregate destination additionally carries an unmaterializable
        // stack. That site cannot erase the siblings' independent proofs.
        let mut relations = adapted.solve(&mut world).unwrap();
        let sites_by_key = &relations[0].sites;
        let types = world.types_mut();
        let input = types.atom_lit("input");
        let output = types.atom_lit("output");
        let frame = types.atom_lit("frame");
        let nil = types.empty_list();
        let one = types.cons_cell(frame, nil);
        let two = types.cons_cell(frame, one);
        for (site, length, correct, wrong) in [(sites[0], 1, one, two), (sites[1], 2, two, one)] {
            let [row] = sites_by_key[&site].as_slice() else {
                panic!("expected one witnessed publication")
            };
            assert_eq!(row.source_operands, [(1, Some(input))]);
            assert_eq!(row.destination.operands, [(0, Some(output))]);
            assert_eq!(row.written, length);
            assert!(types.is_equivalent(&row.destination.stack.unwrap(), &correct));
            assert!(types.is_disjoint(&row.destination.stack.unwrap(), &wrong));
        }
        assert!(sites_by_key[&sites[2]].is_empty());
        let unknown_stack = &sites_by_key[&sites[3]];
        assert_eq!(unknown_stack.len(), 2);
        assert!(unknown_stack.iter().all(|row| row.destination.stack.is_none()));
        assert!(
            unknown_stack
                .iter()
                .any(|row| row.destination.operands == [(0, Some(output))])
        );
        assert!(unknown_stack.iter().any(|row| row.destination.operands == [(0, None)]));

        let genuine = types.atom_lit("genuine");
        let actual_key = types.union(output, genuine);
        let actual_stack = types.union(nil, one);
        let family = super::super::FamilyInputs {
            cycle: std::rc::Rc::new(super::super::Cycle {
                positions: BTreeMap::from([(source, 0), (destination, 1)]),
                consumers: vec![destination],
                preserved: BTreeSet::new(),
            }),
            seeds: vec![(
                crate::compiler2::ActivationKey::from_inputs(crate::compiler2::RootId::for_test(0), source, &[], types),
                Vec::new(),
                Some(std::rc::Rc::new(relations.remove(0))),
            )],
        };
        let (closed, rows) = family
            .publish(types, sites[3], |_| None, &[actual_key, actual_stack])
            .unwrap();
        assert_eq!(closed, None);
        assert!(
            rows.contains(&vec![actual_key, actual_stack]),
            "the wholly unknown alternative keeps the genuine key and nullable stack"
        );
        assert!(rows.contains(&vec![output, actual_stack]));
        // A known disjoint scalar cannot erase the unknown alternative.
        let genuine = types.atom_lit("genuine");
        let (closed, rows) = family.publish(types, sites[3], |_| None, &[genuine, nil]).unwrap();
        assert_eq!((closed, rows), (None, vec![vec![genuine, nil]]));
    }

    #[test]
    fn lowered_frame_keeps_the_saved_argument_across_push_and_pop() {
        let source = r#"
def walk(<<0, rest::binary>>, [] = xs, acc), do: walk(rest, [:frame, acc | xs], :inside)
def walk(<<1, rest::binary>>, [:frame, saved | tail], _), do: walk(rest, tail, saved)
def walk(<<>>, xs, acc), do: {xs, acc}
"#;
        let tel = ConfiguredTelemetry::new();
        let functions = FunctionCapture::new();
        functions.install(&tel);
        let mut compiler = Compiler2::new(tel);
        let source = compiler.submit_code(CodeSubmission {
            name: Some("native-lowered-adapter.fz".into()),
            text: source.into(),
        });
        assert_resolved(compiler.drive(), "source indexing");
        compiler.demand(Job::ScopeCode(source));
        assert_resolved(compiler.drive(), "function scope");
        let f = function_id(&functions, "walk", 3);
        compiler.demand(Job::LowerFunction(f));
        assert_resolved(compiler.drive(), "function lowering");
        let world = compiler.world_mut();
        let original = vec![Value::Kind(world.types_mut().str_t()), Value::Empty, atom("saved")];
        let entry = Entry {
            function: f,
            operands: original.clone(),
        };
        let carriers = BTreeMap::from([(f, 1)]);
        let (edges, _) = templates(world, &carriers, f, &original, &mut ProofReads::default()).unwrap();
        let adapted = build(world, &carriers, &edges, &[entry], &[(f, 2)]).unwrap();
        let relation = adapted.solve(world).unwrap().pop().unwrap();
        let rows = || relation.sites.values().flatten().map(|row| &row.destination);
        let types = world.types_mut();
        let saved = types.atom_lit("saved");
        let inside = types.atom_lit("inside");
        let frame = types.atom_lit("frame");
        let nil = types.empty_list();
        let unknown = types.any();
        let ends_in_saved = types.cons_cell(saved, unknown);
        let pushed = types.cons_cell(frame, ends_in_saved);
        assert!(rows().any(|row| {
            row.operands.contains(&(2, Some(saved))) && row.stack.is_some_and(|stack| types.is_equivalent(&stack, &nil))
        }));
        assert!(rows().any(|row| {
            row.operands.contains(&(2, Some(inside)))
                && row.stack.is_some_and(|stack| types.is_subtype(&stack, &pushed))
        }));

        let push_pair = Edge {
            source: f,
            destination: f,
            site: ControlEntryId::from_u32(1),
            tests: vec![Guard(Value::Stack(0), Region::List(ListRegion::Empty), true)],
            operands: vec![
                Value::Kind(world.types_mut().str_t()),
                Value::Cons(std::rc::Rc::new((
                    Value::Tuple(vec![
                        Value::Tuple(vec![Value::Argument(2), Value::Argument(2)]),
                        Value::Argument(2),
                    ]),
                    Value::Stack(0),
                ))),
                atom("inside"),
            ],
        };
        let entries = ["one", "two"].map(|name| Entry {
            function: f,
            operands: vec![Value::Kind(world.types_mut().str_t()), Value::Empty, atom(name)],
        });
        let adapted = build(world, &carriers, &[push_pair], &entries, &[(f, 2)]).unwrap();
        let result = adapted.graph.solve_with_observed_cells(&adapted.widths).unwrap();
        let records = (0..2)
            .flat_map(|seed| witness_records(&adapted.site_witnesses(&result, |index| index, seed), seed))
            .collect::<Vec<_>>();
        assert_eq!(records.len(), 4);
        for record in records
            .iter()
            .filter(|record| matches!(record.operands.first(), Some(SiteOperand::Local(_))))
        {
            let [SiteOperand::Local(inner), SiteOperand::Label(value)] = record.operands[..] else {
                panic!("nested local construction lost its witness");
            };
            let inner = records
                .iter()
                .find(|entry| entry.seed == record.seed && entry.witness == record.witness && entry.label == inner)
                .unwrap();
            assert_eq!(inner.operands, [SiteOperand::Label(value), SiteOperand::SameValue(0)]);
        }

        let support = |world: &mut World, seed| {
            let controls = result
                .controls
                .iter()
                .zip(&result.stacks.entries)
                .filter(|(control, _)| control.seed == seed);
            let roots = controls.clone().filter_map(|(_, entry)| *entry).collect();
            let labels = controls
                .flat_map(|(control, _)| control.operands.iter().copied())
                .collect();
            let witnesses = adapted.site_witnesses(&result, |index| index, seed);
            adapted.stack_support(world, &result, roots, labels, witnesses).unwrap()
        };
        let first = support(world, 0);
        let other_seed = support(world, 1);
        let repeated = support(world, 0);
        assert_ne!(
            first.labels, other_seed.labels,
            "a different reached constructor uses its own payload"
        );
        assert_eq!(first.labels, repeated.labels);
        assert_eq!(first.states, repeated.states);
        assert!(
            std::ptr::eq(first.labels.as_ptr(), repeated.labels.as_ptr()),
            "the same complete witness layout should reuse the typed data"
        );
        assert!(
            std::ptr::eq(first.states.as_ptr(), repeated.states.as_ptr()),
            "the same typed equations should reuse the solved states"
        );
    }
}
