//! Exact regular languages for a finite-control, single-stack component.
//!
//! Saturation preserves the seed and control operands. Its productive
//! observations supply the jointly reached constructor rows to `data`.

use std::collections::{BTreeMap, VecDeque};

use crate::fast_hash::{HashMap, HashSet};
use std::fmt;

use fz_types::{Ty, Types};

pub(super) mod data;
mod finite;
use finite::{FiniteControl, FiniteIndex, PublishedStack, ReachedTransfer};
pub(super) use finite::{
    FiniteGraph, FiniteLanguages, FiniteSeed, Function, FunctionId, OperandFilter, Term, Transfer,
};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ControlId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct LabelId(pub usize);

/// Which positional argument of a function: an index into its operands.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ArgumentSlot(pub usize);

/// Which cell of the stack, counted from the top.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CellIndex(pub usize);

/// Position of a transfer in `FiniteGraph::transfers`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TransferIndex(pub usize);

/// Position of a seed in `FiniteGraph::seeds`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SeedIndex(pub usize);

/// Position of an equation in `StackLanguages::equations`; a root names one.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EquationId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MatchCell {
    Any,
    Exact(LabelId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum WriteCell {
    Label(LabelId),
    Cell(CellIndex),
}

/// A prefix at a stack offset. An exact test also requires the stack to end
/// there. Negation complements the entire test, including its length.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SignedPrefix {
    pub offset: usize,
    pub cells: Vec<MatchCell>,
    pub exact: bool,
    pub positive: bool,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Equation {
    pub empty: bool,
    pub cells: Vec<(LabelId, EquationId)>,
}

#[derive(Debug)]
pub struct StackLanguages {
    pub entries: Vec<Option<EquationId>>,
    pub equations: Vec<Equation>,
    labels: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    UnknownLabel(LabelId),
    PrefixLengthOverflow,
    UnknownFunction(FunctionId),
    UnsortedOperands(FunctionId),
    UnknownOperand {
        function: FunctionId,
        argument: ArgumentSlot,
    },
    OperandCount {
        function: FunctionId,
        expected: usize,
        actual: usize,
    },
    ObservedWidths {
        expected: usize,
        actual: usize,
    },
    LabelTypes {
        expected: usize,
        actual: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownLabel(id) => write!(f, "unknown label {}", id.0),
            Self::PrefixLengthOverflow => write!(f, "stack prefix length overflows usize"),
            Self::UnknownFunction(id) => write!(f, "unknown function {}", id.0),
            Self::UnsortedOperands(id) => {
                write!(f, "function {} has non-increasing live operand slots", id.0)
            }
            Self::UnknownOperand { function, argument } => {
                write!(
                    f,
                    "function {} has no live operand at argument {}",
                    function.0, argument.0
                )
            }
            Self::OperandCount {
                function,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "function {} expects {expected} live operands, received {actual}",
                    function.0
                )
            }
            Self::ObservedWidths { expected, actual } => {
                write!(f, "expected {expected} observed widths, received {actual}")
            }
            Self::LabelTypes { expected, actual } => {
                write!(f, "expected {expected} label types, received {actual}")
            }
        }
    }
}
impl std::error::Error for Error {}

fn checked_label(labels: usize, id: LabelId) -> Result<(), Error> {
    (id.0 < labels).then_some(()).ok_or(Error::UnknownLabel(id))
}

fn checked_cell(index: CellIndex) -> Result<usize, Error> {
    index.0.checked_add(1).ok_or(Error::PrefixLengthOverflow)
}

fn test_width(labels: usize, tests: &[SignedPrefix], retain: usize) -> Result<usize, Error> {
    let mut width = retain;
    for test in tests {
        let end = test
            .offset
            .checked_add(test.cells.len())
            .and_then(|end| end.checked_add(usize::from(test.exact)))
            .ok_or(Error::PrefixLengthOverflow)?;
        width = width.max(end);
        for &cell in &test.cells {
            if let MatchCell::Exact(label) = cell {
                checked_label(labels, label)?;
            }
        }
    }
    Ok(width)
}

impl StackLanguages {
    /// Input to consumers that need a selected root's alternatives individually.
    pub fn materialize_equations(&self, types: &mut Types, labels: &[Ty]) -> Result<Vec<Ty>, Error> {
        if labels.len() != self.labels {
            return Err(Error::LabelTypes {
                expected: self.labels,
                actual: labels.len(),
            });
        }
        Ok(if self.equations.is_empty() {
            Vec::new()
        } else {
            types.recursive(self.equations.len(), |types, binders| {
                self.equations
                    .iter()
                    .map(|equation| {
                        let mut body = if equation.empty {
                            types.empty_list()
                        } else {
                            types.none()
                        };
                        for &(label, next) in &equation.cells {
                            let cell = types.cons_cell(labels[label.0], binders[next.0]);
                            body = types.union(body, cell);
                        }
                        body
                    })
                    .collect()
            })
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct State(usize);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Symbol {
    Epsilon,
    Cell(LabelId),
    Bottom,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Edge {
    from: State,
    symbol: Symbol,
    to: State,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Probe {
    rule: usize,
    prefix: Option<PrefixId>,
    state: State,
}

#[derive(Clone, Copy)]
enum Work {
    Read(Probe),
    Added(Edge),
}

/// A node of the `Prefixes` trie. No node is the empty prefix.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct PrefixId(usize);

/// A trie gives a bounded stack prefix one ID across epsilon paths and
/// rules. Probe deduplication costs a few integers, even for long patterns.
#[derive(Default)]
struct Prefixes {
    links: HashMap<(Option<PrefixId>, Symbol), PrefixId>,
    nodes: Vec<(Option<PrefixId>, Symbol, usize)>,
}

impl Prefixes {
    fn append(&mut self, prefix: Option<PrefixId>, symbol: Symbol) -> PrefixId {
        if let Some(id) = self.links.get(&(prefix, symbol)) {
            return *id;
        }
        let id = PrefixId(self.nodes.len());
        let len = self.length(prefix) + 1;
        self.nodes.push((prefix, symbol, len));
        self.links.insert((prefix, symbol), id);
        id
    }

    fn length(&self, prefix: Option<PrefixId>) -> usize {
        prefix.map_or(0, |id| self.nodes[id.0].2)
    }

    fn ends(&self, prefix: Option<PrefixId>) -> bool {
        prefix.is_some_and(|id| self.nodes[id.0].1 == Symbol::Bottom)
    }

    fn word(&self, mut prefix: Option<PrefixId>) -> Vec<Symbol> {
        let mut word = Vec::with_capacity(self.length(prefix));
        while let Some(id) = prefix {
            let (parent, symbol, _) = self.nodes[id.0];
            prefix = parent;
            word.push(symbol);
        }
        word.reverse();
        word
    }
}

/// Semi-naive post-reachability. A probe can be continued by an already
/// known edge; a new edge continues all probes waiting at its source.
#[derive(Clone)]
struct Plan<'a> {
    tests: &'a [SignedPrefix],
    width: usize,
    retain: usize,
    prefix: Vec<WriteCell>,
    target: PlannedTarget,
    observation: Option<ObservationPlan>,
}

impl Plan<'_> {
    fn rejects_cell(&self, depth: usize, label: LabelId) -> bool {
        self.tests.iter().any(|test| {
            test.positive
                && matches!(
                    depth.checked_sub(test.offset).and_then(|position| test.cells.get(position)),
                    Some(MatchCell::Exact(expected)) if *expected != label
                )
        })
    }
}

#[derive(Clone)]
struct PlannedTarget {
    seed: SeedIndex,
    function: FunctionId,
    operands: Vec<WriteCell>,
}

#[derive(Clone, Copy)]
struct ObservationPlan {
    source: ControlId,
    transfer: TransferIndex,
}

#[derive(Clone, Copy)]
struct WritePath {
    from: State,
    symbol: Symbol,
    target: ControlId,
    first_edge: Option<(Symbol, State)>,
}

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Publication {
    source: ControlId,
    transfer: TransferIndex,
    target: ControlId,
}

struct Saturation<'a> {
    labels: usize,
    accept: State,
    controls: Vec<State>,
    plans: Vec<Plan<'a>>,
    finite: FiniteIndex<'a>,
    outgoing: Vec<Vec<Edge>>,
    edges: HashSet<Edge>,
    subscriptions: Vec<Vec<Probe>>,
    unstarted: Vec<Option<ControlId>>,
    probes: HashSet<Probe>,
    work: VecDeque<Work>,
    prefixes: Prefixes,
    writes: HashMap<(usize, Option<PrefixId>), Option<WritePath>>,
    observations: Vec<(Probe, ControlId)>,
}

impl<'a> Saturation<'a> {
    fn new(labels: usize, finite: FiniteIndex<'a>) -> Self {
        Self {
            labels,
            accept: State(0),
            controls: Vec::new(),
            plans: Vec::new(),
            finite,
            outgoing: vec![Vec::new()],
            edges: HashSet::default(),
            subscriptions: vec![Vec::new()],
            unstarted: vec![None],
            probes: HashSet::default(),
            work: VecDeque::new(),
            prefixes: Prefixes::default(),
            writes: HashMap::default(),
            observations: Vec::new(),
        }
    }

    fn intern(&mut self, control: FiniteControl) -> ControlId {
        let (index, inserted) = self.finite.controls.insert_full(control);
        let id = ControlId(index);
        if !inserted {
            return id;
        }
        let state = self.new_state();
        self.controls.push(state);
        self.unstarted[state.0] = Some(id);
        id
    }

    fn seed(&mut self, control: ControlId, word: &[LabelId]) {
        let mut state = self.controls[control.0];
        for &label in word {
            let next = self.new_state();
            self.insert(state, Symbol::Cell(label), next);
            state = next;
        }
        self.insert(state, Symbol::Bottom, self.accept);
    }

    fn new_state(&mut self) -> State {
        let state = State(self.outgoing.len());
        self.outgoing.push(Vec::new());
        self.subscriptions.push(Vec::new());
        self.unstarted.push(None);
        state
    }

    fn insert(&mut self, from: State, symbol: Symbol, to: State) {
        let edge = Edge { from, symbol, to };
        if self.edges.insert(edge) {
            self.outgoing[from.0].push(edge);
            self.work.push_back(Work::Added(edge));
            // A rule can acquire stacks only after its source has an edge.
            // A coarser finite control adapter may name many unused sources.
            if let Some(control) = self.unstarted[from.0].take() {
                for plan in self.finite.plans(control) {
                    let rule = self.plans.len();
                    self.plans.push(plan);
                    self.offer(Probe {
                        rule,
                        prefix: None,
                        state: from,
                    });
                }
            }
        }
    }

    fn offer(&mut self, probe: Probe) {
        if self.probes.insert(probe) {
            self.work.push_back(Work::Read(probe));
        }
    }

    fn advance(&mut self, probe: Probe, edge: Edge) {
        let prefix = match edge.symbol {
            Symbol::Epsilon => probe.prefix,
            Symbol::Cell(label) if self.plans[probe.rule].rejects_cell(self.prefixes.length(probe.prefix), label) => {
                return;
            }
            cell => Some(self.prefixes.append(probe.prefix, cell)),
        };
        self.offer(Probe {
            prefix,
            state: edge.to,
            ..probe
        });
    }

    fn run(&mut self) {
        while let Some(item) = self.work.pop_front() {
            match item {
                Work::Read(probe) => {
                    if self.prefixes.length(probe.prefix) >= self.plans[probe.rule].width
                        || self.prefixes.ends(probe.prefix)
                    {
                        self.complete(probe);
                    } else {
                        self.subscriptions[probe.state.0].push(probe);
                        for index in 0..self.outgoing[probe.state.0].len() {
                            self.advance(probe, self.outgoing[probe.state.0][index]);
                        }
                    }
                }
                Work::Added(edge) => {
                    for index in 0..self.subscriptions[edge.from.0].len() {
                        self.advance(self.subscriptions[edge.from.0][index], edge);
                    }
                }
            }
        }
    }

    fn complete(&mut self, probe: Probe) {
        let key = (probe.rule, probe.prefix);
        let ending = match self.writes.get(&key) {
            Some(&ending) => ending,
            None => {
                let ending = self.write_path(probe);
                self.writes.insert(key, ending);
                ending
            }
        };
        if let Some(path) = ending {
            if self.plans[probe.rule].observation.is_some() {
                self.observations.push((probe, path.target));
            }
            self.insert(path.from, path.symbol, probe.state);
        }
    }

    fn write_path(&mut self, probe: Probe) -> Option<WritePath> {
        let rule = &self.plans[probe.rule];
        let word = self.prefixes.word(probe.prefix);
        let (heads, bottom) = match word.strip_suffix(&[Symbol::Bottom]) {
            Some(heads) => (heads, true),
            None => (word.as_slice(), false),
        };
        if rule.retain > heads.len() || !rule.tests.iter().all(|test| prefix_matches(test, heads, bottom)) {
            return None;
        }
        let read = |cell| match cell {
            WriteCell::Label(label) => Some(label),
            WriteCell::Cell(index) => match heads.get(index.0)? {
                Symbol::Cell(label) => Some(*label),
                _ => None,
            },
        };
        let mut write = Vec::with_capacity(rule.prefix.len() + word.len() - rule.retain);
        for &cell in rule.prefix.iter() {
            write.push(Symbol::Cell(read(cell)?));
        }
        write.extend_from_slice(&word[rule.retain..]);
        let target = self.intern(FiniteControl {
            seed: rule.target.seed,
            function: rule.target.function,
            operands: rule.target.operands.iter().copied().map(read).collect::<Option<_>>()?,
        });
        let mut state = self.controls[target.0];
        let Some((last, front)) = write.split_last() else {
            return Some(WritePath {
                from: state,
                symbol: Symbol::Epsilon,
                target,
                first_edge: None,
            });
        };
        let mut first_edge = None;
        for &cell in front {
            let next = self.new_state();
            self.insert(state, cell, next);
            state = next;
            first_edge.get_or_insert((cell, next));
        }
        Some(WritePath {
            from: state,
            symbol: *last,
            target,
            first_edge,
        })
    }

    fn productive(&self) -> Vec<bool> {
        let mut inbound = vec![Vec::new(); self.outgoing.len()];
        for edge in self.outgoing.iter().flatten() {
            inbound[edge.to.0].push(edge.from);
        }
        let mut live = vec![false; self.outgoing.len()];
        live[self.accept.0] = true;
        let mut pending = vec![self.accept];
        while let Some(state) = pending.pop() {
            for &source in &inbound[state.0] {
                if !live[source.0] {
                    live[source.0] = true;
                    pending.push(source);
                }
            }
        }
        live
    }

    fn reached(&self, live: &[bool]) -> Vec<ReachedTransfer> {
        let mut seen = HashSet::default();
        self.observations
            .iter()
            .filter_map(|&(probe, target)| {
                if !live[probe.state.0] || !seen.insert((probe.rule, probe.prefix)) {
                    return None;
                }
                let origin = self.plans[probe.rule].observation.unwrap();
                let heads = self
                    .prefixes
                    .word(probe.prefix)
                    .into_iter()
                    .filter_map(|symbol| match symbol {
                        Symbol::Cell(id) => Some(id),
                        Symbol::Bottom | Symbol::Epsilon => None,
                    })
                    .collect();
                Some(ReachedTransfer {
                    source: origin.source,
                    transfer: origin.transfer,
                    target,
                    heads,
                    ended: self.prefixes.ends(probe.prefix),
                })
            })
            .collect()
    }

    fn publication_states(&mut self, live: &mut Vec<bool>, targets: &[FunctionId]) -> BTreeMap<Publication, State> {
        let mut states = BTreeMap::new();
        if targets.is_empty() {
            return states;
        }
        let mut seen = HashSet::default();
        // These roots are outside saturation. They share the productive
        // writer path but are never a source of an ordinary stack fact.
        for &(probe, target) in &self.observations {
            if !live[probe.state.0] || !targets.contains(&self.finite.controls[target.0].function) {
                continue;
            }
            let origin = self.plans[probe.rule].observation.unwrap();
            let key = Publication {
                source: origin.source,
                transfer: origin.transfer,
                target,
            };
            let from = *states.entry(key).or_insert_with(|| {
                let state = State(self.outgoing.len());
                self.outgoing.push(Vec::new());
                live.push(true);
                state
            });
            let write = self.writes[&(probe.rule, probe.prefix)].unwrap();
            let (symbol, to) = write.first_edge.unwrap_or((write.symbol, probe.state));
            let edge = Edge { from, symbol, to };
            if seen.insert(edge) {
                self.outgoing[from.0].push(edge);
            }
        }
        states
    }

    fn languages(
        mut self,
        mut live: Vec<bool>,
        publication_targets: &[FunctionId],
        receiver_roots: bool,
    ) -> FiniteLanguages {
        let reached = self.reached(&live);
        let sites = self.publication_states(&mut live, publication_targets);
        let mut dfa = Determinize::new(&self.outgoing, self.accept, live);
        let mut entries = Vec::new();
        if receiver_roots {
            entries.extend(self.controls.iter().map(|&state| dfa.intern([state])));
        }
        let receivers = entries.len();
        entries.extend(sites.values().map(|&state| dfa.intern([state])));
        dfa.build();
        let (roots, equations) = minimize(entries, dfa.equations);
        let (entries, roots) = {
            let mut entries = roots;
            let roots = entries.split_off(receivers);
            (entries, roots)
        };
        let publications = sites
            .into_keys()
            .zip(roots)
            .filter_map(|(site, root)| {
                root.map(|root| PublishedStack {
                    source: site.source,
                    transfer: site.transfer,
                    target: site.target,
                    root,
                })
            })
            .collect();
        let stacks = StackLanguages {
            entries,
            equations,
            labels: self.labels,
        };
        FiniteLanguages {
            stacks,
            publications,
            reached,
            controls: self.finite.controls.into_iter().collect(),
        }
    }
}

fn prefix_matches(test: &SignedPrefix, heads: &[Symbol], bottom: bool) -> bool {
    let end = test.offset + test.cells.len();
    let positive = heads.get(test.offset..end).is_some_and(|actual| {
        (!test.exact || (bottom && end == heads.len()))
            && actual.iter().zip(&test.cells).all(|(actual, expected)| match expected {
                MatchCell::Any => true,
                MatchCell::Exact(id) => *actual == Symbol::Cell(*id),
            })
    });
    positive == test.positive
}

struct Determinize<'a> {
    outgoing: &'a [Vec<Edge>],
    accept: State,
    live: Vec<bool>,
    marked: Vec<bool>,
    sets: Vec<Vec<State>>,
    ids: HashMap<Vec<State>, EquationId>,
    equations: Vec<Equation>,
}

impl<'a> Determinize<'a> {
    fn new(outgoing: &'a [Vec<Edge>], accept: State, live: Vec<bool>) -> Self {
        Self {
            outgoing,
            accept,
            live,
            marked: vec![false; outgoing.len()],
            sets: Vec::new(),
            ids: HashMap::default(),
            equations: Vec::new(),
        }
    }

    fn intern(&mut self, seeds: impl IntoIterator<Item = State>) -> Option<EquationId> {
        let mut members = Vec::new();
        for state in seeds {
            if self.live[state.0] && !self.marked[state.0] {
                self.marked[state.0] = true;
                members.push(state);
            }
        }
        let mut cursor = 0;
        while cursor < members.len() {
            let state = members[cursor];
            for edge in &self.outgoing[state.0] {
                if edge.symbol == Symbol::Epsilon && self.live[edge.to.0] && !self.marked[edge.to.0] {
                    self.marked[edge.to.0] = true;
                    members.push(edge.to);
                }
            }
            cursor += 1;
        }
        for &state in &members {
            self.marked[state.0] = false;
        }
        if members.is_empty() {
            return None;
        }
        members.sort_unstable();
        if let Some(&id) = self.ids.get(&members) {
            return Some(id);
        }
        let id = EquationId(self.sets.len());
        self.ids.insert(members.clone(), id);
        self.sets.push(members);
        Some(id)
    }

    fn build(&mut self) {
        while self.equations.len() < self.sets.len() {
            let mut targets: BTreeMap<LabelId, Vec<State>> = BTreeMap::new();
            let mut endings = Vec::new();
            for &state in &self.sets[self.equations.len()] {
                for edge in &self.outgoing[state.0] {
                    match edge.symbol {
                        Symbol::Cell(label) => targets.entry(label).or_default().push(edge.to),
                        Symbol::Bottom => endings.push(edge.to),
                        Symbol::Epsilon => {}
                    }
                }
            }
            let empty = self.ends(endings);
            let cells = targets
                .into_iter()
                .filter_map(|(label, states)| self.intern(states).map(|id| (label, id)))
                .collect();
            self.equations.push(Equation { empty, cells });
        }
    }

    fn ends(&mut self, mut pending: Vec<State>) -> bool {
        let mut cursor = 0;
        let mut result = false;
        while cursor < pending.len() && !result {
            let state = pending[cursor];
            if !self.marked[state.0] {
                self.marked[state.0] = true;
                result = state == self.accept;
                pending.extend(
                    self.outgoing[state.0]
                        .iter()
                        .filter_map(|edge| (edge.symbol == Symbol::Epsilon).then_some(edge.to)),
                );
            }
            cursor += 1;
        }
        for state in pending {
            self.marked[state.0] = false;
        }
        result
    }
}

fn minimize(entries: Vec<Option<EquationId>>, equations: Vec<Equation>) -> (Vec<Option<EquationId>>, Vec<Equation>) {
    let mut classes = vec![EquationId(0); equations.len()];
    loop {
        let mut partition = HashMap::default();
        let next: Vec<_> = equations
            .iter()
            .map(|equation| {
                let key = (
                    equation.empty,
                    equation
                        .cells
                        .iter()
                        .map(|&(label, next)| (label, classes[next.0]))
                        .collect::<Vec<_>>(),
                );
                let ordinal = EquationId(partition.len());
                *partition.entry(key).or_insert(ordinal)
            })
            .collect();
        if classes == next {
            let mut representatives: Vec<Equation> = Vec::new();
            for (id, equation) in equations.into_iter().enumerate() {
                if classes[id].0 == representatives.len() {
                    representatives.push(Equation {
                        empty: equation.empty,
                        cells: equation
                            .cells
                            .into_iter()
                            .map(|(label, next)| (label, classes[next.0]))
                            .collect(),
                    });
                }
            }
            return (
                entries.into_iter().map(|id| id.map(|id| classes[id.0])).collect(),
                representatives,
            );
        }
        classes = next;
    }
}

#[cfg(test)]
#[path = "stack_test.rs"]
mod stack_test;
