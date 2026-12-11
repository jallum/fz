//! Infer the language of a stack transported around a direct-call cycle.
//! Each external input seeds equations at its receiving activation. Solving
//! depends on the function and seed types. Routing also depends on the seed
//! activation and describes which operands can arrive together at a call site.
mod adapter;
mod carrier;
#[cfg(test)]
mod events_test;
mod lower;
mod reads;
mod receiver;
mod routes;
pub(crate) use self::lower::{OperandPlace, StackProofFailure};
use self::stack::ArgumentSlot;
pub(crate) use adapter::{SiteKind, StackLabel};
pub(crate) use routes::Reachable;
pub(crate) use stack::data::{DataError, Node, NodeId};
mod stack;
use self::adapter::{Entry, StackRelation, build};
use self::carrier::{input_uses, spine_components};
use self::lower::{Edge, ProofReads, Value, operand, templates};
use self::reads::RecordedReads;
use super::body::{ControlDestination, DirectCallee};
use super::drive::{AnswerUse, DependencyKey, Job, UseCollector};
use super::semantic::ActivationInputMap;
use super::{ActivationKey, FactKey, FunctionId, LoweredTail, Ty, World};
use crate::telemetry::{Telemetry, TelemetryExt as _};
use fz_engine::FactUse;
use fz_types::{MapReach, Types};
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

#[derive(PartialEq, Eq)]
pub(crate) struct Cycle {
    positions: BTreeMap<FunctionId, ArgumentSlot>,
    consumers: BTreeSet<FunctionId>,
    preserved: BTreeSet<ArgumentSlot>,
}

impl Cycle {
    /// Each member of the family with the argument that carries its stack.
    pub(crate) fn carriers(&self) -> impl Iterator<Item = (FunctionId, usize)> + '_ {
        self.positions.iter().map(|(&function, slot)| (function, slot.0))
    }

    /// A direct tail call that returns to the caller's caller, into a member
    /// of this family: the only call sites the solver's routes follow.
    fn follows(&self, tail: &LoweredTail) -> bool {
        matches!(
            tail,
            LoweredTail::DirectCall {
                callee: DirectCallee::Function(callee),
                dest: ControlDestination::Return,
                ..
            } if self.positions.contains_key(callee)
        )
    }

    /// Whether a seed entering at `function` carries a stack of known cells,
    /// the only start the solver can take.
    fn starts_with_finite_stack(&self, function: FunctionId, seed: &[Ty], types: &mut Types) -> bool {
        self.positions
            .get(&function)
            .and_then(|&slot| seed.get(slot.0))
            .is_some_and(|ty| types.exact_list_cells(ty).is_some())
    }
}

struct Description {
    members: Vec<FunctionId>,
    cycle: Option<Rc<Cycle>>,
}

/// Whether a solution depends on a read fact being settled, and which way it was.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Settlement {
    /// Only the fact's revision mattered.
    NotRequired,
    /// The fact was settled when read, and must still be.
    WasSettled,
    /// The fact was unsettled when read, and must still be.
    WasUnsettled,
}

impl Settlement {
    fn recorded(required: bool, settled: impl FnOnce() -> bool) -> Self {
        if !required {
            Self::NotRequired
        } else if settled() {
            Self::WasSettled
        } else {
            Self::WasUnsettled
        }
    }

    fn is_required(self) -> bool {
        self != Self::NotRequired
    }

    fn holds(self, settled_now: impl FnOnce() -> bool) -> bool {
        match self {
            Self::NotRequired => true,
            Self::WasSettled => settled_now(),
            Self::WasUnsettled => !settled_now(),
        }
    }
}

pub(crate) struct Solution {
    cycle: Rc<Cycle>,
    rows: Result<Rc<StackRelation>, StackProofFailure>,
    reads: RecordedReads<Settlement>,
}

impl Solution {
    fn current(&self, world: &World, cycle: &Cycle) -> bool {
        self.cycle.as_ref() == cycle
            && self.reads.unchanged(world)
            && self
                .reads
                .entries()
                .all(|(key, settlement)| settlement.holds(|| world.fact_is_settled(key)))
    }

    /// The reads this solution was built on before they could be answered: a
    /// fact that did not exist yet but has a job that will produce it, or a
    /// body that had not settled. Such a solution says what the solver could
    /// see so far, not what the cycle does, so its reader waits for these
    /// instead of using it. An absent fact that nothing produces, such as the
    /// source of a generated function, is not pending: its absence is the
    /// answer.
    pub(crate) fn pending<'a>(&'a self, world: &'a World) -> impl Iterator<Item = FactUse<FactKey>> + 'a {
        let absent = self
            .reads
            .absent()
            .filter(|fact| world.fact_producer(fact).is_some())
            .cloned()
            .map(FactUse::current);
        let unsettled = self
            .reads
            .entries()
            .filter(|(_, settlement)| **settlement == Settlement::WasUnsettled)
            .map(|(fact, _)| FactUse::settled(fact.clone()));
        absent.chain(unsettled)
    }

    /// Why the solver could not solve this seed; `None` when it did.
    pub(crate) fn refusal(&self) -> Option<&StackProofFailure> {
        self.rows.as_ref().err()
    }

    fn observe(&self, uses: &mut UseCollector) -> Option<Rc<StackRelation>> {
        for (key, settlement) in self.reads.entries() {
            if settlement.is_required() {
                uses.record_read(FactUse::settled(key.clone()));
            }
            uses.read(key.clone());
        }
        self.rows.as_ref().ok().cloned()
    }
}

#[derive(Default)]
pub(crate) struct Relations {
    descriptions: BTreeMap<FunctionId, Rc<Description>>,
    published: BTreeMap<FunctionId, Rc<Cycle>>,
    edges: BTreeMap<FunctionId, BTreeSet<carrier::SpineEdge>>,
    solutions: BTreeMap<FunctionId, BTreeMap<Vec<Ty>, Solution>>,
    origins: BTreeMap<ActivationKey, (Rc<Cycle>, Origins)>,
    seed_watches: BTreeMap<ActivationKey, SeedWatch>,
    watched_by: BTreeMap<ActivationKey, BTreeSet<ActivationKey>>,
}

type Route = (ActivationKey, super::ControlEntryId, ActivationKey);
type ReceiverRows = BTreeMap<ActivationKey, BTreeSet<adapter::RoutedStackRow>>;
type SeedRows = Vec<(ActivationKey, Vec<Ty>)>;

struct SeedWatch {
    cycle: Rc<Cycle>,
    incoming: SeedRows,
    visited: BTreeSet<ActivationKey>,
}

impl SeedWatch {
    fn changed_answer(&self, next: &Self, types: &mut Types) -> bool {
        if self.incoming == next.incoming {
            return false;
        }
        // A nonempty set of unsupported seeds still supplies the family
        // fallback. None can contribute a receiver or publication proof.
        let mut needs_exact_incoming = |watch: &Self| {
            watch.incoming.is_empty()
                || watch
                    .incoming
                    .iter()
                    .any(|(key, row)| watch.cycle.starts_with_finite_stack(key.function, row, types))
        };
        needs_exact_incoming(self) || needs_exact_incoming(next)
    }
}

#[derive(Default, PartialEq, Eq)]
struct Origins {
    callers: BTreeSet<ActivationKey>,
    seeds: BTreeSet<Vec<Ty>>,
}

impl Origins {
    fn read(inputs: &ActivationInputMap<Job>, key: &ActivationKey, cycle: &Cycle) -> Self {
        let mut origins = Self::default();
        for (publisher, rows) in inputs.contributors(key) {
            if rows.rows().is_empty() {
                continue;
            }
            match publisher {
                Job::AnalyzeActivation(caller)
                    if caller.root == key.root && cycle.positions.contains_key(&caller.function) =>
                {
                    origins.callers.insert(caller.clone());
                }
                _ => origins
                    .seeds
                    .extend(rows.rows().iter().map(|row| row.columns().to_vec())),
            }
        }
        origins
    }
}

/// What refreshing an activation's recorded origins found.
pub(super) enum OriginsRefresh {
    /// No origins are recorded for the activation.
    NotWatched,
    /// The recorded origins differ from the current ones.
    Changed,
    /// The recorded origins are still current.
    Unchanged,
}

impl Relations {
    pub(super) fn invalidate_member(&mut self, function: FunctionId) {
        self.edges.remove(&function);
        if let Some(description) = self.descriptions.remove(&function) {
            for member in &description.members {
                self.descriptions.remove(member);
            }
        }
    }

    pub(super) fn invalidate(&mut self) {
        self.edges.clear();
        self.descriptions.clear();
        self.solutions.clear();
    }

    pub(super) fn refresh_origins(&mut self, inputs: &ActivationInputMap<Job>, key: &ActivationKey) -> OriginsRefresh {
        let Some((cycle, old)) = self.origins.get_mut(key) else {
            return OriginsRefresh::NotWatched;
        };
        let new = Origins::read(inputs, key, cycle);
        let changed = new != *old;
        if inputs.get(key).is_none() {
            self.origins.remove(key);
        } else if changed {
            *old = new;
        }
        if changed {
            OriginsRefresh::Changed
        } else {
            OriginsRefresh::Unchanged
        }
    }

    /// The stack family `function` belongs to, as last published.
    pub(crate) fn family(&self, function: FunctionId) -> Option<&Cycle> {
        self.published.get(&function).map(|cycle| &**cycle)
    }

    /// The solution of `seed` entering the family at `function`.
    pub(crate) fn solution(&self, function: FunctionId, seed: &[Ty]) -> Option<&Solution> {
        self.solutions.get(&function)?.get(seed)
    }

    pub(super) fn watches_seed(&self, key: &ActivationKey) -> bool {
        self.seed_watches.contains_key(key)
    }

    pub(super) fn refresh_seed_watches<'a>(
        &mut self,
        inputs: &ActivationInputMap<Job>,
        touched: impl IntoIterator<Item = &'a ActivationKey>,
        types: &mut Types,
    ) -> Vec<ActivationKey> {
        let mut targets = BTreeSet::new();
        for key in touched {
            if !self.watched_by.contains_key(key) {
                continue;
            }
            let moves_watchers = match self.refresh_origins(inputs, key) {
                OriginsRefresh::Changed => true,
                OriginsRefresh::NotWatched => inputs.get(key).is_some(),
                OriginsRefresh::Unchanged => false,
            };
            if moves_watchers {
                targets.extend(self.watched_by[key].iter().cloned());
            }
        }
        targets
            .into_iter()
            .filter(|target| {
                let pending = self
                    .seed_watches
                    .remove(target)
                    .expect("a reverse edge has a seed watch");
                let mut next = self.walk_origins(inputs, target, pending.cycle.clone());
                let changed = pending.changed_answer(&next, types);
                if inputs.get(target).is_none() {
                    next.visited.clear();
                }
                self.update_watch(target, Some(&pending), next);
                changed
            })
            .collect()
    }

    fn update_watch(&mut self, target: &ActivationKey, old: Option<&SeedWatch>, next: SeedWatch) {
        if let Some(old) = old {
            for former in old.visited.difference(&next.visited) {
                if let std::collections::btree_map::Entry::Occupied(mut group) = self.watched_by.entry(former.clone()) {
                    group.get_mut().remove(target);
                    if group.get().is_empty() {
                        group.remove();
                        self.origins.remove(former);
                    }
                }
            }
        }
        for added in next
            .visited
            .iter()
            .filter(|key| old.is_none_or(|prior| !prior.visited.contains(*key)))
        {
            self.watched_by.entry(added.clone()).or_default().insert(target.clone());
        }
        if !next.visited.is_empty() {
            self.seed_watches.insert(target.clone(), next);
        }
    }

    fn seeds(
        &mut self,
        inputs: &ActivationInputMap<Job>,
        target: &ActivationKey,
        cycle: &Rc<Cycle>,
        uses: &mut UseCollector,
        has_origin_fact: impl Fn(&FactKey) -> bool,
    ) -> SeedRows {
        let fact = FactKey::StackOrigins(target.clone());
        if !has_origin_fact(&fact) {
            uses.read(FactKey::ActivationInputs(target.clone()));
        }
        uses.read(fact);
        if let Some(watch) = self.seed_watches.get(target)
            && Rc::ptr_eq(&watch.cycle, cycle)
        {
            return watch.incoming.clone();
        }
        let next = self.walk_origins(inputs, target, cycle.clone());
        let incoming = next.incoming.clone();
        let old = self.seed_watches.remove(target);
        self.update_watch(target, old.as_ref(), next);
        incoming
    }

    fn walk_origins(
        &mut self,
        inputs: &ActivationInputMap<Job>,
        target: &ActivationKey,
        cycle: Rc<Cycle>,
    ) -> SeedWatch {
        let mut visited = BTreeSet::new();
        let mut pending = vec![target.clone()];
        let mut seeds = BTreeSet::new();
        while let Some(key) = pending.pop() {
            if !visited.insert(key.clone()) || inputs.get(&key).is_none() {
                continue;
            }
            let (description, origins) = self
                .origins
                .entry(key.clone())
                .or_insert_with(|| (cycle.clone(), Origins::read(inputs, &key, &cycle)));
            if !Rc::ptr_eq(description, &cycle) {
                *origins = Origins::read(inputs, &key, &cycle);
                *description = cycle.clone();
            }
            pending.extend(origins.callers.iter().cloned());
            seeds.extend(origins.seeds.iter().map(|seed| (key.clone(), seed.clone())));
        }
        SeedWatch {
            cycle,
            incoming: seeds.into_iter().collect(),
            visited,
        }
    }
}

fn cache_edges(world: &mut World, function: FunctionId) -> bool {
    if !world.source_relations.edges.contains_key(&function) {
        if !world.has_fact(&FactKey::LoweredBody(function)) {
            return false;
        }
        let edges = carrier::body_edges(function, &world.lowered_body(function));
        world.source_relations.edges.insert(function, edges);
    }
    carrier::possible_at_body(function, &world.source_relations.edges[&function])
}

/// The argument a call into `function` passes its stack family's stack in:
/// `None` when `function` is in no published family. A literal list passed
/// there must keep its cells, because the solver can start only from a stack
/// whose cells it knows. `Err` holds the family fact still to wait for.
pub(in crate::compiler2) fn stack_carrier(
    world: &mut World,
    function: FunctionId,
    uses: &mut UseCollector,
) -> Result<Option<usize>, AwaitedFacts> {
    if !cache_edges(world, function) {
        return Ok(None);
    }
    match uses.classify(world, FactKey::StackFamily(function)) {
        AnswerUse::Wait(wait) => return Err(vec![wait]),
        AnswerUse::Partner(read) | AnswerUse::Concluded(read) => uses.record_read(read),
    }
    Ok(world
        .stack_relations()
        .family(function)
        .and_then(|cycle| cycle.positions.get(&function))
        .map(|slot| slot.0))
}

/// Whether the routes of `function`'s published stack family follow `tail`.
/// An analysis publishes a call site's targets as a fact exactly then.
pub(in crate::compiler2) fn follows_call_site(world: &World, function: FunctionId, tail: &LoweredTail) -> bool {
    world
        .source_relations
        .published
        .get(&function)
        .is_some_and(|cycle| cycle.follows(tail))
}

/// Publish the stack shape alongside the static reach which owns the edge
/// walk. Activations can share its subscriptions across all argument rows.
pub(in crate::compiler2) fn define_stack_family(
    world: &mut World,
    tel: &impl Telemetry,
    function: FunctionId,
    reach: &BTreeSet<FunctionId>,
    uses: &mut UseCollector,
) -> bool {
    let cycle = if !reach.contains(&function) {
        None
    } else if cache_edges(world, function) {
        describe_reached(world, function, reach, uses)
    } else {
        // A lowered body can begin transporting a list while its callees
        // remain exactly the same.
        uses.read(FactKey::LoweredBody(function));
        None
    };
    if world.source_relations.published.get(&function) == cycle.as_ref() {
        return false;
    }
    if let Some(cycle) = cycle {
        world.source_relations.published.insert(function, cycle);
    } else {
        world.source_relations.published.remove(&function);
    }
    tel.raw_event2(&["fz", "compiler2", "stack_family", "defined"], &*world, &function);
    true
}

fn describe_reached(
    world: &mut World,
    function: FunctionId,
    reach: &BTreeSet<FunctionId>,
    uses: &mut UseCollector,
) -> Option<Rc<Cycle>> {
    let members = world.cycle_members(function, reach);
    let description = if let Some(cached) = world
        .source_relations
        .descriptions
        .get(&function)
        .filter(|cached| cached.members == members)
    {
        cached.clone()
    } else {
        let mut ready = true;
        for &member in &members {
            if !world.has_fact(&FactKey::LoweredBody(member)) {
                uses.read(FactKey::LoweredBody(member));
                ready = false;
            }
        }
        if !ready {
            return None;
        }
        let mut edges = BTreeSet::new();
        for &member in &members {
            cache_edges(world, member);
            let handoffs = &world.source_relations.edges[&member];
            if members.len() > 1
                && !handoffs
                    .iter()
                    .any(|(_, (target, _), _)| *target != member && members.binary_search(target).is_ok())
            {
                // No transported stack can leave this member and stay in
                // the component. Only this body can repair that handoff.
                uses.read(FactKey::LoweredBody(member));
                return None;
            }
            edges.extend(handoffs.iter().copied());
        }
        let groups = spine_components(&edges);
        let cycle = match groups.as_slice() {
            [group] if group.len() == members.len() => {
                let positions = group.iter().copied().collect::<BTreeMap<_, _>>();
                if positions.keys().copied().eq(members.iter().copied()) {
                    let (consumers, preserved) = input_uses(world, &positions);
                    Some(Rc::new(Cycle {
                        positions,
                        consumers,
                        preserved,
                    }))
                } else {
                    None
                }
            }
            _ => None,
        };
        let description = Rc::new(Description { members, cycle });
        for &member in &description.members {
            world.source_relations.descriptions.insert(member, description.clone());
        }
        description
    };
    for &member in &description.members {
        uses.read(FactKey::LoweredBody(member));
    }
    description.cycle.clone()
}
fn observable(value: &Value, from: FunctionId, known: &BTreeSet<(FunctionId, ArgumentSlot)>) -> bool {
    match value {
        Value::Opaque | Value::Stack(_) => false,
        Value::Argument(i) => known.contains(&(from, *i)),
        Value::Tuple(xs) => xs.iter().all(|v| observable(v, from, known)),
        Value::Cons(p) => observable(&p.0, from, known) && observable(&p.1, from, known),
        Value::Primitive(_, v) => observable(v, from, known),
        Value::Map(xs) => xs.is_empty(),
        _ => true,
    }
}
fn observations(world: &World, cycle: &Cycle, seed: &Entry, edges: &[Edge]) -> Vec<(FunctionId, ArgumentSlot)> {
    let mut known = cycle
        .positions
        .iter()
        .flat_map(|(&f, &stack)| {
            (0..world.function_arity(f))
                .map(ArgumentSlot)
                .filter(move |i| *i != stack)
                .map(move |i| (f, i))
        })
        .collect::<BTreeSet<_>>();
    loop {
        let mut invalid = BTreeSet::new();
        for (source, destination, operands) in std::iter::once((seed.function, seed.function, &seed.operands))
            .chain(edges.iter().map(|e| (e.source, e.destination, &e.operands)))
        {
            for (i, value) in operands.iter().enumerate() {
                if !observable(value, source, &known) {
                    invalid.insert((destination, ArgumentSlot(i)));
                }
            }
        }
        let before = known.len();
        known.retain(|x| !invalid.contains(x));
        if known.len() == before {
            break;
        }
    }
    known
        .into_iter()
        .filter(|(f, i)| cycle.consumers.contains(f) && !cycle.preserved.contains(i))
        .collect()
}
fn derive(
    world: &mut World,
    tel: &impl Telemetry,
    cycle: &Cycle,
    from: FunctionId,
    seed: &[Ty],
    reads: &mut ProofReads,
) -> Result<StackRelation, StackProofFailure> {
    if !cycle.starts_with_finite_stack(from, seed, world.types_mut()) {
        return Err(StackProofFailure::EntryStackNotFiniteList);
    }
    let values = seed
        .iter()
        .map(|ty| operand(world, *ty, &mut BTreeSet::new(), reads))
        .collect::<Vec<_>>();
    let start = Entry {
        function: from,
        operands: values,
    };
    let (edges, scalars) = templates(world, &cycle.positions, from, &start.operands, reads)?;
    if carrier::has_recursive_payload_growth(&cycle.positions, &edges) {
        return Err(StackProofFailure::PayloadNestsRecursively);
    }
    let observe = observations(world, cycle, &start, &edges);
    let native = build(world, &cycle.positions, &edges, &start, &observe)?;
    let mut relation = native.solve(world, tel, from)?;
    relation.scalars = scalars;
    relation.native = Some(Rc::new(native));
    Ok(relation)
}

pub(in crate::compiler2) struct FamilyInputs {
    cycle: Rc<Cycle>,
    seeds: Vec<(ActivationKey, Vec<Ty>, Option<Rc<StackRelation>>)>,
}

/// The facts a stack solution was built without, which its reader waits on.
pub(in crate::compiler2) type AwaitedFacts = Vec<FactUse<FactKey>>;

/// The stack family an activation's inputs pass through, with each incoming
/// seed's solution. `Err` holds the facts some seed's solution is still waiting
/// on: until they arrive the solver has no answer, and reading its silence as
/// "no solution" would type the stack as a plain list and publish rows the
/// solved stack rules out.
pub(in crate::compiler2) fn family_inputs(
    world: &mut World,
    tel: &impl Telemetry,
    key: &ActivationKey,
    uses: &mut UseCollector,
) -> Result<(Option<FactKey>, Option<FamilyInputs>), AwaitedFacts> {
    if !cache_edges(world, key.function) {
        return Ok((None, None));
    }
    let fact = FactKey::StackFamily(key.function);
    let Some(cycle) = world.source_relations.published.get(&key.function).cloned() else {
        // A reachable tail call may use this conclusion after a peer edit.
        // A walk consisting solely of terminal paths does not consult it.
        return Ok((Some(fact), None));
    };
    uses.read(fact);
    let incoming = world
        .source_relations
        .seeds(&world.activation_inputs, key, &cycle, uses, |fact| {
            world
                .work_graph
                .facts()
                .revision(&DependencyKey::Fact(fact.clone()))
                .is_some()
        });
    if incoming.is_empty() {
        return Ok((None, None));
    }
    let mut all = Vec::new();
    let mut pending = Vec::new();
    for (root, seed) in incoming {
        let function = root.function;
        let current = world
            .source_relations
            .solutions
            .get(&function)
            .and_then(|entries| entries.get(&seed))
            .is_some_and(|existing| existing.current(world, &cycle));
        if !current {
            let solution = solve(world, tel, &cycle, function, &seed);
            world
                .source_relations
                .solutions
                .entry(function)
                .or_default()
                .insert(seed.clone(), solution);
            tel.raw_event3(&["fz", "compiler2", "stack_seed", "solved"], &*world, &root, &seed);
        }
        let solution = &world.source_relations.solutions[&function][&seed];
        pending.extend(solution.pending(world));
        let rows = solution.observe(uses);
        all.push((root, seed, rows));
    }
    if !pending.is_empty() {
        return Err(pending);
    }
    Ok((None, Some(FamilyInputs { cycle, seeds: all })))
}

fn solve(world: &mut World, tel: &impl Telemetry, cycle: &Rc<Cycle>, function: FunctionId, seed: &[Ty]) -> Solution {
    let mut reads = ProofReads::default();
    let rows = derive(world, tel, cycle, function, seed, &mut reads).map(Rc::new);
    let mut recorded = RecordedReads::default();
    for fact in reads.facts() {
        let settlement = Settlement::recorded(reads.requires_settlement(&fact), || world.fact_is_settled(&fact));
        recorded.record(world, fact, settlement);
    }
    Solution {
        cycle: cycle.clone(),
        rows,
        reads: recorded,
    }
}

impl FamilyInputs {
    fn receiver_products(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        key: &ActivationKey,
        uses: &mut UseCollector,
    ) -> Vec<(ArgumentSlot, adapter::RoutedStackRow)> {
        let mut output = Vec::new();
        let slot = self.cycle.positions[&key.function];
        let arity = world.function_ref(key.function).arity;
        for (root, seed, relation) in &self.seeds {
            let Some(relation) = relation else { continue };
            let Some(native) = &relation.native else { continue };
            let solved = relation.routes.rows(world, tel, uses, root, native, &self.cycle);
            let Some(products) = solved.get(key) else { continue };
            for product in products {
                let mut product = product.clone();
                for i in (0..arity).map(ArgumentSlot) {
                    if i == slot || product.operands.iter().any(|(j, _)| *j == i) {
                        continue;
                    }
                    let t = relation.scalars.get(key.function, i).or_else(|| {
                        self.cycle
                            .preserved
                            .contains(&i)
                            .then(|| seed.get(i.0).copied())
                            .flatten()
                    });
                    if let Some(t) = t {
                        product.operands.push((i, Some(t)));
                    }
                }
                if !output.iter().any(|(_, p)| p == &product) {
                    output.push((slot, product));
                }
            }
        }
        output
    }
    pub(in crate::compiler2) fn split_receiver_rows(
        &self,
        world: &mut World,
        tel: &impl Telemetry,
        key: &ActivationKey,
        uses: &mut UseCollector,
        input_rows: Vec<Vec<Ty>>,
        row_entries: Vec<Rc<[MapReach]>>,
    ) -> (Vec<Vec<Ty>>, Vec<Rc<[MapReach]>>) {
        let products = self.receiver_products(world, tel, key, uses);
        let mut rows = Vec::new();
        let mut entries = Vec::new();
        for (row, entry) in input_rows.iter().zip(&row_entries) {
            for split in receiver_rows(world.types(), row, &products) {
                if !rows.iter().zip(&entries).any(|(r, e)| r == &split && e == entry) {
                    rows.push(split);
                    entries.push(entry.clone());
                }
            }
        }
        let split = ReceiverSplit {
            inputs: input_rows,
            products,
            rows,
        };
        tel.raw_event3(&["fz", "compiler2", "stack_receiver", "split"], &*world, key, &split);
        (split.rows, entries)
    }

    /// The argument rows a call site receives from a cycle's solved stacks.
    /// `None` when no seed's relation covers the site.
    pub(in crate::compiler2) fn publish(
        &self,
        types: &mut fz_types::Types,
        site: PublishingSite,
        source_argument: impl Fn(usize) -> Option<Ty>,
        actual: &[Ty],
    ) -> Option<Vec<Vec<Ty>>> {
        let slot = *self.cycle.positions.get(&site.destination)?;
        let mut rows = Vec::new();
        let mut witnessed = false;
        let mut last_suffix = None;
        for (_, seed, relation) in &self.seeds {
            if self
                .cycle
                .preserved
                .iter()
                .any(|&i| matches!((source_argument(i.0),seed.get(i.0)),(Some(x),Some(y)) if types.is_disjoint(&x,y)))
            {
                continue;
            }
            let relation = relation.as_ref()?;
            let alternatives = relation.sites.get(&site)?;
            witnessed = true;
            for alternative in alternatives {
                if alternative.source_operands.iter().any(|&(slot,domain)|
                    matches!((source_argument(slot.0),domain),(Some(actual),Some(domain)) if types.is_disjoint(&actual,&domain))) {continue;}
                let Some(mut candidate) = receiver::publication(types, actual, slot, &alternative.destination) else {
                    continue;
                };
                if alternative.destination.stack.is_some() {
                    let source = source_argument(self.cycle.positions[&site.source].0)?;
                    let transfer = (source, alternative.popped, alternative.written);
                    let residual = match last_suffix {
                        Some((previous, suffix)) if previous == transfer => suffix,
                        _ => {
                            let suffix =
                                receiver::transferred_suffix(types, source, alternative.popped, alternative.written);
                            last_suffix = Some((transfer, suffix));
                            suffix
                        }
                    };
                    let Some(stack) = receiver::meet(types, candidate[slot.0], residual) else {
                        continue;
                    };
                    candidate[slot.0] = stack;
                }
                if !rows.contains(&candidate) {
                    rows.push(candidate);
                }
            }
        }
        witnessed.then_some(rows)
    }
}

pub(in crate::compiler2) use adapter::PublishingSite;

/// A receiver's input rows, the route products it compared them with, and
/// the rows it keeps: each input row is split into the products that answer
/// it, or kept as it is when none does.
pub(crate) struct ReceiverSplit {
    pub inputs: Vec<Vec<Ty>>,
    pub products: Vec<(ArgumentSlot, adapter::RoutedStackRow)>,
    pub rows: Vec<Vec<Ty>>,
}

/// The row `product` answers for `row` with `stack` at `slot`: each other
/// column takes the product's operand domain where that domain dominates the
/// actual column. `Err` names the first column whose domain does not.
pub(crate) fn product_row(
    types: &fz_types::Types,
    row: &[Ty],
    slot: ArgumentSlot,
    product: &adapter::RoutedStackRow,
    stack: Ty,
) -> Result<Vec<Ty>, usize> {
    row.iter()
        .enumerate()
        .map(|(column, &actual)| {
            if ArgumentSlot(column) == slot {
                return Ok(stack);
            }
            let domain = product
                .operands
                .iter()
                .find(|(i, _)| *i == ArgumentSlot(column))
                .and_then(|(_, domain)| *domain)
                .unwrap_or_else(|| types.any());
            if types.row_column_dominates(&domain, &actual) {
                Ok(domain)
            } else {
                Err(column)
            }
        })
        .collect()
}

fn receiver_rows(
    types: &fz_types::Types,
    row: &[Ty],
    products: &[(ArgumentSlot, adapter::RoutedStackRow)],
) -> Vec<Vec<Ty>> {
    let mut result = Vec::new();
    for (slot, prod) in products {
        let slot = *slot;
        let actual_stack = row[slot.0];
        let pieces = prod
            .partitions
            .iter()
            .copied()
            .filter(|part| types.row_column_dominates(&actual_stack, part))
            .collect::<Vec<_>>();
        let covered_part = !pieces.is_empty();
        for stack in pieces.into_iter().chain((!covered_part).then_some(prod.stack)) {
            if stack == actual_stack || !covered_part && !types.row_column_dominates(&actual_stack, &stack) {
                continue;
            }
            if let Ok(product) = product_row(types, row, slot, prod, stack)
                && !result.contains(&product)
            {
                result.push(product);
            }
        }
    }
    if !result.iter().any(|product| types.row_dominates(row, product)) {
        result.insert(0, row.to_vec());
    }
    result
}
