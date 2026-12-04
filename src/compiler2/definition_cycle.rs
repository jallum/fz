//! A module definition that waits on itself.
//!
//! Code that runs while a module is being defined (a macro the body invokes,
//! and everything that macro's compiled program needs) can call into that
//! module. The module's definition then waits on code that waits on the
//! module's definition, and the drive stalls. At the terminal frontier that
//! loop is visible in the waits: each stalled job waits on a fact or a
//! product, each fact has the job that produces it, each suspended product
//! traversal holds its exact fact waits, and a job that finished is still on
//! the loop while a fact it read can move.
//!
//! The work graph answers in an unspecified order, so the report is chosen by
//! rank, not by the order the walk happens to meet things in: the loop is
//! found layer by layer, and the entry and exit are the least candidates in the
//! semantic order `World` owns.

use crate::fast_hash::{HashMap, HashSet};

use super::drive::{DependencyKey, Derivation, FactKey, Job, WorkGraph, fact_dependency};
use super::identity::ModuleId;
use super::pull::ProductScope;
use super::types::Types;
use fz_engine::{ExternalDependencyStates, FactReadiness, FactUse, SemanticOrd, UnresolvedWait};

/// The loop through `DefineModule(module)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DefinitionCycle {
    pub(crate) module: ModuleId,
    /// The job on the loop that waits on a fact the module's definition
    /// produces: the least such job in the nearest layer that has one.
    pub(crate) entry: Job,
    /// What the module's definition waits on to reach `entry`: the least of
    /// its waits that lead there by a shortest path.
    pub(crate) exit: DependencyKey,
    /// Every stalled job that waits, directly or through others, on the
    /// module's definition. A wait whose producer is one of them is stalled
    /// because of the loop.
    pub(crate) stalled_by_it: HashSet<Job>,
}

/// Who waits on whom among the stalled jobs.
pub(crate) struct WaitForGraph {
    /// The jobs parked on a wait, in the frontier's order, so the module
    /// reported first is the same on every run. A job reached only through a
    /// finished job's reads has no waits and so cannot start a loop.
    waiting_jobs: Vec<Job>,
    /// What each parked job stands waiting on.
    edges: HashMap<Job, Vec<(DependencyKey, Vec<Job>)>>,
    /// What keeps a job's answers from being final: the facts it read that
    /// can still move. A job reads on while it waits, but a definition is on a
    /// loop only through what it waits on, so the walk never leaves the
    /// definition by one of these. Each list is read as a set.
    unquiet_reads: HashMap<Job, Vec<(DependencyKey, Vec<Job>)>>,
}

impl WaitForGraph {
    /// A stalled job waits on the job that produces what it waits for, and,
    /// when the wait is `Concluded` or `Settled`, on every answer the work
    /// graph says holds that fact back from that job (`Scheduler::holding_back`).
    /// A held-back answer that is unfinal waits in turn on the answers holding
    /// back each read that makes it so (`Scheduler::unquiet_reads`): a job that
    /// finished is still on the loop while what it read can move. The work
    /// graph names those answers in no particular order; the walk reads each
    /// list as a set.
    ///
    /// `producer` names the job that publishes a fact; `product_waits` names the
    /// facts the suspended traversal is waiting on.
    pub(crate) fn new(
        waits: &[UnresolvedWait<Job, DependencyKey>],
        work_graph: &WorkGraph,
        external: &impl ExternalDependencyStates<DependencyKey>,
        producer: impl Fn(&FactKey) -> Option<Job>,
        product_waits: impl Fn(&ProductScope) -> Vec<FactUse<FactKey>>,
    ) -> Self {
        let holders_of = |reader: &Job, wait: &FactUse<DependencyKey>| -> Vec<&Derivation> {
            match wait.fact() {
                DependencyKey::Fact(_) => work_graph.holding_back(reader, wait),
                DependencyKey::Product(_) if wait.readiness() == FactReadiness::Current => Vec::new(),
                DependencyKey::Product(address) => product_waits(&address.scope)
                    .into_iter()
                    .flat_map(|question| work_graph.holding_back(reader, &fact_dependency(question)))
                    .collect(),
            }
        };
        let mut graph = Self {
            waiting_jobs: Vec::new(),
            edges: HashMap::default(),
            unquiet_reads: HashMap::default(),
        };
        let mut unexamined: Vec<&Derivation> = Vec::new();
        for wait in waits {
            let dependency = wait.fact.fact();
            let produced: Vec<Job> = match dependency {
                DependencyKey::Fact(fact) => producer(fact).into_iter().collect(),
                DependencyKey::Product(address) => product_waits(&address.scope)
                    .iter()
                    .filter_map(|question| producer(question.fact()))
                    .collect(),
            };
            for job in &wait.jobs {
                let holders = holders_of(job, &wait.fact);
                let mut next = produced.clone();
                next.extend(holders.iter().map(|holder| holder.job.clone()));
                unexamined.extend(holders);
                graph.edges_of_waiting_job(job).push((dependency.clone(), next));
            }
        }
        let mut examined = HashSet::default();
        while let Some(answer) = unexamined.pop() {
            if !examined.insert(answer) {
                continue;
            }
            for read in work_graph.unquiet_reads(answer, external) {
                let holders = holders_of(&answer.job, &FactUse::settled(read.fact().clone()));
                let next: Vec<Job> = holders.iter().map(|holder| holder.job.clone()).collect();
                graph
                    .unquiet_reads
                    .entry(answer.job.clone())
                    .or_default()
                    .push((read.fact().clone(), next));
                unexamined.extend(holders);
            }
        }
        graph
    }

    fn edges_of_waiting_job(&mut self, job: &Job) -> &mut Vec<(DependencyKey, Vec<Job>)> {
        if !self.edges.contains_key(job) {
            self.waiting_jobs.push(job.clone());
        }
        self.edges.entry(job.clone()).or_default()
    }

    /// The first stalled module definition that its own waits lead back to.
    pub(crate) fn definition_cycle(&self, types: &Types) -> Option<DefinitionCycle> {
        self.waiting_jobs.iter().find_map(|job| match job {
            Job::DefineModule(module) => self.cycle_through(*module, job, types),
            _ => None,
        })
    }

    /// Walks outward from `definition` one layer at a time, a layer being the
    /// jobs first reached after that many steps. The layer where the walk first
    /// meets the definition again is the same whatever order the walk visits
    /// jobs in, so the loop is reported from that layer. Layer 0 is the
    /// definition alone, which closes the loop when it waits on a fact it
    /// produces itself; layer 1 is what the definition's own waits lead to.
    fn cycle_through<'a>(&'a self, module: ModuleId, definition: &'a Job, types: &Types) -> Option<DefinitionCycle> {
        let cycle_in = |layer: &Layer<'a>| {
            let (entry, exit) = self.least_closing_step(layer, definition, types)?;
            Some(DefinitionCycle {
                module,
                entry: entry.clone(),
                exit: exit.clone(),
                stalled_by_it: self.waiting_on(definition),
            })
        };
        let mut reached: HashSet<&Job> = HashSet::from_iter([definition]);
        if let Some(cycle) = cycle_in(&self.definition_alone(definition)) {
            return Some(cycle);
        }
        let mut layer = self.waited_on_by(definition, &reached);
        while !layer.is_empty() {
            if let Some(cycle) = cycle_in(&layer) {
                return Some(cycle);
            }
            reached.extend(layer.keys());
            layer = self.layer_after(&layer, definition, &reached);
        }
        None
    }

    /// Layer 0: the definition, carrying the waits of its own that wait on a
    /// fact it produces, so that closing on itself reports the wait it closed by.
    fn definition_alone<'a>(&'a self, definition: &'a Job) -> Layer<'a> {
        let closing_waits = self
            .edges_of(definition, definition)
            .filter(|edge| closes_on(edge, definition))
            .map(|edge| &edge.0)
            .collect();
        Layer::from_iter([(definition, closing_waits)])
    }

    /// Layer 1: each job one of the definition's waits leads to, with the waits
    /// that lead to it.
    fn waited_on_by<'a>(&'a self, definition: &'a Job, reached: &HashSet<&Job>) -> Layer<'a> {
        let mut first = Layer::default();
        for edge in self.edges_of(definition, definition) {
            for producer in edge.1.iter().filter(|producer| !reached.contains(producer)) {
                first.entry(producer).or_default().insert(&edge.0);
            }
        }
        first
    }

    /// Of the jobs in `layer` that wait on a fact `definition` produces, the
    /// least; and of the definition's waits that lead to it, the least.
    fn least_closing_step<'a>(
        &'a self,
        layer: &Layer<'a>,
        definition: &Job,
        types: &Types,
    ) -> Option<(&'a Job, &'a DependencyKey)> {
        let (entry, exits) = layer
            .iter()
            .filter(|(job, _)| self.edges_of(job, definition).any(|edge| closes_on(edge, definition)))
            .min_by(|(left, _), (right, _)| left.semantic_cmp(right, types))?;
        let exit = exits
            .iter()
            .copied()
            .min_by(|left, right| left.semantic_cmp(right, types))?;
        Some((entry, exit))
    }

    /// The jobs `layer` waits on that no earlier layer reached, each carrying
    /// the waits of the definition that led to the jobs waiting on it.
    fn layer_after<'a>(&'a self, layer: &Layer<'a>, definition: &Job, reached: &HashSet<&Job>) -> Layer<'a> {
        let mut next = Layer::default();
        for (job, exits) in layer {
            for edge in self.edges_of(job, definition) {
                for producer in edge.1.iter().filter(|producer| !reached.contains(producer)) {
                    next.entry(producer).or_default().extend(exits.iter().copied());
                }
            }
        }
        next
    }

    /// Every job from which `target` is reachable, `target` included.
    fn waiting_on(&self, target: &Job) -> HashSet<Job> {
        let mut waiters_of: HashMap<&Job, Vec<&Job>> = HashMap::default();
        for (job, job_edges) in self.edges.iter().chain(&self.unquiet_reads) {
            for producer in job_edges.iter().flat_map(|(_, producers)| producers) {
                waiters_of.entry(producer).or_default().push(job);
            }
        }
        let mut reached = HashSet::from_iter([target.clone()]);
        let mut frontier = vec![target];
        while let Some(job) = frontier.pop() {
            for waiter in waiters_of.get(job).into_iter().flatten() {
                if reached.insert((*waiter).clone()) {
                    frontier.push(waiter);
                }
            }
        }
        reached
    }

    /// Where `job` waits, and, except for the definition the walk started
    /// from, what it read that can still move.
    fn edges_of<'a>(
        &'a self,
        job: &Job,
        definition: &Job,
    ) -> impl Iterator<Item = &'a (DependencyKey, Vec<Job>)> + use<'a> {
        let waits = self.edges.get(job).into_iter().flatten();
        let reads = self.unquiet_reads.get(job).filter(|_| job != definition);
        waits.chain(reads.into_iter().flatten())
    }
}

/// The jobs one step further out, each with the waits of the definition that
/// lead to it by a shortest path. The definition alone, as layer 0, carries
/// the waits of its own that close on it.
type Layer<'a> = HashMap<&'a Job, HashSet<&'a DependencyKey>>;

/// A wait on a fact the definition produces. A wait on a product that leads
/// back to the definition does not close the loop: only a fact wait does.
fn closes_on(edge: &(DependencyKey, Vec<Job>), definition: &Job) -> bool {
    matches!(edge.0, DependencyKey::Fact(_)) && edge.1.contains(definition)
}

#[cfg(test)]
#[path = "definition_cycle_test.rs"]
mod definition_cycle_test;
