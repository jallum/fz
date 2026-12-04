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

use crate::fast_hash::{HashMap, HashSet};

use super::drive::{DependencyKey, Derivation, FactKey, Job, WorkGraph, fact_dependency};
use super::identity::ModuleId;
use super::pull::ProductScope;
use super::types::Types;
use fz_engine::{ExternalDependencyStates, FactReadiness, FactUse, UnresolvedWait};

/// The loop through `DefineModule(module)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DefinitionCycle {
    pub(crate) module: ModuleId,
    /// The job on the loop that waits on a fact the module's definition
    /// produces.
    pub(crate) entry: Job,
    /// What the module's definition waits on: the loop's first step.
    pub(crate) exit: DependencyKey,
    /// Every stalled job that waits, directly or through others, on the
    /// module's definition. A wait whose producer is one of them is stalled
    /// because of the loop.
    pub(crate) stalled_by_it: HashSet<Job>,
}

/// Who waits on whom among the stalled jobs.
pub(crate) struct WaitForGraph {
    /// In the frontier's order, so the loop found first is the same on
    /// every run.
    jobs: Vec<Job>,
    /// What each parked job stands waiting on.
    edges: HashMap<Job, Vec<(DependencyKey, Vec<Job>)>>,
    /// What keeps a job's answers from being final: the facts it read that
    /// can still move. A job reads on while it waits, but a definition is on a
    /// loop only through what it waits on, so the walk never leaves the
    /// definition by one of these.
    unquiet_reads: HashMap<Job, Vec<(DependencyKey, Vec<Job>)>>,
}

impl WaitForGraph {
    /// A stalled job waits on the job that produces what it waits for, and,
    /// when the wait is `Concluded` or `Settled`, on every answer the work
    /// graph says holds that fact back from that job (`Scheduler::holding_back`). A held-back
    /// answer that is unfinal waits in turn on the answers holding back each
    /// read that makes it so (`Scheduler::unquiet_reads`): a job that finished
    /// is still on the loop while what it read can move.
    ///
    /// `producer` names the job that publishes a fact; `product_waits` names the
    /// facts the suspended traversal is waiting on.
    pub(crate) fn new(
        waits: &[UnresolvedWait<Job, DependencyKey>],
        work_graph: &WorkGraph,
        external: &impl ExternalDependencyStates<DependencyKey>,
        types: &Types,
        producer: impl Fn(&FactKey) -> Option<Job>,
        product_waits: impl Fn(&ProductScope) -> Vec<FactUse<FactKey>>,
    ) -> Self {
        let holders_of = |reader: &Job, wait: &FactUse<DependencyKey>| -> Vec<&Derivation> {
            match wait.fact() {
                DependencyKey::Fact(_) => work_graph.holding_back(reader, wait, types),
                DependencyKey::Product(_) if wait.readiness() == FactReadiness::Current => Vec::new(),
                DependencyKey::Product(address) => product_waits(&address.scope)
                    .into_iter()
                    .flat_map(|question| work_graph.holding_back(reader, &fact_dependency(question), types))
                    .collect(),
            }
        };
        let mut graph = Self {
            jobs: Vec::new(),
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
                dedupe(&mut next);
                unexamined.extend(holders);
                graph.note_job(job);
                graph
                    .edges
                    .entry(job.clone())
                    .or_default()
                    .push((dependency.clone(), next.clone()));
            }
        }
        let mut examined = HashSet::default();
        while let Some(answer) = unexamined.pop() {
            if !examined.insert(answer) {
                continue;
            }
            for read in work_graph.unquiet_reads(answer, external, types) {
                let holders = holders_of(&answer.job, &FactUse::settled(read.fact().clone()));
                let mut next: Vec<Job> = holders.iter().map(|holder| holder.job.clone()).collect();
                dedupe(&mut next);
                graph.note_job(&answer.job);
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

    fn note_job(&mut self, job: &Job) {
        if !self.edges.contains_key(job) && !self.unquiet_reads.contains_key(job) {
            self.jobs.push(job.clone());
        }
    }

    /// The first stalled module definition that its own waits lead back to.
    pub(crate) fn definition_cycle(&self) -> Option<DefinitionCycle> {
        self.jobs.iter().find_map(|job| match job {
            Job::DefineModule(module) => self.cycle_through(*module, job),
            _ => None,
        })
    }

    fn cycle_through(&self, module: ModuleId, definition: &Job) -> Option<DefinitionCycle> {
        let mut reached_by: HashMap<Job, (Job, DependencyKey)> = HashMap::default();
        let mut frontier = vec![definition.clone()];
        while !frontier.is_empty() {
            let mut next_frontier = Vec::new();
            for job in frontier {
                for (dependency, producers) in self.edges_of(&job, definition) {
                    for producer in producers {
                        if producer == definition {
                            if !matches!(dependency, DependencyKey::Fact(_)) {
                                continue;
                            }
                            let exit = self.first_step(definition, &job, dependency, &reached_by);
                            return Some(DefinitionCycle {
                                module,
                                entry: job,
                                exit,
                                stalled_by_it: self.waiting_on(definition),
                            });
                        }
                        if !reached_by.contains_key(producer) {
                            reached_by.insert(producer.clone(), (job.clone(), dependency.clone()));
                            next_frontier.push(producer.clone());
                        }
                    }
                }
            }
            frontier = next_frontier;
        }
        None
    }

    /// The dependency the walk left `definition` by on its way to `last`.
    fn first_step(
        &self,
        definition: &Job,
        last: &Job,
        last_dependency: &DependencyKey,
        reached_by: &HashMap<Job, (Job, DependencyKey)>,
    ) -> DependencyKey {
        let mut step = (last.clone(), last_dependency.clone());
        while step.0 != *definition {
            step = reached_by[&step.0].clone();
        }
        step.1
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

fn dedupe(jobs: &mut Vec<Job>) {
    let mut seen = HashSet::default();
    jobs.retain(|job| seen.insert(job.clone()));
}

#[cfg(test)]
#[path = "definition_cycle_test.rs"]
mod definition_cycle_test;
