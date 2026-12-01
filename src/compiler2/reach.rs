//! What a node reaches, answered once and shared.
//!
//! Two questions ask "which nodes can I get to by following one or more
//! edges?": is a function recursive (it reaches itself over its static
//! callees), and is a call on a cycle (the callee reaches back to the caller
//! over settled call-site targets). Each answer is a World fact
//! (`FactKey::StaticReach`, `FactKey::ExecutableReach`) whose job walks the
//! edge facts of everything the node reaches and reads every one of them, so
//! a change to any edge in the cone reopens the answer. A reach never reads
//! another reach.
//!
//! The input-demand solver asks a third, narrower question: which functions
//! an input is forwarded to (`forwarding_reach` in `jobs/keying.rs`). Its
//! edges are only the calls that carry an input on, it is computed inside the
//! `InputDemand` job over that job's own graph, and it is not answered here.

use crate::fast_hash::{HashMap, HashSet, IndexSet};

use super::executable_facts::TransportOrigin;
use super::identity::{ExecutableKey, ExecutableNeed, RootId};
use super::world::World;
use fz_engine::SemanticOrd;

/// Which call-site targets are the edges of an executable's reach.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallChain {
    /// Every settled call-site target except call sites whose return arrives
    /// through a closure call: the edges of a direct call chain.
    Direct,
    /// Every settled call-site target, closure calls included.
    All,
}

/// The entry graph serves every query whose source it contains. A callable
/// reached only through a value can have its own disconnected call graph.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ReachSeed {
    Entry(RootId),
    Callee(ExecutableKey),
}

impl ReachSeed {
    pub(super) fn keying_facts(&self, world: &mut World) -> Option<[super::drive::FactKey; 2]> {
        let Self::Entry(root) = self else { return None };
        let entry = world.root_entry(*root);
        world.activation_key_prerequisites(*root, entry.function, &entry.input)
    }

    pub(super) fn executable(&self, world: &mut World) -> ExecutableKey {
        match self {
            Self::Entry(root) => world.root_entry_executable(*root),
            Self::Callee(key) => key.clone(),
        }
    }
}

impl SemanticOrd<super::types::Types> for ReachSeed {
    fn semantic_cmp(&self, other: &Self, types: &super::types::Types) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Entry(a), Self::Entry(b)) => a.cmp(b),
            (Self::Callee(a), Self::Callee(b)) => a.semantic_cmp(b, types),
            (Self::Entry(_), Self::Callee(_)) => std::cmp::Ordering::Less,
            (Self::Callee(_), Self::Entry(_)) => std::cmp::Ordering::Greater,
        }
    }
}

/// Direct calls form the prefix. A target called both ways belongs to it.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct CallEdges {
    pub(super) targets: Vec<usize>,
    pub(super) direct: usize,
}

impl CallEdges {
    fn targets(&self, chain: CallChain) -> &[usize] {
        match chain {
            CallChain::Direct => &self.targets[..self.direct],
            CallChain::All => &self.targets,
        }
    }
}

/// A closed graph of settled calls. Component numbers increase in topological
/// order. Calls inside a component can reach each other; a path to an earlier
/// component is impossible. Other one-way queries follow the actual edges.
#[derive(Debug)]
pub(crate) struct ExecutableGraph {
    nodes: IndexSet<ExecutableKey>,
    edges: Vec<CallEdges>,
    direct: std::cell::OnceCell<Vec<usize>>,
    all: std::cell::OnceCell<Vec<usize>>,
}

impl PartialEq for ExecutableGraph {
    fn eq(&self, other: &Self) -> bool {
        self.nodes.as_slice() == other.nodes.as_slice() && self.edges == other.edges
    }
}

impl Eq for ExecutableGraph {}

impl ExecutableGraph {
    pub(super) fn new(nodes: IndexSet<ExecutableKey>, edges: Vec<CallEdges>) -> Self {
        Self {
            nodes,
            edges,
            direct: Default::default(),
            all: Default::default(),
        }
    }

    fn components(&self, chain: CallChain) -> &[usize] {
        let slot = match chain {
            CallChain::Direct => &self.direct,
            CallChain::All => &self.all,
        };
        slot.get_or_init(|| Self::number_components(&self.edges, chain))
    }

    fn number_components(edges: &[CallEdges], chain: CallChain) -> Vec<usize> {
        let mut reverse = vec![Vec::new(); edges.len()];
        for (source, targets) in edges.iter().enumerate() {
            for &target in targets.targets(chain) {
                reverse[target].push(source);
            }
        }

        let mut visited = vec![false; edges.len()];
        let mut finished = Vec::with_capacity(edges.len());
        for start in 0..edges.len() {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            let mut frames = vec![(start, edges[start].targets(chain).iter())];
            while let Some((node, children)) = frames.last_mut() {
                if let Some(&child) = children.next() {
                    if !visited[child] {
                        visited[child] = true;
                        frames.push((child, edges[child].targets(chain).iter()));
                    }
                } else {
                    finished.push(*node);
                    frames.pop();
                }
            }
        }

        let mut component = vec![usize::MAX; edges.len()];
        for (number, start) in finished.into_iter().rev().enumerate() {
            if component[start] != usize::MAX {
                continue;
            }
            component[start] = number;
            let mut stack = vec![start];
            while let Some(node) = stack.pop() {
                for &parent in &reverse[node] {
                    if component[parent] == usize::MAX {
                        component[parent] = number;
                        stack.push(parent);
                    }
                }
            }
        }
        component
    }

    pub(crate) fn reaches(&self, from: &ExecutableKey, owner: &ExecutableKey, chain: CallChain) -> Option<bool> {
        let from = self.nodes.get_index_of(from)?;
        let Some(owner) = self.nodes.get_index_of(owner) else {
            return Some(false);
        };
        let component = self.components(chain);
        let target = component[owner];
        if component[from] >= target {
            return Some(component[from] == target);
        }
        let mut seen = HashSet::from_iter([from]);
        let mut stack = vec![from];
        while let Some(node) = stack.pop() {
            for &next in self.edges[node].targets(chain) {
                if component[next] == target {
                    return Some(true);
                }
                if component[next] < target && seen.insert(next) {
                    stack.push(next);
                }
            }
        }
        Some(false)
    }
}

/// Every typed target is a member of the graph, including targets entered only
/// through a closure. The edge policy filters paths when a reader asks.
pub(super) fn executable_calls(world: &World, executable: &ExecutableKey) -> Vec<(ExecutableKey, bool)> {
    let facts = world.executable_facts(executable).expect("settled executable facts");
    let mut targets = HashMap::<ExecutableKey, bool>::default();
    for (site, summary) in facts.callsites() {
        let direct = !matches!(
            facts.callsite_return_origin(*site),
            Some(TransportOrigin::ClosureCallReturn { .. })
        );
        let need = facts
            .callsite_needs()
            .get(site)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        for activation in summary.targets.iter().filter_map(|target| target.activation.as_ref()) {
            *targets
                .entry(ExecutableKey {
                    activation: activation.clone(),
                    need,
                })
                .or_default() |= direct;
        }
    }
    let mut targets: Vec<_> = targets.into_iter().collect();
    targets
        .sort_by(|(a, direct_a), (b, direct_b)| direct_b.cmp(direct_a).then_with(|| a.semantic_cmp(b, world.types())));
    targets
}

#[cfg(test)]
#[path = "reach_test.rs"]
mod tests;
