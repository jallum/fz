//! What a guard already answered about a plan's inputs, said so that another
//! plan can read it.
//!
//! A guard names the values it reads by the plan's own subjects, which mean
//! nothing in another plan. A [`GuardKey`] writes each of them as its path from
//! a plan input instead, so the same expression over the same input reaches the
//! same key in every plan. A fact decides a later question only when that
//! question has the same key: implication between different guards
//! (`n > 0` against `n > 5`) is not claimed.

use super::{PatternDispatchPlan, PatternGuardBinOp, PatternGuardExpr, PatternGuardUnaryOp};
use crate::dispatch_matrix::{
    DispatchNode, GraphNodeId, GuardId, OutcomeId, ProjectionKind, Region, SubjectId, SubjectSource,
};
use crate::ground_value::GroundValue;

/// A guard expression over a plan's inputs, independent of the plan that
/// asks it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum GuardKey {
    Const(GroundValue),
    Tuple(Vec<GuardKey>),
    List {
        items: Vec<GuardKey>,
        tail: Option<Box<GuardKey>>,
    },
    Map(Vec<(GuardKey, GuardKey)>),
    Read(SubjectPath),
    Unary {
        op: PatternGuardUnaryOp,
        expr: Box<GuardKey>,
    },
    Binary {
        op: PatternGuardBinOp,
        lhs: Box<GuardKey>,
        rhs: Box<GuardKey>,
    },
}

/// A value a guard reads: an input, then the projections taken from it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct SubjectPath {
    input: u32,
    projections: Vec<ProjectionKind>,
}

/// A guard and whether it passed.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct GuardFact {
    pub(crate) key: GuardKey,
    pub(crate) passed: bool,
}

impl GuardFact {
    /// What `facts` say of a guard with this key, or `None` when none names it.
    pub(crate) fn answer(facts: &[GuardFact], key: &GuardKey) -> Option<bool> {
        facts.iter().find(|fact| fact.key == *key).map(|fact| fact.passed)
    }

    /// The same fact with each input renamed by `input`, or `None` when it
    /// reads an input `input` has no name for.
    pub(crate) fn renamed(&self, input: &impl Fn(u32) -> Option<u32>) -> Option<Self> {
        Some(Self {
            key: self.key.renamed(input)?,
            passed: self.passed,
        })
    }
}

impl GuardKey {
    fn renamed(&self, input: &impl Fn(u32) -> Option<u32>) -> Option<Self> {
        Some(match self {
            Self::Const(value) => Self::Const(value.clone()),
            Self::Tuple(items) => Self::Tuple(Self::all_renamed(items, input)?),
            Self::List { items, tail } => Self::List {
                items: Self::all_renamed(items, input)?,
                tail: match tail {
                    Some(tail) => Some(Box::new(tail.renamed(input)?)),
                    None => None,
                },
            },
            Self::Map(entries) => Self::Map(
                entries
                    .iter()
                    .map(|(key, value)| Some((key.renamed(input)?, value.renamed(input)?)))
                    .collect::<Option<_>>()?,
            ),
            Self::Read(path) => Self::Read(SubjectPath {
                input: input(path.input)?,
                projections: path.projections.clone(),
            }),
            Self::Unary { op, expr } => Self::Unary {
                op: *op,
                expr: Box::new(expr.renamed(input)?),
            },
            Self::Binary { op, lhs, rhs } => Self::Binary {
                op: *op,
                lhs: Box::new(lhs.renamed(input)?),
                rhs: Box::new(rhs.renamed(input)?),
            },
        })
    }

    fn all_renamed(keys: &[Self], input: &impl Fn(u32) -> Option<u32>) -> Option<Vec<Self>> {
        keys.iter().map(|key| key.renamed(input)).collect()
    }
}

/// What both of two ways to one place know.
fn meet(known: Option<Vec<GuardFact>>, along: Vec<GuardFact>) -> Vec<GuardFact> {
    match known {
        None => along,
        Some(mut known) => {
            known.retain(|fact| along.contains(fact));
            known
        }
    }
}

impl<TypeHandle> PatternDispatchPlan<TypeHandle> {
    /// The key of a guard this plan asks, or `None` when it reads something
    /// no other plan can name: a pinned value, a helper's dispatch, an extern.
    pub(crate) fn guard_key(&self, guard: GuardId) -> Option<GuardKey> {
        self.key_of(self.guards.get(guard.0 as usize)?)
    }

    /// The guards every decision that ends at `outcome` answered, each with
    /// its answer. A guard two paths to the outcome answer differently, or
    /// one path does not ask, is not known there.
    pub(crate) fn outcome_guard_facts(&self, outcome: OutcomeId) -> Vec<GuardFact> {
        let nodes = &self.graph.nodes;
        let mut known: Vec<Option<Vec<GuardFact>>> = vec![None; nodes.len()];
        known[self.graph.root.0 as usize] = Some(Vec::new());
        let mut at_outcome = None;
        for id in self.decision_order() {
            let Some(here) = known[id.0 as usize].clone() else {
                continue;
            };
            match &nodes[id.0 as usize] {
                DispatchNode::Outcome { outcome: reached, .. } if *reached == outcome => {
                    at_outcome = Some(meet(at_outcome, here));
                }
                DispatchNode::Test {
                    predicate,
                    on_match,
                    on_miss,
                } => {
                    let key = match predicate.region {
                        Region::Guard(guard) => self.guard_key(guard),
                        _ => None,
                    };
                    for (edge, passed) in [(on_match, true), (on_miss, false)] {
                        let mut along = here.clone();
                        if let Some(key) = &key {
                            along.push(GuardFact {
                                key: key.clone(),
                                passed,
                            });
                        }
                        let slot = &mut known[edge.target.0 as usize];
                        *slot = Some(meet(slot.take(), along));
                    }
                }
                _ => {}
            }
        }
        at_outcome.unwrap_or_default()
    }

    /// The nodes a decision can reach, each after every node with an edge to
    /// it.
    fn decision_order(&self) -> Vec<GraphNodeId> {
        let nodes = &self.graph.nodes;
        let mut seen = vec![false; nodes.len()];
        let mut finished = Vec::new();
        let mut stack = vec![(self.graph.root, false)];
        while let Some((id, children_done)) = stack.pop() {
            if children_done {
                finished.push(id);
                continue;
            }
            if std::mem::replace(&mut seen[id.0 as usize], true) {
                continue;
            }
            stack.push((id, true));
            if let DispatchNode::Test { on_match, on_miss, .. } = &nodes[id.0 as usize] {
                stack.push((on_miss.target, false));
                stack.push((on_match.target, false));
            }
        }
        finished.reverse();
        finished
    }

    fn key_of(&self, expr: &PatternGuardExpr<TypeHandle>) -> Option<GuardKey> {
        Some(match expr {
            PatternGuardExpr::Const(value) => GuardKey::Const(value.clone()),
            PatternGuardExpr::Tuple(items) => GuardKey::Tuple(self.keys_of(items)?),
            PatternGuardExpr::List { items, tail } => GuardKey::List {
                items: self.keys_of(items)?,
                tail: match tail {
                    Some(tail) => Some(Box::new(self.key_of(tail)?)),
                    None => None,
                },
            },
            PatternGuardExpr::Map(entries) => GuardKey::Map(
                entries
                    .iter()
                    .map(|(key, value)| Some((self.key_of(key)?, self.key_of(value)?)))
                    .collect::<Option<_>>()?,
            ),
            PatternGuardExpr::Subject(subject) => GuardKey::Read(self.path_of(*subject)),
            PatternGuardExpr::Unary { op, expr } => GuardKey::Unary {
                op: *op,
                expr: Box::new(self.key_of(expr)?),
            },
            PatternGuardExpr::Binary { op, lhs, rhs } => GuardKey::Binary {
                op: *op,
                lhs: Box::new(self.key_of(lhs)?),
                rhs: Box::new(self.key_of(rhs)?),
            },
            _ => return None,
        })
    }

    fn keys_of(&self, exprs: &[PatternGuardExpr<TypeHandle>]) -> Option<Vec<GuardKey>> {
        exprs.iter().map(|expr| self.key_of(expr)).collect()
    }

    fn path_of(&self, mut subject: SubjectId) -> SubjectPath {
        let mut projections = Vec::new();
        loop {
            match self.subject(subject) {
                SubjectSource::Input { ordinal } => {
                    projections.reverse();
                    return SubjectPath {
                        input: *ordinal,
                        projections,
                    };
                }
                SubjectSource::Projection(projection) => {
                    projections.push(projection.kind.clone());
                    subject = projection.source;
                }
            }
        }
    }
}
