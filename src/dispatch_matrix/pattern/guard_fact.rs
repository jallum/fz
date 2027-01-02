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
use crate::dispatch_matrix::{GuardId, ProjectionKind, SubjectId, SubjectSource};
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
}

impl<TypeHandle> PatternDispatchPlan<TypeHandle> {
    /// The key of a guard this plan asks, or `None` when it reads something
    /// no other plan can name: a pinned value, a helper's dispatch, an extern.
    pub(crate) fn guard_key(&self, guard: GuardId) -> Option<GuardKey> {
        self.key_of(self.guards.get(guard.0 as usize)?)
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
