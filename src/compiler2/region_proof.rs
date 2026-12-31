//! What a dispatch question proves of the subject it asks, on each edge.
//!
//! One relation answers it for every reader: reachability narrows a subject's
//! type by it, a guard's `not` asks its complement, a question about a literal
//! is decided by it, and native code holds a subject that passed a test at the
//! type the test proved.

use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{ComparisonValue, ListRegion, Region};
use crate::ground_value::GroundValue;

use super::types::{Ty, Types};

/// What a question proves of its subject.
///
/// `hit` is the type every value that passes lies in. `miss` is present only
/// when passing is exactly being in `hit`; it is then what the miss edge takes
/// away from the subject. A question with a hit and no miss narrows only the
/// edge that passed: `x == 3` proves an integer, but an integer may fail it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RegionProof {
    hit: Option<Ty>,
    miss: Option<Ty>,
}

impl RegionProof {
    fn nothing() -> Self {
        Self { hit: None, miss: None }
    }

    /// Every value that passes lies in `ty`, and a value in `ty` may fail.
    fn holders(ty: Ty) -> Self {
        Self {
            hit: Some(ty),
            miss: None,
        }
    }

    /// A value passes exactly when it lies in `ty`.
    fn exactly(ty: Ty) -> Self {
        Self {
            hit: Some(ty),
            miss: Some(ty),
        }
    }

    pub(crate) fn hit(&self) -> Option<Ty> {
        self.hit
    }

    pub(crate) fn miss(&self) -> Option<Ty> {
        self.miss
    }

    /// What asking this question and `other` of one subject proves: a value
    /// that passes both lies in both hits, and passing both is exactly lying in
    /// both when each question is exact.
    pub(crate) fn and(self, other: RegionProof, types: &mut Types) -> RegionProof {
        let mut meet = |a: Option<Ty>, b: Option<Ty>| match (a, b) {
            (Some(a), Some(b)) => Some(types.intersect(a, b)),
            (one, None) | (None, one) => one,
        };
        let hit = meet(self.hit, other.hit);
        let miss = match (self.miss, other.miss) {
            (Some(a), Some(b)) => meet(Some(a), Some(b)),
            _ => None,
        };
        RegionProof { hit, miss }
    }

    /// Whether the question holds of a literal, by the literal's type alone:
    /// it fails when the literal is no value of the hit, holds when the
    /// question is exact and the literal lies in the hit, and is undecided
    /// otherwise (`x == 3` at `4`: both are integers).
    pub(crate) fn at_literal(&self, types: &mut Types, literal: &GroundValue) -> Option<bool> {
        let hit = self.hit?;
        let ty = literal.ty(types);
        if types.is_disjoint(&ty, &hit) {
            return Some(false);
        }
        (self.miss.is_some() && types.is_subtype(&ty, &hit)).then_some(true)
    }

    /// The type of every value that fails the question, when a run-time type
    /// test asks exactly that type: the test of a complement wider than the
    /// type it names would pass values that pass the question too.
    pub(crate) fn complement(&self, types: &mut Types) -> Option<Ty> {
        let complement = types.runtime_complement(self.miss?)?;
        let asked = types.runtime_type_test_envelope(complement);
        types.is_equivalent(&asked, &complement).then_some(complement)
    }
}

impl Region<Ty> {
    /// What passing and failing this question proves of its subject.
    ///
    /// `plan` is the plan that asks the question, which holds a bitstring
    /// question's fields. A question read before its plan exists, while a
    /// guard is being unfolded, proves of a bitstring only that it is one.
    pub(crate) fn proves(&self, types: &mut Types, plan: Option<&PatternDispatchPlan<Ty>>) -> RegionProof {
        let any = types.any();
        match self {
            Region::Type(ty) => RegionProof::exactly(*ty),
            Region::Equal(ComparisonValue::Const(value)) => {
                let ty = value.ty(types);
                if types.as_atom_singleton(&ty).is_some() {
                    RegionProof::exactly(ty)
                } else {
                    RegionProof::holders(ty)
                }
            }
            Region::Equal(ComparisonValue::Pinned(_) | ComparisonValue::Subject(_)) | Region::Guard(_) => {
                RegionProof::nothing()
            }
            Region::TupleArity(arity) => {
                let fields = types.repeat(any, *arity as usize);
                RegionProof::exactly(types.tuple(&fields))
            }
            Region::List(ListRegion::Empty) => RegionProof::exactly(types.empty_list()),
            // The cons test reads one cell, so it passes every non-empty list,
            // proper or not.
            Region::List(ListRegion::Cons) => RegionProof::exactly(types.cons(any, any)),
            Region::MapKind => RegionProof::exactly(types.map_top()),
            // Only a map holds a key. What finding the key proves beyond that
            // is the reachability calculator's map-key selection.
            Region::MapKeyPresent { .. } | Region::MapSize(_) => RegionProof::holders(types.map_top()),
            Region::Arity(arity) => RegionProof::exactly(types.fun_of_arity(*arity as usize)),
            Region::ByteSize(_) => RegionProof::holders(types.bitstring()),
            // Elixir's alignment rule: every field reads bits, and a question
            // that ends the pattern fixes the length, so fields that each say
            // how many bits they span past a whole byte make the subject a
            // binary when they sum to whole bytes.
            Region::Bitstring(shape) => {
                let past = plan.and_then(|plan| plan.bits_past_whole_bytes(shape));
                RegionProof::holders(types.bitstring_of_len(past))
            }
        }
    }
}

#[cfg(test)]
#[path = "region_proof_test.rs"]
mod region_proof_test;
