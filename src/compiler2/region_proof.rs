//! What a dispatch question proves of the subject it asks, on each edge.
//!
//! One relation answers it for every reader: reachability narrows a subject's
//! type by it, a guard's `not` asks its complement, a question about a literal
//! is decided by it, and native code holds a subject that passed a test at the
//! type the test proved.

use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::pattern::unfold::{Conjunction, GuardFacts};
use crate::dispatch_matrix::{
    ComparisonValue, ListRegion, PinnedValueId, ProjectionKind, Region, SubjectId, SubjectSource,
};
use crate::ground_value::GroundValue;

use super::types::{MapKey, Ty, Types};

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

    /// What passing this question or `other`, asked of one subject, proves:
    /// a value that passes either lies in one of the hits, and passing either
    /// is exactly lying in one when each question is exact. `None` when
    /// either is not exact, which no one type says.
    pub(crate) fn or(self, other: RegionProof, types: &mut Types) -> Option<RegionProof> {
        Some(RegionProof::exactly(types.union(self.miss?, other.miss?)))
    }

    /// The type a run-time type test asks to pass exactly the values that
    /// pass this question, when the question is exact and the test of its
    /// type asks no wider type.
    pub(crate) fn type_test(&self, types: &mut Types) -> Option<Ty> {
        let exact = self.miss?;
        let asked = types.runtime_type_test_envelope(exact);
        types.is_equivalent(&asked, &exact).then_some(exact)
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

/// The values an equality question may compare its subject with, other than
/// a literal, typed as the reader holds them: a pinned variable, and a subject
/// of the same pattern asked before.
pub(crate) trait EqualityOperands {
    fn pinned(&mut self, types: &mut Types, pin: PinnedValueId) -> Option<Ty>;
    fn subject(&mut self, types: &mut Types, subject: SubjectId) -> Option<Ty>;
}

/// A reader that types only a literal operand: a guard being unfolded and a
/// literal being asked about hold no values, and native lowering reads a
/// proof only for the layout of the subject it tested.
pub(crate) struct NoOperands;

impl EqualityOperands for NoOperands {
    fn pinned(&mut self, _: &mut Types, _: PinnedValueId) -> Option<Ty> {
        None
    }

    fn subject(&mut self, _: &mut Types, _: SubjectId) -> Option<Ty> {
        None
    }
}

/// The type of the value an equality question compares its subject with, as
/// the running program reads it: a brand is a typing fact the comparison
/// cannot see, so two values of differently branded types may be equal.
fn operand_type(types: &mut Types, operand: &ComparisonValue, operands: &mut dyn EqualityOperands) -> Option<Ty> {
    let ty = match operand {
        ComparisonValue::Const(value) => value.ty(types),
        ComparisonValue::Pinned(pin) => operands.pinned(types, *pin)?,
        ComparisonValue::Subject(subject) => operands.subject(types, *subject)?,
    };
    Some(types.runtime_reading(&ty))
}

/// The one key a map-key question names: a literal that is a map key
/// (`GroundValue::as_map_key`), or a pinned variable the reader holds at
/// exactly one atom. A float, a binary or a pin of any other type is a key
/// known only by its type.
pub(crate) fn named_map_key(
    types: &mut Types,
    key: &ComparisonValue,
    operands: &mut dyn EqualityOperands,
) -> Option<MapKey> {
    match key {
        ComparisonValue::Const(value) => value.as_map_key(),
        ComparisonValue::Pinned(pin) => {
            let held = operands.pinned(types, *pin)?;
            types.as_atom_singleton(&held).map(MapKey::Atom)
        }
        ComparisonValue::Subject(_) => None,
    }
}

impl Region<Ty> {
    /// What passing and failing this question proves of its subject.
    ///
    /// `plan` is the plan that asks the question, which holds a bitstring
    /// question's fields. A question read before its plan exists, while a
    /// guard is being unfolded, proves of a bitstring only that it is one.
    /// `operands` types the value an equality question compares with.
    pub(crate) fn proves(
        &self,
        types: &mut Types,
        plan: Option<&PatternDispatchPlan<Ty>>,
        operands: &mut dyn EqualityOperands,
    ) -> RegionProof {
        let any = types.any();
        match self {
            Region::Type(ty) => RegionProof::exactly(*ty),
            // The question compares strictly (`===`), so an equal value has
            // the operand's type. Only an operand whose type is one atom is
            // the whole of its type: a value unequal to `3` may be any other
            // integer.
            Region::Equal(operand) => match operand_type(types, operand, operands) {
                Some(ty) if types.as_atom_singleton(&ty).is_some() => RegionProof::exactly(ty),
                Some(ty) => RegionProof::holders(ty),
                None => RegionProof::nothing(),
            },
            // The lattice has no integer singletons: a value in the set is an
            // integer, and one outside it may be any value.
            Region::IntegerIn(_) => RegionProof::holders(types.int()),
            Region::Guard(_) => RegionProof::nothing(),
            Region::TupleArity(arity) => {
                let fields = types.repeat(any, *arity as usize);
                RegionProof::exactly(types.tuple(&fields))
            }
            Region::List(ListRegion::Empty) => RegionProof::exactly(types.empty_list()),
            // The cons test reads one cell, so it passes every non-empty list,
            // proper or not.
            Region::List(ListRegion::Cons) => RegionProof::exactly(types.cons(any, any)),
            Region::MapKind => RegionProof::exactly(types.map_top()),
            // A map holds a key it names exactly when it lies in the open map
            // that requires the key, a struct included: a struct type requires
            // a field only where something proved it. A key known only by its
            // type names no field, so finding it proves only a map.
            Region::MapKeyPresent { key } => match named_map_key(types, key, operands) {
                Some(key) => RegionProof::exactly(types.map(&[(key, any)])),
                None => RegionProof::holders(types.map_top()),
            },
            Region::MapSize(_) => RegionProof::holders(types.map_top()),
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

impl GuardFacts<Ty> {
    /// The type of exactly the arguments clause `clause` of a one-parameter
    /// function matches. `None` when no type says it: the clause keeps a guard
    /// expression that is no question, asks a question that passes only some
    /// values of a type, or asks one element of a list, whose type speaks of
    /// them all.
    pub(crate) fn admits_exactly(&self, types: &mut Types, clause: usize) -> Option<Ty> {
        let mut admitted = types.none();
        for way in self.clauses.get(clause)?.matches.ways() {
            let way = self.way_admits_exactly(types, way)?;
            admitted = types.union(admitted, way);
        }
        Some(admitted)
    }

    fn way_admits_exactly(&self, types: &mut Types, way: &Conjunction<Ty>) -> Option<Ty> {
        if !way.residual.is_empty() || way.refused.is_some() || way.partial {
            return None;
        }
        let mut admitted = types.any();
        for question in &way.questions {
            let predicate = &question.predicate;
            let exact = predicate.region.proves(types, None, &mut NoOperands).miss()?;
            let argument = self.argument_holding(types, way, predicate.subject, exact)?;
            admitted = types.intersect(admitted, argument);
        }
        Some(admitted)
    }

    /// The type of the arguments whose `subject` lies in `held`.
    fn argument_holding(&self, types: &mut Types, way: &Conjunction<Ty>, subject: SubjectId, held: Ty) -> Option<Ty> {
        let source = &self.subjects.iter().find(|known| known.id == subject)?.source;
        let projection = match source {
            SubjectSource::Input { ordinal: 0 } => return Some(held),
            SubjectSource::Input { .. } => return None,
            SubjectSource::Projection(projection) => projection,
        };
        let container = match &projection.kind {
            ProjectionKind::StructField(field) => types.map(&[(MapKey::Atom(field.clone()), held)]),
            ProjectionKind::MapValue { key } => {
                let key = named_map_key(types, key, &mut NoOperands)?;
                types.map(&[(key, held)])
            }
            ProjectionKind::TupleField(index) => {
                let arity = way.tuple_arity_asked(projection.source)?;
                let any = types.any();
                let mut fields = types.repeat(any, arity as usize);
                *fields.get_mut(*index as usize)? = held;
                types.tuple(&fields)
            }
            ProjectionKind::ListHead | ProjectionKind::ListTail | ProjectionKind::BitstringField(_) => return None,
        };
        self.argument_holding(types, way, projection.source, container)
    }
}

impl Conjunction<Ty> {
    fn tuple_arity_asked(&self, tuple: SubjectId) -> Option<u32> {
        self.questions
            .iter()
            .find_map(|question| match question.predicate.region {
                Region::TupleArity(arity) if question.predicate.subject == tuple => Some(arity),
                _ => None,
            })
    }
}

#[cfg(test)]
#[path = "region_proof_test.rs"]
mod region_proof_test;
