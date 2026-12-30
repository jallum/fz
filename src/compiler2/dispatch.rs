//! Compiler2's reusable dispatch facts.
//!
//! These slots hold compiler-owned `dispatch_matrix::pattern` artifacts keyed
//! by function id. They are facts, not work queues: identity lives in the
//! owning map, and each slot only tracks lifecycle state plus revision. A
//! defined artifact never changes, so a slot holds a shared pointer and a
//! reader takes a handle on the producer's value rather than a copy of it.
//! SourcePatternResolver supplies the shared producer with World-owned struct
//! identity and the caller's guard-helper resolution.

use std::rc::Rc;

use crate::ast::{CallableName, ModuleTarget, Pattern, Spanned};
use crate::dispatch_matrix::Region;
use crate::dispatch_matrix::pattern::{
    GuardCallee, PatternBodyId, PatternDispatchPlan, PatternResolver, PatternRow, RowTarget, SourcePatternError,
    WholeRest,
};
use crate::function_surface::FunctionSurface;
use crate::ground_value::GroundValue;
use crate::source::Span;

use super::identity::FunctionId;
use super::namespace::Namespace;
use super::region_proof::{NoOperands, RegionProof};
use super::types::{Ty, Types};
use super::world::World;

#[derive(Debug, Clone)]
enum DispatchState<T> {
    Placeholder,
    Defined(T),
}

#[derive(Debug)]
pub(crate) struct FunctionDispatchMap<T> {
    slots: Vec<DispatchState<T>>,
}

/// A reified helper (or the extern a guard calls as it is) is shared because
/// callers embed it in their own plans.
pub(crate) type GuardDispatchMap = FunctionDispatchMap<GuardCallee<Ty>>;
pub(crate) type EntryDispatchMap = FunctionDispatchMap<Rc<PatternDispatchPlan<Ty>>>;

impl<T> FunctionDispatchMap<T>
where
    T: Clone + PartialEq,
{
    pub(crate) fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub(crate) fn define(&mut self, id: FunctionId, value: T) -> bool {
        self.ensure(id);
        let slot = &mut self.slots[id.as_u32() as usize];
        let next = DispatchState::Defined(value);
        let changed = !slot.same_state(&next);
        *slot = next;
        changed
    }

    pub(crate) fn get(&self, id: FunctionId) -> Option<&T> {
        match self.slots.get(id.as_u32() as usize)? {
            DispatchState::Placeholder => None,
            DispatchState::Defined(value) => Some(value),
        }
    }

    fn ensure(&mut self, id: FunctionId) {
        let needed = id.as_u32() as usize + 1;
        if self.slots.len() < needed {
            self.slots.resize_with(needed, || DispatchState::Placeholder);
        }
    }
}

impl<T> Default for FunctionDispatchMap<T> {
    fn default() -> Self {
        Self { slots: Vec::new() }
    }
}

impl<T: PartialEq> DispatchState<T> {
    fn same_state(&self, other: &Self) -> bool {
        match (self, other) {
            (DispatchState::Placeholder, DispatchState::Placeholder) => true,
            (DispatchState::Defined(left), DispatchState::Defined(right)) => left == right,
            _ => false,
        }
    }
}

/// Turns each clause of a function into the dispatch row that selects it: the
/// clause's patterns after `leading` inputs, and the guard. An entry and a
/// reified guard helper both take their rows from here, so a call and a guard
/// ask the same type question.
pub(crate) fn surface_pattern_rows(surface: &FunctionSurface, leading: &[Spanned<Pattern>]) -> Vec<PatternRow<Ty>> {
    surface
        .clauses
        .iter()
        .enumerate()
        .map(|(body_id, clause)| {
            let mut patterns = leading.to_vec();
            patterns.extend(clause.params.clone());
            PatternRow {
                patterns,
                preconditions: Vec::new(),
                guard: clause.guard.clone(),
                target: RowTarget::Body(body_id as PatternBodyId),
            }
        })
        .collect()
}

pub(crate) struct SourcePatternResolver<'a, F> {
    pub(crate) world: &'a mut World,
    pub(crate) namespace: Namespace,
    pub(crate) guard: F,
}

impl<F> PatternResolver<Ty> for SourcePatternResolver<'_, F>
where
    F: FnMut(&mut World, &CallableName, usize) -> Result<Option<GuardCallee<Ty>>, SourcePatternError>,
{
    fn struct_type(
        &mut self,
        module: &ModuleTarget,
        written: &[String],
        _span: Span,
    ) -> Result<Ty, SourcePatternError> {
        let module_id = self.world.resolve_module_target(self.namespace, module);
        Ok(self.world.struct_pattern_ty(module_id, written))
    }

    fn atom_type(&mut self) -> Result<Ty, SourcePatternError> {
        Ok(self.world.types_mut().atom())
    }

    fn whole_rest_type(&mut self, rest: WholeRest) -> Result<Ty, SourcePatternError> {
        let types = self.world.types_mut();
        Ok(match rest {
            WholeRest::Binary => types.str_t(),
            WholeRest::Bitstring => types.bitstring(),
        })
    }

    fn module_alias_atom(
        &mut self,
        alias: &crate::modules::identity::ModuleName,
    ) -> Result<String, SourcePatternError> {
        Ok(self.world.module_alias_atom(self.namespace, alias))
    }

    fn guard_call(
        &mut self,
        callee: &CallableName,
        arity: usize,
    ) -> Result<Option<GuardCallee<Ty>>, SourcePatternError> {
        if callee.raising_form(arity).is_some() {
            return Ok(Some(GuardCallee::Raise));
        }
        (self.guard)(self.world, callee, arity)
    }

    fn is_literal_blind(&self, ty: &Ty) -> bool {
        self.world.types().is_literal_blind(ty)
    }

    fn complement(&mut self, regions: &[Region<Ty>]) -> Option<Region<Ty>> {
        let types = self.world.types_mut();
        all_proved(types, regions)?.complement(types).map(Region::Type)
    }

    fn union(&mut self, ways: &[Vec<Region<Ty>>]) -> Option<Region<Ty>> {
        let types = self.world.types_mut();
        let (first, rest) = ways.split_first()?;
        let first = all_proved(types, first)?;
        let any = rest
            .iter()
            .try_fold(first, |any, way| any.or(all_proved(types, way)?, types))?;
        any.type_test(types).map(Region::Type)
    }

    fn holds_at_literal(&mut self, region: &Region<Ty>, literal: &GroundValue) -> Option<bool> {
        let types = self.world.types_mut();
        region.proves(types, None, &mut NoOperands).at_literal(types, literal)
    }

    /// The bodies some input can reach: the typed reachability calculator asked
    /// about inputs of any type.
    fn reachable_bodies(&mut self, plan: &PatternDispatchPlan<Ty>) -> std::collections::BTreeSet<PatternBodyId> {
        let types = self.world.types_mut();
        let any = types.any();
        let inputs = vec![any; plan.input_count];
        let pins = vec![None; plan.pinned.len()];
        super::dispatch_reachability::calculate_dispatch_reachability(types, plan, &inputs, &pins)
            .outcomes
            .into_iter()
            .filter_map(|outcome| plan.outcome(outcome).map(|o| o.body_id))
            .collect()
    }
}

/// What asking every one of `regions` of one subject proves; `None` when it
/// asks nothing.
fn all_proved(types: &mut Types, regions: &[Region<Ty>]) -> Option<RegionProof> {
    let (first, rest) = regions.split_first()?;
    let first = first.proves(types, None, &mut NoOperands);
    Some(rest.iter().fold(first, |all, region| {
        all.and(region.proves(types, None, &mut NoOperands), types)
    }))
}
