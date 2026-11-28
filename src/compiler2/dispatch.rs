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

use crate::ast::{Callee, ModuleTarget, Pattern, Spanned};
use crate::dispatch_matrix::pattern::{
    GuardCallee, PatternBodyId, PatternDispatchPlan, PatternResolver, PatternRow, PatternSubjectRef, SourcePatternError,
};
use crate::dispatch_matrix::{ListRegion, Region};
use crate::function_surface::FunctionSurface;
use crate::ground_value::GroundValue;
use crate::source::Span;

use super::identity::FunctionId;
use super::namespace::Namespace;
use super::types::Ty;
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

/// A reified helper (or the extern a guard calls as it is) is shared atomically
/// because callers embed it in their own plans, and a plan travels between scheduler threads inside
/// `fz_ir::Term::ReceiveMatched`. An entry plan stays inside the compiler.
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
/// clause's patterns after `leading` inputs, one type precondition per
/// annotated parameter, and the guard. An entry and a reified guard helper both
/// take their rows from here, so a call and a guard ask the same type question.
pub(crate) fn surface_pattern_rows(
    world: &mut World,
    namespace: Namespace,
    surface: &FunctionSurface,
    leading: &[Spanned<Pattern>],
) -> Result<Vec<PatternRow<Ty>>, SourcePatternError> {
    let mut rows = Vec::with_capacity(surface.clauses.len());
    for (body_id, clause) in surface.clauses.iter().enumerate() {
        let mut preconditions = Vec::new();
        for (index, tokens) in clause.param_annotations.iter().enumerate() {
            let Some(tokens) = tokens else {
                continue;
            };
            let ty = world.resolve_type_expr_body(namespace, tokens).map_err(|error| {
                SourcePatternError::ParamAnnotation {
                    index,
                    message: error.msg,
                    span: error.span,
                }
            })?;
            let ty = world.types_mut().runtime_type_test_envelope(ty);
            preconditions.push((PatternSubjectRef::Input((leading.len() + index) as u32), ty));
        }
        let mut patterns = leading.to_vec();
        patterns.extend(clause.params.clone());
        rows.push(PatternRow {
            patterns,
            preconditions,
            guard: clause.guard.clone(),
            body_id: body_id as PatternBodyId,
        });
    }
    Ok(rows)
}

pub(crate) struct SourcePatternResolver<'a, F> {
    pub(crate) world: &'a mut World,
    pub(crate) namespace: Namespace,
    pub(crate) guard: F,
}

impl<F> PatternResolver<Ty> for SourcePatternResolver<'_, F>
where
    F: FnMut(&mut World, &Callee, usize) -> Result<Option<GuardCallee<Ty>>, SourcePatternError>,
{
    fn struct_type(&mut self, module: &ModuleTarget, _span: Span) -> Result<Ty, SourcePatternError> {
        let module_id = self.world.resolve_module_target(self.namespace, module);
        Ok(self.world.struct_record_ty(module_id, Vec::new()))
    }

    fn module_alias_atom(
        &mut self,
        alias: &crate::modules::identity::ModuleName,
    ) -> Result<String, SourcePatternError> {
        Ok(self.world.module_alias_atom(self.namespace, alias))
    }

    fn guard_call(&mut self, callee: &Callee, arity: usize) -> Result<Option<GuardCallee<Ty>>, SourcePatternError> {
        if callee.raising_form(arity).is_some() {
            return Ok(Some(GuardCallee::Raise));
        }
        (self.guard)(self.world, callee, arity)
    }

    fn is_literal_blind(&self, ty: &Ty) -> bool {
        self.world.types().is_literal_blind(ty)
    }

    fn complement(&mut self, region: &Region<Ty>) -> Option<Region<Ty>> {
        let types = self.world.types_mut();
        let any = types.any();
        let excluded = match region {
            Region::Type(ty) => *ty,
            Region::TupleArity(arity) => types.tuple(&vec![any; *arity as usize]),
            Region::MapKind => types.map_top(),
            Region::List(ListRegion::Empty) => types.empty_list(),
            Region::List(ListRegion::Cons)
            | Region::Equal(_)
            | Region::MapKeyPresent { .. }
            | Region::Arity(_)
            | Region::MapSize(_)
            | Region::ByteSize(_)
            | Region::Bitstring(_)
            | Region::Guard(_) => return None,
        };
        types.runtime_complement(excluded).map(Region::Type)
    }

    fn ground_has_type(&mut self, value: &GroundValue, ty: &Ty) -> Option<bool> {
        let types = self.world.types_mut();
        let literal = match value {
            GroundValue::Int(_) => types.int(),
            GroundValue::Float(_) => types.float(),
            GroundValue::Atom(name) => types.atom_lit(name),
            GroundValue::Bool(value) => types.bool_lit(*value),
            GroundValue::Nil => types.nil(),
            GroundValue::Binary(_) | GroundValue::Utf8Binary(_) => return None,
        };
        Some(types.is_subtype(&literal, ty))
    }

    /// The bodies some input can reach: the typed reachability calculator asked
    /// about inputs of any type. A `c_pointer` is left out of those inputs:
    /// an integer literal also admits one, so with it every clause an integer
    /// guard covers would still look reachable.
    fn reachable_bodies(&mut self, plan: &PatternDispatchPlan<Ty>) -> std::collections::BTreeSet<PatternBodyId> {
        let types = self.world.types_mut();
        let (any, c_pointer) = (types.any(), types.c_pointer());
        let any_but_c_pointer = types.difference(any, c_pointer);
        let inputs = vec![any_but_c_pointer; plan.input_count];
        let pins = vec![None; plan.pinned.len()];
        super::dispatch_reachability::calculate_dispatch_reachability(types, plan, &inputs, &pins)
            .outcomes
            .into_iter()
            .filter_map(|outcome| plan.outcome(outcome).map(|o| o.body_id))
            .collect()
    }
}
