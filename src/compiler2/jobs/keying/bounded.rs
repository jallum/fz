//! Source proof for recursive calls that only pass bounded views of their inputs.

use super::super::super::body::{
    CallArg, CallSiteId, ControlDestination, LoweredBody, LoweredStep, LoweredTail, SubjectOriginRoot, ValueId,
};
use super::super::super::drive::FactKey;
use super::super::super::executable_facts::{TransportOrigin, collect_value_origins};
use super::super::super::identity::FunctionId;
use super::super::super::{ValueMap, ValueSet, World};
use crate::fast_hash::HashSet;
use crate::literal_term::LiteralTerm;

pub(super) fn cycle_inputs_bounded(world: &World, members: &[FunctionId], reads: &mut Vec<FactKey>) -> bool {
    !members.is_empty()
        && members.iter().all(|member| {
            let body = world.lowered_body(*member);
            let values = SourceValues::new(&body);
            body_entries(&body).iter().all(|entry| match &entry.tail {
                LoweredTail::DirectCall { callee, args, .. } => callee.function().is_some_and(|target| {
                    !members.contains(&target)
                        || args.iter().all(|arg| {
                            values.bounded_input(arg.value, world, reads, &mut ValueSet::for_values(body.value_count()))
                        })
                }),
                LoweredTail::ClosureCall { .. } => false,
                _ => true,
            })
        })
}

fn body_entries(body: &LoweredBody) -> &[super::super::super::body::LoweredEntry] {
    let LoweredBody::Clauses { entries, .. } = body;
    entries
}

struct SourceValues<'body> {
    body: &'body LoweredBody,
    origins: ValueMap<TransportOrigin>,
}

impl<'body> SourceValues<'body> {
    fn new(body: &'body LoweredBody) -> Self {
        Self {
            body,
            origins: collect_value_origins(body, None),
        }
    }

    fn bounded_input(&self, value: ValueId, world: &World, reads: &mut Vec<FactKey>, seen: &mut ValueSet) -> bool {
        if matches!(self.body.value_definition(value), Some(LoweredStep::Const { .. })) {
            return true;
        }
        if !seen.mark(value) {
            return false;
        }
        let result = self
            .origins
            .get(&value)
            .is_some_and(|origin| self.bounded_origin(origin, world, reads, seen));
        seen.unmark(value);
        result
    }

    fn bounded_origin(
        &self,
        origin: &TransportOrigin,
        world: &World,
        reads: &mut Vec<FactKey>,
        seen: &mut ValueSet,
    ) -> bool {
        match origin {
            TransportOrigin::ExecutableInput(_) => true,
            TransportOrigin::LocalValue(value) | TransportOrigin::Projection { source: value, .. } => {
                self.bounded_input(*value, world, reads, seen)
            }
            TransportOrigin::OutcomeSubject { owner, subject } => {
                let (root, _) = self.body.dispatch_subject_origin(*owner, *subject);
                matches!(root, SubjectOriginRoot::Value(value) if self.bounded_input(value, world, reads, seen))
            }
            TransportOrigin::Join(arms) => {
                !arms.is_empty() && arms.iter().all(|arm| self.bounded_origin(arm, world, reads, seen))
            }
            TransportOrigin::CallsiteReturn(site) => {
                let Some((function, [arg])) = self.direct_call(*site) else {
                    return false;
                };
                self.bounded_input(arg.value, world, reads, seen) && tuple_cursor(world, function, reads)
            }
            _ => false,
        }
    }

    fn direct_call(&self, site: CallSiteId) -> Option<(FunctionId, &'body [CallArg])> {
        let LoweredTail::DirectCall { callee, args, .. } = self.body.callsite_tail(site)? else {
            return None;
        };
        Some((callee.function()?, args))
    }

    fn call_result(&self, value: ValueId) -> Option<(FunctionId, &'body [CallArg])> {
        let TransportOrigin::CallsiteReturn(site) = self.origins.get(&value)? else {
            return None;
        };
        self.direct_call(*site)
    }

    fn literal(&self, value: ValueId) -> Option<&LiteralTerm> {
        let LoweredStep::Const { literal, .. } = self.body.value_definition(value)? else {
            return None;
        };
        Some(literal)
    }

    fn decreased(&self, value: ValueId, world: &World, reads: &mut Vec<FactKey>) -> Option<ValueId> {
        let (function, [input, amount]) = self.call_result(value)? else {
            return None;
        };
        (self.literal(amount.value) == Some(&LiteralTerm::Ground(crate::ground_value::GroundValue::Int(1)))
            && runtime_kernel_operation(world, reads, function, "-", 2))
        .then_some(input.value)
    }
}

fn available(world: &World, reads: &mut Vec<FactKey>, key: FactKey) -> bool {
    // The proof is optional. A missing body keeps the ordinary fold, but
    // publishing that body or editing it must invalidate the proof.
    let available = world.has_fact(&key);
    reads.push(key);
    available
}

// These operations are the language's own Kernel primitives. A user definition
// at the same MFA does not supply their semantics.
fn runtime_kernel_operation(
    world: &World,
    reads: &mut Vec<FactKey>,
    function: FunctionId,
    name: &str,
    arity: usize,
) -> bool {
    let function_ref = world.function_ref(function);
    if function_ref.source_name() != Some(name)
        || function_ref.arity != arity
        || !world
            .module_name(function_ref.module)
            .is_some_and(|module| module.segments() == ["Kernel"])
    {
        return false;
    }
    available(world, reads, FactKey::FunctionDefined(function))
        && world
            .function_source(function)
            .is_some_and(|source| world.is_bootstrap(source.owner))
}

fn lowering(world: &World, reads: &mut Vec<FactKey>, function: FunctionId) -> Option<std::rc::Rc<LoweredBody>> {
    if !available(world, reads, FactKey::FunctionDefined(function)) || world.function_is_provider_boundary(function) {
        return None;
    }
    if !matches!(
        world.function_body_shape(function),
        super::super::super::world::BodyShape::Clauses
    ) {
        return None;
    }
    available(world, reads, FactKey::LoweredBody(function)).then(|| world.lowered_body(function))
}

// Count a tuple with n fields as n + 1 plus their sizes, a cons as 1 plus
// its head and tail sizes, and [] as zero. A cursor that walks distinct
// fields from size - 1 down to zero and prepends each at most once is
// strictly smaller than its tuple, even if a clause returns early.
fn tuple_cursor(world: &World, function: FunctionId, reads: &mut Vec<FactKey>) -> bool {
    if world.function_arity(function) != 1 {
        return false;
    }
    let Some(body) = lowering(world, reads, function) else {
        return false;
    };
    let LoweredBody::Clauses { clauses, entries, .. } = &*body;
    let mut normal = clauses.iter().filter(|clause| {
        !matches!(
            &entries[clause.entry.as_u32() as usize].tail,
            LoweredTail::Dispatch { dispatch, .. }
                if dispatch.edges().next().is_none()
                    && dispatch.miss_entry.is_none()
                    && dispatch.plan.last_resort.is_some()
        )
    });
    let Some(clause) = normal.next() else {
        return false;
    };
    if normal.next().is_some() {
        return false;
    }
    let [tuple] = clause.params.as_slice() else {
        return false;
    };
    let values = SourceValues::new(&body);
    let mut returns = entries.iter().filter_map(|entry| match &entry.tail {
        LoweredTail::DirectCall {
            callee,
            args,
            dest: ControlDestination::Return,
            ..
        } => Some((callee, args)),
        _ => None,
    });
    let Some((callee, args)) = returns.next() else {
        return false;
    };
    if returns.next().is_some()
        || entries.iter().any(|entry| {
            matches!(
                entry.tail,
                LoweredTail::Value {
                    dest: ControlDestination::Return,
                    ..
                } | LoweredTail::Try { .. }
                    | LoweredTail::Receive(_)
                    | LoweredTail::ClosureCall { .. }
            )
        })
    {
        return false;
    }
    let (Some(helper), [input, index, accumulator]) = (callee.function(), args.as_slice()) else {
        return false;
    };
    if input.value != *tuple
        || !matches!(values.literal(accumulator.value), Some(LiteralTerm::List(items)) if items.is_empty())
    {
        return false;
    }
    let Some(size) = values.decreased(index.value, world, reads) else {
        return false;
    };
    let Some((primitive, [arg])) = values.call_result(size) else {
        return false;
    };
    arg.value == *tuple
        && runtime_kernel_operation(world, reads, primitive, "tuple_size", 1)
        && tuple_cursor_helper(world, helper, reads)
}

fn tuple_cursor_helper(world: &World, helper: FunctionId, reads: &mut Vec<FactKey>) -> bool {
    let Some(body) = lowering(world, reads, helper) else {
        return false;
    };
    let LoweredBody::Clauses { clauses, entries, .. } = &*body;
    let values = SourceValues::new(&body);
    if entries.iter().any(|entry| {
        matches!(
            entry.tail,
            LoweredTail::If { .. }
                | LoweredTail::Dispatch { .. }
                | LoweredTail::Try { .. }
                | LoweredTail::Receive(_)
                | LoweredTail::ClosureCall { .. }
        )
    }) {
        return false;
    }
    let mut covered = HashSet::default();
    for clause in clauses.iter() {
        let [tuple, index, accumulator] = clause.params.as_slice() else {
            return false;
        };
        let mut entry = clause.entry;
        loop {
            if !covered.insert(entry) {
                return false;
            }
            let Some(current) = entries.get(entry.as_u32() as usize) else {
                return false;
            };
            match &current.tail {
                LoweredTail::DirectCall {
                    dest: ControlDestination::Deliver(next),
                    ..
                }
                | LoweredTail::Value {
                    dest: ControlDestination::Deliver(next),
                    ..
                } => entry = *next,
                LoweredTail::Value {
                    value,
                    dest: ControlDestination::Return,
                } if value == accumulator => break,
                LoweredTail::DirectCall {
                    callee,
                    args,
                    dest: ControlDestination::Return,
                    ..
                } => {
                    let [next_tuple, next_index, next_accumulator] = args.as_slice() else {
                        return false;
                    };
                    if callee.function() != Some(helper)
                        || next_tuple.value != *tuple
                        || values.decreased(next_index.value, world, reads) != Some(*index)
                        || !prepends_field(
                            &values,
                            world,
                            reads,
                            next_accumulator.value,
                            *tuple,
                            *index,
                            *accumulator,
                        )
                    {
                        return false;
                    }
                    break;
                }
                _ => return false,
            }
        }
    }
    !clauses.is_empty() && covered.len() == entries.len()
}

fn prepends_field(
    values: &SourceValues<'_>,
    world: &World,
    reads: &mut Vec<FactKey>,
    value: ValueId,
    tuple: ValueId,
    index: ValueId,
    accumulator: ValueId,
) -> bool {
    let Some(LoweredStep::List {
        items,
        tail: Some(tail),
        ..
    }) = values.body.value_definition(value)
    else {
        return false;
    };
    let [item] = items.as_slice() else { return false };
    let Some((primitive, [field_tuple, field_index])) = values.call_result(*item) else {
        return false;
    };
    *tail == accumulator
        && field_tuple.value == tuple
        && field_index.value == index
        && runtime_kernel_operation(world, reads, primitive, "elem", 2)
}
