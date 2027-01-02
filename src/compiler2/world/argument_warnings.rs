//! Judge the inputs of executable source calls after their facts have settled.
use super::super::body::{LoweredBody, ValueId, plan_input_of};
use super::super::executable_facts::{ExecutableFacts, TransportOrigin};
use super::{BackendProgram, Diagnostic, HashMap, HashSet, Ty, Types, World, codes};
use crate::compiler2::contract::FunctionContract;

impl World {
    pub(super) fn collect_argument_warnings(&mut self, program: &BackendProgram, out: &mut Vec<Diagnostic>) {
        let active: HashMap<_, _> = program
            .executables()
            .iter()
            .filter_map(|e| Some((&e.key.activation, self.executable_facts.get(&e.key)?.as_ref())))
            .collect();
        let mut reported = HashSet::default();
        for (caller, facts) in &active {
            if self.is_bootstrap(self.function_definition(caller.function).0.owner) {
                continue;
            }
            for (&site, summary) in facts.callsites() {
                if site.span().is_dummy() || summary.last_resort.is_some() {
                    continue;
                }
                let Some(first) = summary.targets.first() else { continue };
                let Some(target) = first.activation.as_ref() else {
                    continue;
                };
                if summary.targets.iter().any(|t| t.narrowed || t.callee != first.callee) {
                    continue;
                }
                let function = target.function;
                let Some(contract) = self.function_contracts.get(function) else {
                    continue;
                };
                if self
                    .function_surface(function)
                    .clauses
                    .first()
                    .is_none_or(|c| c.specs.is_empty())
                {
                    continue;
                }
                let body = facts.body();
                let (Some(args), Some(mode)) = (body.call_args(site), body.call_input_mode(site)) else {
                    continue;
                };
                for (pos, arg) in args.iter().enumerate() {
                    let Some(index) = mode.semantic_index(first.surface_inputs.len(), args.len(), pos) else {
                        continue;
                    };
                    // A case arm or guard may already have removed part of the
                    // producer's result. Only the values reaching this call count.
                    let Some(actual) = summary
                        .targets
                        .iter()
                        .filter_map(|target| target.surface_inputs.get(index).copied())
                        .reduce(|a, b| self.types.union(a, b))
                    else {
                        continue;
                    };
                    let Some((required, outside)) = mixed_argument(&mut self.types, contract, index, actual) else {
                        continue;
                    };
                    let witness = declared_alternative(
                        &mut self.types,
                        self.function_contracts.get(caller.function),
                        body,
                        arg.value,
                        outside,
                    )
                    .or_else(|| {
                        produced_alternative(&mut self.types, facts, facts.value_origin(arg.value)?, outside, &active)
                    });
                    if let Some(value) = witness
                        && reported.insert((site.span(), index))
                    {
                        out.push(self.argument_warning(function, index, arg.span, required, value));
                    }
                }
            }
        }
    }

    fn argument_warning(
        &self,
        function: super::FunctionId,
        index: usize,
        span: super::Span,
        required: Ty,
        outside: Ty,
    ) -> Diagnostic {
        let surface = self.function_surface(function);
        let mut diagnostic = Diagnostic::warning(
            codes::TYPE_POSSIBLE_ARGUMENT_ERROR,
            format!(
                "argument {} to `{}/{}` may fall outside its spec",
                index + 1,
                surface.name,
                surface.arity()
            ),
            span,
        )
        .with_label(format!(
            "expected {}, but this value can also be {}",
            self.display_type(&required),
            self.display_type(&outside)
        ));
        if let Some(specs) = surface.clauses.first().map(|c| &c.specs)
            && let Some(tokens) = specs.first().and_then(|spec| spec.param_body_tokens.get(index))
            && let (Some(first), Some(last)) = (tokens.0.first(), tokens.0.last())
        {
            let label = if specs.len() > 1 {
                "one of the accepted input types is declared here"
            } else {
                "the input type is declared here"
            };
            diagnostic = diagnostic.with_secondary(first.span.merge(last.span), label);
        }
        diagnostic.with_help(format!(
            "Handle {} before making this call.",
            self.display_type(&outside)
        ))
    }
}

fn mixed_argument(types: &mut Types, contract: &FunctionContract, index: usize, actual: Ty) -> Option<(Ty, Ty)> {
    let visible = types.runtime_value_top();
    if !types.is_subtype(&actual, &visible) || types.has_open_vars(&actual) || types.is_empty(&actual) {
        return None;
    }
    let mut domain = types.none();
    let mut failures = Vec::new();
    for arrow in &contract.arrows {
        if !arrow.protocol_domain_obligations.is_empty() || arrow.variadic_tail.is_some() {
            return None;
        }
        let row = arrow.entry_domain(types);
        let param = *row.get(index)?;
        if types.is_empty(&types.arrow_result(&arrow.arrow)?) {
            failures.push(param);
        } else {
            domain = types.union(domain, param);
        }
    }
    // A distinct, intentionally raising operation is also an accepted input.
    for error in failures {
        if !types.is_subtype(&domain, &error) {
            domain = types.union(domain, error);
        }
    }
    if types.is_subtype(&actual, &domain) || types.is_disjoint(&actual, &domain) {
        return None;
    }
    Some((domain, types.difference(actual, domain)))
}

/// A declared parameter names the alternative even when the caller
/// delivers it as a single wide value.
fn declared_alternative(
    types: &mut Types,
    contract: Option<&FunctionContract>,
    body: &LoweredBody,
    value: ValueId,
    outside: Ty,
) -> Option<Ty> {
    let contract = contract?;
    let LoweredBody::Clauses {
        clauses, entry_plan, ..
    } = body;
    let input = clauses.iter().find_map(|clause| {
        if let Some(index) = clause.params.iter().position(|p| *p == value) {
            return Some(index);
        }
        let binding = clause.arguments.iter().find(|arg| arg.parameter == value)?;
        let (index, path) = plan_input_of(entry_plan.as_ref()?.plan(), binding.subject);
        path.is_empty().then_some(index)
    })?;
    let visible = types.runtime_value_top();
    contract.arrows.iter().find_map(|arrow| {
        let domain = arrow.entry_domain(types);
        let param = domain.get(input)?;
        (types.is_subtype(param, &visible) && types.is_subtype(&outside, param)).then_some(outside)
    })
}

/// A join is an upper bound. Only blame an inferred alternative when a
/// reached branch actually supplies a value outside the accepted type.
fn produced_alternative(
    types: &mut Types,
    facts: &ExecutableFacts,
    origin: &TransportOrigin,
    outside: Ty,
    active: &HashMap<&super::ActivationKey, &ExecutableFacts>,
) -> Option<Ty> {
    match origin {
        TransportOrigin::Join(sources) => sources
            .iter()
            .find_map(|source| produced_alternative(types, facts, source, outside, active)),
        TransportOrigin::LocalValue(value) => rejected_value(types, facts, value, outside),
        TransportOrigin::CallsiteReturn(site) | TransportOrigin::ClosureCallReturn { callsite: site, .. } => {
            let summary = facts.callsites().get(site)?;
            let [target] = summary.targets.as_slice() else {
                return None;
            };
            let producer = active.get(target.activation.as_ref()?)?;
            let inputs = target.activation_inputs.as_deref()?;
            rejected_clause_return(types, producer, inputs, outside)
        }
        _ => None,
    }
}

fn rejected_value(types: &Types, facts: &ExecutableFacts, value: &ValueId, outside: Ty) -> Option<Ty> {
    let ty = facts.analysis().value_types.get(value)?;
    (!types.is_empty(ty) && types.is_subtype(ty, &outside)).then_some(*ty)
}

/// The producer may serve other callers too. Its joined result is not
/// evidence that this call can select a particular returning clause.
fn rejected_clause_return(types: &mut Types, producer: &ExecutableFacts, inputs: &[Ty], outside: Ty) -> Option<Ty> {
    use super::super::body::{ControlDestination, LoweredTail};
    use super::super::dispatch_reachability::calculate_dispatch_reachability;
    let LoweredBody::Clauses {
        entry_plan,
        clauses,
        entries,
        ..
    } = producer.body();
    let plan = entry_plan.as_ref()?.plan();
    let reached = calculate_dispatch_reachability(types, plan, inputs, &[]);
    for (outcome, row) in &reached.outcome_inputs {
        let clause = clauses.get(plan.outcome(*outcome)?.body_id as usize)?;
        let LoweredTail::Value {
            value,
            dest: ControlDestination::Return,
        } = &entries.get(clause.entry.as_u32() as usize)?.tail
        else {
            continue;
        };
        let Some(bad) = rejected_value(types, producer, value, outside) else {
            continue;
        };
        let separate = reached
            .outcome_inputs
            .iter()
            .filter(|(other, _)| other != outcome)
            .all(|(_, other)| row.iter().zip(other).any(|(x, y)| types.is_disjoint(x, y)));
        if separate && reached.outcomes.len() > 1 {
            return Some(bad);
        }
    }
    None
}
