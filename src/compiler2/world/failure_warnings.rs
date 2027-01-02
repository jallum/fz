//! Explain calls whose only reachable clause is a declared argument failure.
use super::super::body::{CallSiteId, ControlDestination, LoweredBody, LoweredStep, LoweredTail, plan_input_of};
use super::super::semantic::CallSiteSummary;
use super::{ActivationKey, CallSiteKey, Diagnostic, FunctionId, HashSet, Span, Ty, World, codes};
use crate::ast::{Expr, Pattern};

#[derive(PartialEq, Eq)]
struct Failure {
    function: FunctionId,
    argument: usize,
    actual: Ty,
    required: Ty,
    forwards: Vec<(FunctionId, usize)>,
}

impl World {
    pub(super) fn handled_failure(
        &self,
        key: &CallSiteKey,
        target: &ActivationKey,
        diagnostic: &Diagnostic,
        any: Ty,
    ) -> Option<Diagnostic> {
        let body = self.lowered_body_if_defined(key.activation.function)?;
        let LoweredBody::Clauses { handlers, .. } = body.as_ref();
        let mut local = handlers
            .iter()
            .filter(|h| h.sites.contains(&key.callsite.as_u32()))
            .peekable();
        local.peek()?;
        let (exception, reason) = self.argument_exception(target)?;
        let module = self.module_named(&exception)?;
        if !local.any(|h| h.rescue.binds(module) || h.reasons.iter().any(|r| r.is_none() || *r == reason)) {
            return None;
        }
        if let Some((span, failure)) = self.failure_at_call(&key.activation, key.callsite, any) {
            return Some(self.failure_diagnostic(span, failure));
        }
        let mut warning = diagnostic.clone();
        warning.code = codes::TYPE_ALWAYS_RAISES;
        warning.severity = super::Severity::Warning;
        warning.message = format!("this call will always raise {exception}");
        Some(warning)
    }

    /// Follow only a unique non-returning edge to a single explicit raise.
    fn argument_exception<'a>(
        &'a self,
        mut target: &'a ActivationKey,
    ) -> Option<(crate::modules::identity::ModuleName, Option<String>)> {
        use super::super::semantic::PathResult;
        use crate::dispatch_matrix::pattern::LastResort;
        let mut seen = HashSet::default();
        while seen.insert(target) {
            let analysis = self.activation_analysis(target)?;
            let body = self.lowered_body_if_defined(target.function)?;
            let LoweredBody::Clauses { entries, .. } = body.as_ref();
            let mut raises = analysis
                .trimmed
                .cases
                .iter()
                .filter(|(_, plan)| plan.last_resort == Some(LastResort::Raise));
            let mut next = analysis.callsites.iter().filter_map(|site| {
                let summary = self.callsite_summary(&CallSiteKey {
                    activation: target.clone(),
                    callsite: *site,
                })?;
                matches!(summary.return_ty, PathResult::NeverReturns(_)).then_some(summary)
            });
            if let Some((entry, _)) = raises.next() {
                if raises.next().is_some() || next.next().is_some() {
                    return None;
                }
                let LoweredTail::Dispatch { inputs, .. } = &entries.get(entry.as_u32() as usize)?.tail else {
                    return None;
                };
                let exception = self.types().sole_struct(analysis.value_types.get(inputs.first()?)?)?;
                let reason = inputs
                    .get(1)
                    .and_then(|v| analysis.value_types.get(v))
                    .and_then(|ty| self.types().as_atom_singleton(ty));
                return Some((exception, reason));
            }
            let summary = next.next()?;
            if next.next().is_some() || summary.targets.len() != 1 || summary.last_resort.is_some() {
                return None;
            }
            target = summary.single_owned_target()?.1;
        }
        None
    }

    fn failure_at_call(&self, caller: &ActivationKey, site: CallSiteId, any: Ty) -> Option<(Span, Failure)> {
        let summary = self.callsite_summary(&CallSiteKey {
            activation: caller.clone(),
            callsite: site,
        })?;
        let mut failure = self.proven_failure(summary, any)?;
        let index = failure.argument;
        // A forwarded parameter belongs to the call supplying its value.
        if self.forwarded_argument(caller, site, index).is_some() {
            return None;
        }
        let body = self.lowered_body_if_defined(caller.function)?;
        let LoweredTail::DirectCall { args, .. } = body.callsite_tail(site)? else {
            return None;
        };
        failure.forwards.reverse();
        let mut span = args.get(index)?.span;
        if args.len() == 1 && span == site.span() && !span.is_dummy() {
            let sources = self.source_map();
            let sources = sources.borrow();
            let text = sources
                .code(span.source_version)
                .bytes
                .get(span.start as usize..span.end as usize)?;
            if let Some(inner) = literal_argument(text, span) {
                span = inner;
            }
        }
        Some((span, failure))
    }

    fn proven_failure<'a>(&'a self, mut summary: &'a CallSiteSummary, any: Ty) -> Option<Failure> {
        let mut seen = HashSet::default();
        let mut forwards = Vec::new();
        loop {
            let [target] = summary.targets.as_slice() else {
                return None;
            };
            if target.narrowed || summary.last_resort.is_some() {
                return None;
            }
            let activation = target.activation.as_ref()?;
            let analysis = self.activation_analysis(activation)?;
            let &[reached] = analysis.entry_reachability.clauses() else {
                return None;
            };
            let surface = self.function_surface(activation.function);
            if surface.clauses.get(reached as usize)?.declared_failure.is_some() {
                let mut failure = self.argument_failure(activation.function, &target.surface_inputs, any)?;
                for (wrapper, site) in forwards.into_iter().rev() {
                    failure.argument = self.forwarded_argument(wrapper, site, failure.argument)?;
                    failure.forwards.push((wrapper.function, failure.argument));
                }
                return Some(failure);
            }
            let [site] = analysis.callsites.as_slice() else {
                return None;
            };
            if surface.clauses.len() != 1 || !analysis.unanswered_callsites.is_empty() || !seen.insert(activation) {
                return None;
            }
            forwards.push((activation, *site));
            summary = self.callsite_summary(&CallSiteKey {
                activation: activation.clone(),
                callsite: *site,
            })?;
        }
    }

    fn argument_failure(&self, function: FunctionId, inputs: &[Ty], any: Ty) -> Option<Failure> {
        let [success, fallback] = self.function_surface(function).clauses.as_slice() else {
            return None;
        };
        if fallback.declared_failure.is_none() || fallback.specs.len() != 1 || success.specs.len() != 1 {
            return None;
        }
        let contract = self.function_contract(function)?;
        let [domain, otherwise] = contract.arrows.as_slice() else {
            return None;
        };
        let types = self.types();
        if !types.arrow_params(&otherwise.arrow).iter().all(|ty| *ty == any) {
            return None;
        }
        let expected = types.arrow_params(&domain.arrow);
        let (argument, (&actual, &required)) = inputs
            .iter()
            .zip(expected)
            .enumerate()
            .find(|(_, (actual, required))| !types.is_empty(actual) && types.is_disjoint(actual, required))?;
        Some(Failure {
            function,
            argument,
            actual,
            required,
            forwards: Vec::new(),
        })
    }

    fn failure_diagnostic(&self, span: Span, failure: Failure) -> Diagnostic {
        let surface = self.function_surface(failure.function);
        let success = &surface.clauses[0];
        let fallback = &surface.clauses[1];
        let exception = fallback.declared_failure.as_ref().expect("proven declared failure");
        let mut diagnostic = Diagnostic::warning(
            codes::TYPE_ALWAYS_RAISES,
            format!("this call will always raise {exception}"),
            span,
        )
        .with_label(format!(
            "expected {}, got {}",
            self.display_type(&failure.required),
            self.display_type(&failure.actual)
        ))
        .with_secondary(
            success.guard.as_ref().expect("a failure has a guarded domain").span,
            "the successful clause cannot accept this argument",
        )
        .with_secondary(fallback.span, format!("the only remaining clause raises {exception}"));
        for (position, &(function, index)) in failure.forwards.iter().enumerate() {
            let caller = self.function_ref(function);
            let callee = self.function_ref(
                failure
                    .forwards
                    .get(position + 1)
                    .map_or(failure.function, |item| item.0),
            );
            diagnostic = diagnostic.with_note(format!(
                "{}/{} forwards argument {} to {}/{}",
                caller.display_name(),
                caller.arity,
                index + 1,
                callee.display_name(),
                callee.arity
            ));
        }
        diagnostic
    }

    fn forwarded_argument(&self, wrapper: &ActivationKey, site: CallSiteId, index: usize) -> Option<usize> {
        let [only] = self.function_surface(wrapper.function).clauses.as_slice() else {
            return None;
        };
        if only.guard.is_some()
            || !matches!(only.body.node, Expr::Call(..))
            || !only
                .params
                .iter()
                .all(|param| matches!(param.node, Pattern::Var(_) | Pattern::Wildcard))
        {
            return None;
        }
        let body = self.lowered_body_if_defined(wrapper.function)?;
        let LoweredBody::Clauses {
            clauses,
            entries,
            entry_plan,
            ..
        } = body.as_ref();
        let [clause] = clauses.as_slice() else { return None };
        let entry = entries.get(clause.entry.as_u32() as usize)?;
        let LoweredTail::DirectCall {
            callsite,
            args,
            dest: ControlDestination::Return,
            ..
        } = &entry.tail
        else {
            return None;
        };
        if *callsite != site || !entry.steps.iter().all(|step| matches!(step, LoweredStep::Const { .. })) {
            return None;
        }
        let value = args.get(index)?.value;
        if let Some(input) = clause.params.iter().position(|param| *param == value) {
            return Some(input);
        }
        let binding = clause.arguments.iter().find(|arg| arg.parameter == value)?;
        let (input, path) = plan_input_of(entry_plan.as_ref()?.plan(), binding.subject);
        path.is_empty().then_some(input)
    }
}

/// Bare literals in quoted source inherit the enclosing call's span.
/// Narrow it only when a single literal occupies the whole argument list.
fn literal_argument(text: &str, call: Span) -> Option<Span> {
    use crate::parser::lexer::{Lexer, Tok};
    let mut lexer = Lexer::with_source_version_and_name(text, call.source_version, "");
    loop {
        match lexer.next_token().ok()?.tok {
            Tok::LParen => break,
            Tok::Eof => return None,
            _ => {}
        }
    }
    let token = lexer.next_token().ok()?;
    if !matches!(
        token.tok,
        Tok::Atom(_) | Tok::Int(_) | Tok::Float(_) | Tok::Binary(_) | Tok::True | Tok::False | Tok::Nil
    ) || lexer.next_token().ok()?.tok != Tok::RParen
        || lexer.next_token().ok()?.tok != Tok::Eof
    {
        return None;
    }
    Some(Span::new(
        call.source_version,
        call.start + token.span.start,
        call.start + token.span.end,
    ))
}
