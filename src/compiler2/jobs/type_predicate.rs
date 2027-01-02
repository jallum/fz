//! Type predicates as guard callees.
//!
//! A one-parameter function whose clauses each carry their own `@spec`, every
//! spec answering a literal `true` or `false`, is a test for a type:
//!
//! ```text
//! @spec is_integer(integer) :: true
//! def is_integer(x) when is_integer(x), do: true
//!
//! @spec is_integer(any) :: false
//! def is_integer(_), do: false
//! ```
//!
//! The shape is read once, from the function's noted source
//! (`FunctionSource::type_predicate`). A guard that calls such a function asks
//! the type question directly, so the callee needs neither its definition nor a
//! reified helper: `require_guard_callee` is the one place a guard learns what
//! its callee needs, and it publishes the predicate's guard callee into the
//! same slot a reified helper's fact fills.
//!
//! Publishing checks the clauses against their specs. A clause's body must be
//! the literal its spec answers, each `true` clause must admit exactly the
//! domain its spec names (read through the same unfolding a guard call is), and
//! the last clause must admit whatever is left. The predicate's own `when
//! is_integer(x)` resolves to the predicate being published, so the check of a
//! self-referential clause holds by construction.

use std::rc::Rc;

use crate::ast::{Expr, Pattern, Spanned};
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::pattern::{
    GuardCallee, PatternRow, PatternSubjectRef, RowTarget, SourcePatternError, guard_dispatch_from_rows,
};
use crate::fast_hash::HashSet;
use crate::function_surface::FunctionSurface;
use crate::source::Span;
use fz_engine::{FactUse, FatalError};

use super::super::dispatch::{SourcePatternResolver, surface_pattern_rows};
use super::super::drive::{ExecutionContext, FactKey, emit_job_diagnostic};
use super::super::identity::{FunctionId, TypePredicate};
use super::super::module_interface::InterfaceRequester;
use super::super::namespace::Namespace;
use super::super::quoted_expander::emit_surface_read_error;
use super::super::quoted_function::derive_function_surface;
use super::super::source_publish::{TypeReferences, collect_type_references};
use super::super::types::{Ty, Types};
use super::super::world::{BareUser, World};
use super::dispatch::{collect_guard_calls_in_guards, resolve_guard_callee, resolve_guard_callee_checked};

/// Records what a guard that calls `callee` waits on and reads. A callee whose
/// source is not noted yet waits on the fact that notes it. A type predicate
/// waits on the types its specs name and, once they are defined, is published
/// as a guard callee; any other function waits on its reified `GuardDispatch`.
pub(super) fn require_guard_callee(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    callee: FunctionId,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    require(world, tel, callee, &mut Vec::new(), reads, waits)
}

/// Whether `function` is a type predicate, as its noted source says.
pub(super) fn is_type_predicate(world: &World, function: FunctionId) -> bool {
    world
        .function_source(function)
        .is_some_and(|source| source.type_predicate.is_some())
}

fn require(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    callee: FunctionId,
    stack: &mut Vec<FunctionId>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> Result<(), FatalError> {
    let Some(source) = world.function_source(callee) else {
        waits.insert(FactUse::current(FactKey::FunctionSource(callee)));
        return Ok(());
    };
    reads.push(FactKey::FunctionSource(callee));
    let Some(predicate) = source.type_predicate.clone() else {
        let fact = FactKey::GuardDispatch(callee);
        if world.has_fact(&fact) {
            reads.push(fact);
        } else {
            waits.insert(FactUse::current(fact));
        }
        return Ok(());
    };
    if world.has_guard_callee(callee) {
        return Ok(());
    }
    if stack.contains(&callee) {
        return Ok(());
    }
    stack.push(callee);
    let mut needs = Needs::default();
    let published = publish(world, tel, callee, &predicate, stack, &mut needs);
    stack.pop();
    published?;
    reads.extend(needs.reads);
    waits.extend(needs.waits);
    Ok(())
}

#[derive(Default)]
struct Needs {
    reads: Vec<FactKey>,
    waits: HashSet<FactUse<FactKey>>,
}

impl Needs {
    fn fact(&mut self, world: &World, fact: FactKey) {
        if world.has_fact(&fact) {
            self.reads.push(fact);
        } else {
            self.waits.insert(FactUse::current(fact));
        }
    }
}

/// Publishes `function`'s guard callee once everything it reads is defined:
/// the types its specs name and the callees its clause guards call.
fn publish(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    predicate: &TypePredicate,
    stack: &mut Vec<FunctionId>,
    needs: &mut Needs,
) -> Result<(), FatalError> {
    let source = world
        .function_source(function)
        .expect("a type predicate is read from a noted source")
        .clone();
    let namespace = source.namespace();
    let user = BareUser {
        module: source.owner_module,
        function,
    };
    let requester = InterfaceRequester {
        owner: source.owner,
        module: source.owner_module,
        span: Span::DUMMY,
    };
    let mut refs = TypeReferences::default();
    for (domain, _) in &predicate.clauses {
        collect_type_references(world, namespace, domain, &requester, &mut refs);
    }
    for type_name in refs.types {
        needs.fact(world, FactKey::TypeDefined(type_name));
    }
    for module in refs.structs {
        needs.fact(world, FactKey::StructDefined(module));
    }

    let root = source
        .declared_root()
        .expect("a type predicate is read from declared source");
    let surface = derive_function_surface(root, &world.source_map().borrow())
        .map_err(|error| emit_surface_read_error(tel, "quoted function decode failed", &error))?;
    let guard_calls = collect_guard_calls_in_guards(&surface).map_err(|span| {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                "a type predicate's guards must be dispatch-pure",
                span,
            ),
        )
    })?;
    for call in &guard_calls {
        let callee = resolve_guard_callee(world, tel, namespace, user, call)?;
        if callee != function {
            require(world, tel, callee, stack, &mut needs.reads, &mut needs.waits)?;
        }
    }
    if !needs.waits.is_empty() {
        return Ok(());
    }

    let label = format!("{}/1", surface.name);
    let domains = resolve_domains(world, tel, namespace, predicate, &surface)?;
    refuse_unanswered_bodies(tel, &surface, predicate, &label)?;
    let itself = callee_the_specs_describe(world, tel, namespace, &surface, predicate, &domains, &label)?;
    let callee = checked_callee(
        world, tel, namespace, function, &surface, predicate, &domains, &itself, &label,
    )?;
    ExecutionContext::new(world, tel).define_guard_dispatch(function, callee);
    Ok(())
}

/// The type each clause's spec says it admits.
fn resolve_domains(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    predicate: &TypePredicate,
    surface: &FunctionSurface,
) -> Result<Vec<Ty>, FatalError> {
    let mut domains = Vec::with_capacity(predicate.clauses.len());
    for (domain, _) in &predicate.clauses {
        let ty = world
            .resolve_type_expr(namespace, domain)
            .map_err(|error| emit_job_diagnostic(tel, error.diagnostic()))?;
        domains.push(ty);
    }
    if surface.clauses.len() != predicate.clauses.len() {
        return Err(emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::SPEC_TYPE_PREDICATE_CLAUSE,
                format!(
                    "`{}/1` has {} clauses but {} per-clause specs",
                    surface.name,
                    surface.clauses.len(),
                    predicate.clauses.len()
                ),
                surface.span,
            ),
        ));
    }
    Ok(domains)
}

/// A clause answers the literal its spec names.
fn refuse_unanswered_bodies(
    tel: &impl crate::telemetry::Telemetry,
    surface: &FunctionSurface,
    predicate: &TypePredicate,
    label: &str,
) -> Result<(), FatalError> {
    for (clause, (_, answer)) in surface.clauses.iter().zip(&predicate.clauses) {
        if !matches!(clause.body.node, Expr::Bool(body) if body == *answer) {
            return Err(emit_job_diagnostic(
                tel,
                Diagnostic::error(
                    codes::SPEC_TYPE_PREDICATE_CLAUSE,
                    format!("a clause of `{label}` is specced `:: {answer}` but its body is not `{answer}`"),
                    clause.body.span,
                ),
            ));
        }
    }
    Ok(())
}

/// What a clause that calls its own predicate reaches: each clause admits its
/// spec's domain, as far as a run-time type test can ask it, and answers its
/// literal.
fn callee_the_specs_describe(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    surface: &FunctionSurface,
    predicate: &TypePredicate,
    domains: &[Ty],
    label: &str,
) -> Result<GuardCallee<Ty>, FatalError> {
    let rows = predicate
        .clauses
        .iter()
        .zip(domains)
        .enumerate()
        .map(|(body_id, ((_, answer), domain))| PatternRow {
            patterns: vec![Spanned::new(Pattern::Wildcard, surface.span)],
            preconditions: vec![
                answer
                    .then(|| {
                        let asked = world.types_mut().runtime_type_test_envelope(*domain);
                        (PatternSubjectRef::Input(0), asked)
                    })
                    .into_iter()
                    .collect(),
            ],
            guard: None,
            target: RowTarget::Body(body_id as u32),
        })
        .collect();
    let mut resolver = SourcePatternResolver {
        world,
        namespace,
        guard: |_: &mut World, _: &crate::ast::CallableName, _: usize| Ok(None),
    };
    let dispatch = guard_dispatch_from_rows(surface, rows, &mut resolver)
        .map_err(|error| refuse_unreadable(tel, surface, label, &error))?;
    Ok(GuardCallee::Helper(Rc::new(dispatch)))
}

fn refuse_unreadable(
    tel: &impl crate::telemetry::Telemetry,
    surface: &FunctionSurface,
    label: &str,
    error: &SourcePatternError,
) -> FatalError {
    emit_job_diagnostic(
        tel,
        Diagnostic::error(
            codes::SPEC_TYPE_PREDICATE_CLAUSE,
            format!("`{label}` cannot be read as a type predicate: {error:?}"),
            surface.span,
        ),
    )
}

/// The function as its clauses read, once each `true` clause is found to admit
/// exactly what its spec names and the last to admit the rest. `itself` stands
/// for a call the clauses make to this predicate.
#[allow(clippy::too_many_arguments)]
fn checked_callee(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    function: FunctionId,
    surface: &FunctionSurface,
    predicate: &TypePredicate,
    domains: &[Ty],
    itself: &GuardCallee<Ty>,
    label: &str,
) -> Result<GuardCallee<Ty>, FatalError> {
    let rows = surface_pattern_rows(surface, &[]);
    let mut resolver = SourcePatternResolver {
        world,
        namespace,
        guard: |world: &mut World, name: &crate::ast::CallableName, arity: usize| {
            let target = resolve_guard_callee_checked(world, namespace, name, arity);
            Ok(Some(if target == function {
                itself.clone()
            } else {
                world.guard_callee(target)
            }))
        },
    };
    let read = guard_dispatch_from_rows(surface, rows, &mut resolver)
        .map_err(|error| refuse_unreadable(tel, surface, label, &error))?;
    for (index, ((_, answer), domain)) in predicate.clauses.iter().zip(domains).enumerate() {
        let types = world.types_mut();
        let admits = read.facts.as_ref().and_then(|facts| facts.admits_exactly(types, index));
        let wanted = if *answer { *domain } else { types.any() };
        if admits.is_some_and(|admits| types.is_equivalent(&admits, &wanted)) {
            continue;
        }
        let message = if *answer {
            describe_disagreement(types, label, admits, wanted)
        } else {
            format!("the last clause of `{label}` must admit every argument the clauses above leave")
        };
        return Err(emit_job_diagnostic(
            tel,
            Diagnostic::error(codes::SPEC_TYPE_PREDICATE_CLAUSE, message, surface.clauses[index].span),
        ));
    }
    Ok(GuardCallee::Helper(Rc::new(read)))
}

fn describe_disagreement(types: &Types, label: &str, admits: Option<Ty>, specced: Ty) -> String {
    let specced = types.display(&specced);
    match admits {
        Some(admits) => format!(
            "a clause of `{label}` admits {}, but its `@spec` says {specced}",
            types.display(&admits)
        ),
        None => format!("no type says what a clause of `{label}` admits, but its `@spec` says {specced}"),
    }
}
