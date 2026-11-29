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

use std::sync::Arc;

use crate::ast::{Expr, Pattern, Spanned};
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::pattern::{GuardCallee, PatternRow, PatternSubjectRef, guard_dispatch_from_rows};
use crate::fast_hash::HashSet;
use crate::function_surface::FunctionSurface;
use crate::source::Span;
use fz_engine::FatalError;

use super::super::dispatch::{SourcePatternResolver, surface_pattern_rows};
use super::super::drive::{ExecutionContext, FactKey, emit_job_diagnostic};
use super::super::identity::{FunctionId, TypePredicate};
use super::super::module_interface::InterfaceRequester;
use super::super::namespace::Namespace;
use super::super::quoted_expander::emit_surface_read_error;
use super::super::quoted_function::derive_function_surface;
use super::super::source_publish::{TypeReferences, collect_type_references};
use super::super::types::Ty;
use super::super::world::World;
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
    waits: &mut HashSet<FactKey>,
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
    waits: &mut HashSet<FactKey>,
) -> Result<(), FatalError> {
    let Some(source) = world.function_source(callee) else {
        waits.insert(FactKey::FunctionSource(callee));
        return Ok(());
    };
    reads.push(FactKey::FunctionSource(callee));
    let Some(predicate) = source.type_predicate.clone() else {
        let fact = FactKey::GuardDispatch(callee);
        if world.has_fact(&fact) {
            reads.push(fact);
        } else {
            waits.insert(fact);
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
    waits: HashSet<FactKey>,
}

impl Needs {
    fn fact(&mut self, world: &World, fact: FactKey) {
        if world.has_fact(&fact) {
            self.reads.push(fact);
        } else {
            self.waits.insert(fact);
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
    let namespace = source.namespace;
    let requester = InterfaceRequester {
        owner: source.owner,
        module: source.owner_module,
        span: Span::DUMMY,
    };
    let mut refs = TypeReferences::default();
    for (domain, _) in &predicate.clauses {
        collect_type_references(world, tel, namespace, domain, &requester, &mut refs)?;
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
        let callee = resolve_guard_callee(world, tel, namespace, call)?;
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
    let callee = predicate_callee(world, tel, namespace, &surface, predicate, &domains, &label)?;
    check_clauses(
        world, tel, namespace, function, &surface, predicate, &domains, &callee, &label,
    )?;
    ExecutionContext::new(world, tel).define_guard_dispatch(function, callee);
    Ok(())
}

/// Each clause's spec domain, as a type the run-time test can ask.
fn resolve_domains(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    predicate: &TypePredicate,
    surface: &FunctionSurface,
) -> Result<Vec<Ty>, FatalError> {
    let mut domains = Vec::with_capacity(predicate.clauses.len());
    for (domain, _) in &predicate.clauses {
        let ty = world.resolve_type_expr(namespace, domain).map_err(|error| {
            emit_job_diagnostic(tel, Diagnostic::error(codes::RESOLVE_TYPE_ALIAS, error.msg, error.span))
        })?;
        domains.push(world.types_mut().runtime_type_test_envelope(ty));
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

/// The function as its specs state it: each clause admits its spec's domain,
/// whatever its own patterns and guard say, and answers its literal.
fn predicate_callee(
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
            preconditions: answer
                .then(|| (PatternSubjectRef::Input(0), *domain))
                .into_iter()
                .collect(),
            guard: None,
            body_id: body_id as u32,
        })
        .collect();
    let mut resolver = SourcePatternResolver {
        world,
        namespace,
        guard: |_: &mut World, _: &crate::ast::CallableName, _: usize| Ok(None),
    };
    let dispatch = guard_dispatch_from_rows(surface, rows, &mut resolver).map_err(|error| {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::SPEC_TYPE_PREDICATE_CLAUSE,
                format!("`{label}` cannot be read as a type predicate: {error:?}"),
                surface.span,
            ),
        )
    })?;
    Ok(GuardCallee::Helper(Arc::new(dispatch)))
}

/// Each `true` clause admits what its spec names, and the last admits the
/// rest. What a clause admits is read from its own patterns and guard, with a
/// call to this predicate standing for the callee built from the specs.
#[allow(clippy::too_many_arguments)]
fn check_clauses(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    function: FunctionId,
    surface: &FunctionSurface,
    predicate: &TypePredicate,
    domains: &[Ty],
    callee: &GuardCallee<Ty>,
    label: &str,
) -> Result<(), FatalError> {
    let rows = surface_pattern_rows(world, namespace, surface, &[]).map_err(|error| {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::SPEC_TYPE_PREDICATE_CLAUSE,
                format!("`{label}` cannot be read as a type predicate: {error:?}"),
                surface.span,
            ),
        )
    })?;
    let mut resolver = SourcePatternResolver {
        world,
        namespace,
        guard: |world: &mut World, name: &crate::ast::CallableName, arity: usize| {
            let target = resolve_guard_callee_checked(world, namespace, name, arity);
            Ok(Some(if target == function {
                callee.clone()
            } else {
                world.guard_callee(target)
            }))
        },
    };
    let read = guard_dispatch_from_rows(surface, rows, &mut resolver);
    let facts = read.ok().and_then(|dispatch| dispatch.facts);
    for (index, ((_, answer), domain)) in predicate.clauses.iter().zip(domains).enumerate() {
        let admitted = facts.as_ref().and_then(|facts| facts.type_tests_on_input(index, 0));
        let types = world.types_mut();
        let admits = admitted.map(|tests| {
            tests
                .into_iter()
                .fold(types.any(), |all, test| types.intersect(all, *test))
        });
        let wanted = if *answer { *domain } else { types.any() };
        let matches =
            admits.is_some_and(|admits| types.is_subtype(&admits, &wanted) && types.is_subtype(&wanted, &admits));
        if !matches {
            let clause = &surface.clauses[index];
            return Err(emit_job_diagnostic(
                tel,
                Diagnostic::error(
                    codes::SPEC_TYPE_PREDICATE_CLAUSE,
                    if *answer {
                        format!("a clause of `{label}` does not admit exactly the domain its `@spec` names")
                    } else {
                        format!("the last clause of `{label}` must admit every argument the clauses above leave")
                    },
                    clause.span,
                ),
            ));
        }
    }
    Ok(())
}
