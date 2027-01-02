//! Compiler2 guard and entry-dispatch jobs.
//!
//! This module owns the shared-dispatch layer for Compiler2. It reifies named
//! dispatch-pure helpers into `PatternGuardDispatch`, plans ordered function
//! entry dispatch from clause heads, and keeps both facts keyed by
//! `FunctionId`.

use crate::fast_hash::{HashMap, HashSet};
use std::rc::Rc;

use super::super::dispatch_reachability::{pinned_ty, project_subject};
use super::super::drive::{FactKey, JobEffects, current_uses, emit_job_diagnostic};
use super::super::identity::{FunctionId, FunctionOrigin, FunctionSource};
use super::super::namespace::{Namespace, NamespaceSymbol};
use super::super::types::Ty;
use super::super::world::{BareUser, World};
use super::semantic::{ExternRow, WrittenEntry, cells_ty, extern_row, written_map_ty};
use super::type_predicate::{is_type_predicate, require_guard_callee};
use crate::ast::{CallableName, Expr, Pattern, Spanned, UnOp, Var, VarContext};
use crate::diag::Diagnostic;
use crate::diag::codes;
use crate::dispatch_matrix::PinnedValueId;
use crate::dispatch_matrix::pattern::{
    GuardCallee, GuardExtern, LastResort, PatternDispatchError, PatternDispatchPlan, PatternGuardExpr,
    PatternPinnedInput, PatternResolver, PatternRow, PatternSubjectRef, RowTarget, SourcePatternError,
    SourcePatternRows, guard_dispatch_from_rows, pattern_dispatch_from_rows,
    pattern_dispatch_from_source_with_resolver,
};
use crate::function_surface::FunctionSurface;
use crate::source::Span;
use fz_engine::{FactUse, FatalError};

#[derive(Debug, Clone)]
pub(super) struct GuardCall {
    callee: CallableName,
    arity: usize,
    span: Span,
}

/// Reifies one dispatch-pure helper into the shared guard-dispatch artifact.
///
/// The job stays at the function-definition layer. It waits on missing helper
/// definitions, rejects impure helper bodies or cycles with diagnostics, and
/// publishes one `GuardDispatch(function)` fact when the helper is reifiable.
pub(super) fn reify_guard_dispatch(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
) -> Result<JobEffects, FatalError> {
    let Some(_) = world.function_defined_revision(function) else {
        return Ok(world.wait_for_function_definition(function));
    };

    let surface = world.function_surface(function);
    if surface.is_macro {
        return Err(emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!(
                    "compiler2 cannot reify macro `{}` as a dispatch-pure helper",
                    function_label(surface)
                ),
                surface.span,
            ),
        ));
    }
    let fn_span = surface.span;

    let mut reads = Vec::new();
    let mut waits = HashSet::default();
    let mut seen = HashSet::default();
    let mut stack = Vec::new();
    collect_requirements(world, tel, function, &mut reads, &mut waits, &mut seen, &mut stack)?;
    if !waits.is_empty() {
        return Ok(JobEffects {
            reads: current_uses(reads),
            waits: waits.into_iter().collect(),
            ..JobEffects::default()
        });
    }

    let mut cache = HashMap::default();
    let mut build_stack = Vec::new();
    let callee = build_guard_dispatch(world, function, &mut cache, &mut build_stack)
        .map_err(|err| emit_guard_dispatch_error(tel, world, function, fn_span, err))?;
    let changed = super::super::drive::ExecutionContext::new(world, tel).define_guard_dispatch(function, callee);
    Ok(JobEffects {
        reads: current_uses(reads),
        outputs: vec![FactKey::GuardDispatch(function)],
        changed: changed
            .then_some(FactKey::GuardDispatch(function))
            .into_iter()
            .collect(),
        ..JobEffects::default()
    })
}

/// Plans ordered function entry selection from clause heads and guards.
///
/// The job asks for exactly what it reads: `FunctionDefined(function)`, the
/// `TypeDefined` and `StructDefined` facts its clause heads name, and the
/// `GuardDispatch` of each helper its guards call. It does not wait on
/// `ModuleDefined(owner_module)`, whose value it never consumes. When every
/// dependency is ready the job publishes one `EntryDispatch(function)` fact
/// carrying the shared pattern-dispatch artifact that later semantic jobs
/// consume.
pub(super) fn plan_entry_dispatch(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
) -> Result<JobEffects, FatalError> {
    let Some(_) = world.function_defined_revision(function) else {
        return Ok(world.wait_for_function_definition(function));
    };

    let (source, surface) = world.function_definition(function);
    let (source, surface) = (Rc::clone(source), Rc::clone(surface));
    let user = BareUser {
        module: source.owner_module,
        function,
    };
    let mut reads = vec![FactKey::FunctionDefined(function)];
    let mut waits = HashSet::default();
    collect_declared_type_requirements(world, function, &mut reads, &mut waits);
    collect_entry_contract_requirement(world, function, &mut reads, &mut waits);
    for clause in &surface.clauses {
        for pattern in &clause.params {
            super::body::collect_local_pattern_requirements(
                world,
                tel,
                source.namespace(),
                user,
                source.owner,
                pattern,
                &mut reads,
                &mut waits,
            )?;
        }
    }
    for call in collect_guard_calls_in_guards(&surface)
        .map_err(|span| emit_entry_guard_error(tel, world, function, span, "are not dispatch-pure"))?
    {
        let callee = resolve_guard_callee(world, tel, source.namespace(), user, &call)?;
        require_guard_callee(world, tel, callee, &mut reads, &mut waits)?;
    }
    if is_type_predicate(world, function) {
        require_guard_callee(world, tel, function, &mut reads, &mut waits)?;
    }
    if !waits.is_empty() {
        return Ok(JobEffects {
            reads: current_uses(reads),
            waits: waits.into_iter().collect(),
            ..JobEffects::default()
        });
    }

    let denotation = world.function_ref(function).denotation.clone();
    let (module, name) = denotation.elixir_module_and_name();
    let no_clause = LastResort::function_clause(module, name, denotation.arity as u32);
    let source_patterns = entry_source_patterns(world, function, &source, &surface).raising(no_clause);
    let namespace = source.namespace();
    let fn_span = surface.span;
    let mut resolver = super::super::dispatch::SourcePatternResolver {
        world,
        namespace,
        guard: |world: &mut World, callee: &CallableName, arity: usize| {
            let callee = resolve_guard_callee_checked(world, namespace, callee, arity);
            Ok(Some(world.guard_callee(callee)))
        },
    };
    let plan = match pattern_dispatch_from_source_with_resolver(&source_patterns, &mut resolver) {
        Ok(plan) => plan,
        Err(error) => return Err(emit_entry_dispatch_error(tel, world, function, fn_span, error)),
    };
    if let Some(diagnostic) = conflicting_spec_guard(&source_patterns, &plan, &surface, &mut resolver) {
        return Err(emit_job_diagnostic(tel, diagnostic));
    }
    if source_patterns.rows.len() > 1 {
        let redundant_rows = crate::dispatch_matrix::pattern::source::find_redundant_rows_with_resolver(
            &source_patterns,
            &plan,
            &mut resolver,
        );
        let written_name = match &denotation.origin {
            FunctionOrigin::Named { name, .. } => Some(name.as_str()),
            FunctionOrigin::Generated { .. } => None,
        };
        for redundant in redundant_rows {
            let covering_span = surface.clauses[redundant.covered_by].span;
            let covering = super::super::source_diagnostics::CoveringClause {
                line: world.source_map().borrow().locate(covering_span).line,
                always_matches: redundant.cover_always_matches,
            };
            let diagnostic = super::super::source_diagnostics::redundant_clause_diagnostic(
                surface.clauses[redundant.row].span,
                &covering,
                written_name.map(|name| (name, surface.arity())),
            );
            super::super::drive::ExecutionContext::new(world, tel).emit_warning_once(diagnostic);
        }
    }
    let changed = super::super::drive::ExecutionContext::new(world, tel).define_entry_dispatch(function, Rc::new(plan));
    Ok(JobEffects {
        reads: current_uses(reads),
        outputs: vec![FactKey::EntryDispatch(function)],
        changed: changed
            .then_some(FactKey::EntryDispatch(function))
            .into_iter()
            .collect(),
        ..JobEffects::default()
    })
}

fn collect_entry_contract_requirement(
    world: &World,
    function: FunctionId,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) {
    if !world.function_declares_contract(function) {
        return;
    }
    let contract = FactKey::FunctionContract(function);
    if world.has_fact(&contract) {
        reads.push(contract);
    } else {
        waits.insert(FactUse::current(contract));
    }
}

/// The facts a function's declared types are resolved against: the type
/// aliases its `@spec`s and extern signature name and the structs behind any
/// `%Mod{}` they spell. An entry and a reified helper read them the same way,
/// so both wait here.
fn collect_declared_type_requirements(
    world: &World,
    function: FunctionId,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) {
    let type_facts = world
        .function_type_refs(function)
        .iter()
        .cloned()
        .map(FactKey::TypeDefined);
    let struct_facts = world
        .function_type_struct_refs(function)
        .iter()
        .copied()
        .map(FactKey::StructDefined);
    for fact in type_facts.chain(struct_facts) {
        if world.has_fact(&fact) {
            reads.push(fact);
        } else {
            waits.insert(FactUse::current(fact));
        }
    }
}

fn collect_requirements(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
    seen: &mut HashSet<FunctionId>,
    stack: &mut Vec<FunctionId>,
) -> Result<(), FatalError> {
    if let Some(cycle_start) = stack.iter().position(|id| *id == function) {
        return Err(emit_cycle(tel, world, function, &stack[cycle_start..]));
    }
    if !seen.insert(function) {
        return Ok(());
    }
    if is_type_predicate(world, function) || world.function_source(function).is_none() {
        return require_guard_callee(world, tel, function, reads, waits);
    }
    let Some(_) = world.function_defined_revision(function) else {
        waits.insert(FactUse::current(FactKey::FunctionDefined(function)));
        return Ok(());
    };
    reads.push(FactKey::FunctionDefined(function));
    let (source, surface) = world.function_definition(function);
    collect_entry_contract_requirement(world, function, reads, waits);
    // An extern has no clauses to reify. Its contract settles its wire.
    if surface.extern_abi.is_some() {
        return Ok(());
    }
    let namespace = source.namespace();
    let user = BareUser {
        module: source.owner_module,
        function,
    };
    let owner = source.owner;
    let surface = surface.clone();
    collect_declared_type_requirements(world, function, reads, waits);
    stack.push(function);
    for clause in &surface.clauses {
        for pattern in &clause.params {
            super::body::collect_local_pattern_requirements(world, tel, namespace, user, owner, pattern, reads, waits)?;
        }
    }
    let guards = surface.clauses.iter().filter_map(|clause| clause.guard.as_ref());
    let bodies = surface.clauses.iter().map(|clause| &clause.body);
    for expr in guards.chain(bodies) {
        let walked = walk_guard_calls(expr, &mut |call| {
            let callee = resolve_guard_callee(world, tel, namespace, user, &call)?;
            collect_requirements(world, tel, callee, reads, waits, seen, stack)?;
            Ok(guard_call_arguments(world, callee))
        });
        match walked {
            Ok(()) => {}
            Err(GuardWalkError::Visit(error)) => return Err(error),
            Err(GuardWalkError::NotAGuardExpr(span)) => {
                return Err(emit_guard_dispatch_error(
                    tel,
                    world,
                    function,
                    span,
                    SourcePatternError::UnsupportedGuardExpr,
                ));
            }
        }
    }
    stack.pop();
    Ok(())
}

/// What a guard does with the arguments of a call to `function`. A call that
/// can only abort is the guard failing, and reification replaces the whole
/// call with that failure, so nothing its arguments name is needed. While the
/// callee's definition or wire is unsettled the answer is also `Unread`: the
/// collection has recorded a wait on it and runs again once it settles.
fn guard_call_arguments(world: &mut World, function: FunctionId) -> GuardArguments {
    if is_type_predicate(world, function) {
        return GuardArguments::Evaluated;
    }
    match only_aborts(world, function, &mut Vec::new()) {
        Some(false) => GuardArguments::Evaluated,
        Some(true) | None => GuardArguments::Unread,
    }
}

/// Whether a call to `function` can only abort: an extern that returns
/// `none`, or a function whose every clause body is one such call. `None`
/// while a definition or an extern's wire on the way is unsettled.
fn only_aborts(world: &mut World, function: FunctionId, visiting: &mut Vec<FunctionId>) -> Option<bool> {
    world.function_defined_revision(function)?;
    let (source, surface) = world.function_definition(function);
    if surface.extern_abi.is_some() {
        return world
            .extern_wire(function)
            .map(|wire| wire.ret == crate::fz_ir::ExternTy::Never);
    }
    if surface.clauses.is_empty() || visiting.contains(&function) {
        return Some(false);
    }
    let namespace = source.namespace();
    let surface = Rc::clone(surface);
    visiting.push(function);
    let mut verdict = Some(true);
    for clause in &surface.clauses {
        match body_only_aborts(world, namespace, &clause.body, visiting) {
            Some(true) => {}
            Some(false) => {
                verdict = Some(false);
                break;
            }
            None => verdict = None,
        }
    }
    visiting.pop();
    verdict
}

fn body_only_aborts(
    world: &mut World,
    namespace: Namespace,
    body: &Spanned<Expr>,
    visiting: &mut Vec<FunctionId>,
) -> Option<bool> {
    let Expr::Call(target, args) = &body.node else {
        return Some(false);
    };
    let Some(callee) = CallableName::for_call(&target.node, args.len()) else {
        return Some(false);
    };
    if callee.raising_form(args.len()).is_some() {
        return Some(true);
    }
    match world.lookup_callee(namespace, &callee, args.len()) {
        Some(NamespaceSymbol::Function(function)) | Some(NamespaceSymbol::Callable(function)) => {
            only_aborts(world, function, visiting)
        }
        _ => Some(false),
    }
}

fn build_guard_dispatch(
    world: &mut World,
    function: FunctionId,
    cache: &mut HashMap<FunctionId, GuardCallee<Ty>>,
    stack: &mut Vec<FunctionId>,
) -> Result<GuardCallee<Ty>, SourcePatternError> {
    if let Some(callee) = cache.get(&function) {
        return Ok(callee.clone());
    }
    if is_type_predicate(world, function) {
        return Ok(world.guard_callee(function));
    }
    if stack.contains(&function) {
        let surface = world.function_surface(function);
        return Err(SourcePatternError::GuardCallCycle(
            surface.name.clone(),
            surface.arity(),
        ));
    }

    let (source, surface) = world.function_definition(function);
    if surface.extern_abi.is_some() {
        let wire = world
            .extern_wire(function)
            .expect("an extern's wire is settled before its guard callee is built");
        let callee = GuardCallee::Extern(Rc::new(
            GuardExtern::new(function, wire.abi, &wire.symbol, &wire.params, wire.ret, wire.variadic)?
                .projecting(surface.extern_projects),
        ));
        cache.insert(function, callee.clone());
        return Ok(callee);
    }
    let namespace = source.namespace();
    let surface = surface.clone();
    stack.push(function);
    let mut rows = super::super::dispatch::surface_pattern_rows(&surface, &[]);
    attach_spec_guards(world, function, &surface, 0, &mut rows);
    let mut resolver = super::super::dispatch::SourcePatternResolver {
        world,
        namespace,
        guard: |world: &mut World, callee: &CallableName, arity: usize| {
            let callee = resolve_guard_callee_checked(world, namespace, callee, arity);
            Ok(Some(build_guard_dispatch(world, callee, cache, stack)?))
        },
    };
    let callee = GuardCallee::Helper(Rc::new(guard_dispatch_from_rows(
        surface.as_ref(),
        rows,
        &mut resolver,
    )?));
    stack.pop();
    cache.insert(function, callee.clone());
    Ok(callee)
}

fn entry_source_patterns(
    world: &mut World,
    function: FunctionId,
    source: &FunctionSource,
    surface: &FunctionSurface,
) -> SourcePatternRows<Ty> {
    let capture_patterns = source
        .capture_params
        .iter()
        .map(|name| Spanned::new(Pattern::Var(name.clone()), surface.span))
        .collect::<Vec<_>>();
    let macro_caller_patterns = surface
        .is_macro
        .then(|| Spanned::new(Pattern::Var(Var::user("__CALLER__")), surface.span))
        .into_iter()
        .collect::<Vec<_>>();
    let macro_offset = macro_caller_patterns.len();
    let input_count = macro_offset + capture_patterns.len() + surface.arity();
    // A function entry has no enclosing scope of its own. What a lambda closed
    // over arrives as its leading inputs, and that capture prefix is the whole
    // of the snapshot its patterns may pin against.
    let captures = source
        .capture_params
        .iter()
        .enumerate()
        .map(|(index, name)| (name.clone(), (macro_offset + index) as u32))
        .collect::<Vec<_>>();
    if surface.extern_abi.is_some() {
        return SourcePatternRows::entry(
            input_count,
            vec![PatternRow {
                patterns: (0..input_count)
                    .map(|_| Spanned::new(Pattern::Wildcard, surface.span))
                    .collect(),
                preconditions: vec![extern_entry_preconditions(world, function)],
                guard: None,
                target: RowTarget::Body(0),
            }],
            captures,
        );
    }

    let leading = [macro_caller_patterns, capture_patterns].concat();
    let mut rows = super::super::dispatch::surface_pattern_rows(surface, &leading);
    attach_spec_guards(world, function, surface, leading.len(), &mut rows);

    SourcePatternRows::entry(input_count, rows, captures)
}

fn attach_spec_guards(
    world: &mut World,
    function: FunctionId,
    surface: &FunctionSurface,
    input_offset: usize,
    rows: &mut [PatternRow<Ty>],
) {
    let Some((contract, types)) = world.function_contract_and_types_mut(function) else {
        return;
    };
    let declared = surface.specs.iter().map(|spec| spec.item);
    // Contract arrows preserve the source order of their declarations.
    let domains = declared
        .zip(&contract.arrows)
        .map(|(item, arrow)| (item, arrow.entry_domain(types)))
        .collect::<HashMap<_, _>>();
    let any = types.any();
    let scalar_kinds = [
        types.int(),
        types.float(),
        types.atom(),
        types.bitstring(),
        types.pid(),
        types.reference(),
        types.empty_list(),
    ];
    let scalar = scalar_kinds
        .into_iter()
        .reduce(|left, right| types.union(left, right))
        .unwrap();
    let whole_kinds = [types.map_top(), types.tuple_top(), types.fun_top(), types.any_list()];
    for (clause, row) in surface.clauses.iter().zip(rows) {
        row.preconditions = clause
            .specs
            .iter()
            .map(|spec| {
                domains[&spec.item]
                    .iter()
                    .copied()
                    .enumerate()
                    // Use only the types these runtime questions check
                    // exactly. A shallow list or map observation does not
                    // earn the declared element or field types.
                    .filter(|(_, ty)| *ty != any && (types.is_subtype(ty, &scalar) || whole_kinds.contains(ty)))
                    .map(|(index, ty)| (PatternSubjectRef::Input((input_offset + index) as u32), ty))
                    .collect()
            })
            .collect();
    }
}

fn conflicting_spec_guard<F>(
    patterns: &SourcePatternRows<Ty>,
    plan: &PatternDispatchPlan<Ty>,
    surface: &FunctionSurface,
    resolver: &mut super::super::dispatch::SourcePatternResolver<'_, F>,
) -> Option<Diagnostic>
where
    F: FnMut(&mut World, &CallableName, usize) -> Result<Option<GuardCallee<Ty>>, SourcePatternError>,
{
    let reached = resolver.reachable_bodies(plan);
    for (clause, row) in surface.clauses.iter().zip(&patterns.rows) {
        let (Some(body), [spec]) = (row.body(), clause.specs.as_ref()) else {
            continue;
        };
        let [checks] = row.preconditions.as_slice() else {
            continue;
        };
        let [(PatternSubjectRef::Input(input), required)] = checks.as_slice() else {
            continue;
        };
        if reached.contains(&body) {
            continue;
        }
        let parameter = *input as usize - (patterns.input_count - surface.arity());
        let reachable_alone =
            |row: &PatternRow<Ty>, resolver: &mut super::super::dispatch::SourcePatternResolver<'_, F>| {
                pattern_dispatch_from_rows(
                    patterns.input_count,
                    &patterns.prematch,
                    None,
                    [row].into_iter(),
                    resolver,
                )
                .ok()
                .map(|plan| resolver.reachable_bodies(&plan).contains(&body))
            };
        if reachable_alone(row, resolver) != Some(false) {
            continue;
        }
        let mut without_spec = row.clone();
        without_spec.preconditions.clear();
        if reachable_alone(&without_spec, resolver) != Some(true) {
            continue;
        }
        let tokens = &spec.param_body_tokens[parameter].0;
        let first = tokens.first()?.span;
        let spec_span = first.merge(tokens.last()?.span);
        let mut without_guard = row.clone();
        without_guard.guard = None;
        let (span, condition) = match &clause.guard {
            Some(guard) if reachable_alone(&without_guard, resolver) == Some(true) => (guard.span, "guard"),
            _ => (clause.params[parameter].span, "pattern"),
        };
        let ty = resolver.world.types().display(required);
        return Some(
            Diagnostic::error(
                codes::SPEC_GUARD_CONFLICT,
                format!("this clause of `{}/{}` can never match", surface.name, surface.arity()),
                span,
            )
            .with_label(format!("this {condition} excludes every value of type `{ty}`"))
            .with_secondary(
                spec_span,
                format!("the spec requires argument {} to be `{ty}`", parameter + 1),
            )
            .with_help(format!(
                "if the spec expresses your intent, let the {condition} accept `{ty}`"
            ))
            .with_help(format!(
                "if the {condition} expresses your intent, update the spec to describe the input and return types"
            )),
        );
    }
    None
}

/// An extern is a function with one typed clause: a call whose argument is
/// outside a declared parameter's type meets the same arm of last resort an
/// ordinary function's mismatch does. A parameter that admits every value
/// asks nothing.
fn extern_entry_preconditions(world: &mut World, function: FunctionId) -> Vec<(PatternSubjectRef, Ty)> {
    let (contract, types) = world
        .function_contract_and_types_mut(function)
        .expect("an extern's contract is settled before its entry dispatch is planned");
    let domain = contract.arrows[0].entry_domain(types);
    let any = types.any();
    domain
        .into_iter()
        .enumerate()
        .filter(|(_, ty)| *ty != any)
        .map(|(index, ty)| {
            (
                PatternSubjectRef::Input(index as u32),
                types.runtime_type_test_envelope(ty),
            )
        })
        .collect()
}

pub(super) fn collect_guard_calls_in_guards(def: &FunctionSurface) -> Result<Vec<GuardCall>, Span> {
    let mut calls = Vec::new();
    for clause in &def.clauses {
        if let Some(guard) = &clause.guard {
            collect_guard_calls_in_expr(guard, &mut calls)?;
        }
    }
    Ok(calls)
}

/// A zero-argument call a receive guard makes, hoisted out of the guard so the
/// receiver evaluates it before it parks. `name` is what the guard reads in
/// the call's place.
pub(super) struct HoistedGuardCall {
    pub(super) name: Var,
    pub(super) call: Spanned<Expr>,
}

/// Replaces each zero-argument call in `guard` with a fresh variable and
/// records the call in `hoisted`.
///
/// A receive matcher can run on the process that sends the message, so
/// whatever a guard reads from process state would name the sender. A call
/// with no arguments has no inputs but process state, so the receiver
/// evaluates it once, and the guard sees the result as a pinned value like any
/// other variable the guard reads from outside the pattern.
/// The context of the names that hoist a guard's zero-argument calls.
const GUARD_HOIST_CONTEXT: &str = "fz_guard_hoist";

pub(super) fn hoist_zero_argument_guard_calls(
    guard: &Spanned<Expr>,
    hoisted: &mut Vec<HoistedGuardCall>,
) -> Spanned<Expr> {
    let node = match &guard.node {
        Expr::Call(_, args) if args.is_empty() => {
            let name = Var {
                name: "__fz_guard_call".to_string(),
                context: VarContext::minted(GUARD_HOIST_CONTEXT, hoisted.len() as i64),
            };
            hoisted.push(HoistedGuardCall {
                name: name.clone(),
                call: guard.clone(),
            });
            Expr::Var(name)
        }
        Expr::Call(target, args) => Expr::Call(
            target.clone(),
            args.iter()
                .map(|arg| hoist_zero_argument_guard_calls(arg, hoisted))
                .collect(),
        ),
        Expr::Ascribe(inner, ty) => {
            Expr::Ascribe(Box::new(hoist_zero_argument_guard_calls(inner, hoisted)), ty.clone())
        }
        Expr::UnOp(op, inner) => Expr::UnOp(*op, Box::new(hoist_zero_argument_guard_calls(inner, hoisted))),
        Expr::BinOp(op, lhs, rhs) => Expr::BinOp(
            *op,
            Box::new(hoist_zero_argument_guard_calls(lhs, hoisted)),
            Box::new(hoist_zero_argument_guard_calls(rhs, hoisted)),
        ),
        other => other.clone(),
    };
    Spanned::new(node, guard.span)
}

/// Whether dispatch can evaluate `expr` as a guard.
pub(in crate::compiler2) fn is_guard_expr(expr: &Spanned<Expr>) -> bool {
    collect_guard_calls_in_expr(expr, &mut Vec::new()).is_ok()
}

pub(super) fn collect_guard_calls_in_expr(expr: &Spanned<Expr>, out: &mut Vec<GuardCall>) -> Result<(), Span> {
    let walked = walk_guard_calls::<std::convert::Infallible>(expr, &mut |call| {
        out.push(call);
        Ok(GuardArguments::Evaluated)
    });
    match walked {
        Ok(()) => Ok(()),
        Err(GuardWalkError::NotAGuardExpr(span)) => Err(span),
        Err(GuardWalkError::Visit(never)) => match never {},
    }
}

/// Whether a guard evaluates a call's arguments.
enum GuardArguments {
    Evaluated,
    Unread,
}

enum GuardWalkError<E> {
    /// The expression at this span is not one a guard can evaluate.
    NotAGuardExpr(Span),
    Visit(E),
}

/// Visits each call a guard expression makes, a call before its arguments.
/// `visit` answers whether the guard evaluates those arguments; the walk
/// leaves the arguments of a call that does not unvisited and unjudged.
fn walk_guard_calls<E>(
    expr: &Spanned<Expr>,
    visit: &mut impl FnMut(GuardCall) -> Result<GuardArguments, E>,
) -> Result<(), GuardWalkError<E>> {
    match &expr.node {
        Expr::Int(_)
        | Expr::Float(_)
        | Expr::Binary(_)
        | Expr::Atom(_)
        | Expr::Alias(_)
        | Expr::Bool(_)
        | Expr::Nil
        | Expr::Var(_) => Ok(()),
        aggregate @ (Expr::Tuple(_) | Expr::List(..) | Expr::Map(_)) => aggregate
            .aggregate_parts()
            .expect("a tuple, list or map literal has parts")
            .into_iter()
            .try_for_each(|part| walk_guard_calls(part, visit)),
        Expr::Ascribe(inner, _) => walk_guard_calls(inner, visit),
        Expr::UnOp(op, inner) => {
            let callee = matches!(op, UnOp::Neg).then(CallableName::negation);
            walk_guard_call(callee, expr.span, std::slice::from_ref(inner.as_ref()), visit)
        }
        Expr::BinOp(op, left, right) => {
            let callee = op.arithmetic_function().map(CallableName::source);
            walk_guard_call(callee, expr.span, &[left.as_ref(), right.as_ref()], visit)
        }
        Expr::Call(target, args) => {
            let Some(callee) = CallableName::for_call(&target.node, args.len()) else {
                return Err(GuardWalkError::NotAGuardExpr(expr.span));
            };
            if callee.raising_form(args.len()).is_some() {
                // A raise only aborts: the guard fails there, and what it
                // raises is not evaluated.
                return Ok(());
            }
            walk_guard_call(Some(callee), expr.span, args, visit)
        }
        Expr::FnRef { .. }
        | Expr::Capture(_)
        | Expr::CaptureArg(_)
        | Expr::Bitstring(_)
        | Expr::MapUpdate(_, _)
        | Expr::Struct { .. }
        | Expr::Field(_, _)
        | Expr::Index(_, _)
        | Expr::ClosureCall(_, _)
        | Expr::If(_, _, _)
        | Expr::Case(_, _)
        | Expr::Cond(_)
        | Expr::With(_, _, _)
        | Expr::Receive { .. }
        | Expr::Try { .. }
        | Expr::Match(_, _)
        | Expr::Block(_)
        | Expr::Lambda { .. }
        | Expr::Quote(..)
        | Expr::Unquote(_) => Err(GuardWalkError::NotAGuardExpr(expr.span)),
    }
}

/// One operation over `args`. An operator the guard evaluates itself has no
/// callee, and its operands are always evaluated.
fn walk_guard_call<E, A: std::borrow::Borrow<Spanned<Expr>>>(
    callee: Option<CallableName>,
    span: Span,
    args: &[A],
    visit: &mut impl FnMut(GuardCall) -> Result<GuardArguments, E>,
) -> Result<(), GuardWalkError<E>> {
    let arguments = match callee {
        Some(callee) => visit(GuardCall {
            callee,
            arity: args.len(),
            span,
        })
        .map_err(GuardWalkError::Visit)?,
        None => GuardArguments::Evaluated,
    };
    match arguments {
        GuardArguments::Evaluated => args.iter().try_for_each(|arg| walk_guard_calls(arg.borrow(), visit)),
        GuardArguments::Unread => Ok(()),
    }
}

/// How a guard's callee reads in a diagnostic: the name as written.
fn guard_callee_label(callee: &CallableName, arity: usize) -> String {
    format!("{callee}/{arity}")
}

/// The function a guard of `user` calls, as the guard is first read. A bare
/// callee that the user's module defines and an import names too is refused.
pub(super) fn resolve_guard_callee(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    user: BareUser,
    call: &GuardCall,
) -> Result<FunctionId, FatalError> {
    let label = guard_callee_label(&call.callee, call.arity);
    let callable = world.lookup_named_callable(namespace, &call.callee, call.arity);
    if let Some(callable) = &callable
        && let Some(refusal) = world.bare_use_refusal(user, &call.callee.name, call.arity, callable, call.span)
    {
        return Err(emit_job_diagnostic(tel, refusal));
    }
    match callable.map(|callable| callable.reached) {
        Some(NamespaceSymbol::Function(function)) | Some(NamespaceSymbol::Callable(function)) => Ok(function),
        Some(NamespaceSymbol::Macro(_)) => Err(emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 guard calls must be expanded before dispatch planning: `{label}`"),
                call.span,
            ),
        )),
        Some(NamespaceSymbol::Module(_)) | Some(NamespaceSymbol::Type(_)) | Some(NamespaceSymbol::Splice(_)) | None => {
            Err(emit_job_diagnostic(
                tel,
                Diagnostic::error(
                    codes::LOWER_UNBOUND,
                    format!("compiler2 guard call `{label}` is unresolved in this namespace"),
                    call.span,
                ),
            ))
        }
    }
}

pub(super) fn resolve_guard_callee_checked(
    world: &mut World,
    namespace: Namespace,
    callee: &CallableName,
    arity: usize,
) -> FunctionId {
    match world.lookup_callee(namespace, callee, arity) {
        Some(NamespaceSymbol::Function(function)) | Some(NamespaceSymbol::Callable(function)) => function,
        Some(NamespaceSymbol::Macro(_)) => {
            panic!("guard analysis should reject macro calls before building dispatch artifacts")
        }
        Some(NamespaceSymbol::Module(_)) | Some(NamespaceSymbol::Type(_)) | Some(NamespaceSymbol::Splice(_)) | None => {
            panic!("guard analysis should reject unresolved helper calls before building dispatch artifacts")
        }
    }
}

fn emit_cycle(
    tel: &impl crate::telemetry::Telemetry,
    world: &World,
    function: FunctionId,
    cycle: &[FunctionId],
) -> FatalError {
    let mut path = cycle
        .iter()
        .map(|function| function_label(world.function_surface(*function)))
        .collect::<Vec<_>>();
    path.push(function_label(world.function_surface(function)));
    emit_job_diagnostic(
        tel,
        Diagnostic::error(
            codes::LOWER_UNSUPPORTED,
            format!("compiler2 guard helper cycle detected: {}", path.join(" -> ")),
            world.function_surface(function).span,
        ),
    )
}

fn emit_guard_dispatch_error(
    tel: &impl crate::telemetry::Telemetry,
    world: &World,
    function: FunctionId,
    span: Span,
    error: SourcePatternError,
) -> FatalError {
    let label = function_label(world.function_surface(function));
    match error {
        SourcePatternError::UnsupportedGuardExpr => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 helper `{label}` is not dispatch-pure and cannot be reified into guard dispatch"),
                span,
            ),
        ),
        SourcePatternError::UndefinedPins(pinned) => emit_undefined_pins(tel, &pinned),
        SourcePatternError::UnknownPinned(name) | SourcePatternError::UnknownGuardVar(name) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNBOUND,
                format!("compiler2 helper `{label}` references unknown guard name `{name}`"),
                span,
            ),
        ),
        SourcePatternError::GuardCallCycle(name, arity) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 guard helper cycle detected through `{name}/{arity}`"),
                span,
            ),
        ),
        SourcePatternError::DispatchMatrix(message) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 helper `{label}` could not be reified: {message}"),
                span,
            ),
        ),
        SourcePatternError::GuardExternClass { symbol, why } => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 guards cannot call extern `{symbol}`: {why}"),
                span,
            ),
        ),
        SourcePatternError::UnknownSubject(_)
        | SourcePatternError::UnresolvedStruct(_)
        | SourcePatternError::UnresolvedType
        | SourcePatternError::RowPatternArity { .. }
        | SourcePatternError::NonMonotonicBodyId { .. } => {
            panic!("compiler2 built an invalid guard dispatch row set: {error:?}")
        }
        SourcePatternError::UnsupportedMapKey => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 helper `{label}` uses an unsupported map key in a guard pattern"),
                span,
            ),
        ),
    }
}

fn emit_entry_guard_error(
    tel: &impl crate::telemetry::Telemetry,
    world: &World,
    function: FunctionId,
    span: Span,
    reason: &str,
) -> FatalError {
    emit_job_diagnostic(
        tel,
        Diagnostic::error(
            codes::LOWER_UNSUPPORTED,
            format!(
                "compiler2 entry guards for `{}` {reason} and cannot be planned",
                function_label(world.function_surface(function))
            ),
            span,
        ),
    )
}

fn emit_entry_dispatch_error(
    tel: &impl crate::telemetry::Telemetry,
    world: &World,
    function: FunctionId,
    span: Span,
    error: PatternDispatchError,
) -> FatalError {
    let label = function_label(world.function_surface(function));
    match error {
        PatternDispatchError::SourcePattern(SourcePatternError::UnsupportedGuardExpr) => {
            emit_entry_guard_error(tel, world, function, span, "are not dispatch-pure")
        }
        PatternDispatchError::SourcePattern(SourcePatternError::UndefinedPins(pinned)) => {
            emit_undefined_pins(tel, &pinned)
        }
        PatternDispatchError::SourcePattern(SourcePatternError::UnknownPinned(name))
        | PatternDispatchError::SourcePattern(SourcePatternError::UnknownGuardVar(name)) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNBOUND,
                format!("compiler2 entry guard for `{label}` references unknown guard name `{name}`"),
                span,
            ),
        ),
        PatternDispatchError::SourcePattern(SourcePatternError::UnsupportedMapKey) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 entry dispatch for `{label}` uses an unsupported map key"),
                span,
            ),
        ),
        PatternDispatchError::SourcePattern(
            SourcePatternError::UnknownSubject(_)
            | SourcePatternError::UnresolvedStruct(_)
            | SourcePatternError::UnresolvedType
            | SourcePatternError::RowPatternArity { .. }
            | SourcePatternError::NonMonotonicBodyId { .. }
            | SourcePatternError::GuardCallCycle(_, _)
            | SourcePatternError::GuardExternClass { .. }
            | SourcePatternError::DispatchMatrix(_),
        ) => panic!("compiler2 built an invalid entry-dispatch row set: {error:?}"),
        PatternDispatchError::MatrixBuild(error) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 could not build entry dispatch for `{label}`: {error:?}"),
                span,
            ),
        ),
        PatternDispatchError::Compile(error) => emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::LOWER_UNSUPPORTED,
                format!("compiler2 could not compile entry dispatch for `{label}`: {error:?}"),
                span,
            ),
        ),
    }
}

/// Every name the patterns reached for that was never bound, each reported at
/// the place that reached for it.
fn emit_undefined_pins(tel: &impl crate::telemetry::Telemetry, pinned: &[PatternPinnedInput]) -> FatalError {
    let mut error = FatalError;
    for pin in pinned {
        error = emit_job_diagnostic(
            tel,
            Diagnostic::error(codes::LOWER_UNBOUND, pin.undefined_message(), pin.span),
        );
    }
    error
}

fn function_label(def: &FunctionSurface) -> String {
    format!("{}/{}", def.name, def.arity())
}

/// What keeps a value a guard computes from having a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum UntypedGuardValue {
    /// A pinned value whose type no scope holds.
    Pin(PinnedValueId),
    /// An extern whose contract is not settled, or declares no result for the
    /// row its arguments make.
    Extern(String),
}

/// The type of the value `expr` computes, in a dispatch whose inputs have the
/// types `roots` and whose enclosing scope holds its pins at `scope_pins`. A
/// helper call answers what its bodies answer, each typed under the helper's
/// own inputs: the types of the expressions handed to it. Helpers call one
/// another without a cycle (`build_guard_dispatch` refuses one), so this
/// recursion ends.
pub(crate) fn guard_expr_ty(
    world: &mut World,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    expr: &PatternGuardExpr<Ty>,
) -> Result<Ty, UntypedGuardValue> {
    Ok(match expr {
        PatternGuardExpr::Const(value) => value.ty(world.types_mut()),
        PatternGuardExpr::Tuple(items) => {
            let items = guard_exprs_tys(world, plan, roots, scope_pins, items)?;
            world.types_mut().tuple(&items)
        }
        PatternGuardExpr::List { items, tail } => {
            let items = guard_exprs_tys(world, plan, roots, scope_pins, items)?;
            let tail = match tail {
                Some(tail) => guard_expr_ty(world, plan, roots, scope_pins, tail)?,
                None => world.types_mut().empty_list(),
            };
            cells_ty(world, &items, tail)
        }
        PatternGuardExpr::Map(entries) => {
            let mut written = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                let literal = match key {
                    PatternGuardExpr::Const(key) => key.as_map_key(),
                    _ => None,
                };
                written.push(WrittenEntry {
                    literal,
                    key: guard_expr_ty(world, plan, roots, scope_pins, key)?,
                    value: guard_expr_ty(world, plan, roots, scope_pins, value)?,
                });
            }
            written_map_ty(world, &written)
        }
        PatternGuardExpr::Subject(subject) => project_subject(world.types_mut(), plan, roots, scope_pins, *subject),
        PatternGuardExpr::Pinned(pin) => {
            pinned_ty(plan, roots, scope_pins, *pin).ok_or(UntypedGuardValue::Pin(*pin))?
        }
        PatternGuardExpr::Unary { .. } | PatternGuardExpr::Binary { .. } => world.types_mut().bool(),
        PatternGuardExpr::Fails => world.types_mut().none(),
        PatternGuardExpr::Extern { extern_fn, args } => {
            guard_extern_ty(world, plan, roots, scope_pins, extern_fn, args)?
        }
        PatternGuardExpr::Dispatch { inputs, dispatch, .. } => {
            let helper_roots = guard_exprs_tys(world, plan, roots, scope_pins, inputs)?;
            let mut answered = world.types_mut().none();
            for body in &dispatch.bodies {
                let body = guard_expr_ty(world, &dispatch.plan, &helper_roots, &[], body)?;
                answered = world.types_mut().union(answered, body);
            }
            answered
        }
    })
}

/// The types of `exprs`, in order.
pub(crate) fn guard_exprs_tys(
    world: &mut World,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    exprs: &[PatternGuardExpr<Ty>],
) -> Result<Vec<Ty>, UntypedGuardValue> {
    exprs
        .iter()
        .map(|expr| guard_expr_ty(world, plan, roots, scope_pins, expr))
        .collect()
}

/// What a guard's call to `extern_fn` on `args` returns: its contract's
/// answer for the row of the arguments' types, as for any call to it. A call
/// that raises answers nothing, and fails the guard.
pub(crate) fn guard_extern_ty(
    world: &mut World,
    plan: &PatternDispatchPlan<Ty>,
    roots: &[Ty],
    scope_pins: &[Option<Ty>],
    extern_fn: &GuardExtern,
    args: &[PatternGuardExpr<Ty>],
) -> Result<Ty, UntypedGuardValue> {
    let arg_tys = guard_exprs_tys(world, plan, roots, scope_pins, args)?;
    let undeclared = || UntypedGuardValue::Extern(extern_fn.symbol.clone());
    if world.function_contract(extern_fn.function).is_none() {
        return Err(undeclared());
    }
    match extern_row(world, extern_fn.function, &arg_tys) {
        ExternRow::NoCall | ExternRow::Raises => Ok(world.types_mut().none()),
        ExternRow::Returns(returned) => Ok(returned),
        ExternRow::Undeclared => Err(undeclared()),
    }
}
