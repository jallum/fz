//! Compiler2 function-contract derivation jobs.
//!
//! A contract is the callee-owned declared surface for one function. Semantic
//! call resolution consumes it to refine observed arguments before waking
//! activations or callable-boundary demand.

use crate::fast_hash::{HashMap, HashSet};

use crate::ast::Attribute;
use crate::diag::Diagnostic;
use crate::diag::codes;
use crate::diag::driver::emit_through;
use crate::dispatch_matrix::pattern::LastResort;
use crate::extern_contract::{
    ExternContractError, explicit_extern_wire_hint, extern_semantic_contract, extern_symbol_from_name, ty_to_extern_ty,
    variadic_tail_domain,
};
use crate::function_surface::{ExternRaises, FunctionSurface};
use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
use crate::ground_value::GroundValue;
use crate::types::{Types as _, ValueLane};

use super::super::body::LoweredExtern;
use super::super::code::SourceOwner;
use super::super::contract::FunctionContract;
use super::super::drive::{FactKey, JobEffects, current_uses, emit_job_diagnostic};
use super::super::identity::{FunctionId, FunctionSource};
use super::super::world::World;
use super::body::record_struct_reference;
use crate::literal_term::LiteralTerm;
use fz_engine::FatalError;
use fz_runtime::failure::EXCEPTION_FIELD;

pub(super) fn derive_function_contract(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
) -> Result<JobEffects, FatalError> {
    let Some(_) = world.function_defined_revision(function) else {
        return Ok(world.wait_for_function_definition(function));
    };
    if !world.function_declares_contract(function) {
        return Ok(JobEffects::default());
    }

    let (source, surface) = world.function_definition(function);
    let (source, surface) = (source.clone(), surface.clone());
    let declared_specs = surface
        .attrs
        .iter()
        .filter_map(|attr| match attr {
            Attribute::Spec(spec) => Some(spec.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    let specs = if !declared_specs.is_empty() {
        declared_specs
    } else {
        match extern_semantic_contract(surface.as_ref()) {
            Ok(spec) => vec![spec],
            Err(ExternContractError::NotAnExtern) => Vec::new(),
            Err(refusal @ ExternContractError::WireSpellingInsideType { .. }) => {
                emit_through(tel, &[refusal.diagnostic(&surface.name, surface.name_span)]);
                Vec::new()
            }
        }
    };

    let mut reads = vec![FactKey::FunctionDefined(function)];
    let mut waits = Vec::new();
    for referenced in world.function_type_refs(function).iter().cloned() {
        let fact = FactKey::TypeDefined(referenced);
        if world.has_fact(&fact) {
            reads.push(fact);
        } else {
            waits.push(fact);
        }
    }
    // Same wait, `StructDefined` side: a `%Mod{...}` in this contract needs
    // `Mod`'s precise field order before `resolve_spec_decl` can classify it,
    // exactly as the `TypeDefined` loop above waits on referenced aliases
    // (fz-rh2.17.5.6.10).
    for module in world.function_type_struct_refs(function).iter().copied() {
        let fact = FactKey::StructDefined(module);
        if world.has_fact(&fact) {
            reads.push(fact);
        } else {
            waits.push(fact);
        }
    }
    if let Some(raises) = &surface.extern_raises {
        waits.extend(reference_declared_exception(world, tel, &source, raises, &mut reads)?);
    }
    if !waits.is_empty() {
        return Ok(JobEffects {
            reads: current_uses(reads),
            waits: current_uses(waits),
            ..JobEffects::default()
        });
    }

    // A spec names only types the compiler can read: one it cannot is
    // refused under the name, and the compile stops, since a contract with a
    // spec left out would check less than the source says.
    let mut contract = Vec::with_capacity(specs.len());
    for spec in &specs {
        let resolved = world.resolve_spec_decl(source.namespace, spec).map_err(|error| {
            emit_job_diagnostic(tel, Diagnostic::error(codes::RESOLVE_TYPE_ALIAS, error.msg, error.span))
        })?;
        contract.push(resolved);
    }
    let contract = if surface.variadic {
        let tail = variadic_tail_domain(world.types_mut());
        FunctionContract::from_resolved_variadic(world.types_mut(), contract, tail)
    } else {
        FunctionContract::from_resolved(world.types_mut(), contract)
    };
    let contract = if surface.extern_abi.is_some() {
        let wire = resolve_extern_wire(world, tel, &source, &surface, &contract)?;
        contract.with_extern_wire(wire)
    } else {
        contract
    };
    Ok(publish_contract(world, tel, function, reads, contract))
}

/// The declared calling convention, or a diagnostic.
///
/// Three ways to get it wrong, and every one of them is refused HERE rather
/// than in a door's lowering, because a diagnostic raised in the shared front
/// end is the only kind every door raises identically. Each of these was, at
/// some point, a per-door check that protected fewer doors than it appeared
/// to.
///
/// 1. An unrecognised name must not fall back to C: the conventions disagree
///    about the implicit process argument and about what a `binary`
///    parameter is, so a wrong guess is a crash inside the callee.
///
/// 2. `"fz"` is reserved to the runtime library, because it passes fz's own
///    `*mut Process` and fz's internal value representation. Both belong to
///    the runtime, and a foreign function cannot accept either.
///
/// 3. There is no variadic `"fz"`: a variadic call goes through a
///    fixed-arity C dispatcher with nowhere to put the process.
fn resolve_extern_abi(
    tel: &impl crate::telemetry::Telemetry,
    world: &World,
    owner: SourceOwner,
    surface: &FunctionSurface,
) -> Result<ExternAbi, FatalError> {
    let declared = surface
        .extern_abi
        .as_deref()
        .expect("extern signatures only resolve for extern fns");
    let Some(abi) = ExternAbi::parse(declared) else {
        return Err(extern_abi_error(
            tel,
            surface,
            format!(
                "unknown extern ABI `{}` on `{}`; expected one of {}",
                declared,
                surface.name,
                ExternAbi::ALL
                    .iter()
                    .map(|known| format!("`{known}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    };
    if abi.takes_process() && !world.is_bootstrap(owner) {
        return Err(extern_abi_error(
            tel,
            surface,
            format!(
                "`{}` declares the `fz` ABI, which is reserved for fz's own runtime library; \
                 it passes the running process and fz's internal value representation, \
                 so declare a foreign symbol `extern \"C\"` instead",
                surface.name
            ),
        ));
    }
    if abi.takes_process() && surface.variadic {
        return Err(extern_abi_error(
            tel,
            surface,
            format!(
                "`{}` is variadic and declares the `fz` ABI; every variadic call goes through a \
                 fixed-arity C dispatcher, which has nowhere to put the implicit process argument",
                surface.name
            ),
        ));
    }
    Ok(abi)
}

fn extern_abi_error(tel: &impl crate::telemetry::Telemetry, surface: &FunctionSurface, message: String) -> FatalError {
    emit_job_diagnostic(
        tel,
        Diagnostic::error(codes::LOWER_UNSUPPORTED, message, surface.name_span),
    )
}

/// An extern has no body of its own, so its declared types and bounds come
/// off the contract clause this same job just built, not a second
/// resolution somewhere downstream.
fn resolve_extern_wire(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    source: &FunctionSource,
    surface: &FunctionSurface,
    contract: &FunctionContract,
) -> Result<LoweredExtern, FatalError> {
    // Checked first: it is the cheapest question, and a wrong answer makes
    // every later one moot.
    let abi = resolve_extern_abi(tel, world, source.owner, surface)?;
    // A refused contract (a wire spelling with no register of its own inside
    // a tuple, say) already reported its own diagnostic in the specs loop
    // above, and leaves this contract with no arrow. There is nothing here
    // to lower an extern signature from, so the compile halts on the
    // diagnostic already filed rather than panicking on a witness that was
    // never going to exist.
    let Some(clause) = contract.arrows.first().cloned() else {
        return Err(FatalError);
    };
    let params_ty = world.types().arrow_params(&clause.arrow).to_vec();
    let result_ty = world
        .types()
        .arrow_result(&clause.arrow)
        .expect("a contract clause is an arrow with a result slot");
    let params: Vec<_> = surface
        .extern_param_tokens
        .iter()
        .zip(params_ty.iter())
        .enumerate()
        .map(|(position, (body, ty))| extern_param_wire(world.types_mut(), position, body, ty, &clause.bounds, abi))
        .collect::<Result<_, _>>()
        .map_err(|message| extern_abi_error(tel, surface, format!("`{}`: {message}", surface.name)))?;
    let ret = extern_return_wire(
        world.types_mut(),
        &surface.extern_ret_tokens,
        &result_ty,
        &clause.bounds,
        abi,
    )
    .map_err(|message| extern_abi_error(tel, surface, format!("`{}`: {message}", surface.name)))?;
    let refuse = |message: String| extern_abi_error(tel, surface, format!("`{}`: {message}", surface.name));
    let (ret, raises) = match extern_failure(world, tel, source, surface)? {
        None => (ret, None),
        Some(DeclaredFailure::Fixed(failure)) => (checked_return(ret, abi, failure).map_err(refuse)?, None),
        Some(DeclaredFailure::Worded(exception)) => {
            worded_failure(&ret, abi).map_err(refuse)?;
            (ret, Some(exception))
        }
    };
    let symbol = extern_symbol_from_name(&surface.name);
    Ok(LoweredExtern {
        abi,
        symbol: symbol.to_string(),
        params,
        variadic: surface.variadic,
        ret,
        raises,
        projects: surface.extern_projects,
        borrows: surface.extern_only_borrows(),
    })
}

/// The field of an exception that holds the text `message:` declares.
const MESSAGE_FIELD: &str = "message";

/// A declared failure is the struct literal `%Exception{message: text}`, so
/// the extern refers to the exception's struct as a body that wrote that
/// literal would: from the name `raises:` wrote, with the one field `message`.
/// Answers the fact the contract waits for when the struct is not yet defined.
fn reference_declared_exception(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    source: &FunctionSource,
    raises: &ExternRaises,
    reads: &mut Vec<FactKey>,
) -> Result<HashSet<FactKey>, FatalError> {
    let mut waits = HashSet::default();
    let module = world.resolve_module_name(source.namespace, &raises.exception);
    record_struct_reference(
        world,
        tel,
        source.owner_module,
        source.owner,
        module,
        [MESSAGE_FIELD].into_iter(),
        raises.span,
        reads,
        &mut waits,
    )?;
    Ok(waits)
}

/// What an extern's `raises:` declares.
enum DeclaredFailure {
    /// A `C` extern's failure: the exception carrying the declaration's text,
    /// built by compiled code when the extern's result says it failed.
    Fixed(LastResort),
    /// An `fz` extern's failure: the atom of the exception module the runtime
    /// builds and raises itself.
    Worded(String),
}

/// What the extern's `raises:` declares: a struct of the exception it names,
/// resolved the way a body resolves the same alias.
fn extern_failure(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    source: &FunctionSource,
    surface: &FunctionSurface,
) -> Result<Option<DeclaredFailure>, FatalError> {
    let Some(raises) = surface.extern_raises.as_ref() else {
        return Ok(None);
    };
    let module = world.resolve_module_name(source.namespace, &raises.exception);
    let exception = world.module_alias_atom(source.namespace, &raises.exception);
    let def = world
        .struct_def(module)
        .expect("a contract waits for the struct its declared failure names");
    let marked = LiteralTerm::Ground(GroundValue::Bool(true));
    if def.defaults.get(EXCEPTION_FIELD) != Some(&marked) {
        emit_job_diagnostic(
            tel,
            Diagnostic::error(
                codes::RESOLVE_NOT_AN_EXCEPTION,
                format!("module `{}` is not an exception", raises.exception),
                raises.span,
            ),
        );
        return Err(FatalError);
    }
    Ok(Some(match &raises.message {
        Some(message) => DeclaredFailure::Fixed(LastResort::declared(exception, message, raises.reason.as_deref())),
        None => DeclaredFailure::Worded(exception),
    }))
}

/// The return of an `fz` extern that raises from the runtime. It never
/// returns, so no caller has a result to check: a raising extern that returned
/// would leave its caller to unwind, and only a `none` extern is known to end
/// the caller's path.
fn worded_failure(wire: &ExternReturn, abi: ExternAbi) -> Result<(), String> {
    if abi != ExternAbi::Fz {
        return Err(
            "`raises:` without a `message:` needs the `fz` ABI: only the runtime can word a message".to_string(),
        );
    }
    match wire {
        ExternReturn::Scalar(ExternTy::Never) => Ok(()),
        _ => {
            Err("`raises:` without a `message:` needs the result declared `none`: the extern never returns".to_string())
        }
    }
}

/// The return of an extern that declares `raises:`. A failure travels as the
/// `{value, failed}` pair only a C function returns, and the value is an
/// integer or a float.
pub(super) fn checked_return(wire: ExternReturn, abi: ExternAbi, failure: LastResort) -> Result<ExternReturn, String> {
    if abi != ExternAbi::C {
        return Err(
            "`raises:` needs the `C` ABI: only a C function returns the value-and-flag pair a failure travels in"
                .to_string(),
        );
    }
    match wire {
        ExternReturn::Scalar(lane @ (ExternTy::I64 | ExternTy::F64)) => Ok(ExternReturn::Checked(lane, failure)),
        _ => Err(
            "`raises:` needs the result declared `integer` or `float`, the payloads of the value-and-flag pair a failure travels in"
                .to_string(),
        ),
    }
}

fn extern_wire_ty(
    types: &mut super::super::types::Types,
    body: &crate::ast::TypeExprBody,
    semantic_ty: &super::super::types::Ty,
    constraints: &HashMap<super::super::types::TypeVarId, super::super::types::Ty>,
) -> crate::fz_ir::ExternTy {
    if let Some(hint) = explicit_extern_wire_hint(body) {
        return hint;
    }
    let upper_bound = if constraints.is_empty() {
        *semantic_ty
    } else {
        types.instantiate(semantic_ty, constraints)
    };
    ty_to_extern_ty(types, &upper_bound)
}

/// The wire class of a declared extern type. A one-word reference cannot name
/// an integer, a float or a reference, so a type that admits one while its wire
/// class is that one word (`any`) is refused: the declaration must say
/// `stored_value`, which carries the value's word and kind.
fn number_safe_wire(
    types: &mut super::super::types::Types,
    resolved: &super::super::types::Ty,
    wire: ExternTy,
    place: impl FnOnce() -> String,
) -> Result<ExternTy, String> {
    if wire == ExternTy::Any && types.value_lane(resolved) == ValueLane::Stored {
        return Err(format!(
            "{} is declared `{}`, which admits an integer, a float or a reference, but its wire class is \
             one reference word that cannot carry a number; declare it `stored_value`",
            place(),
            types.display(resolved),
        ));
    }
    Ok(wire)
}

fn extern_param_wire(
    types: &mut super::super::types::Types,
    position: usize,
    body: &crate::ast::TypeExprBody,
    semantic_ty: &super::super::types::Ty,
    constraints: &HashMap<super::super::types::TypeVarId, super::super::types::Ty>,
    abi: crate::fz_ir::ExternAbi,
) -> Result<crate::fz_ir::ExternTy, String> {
    let resolved = if constraints.is_empty() {
        *semantic_ty
    } else {
        types.instantiate(semantic_ty, constraints)
    };
    if abi == crate::fz_ir::ExternAbi::C && types.is_tuple_type(&resolved) {
        return Err("C extern aggregate arguments are unsupported; pass an opaque value reference or define an exact scalar C signature".to_string());
    }
    let wire = extern_wire_ty(types, body, semantic_ty, constraints);
    number_safe_wire(types, &resolved, wire, || format!("parameter {}", position + 1))
}

fn extern_return_wire(
    types: &mut super::super::types::Types,
    body: &crate::ast::TypeExprBody,
    semantic_ty: &super::super::types::Ty,
    constraints: &HashMap<super::super::types::TypeVarId, super::super::types::Ty>,
    abi: crate::fz_ir::ExternAbi,
) -> Result<crate::fz_ir::ExternReturn, String> {
    let resolved = if constraints.is_empty() {
        *semantic_ty
    } else {
        types.instantiate(semantic_ty, constraints)
    };
    if abi == crate::fz_ir::ExternAbi::C && types.is_tuple_type(&resolved) {
        return Err("C extern aggregate results are unsupported; return an opaque value reference or define an exact scalar C signature".to_string());
    }
    let wire = extern_wire_ty(types, body, semantic_ty, constraints);
    let wire = number_safe_wire(types, &resolved, wire, || "the result".to_string())?;
    Ok(crate::fz_ir::ExternReturn::Scalar(wire))
}

fn publish_contract(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    reads: Vec<FactKey>,
    contract: FunctionContract,
) -> JobEffects {
    let changed = super::super::drive::ExecutionContext::new(world, tel).define_function_contract(function, contract);
    JobEffects {
        reads: current_uses(reads),
        outputs: vec![FactKey::FunctionContract(function)],
        changed: changed
            .then_some(FactKey::FunctionContract(function))
            .into_iter()
            .collect(),
        ..JobEffects::default()
    }
}

#[cfg(test)]
#[path = "contract_test.rs"]
mod contract_test;
