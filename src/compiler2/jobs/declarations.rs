//! A submitted source's declarations are checked because the source wrote
//! them, not because something reaches them.
//!
//! `CheckDeclarations` reads the indexed surface to find which parts of the
//! source declare something, and waits on the facts the reached path would
//! have asked for: the source's own scope if its top level declares, each
//! declaring module defined, then each function that declares a contract has
//! its contract derived and each `@type` has its type defined, and each
//! `@callback`, which belongs to no function, has the types it names defined
//! and is then resolved as a `@spec` is. Those jobs carry every diagnostic but
//! the callbacks'; this one only asks, and resolves those. A source or module that declares
//! nothing is never scoped or defined for it, and it never asks for a lowered
//! body, so a function nothing calls stays cold past its contract.

use super::super::code::SourceOwner;
use super::super::drive::{FactKey, JobEffects, current_uses, refuse_when_settled};
use super::super::type_expr::TypeExprError;
use super::super::world::World;
use fz_engine::FatalError;

/// Which parts of a source declare something is known once it is indexed.
pub(super) fn check_declarations_gates(world: &World, owner: SourceOwner) -> Vec<FactKey> {
    let indexed = FactKey::CodeIndexed(owner);
    if world.has_fact(&indexed) {
        Vec::new()
    } else {
        vec![indexed]
    }
}

pub(super) fn check_declarations(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    owner: SourceOwner,
) -> Result<JobEffects, FatalError> {
    if let Some(gate) = check_declarations_gates(world, owner).into_iter().next() {
        return Ok(JobEffects::wait_on_current(gate));
    }
    let mut asked = vec![FactKey::CodeIndexed(owner)];
    if world.code_writes_declarations(owner) {
        asked.push(FactKey::CodeScoped(owner));
    }
    asked.extend(defined_modules(world, owner));
    if let Some(waits) = missing(world, &asked) {
        return Ok(waits);
    }
    asked.extend(written_functions(world, owner));
    asked.extend(declarations(world, owner));
    if let Some(waits) = missing(world, &asked) {
        return Ok(waits);
    }
    if let Err(error) = check_callbacks(world, owner) {
        return refuse_when_settled(world, tel, asked, error.diagnostic());
    }
    Ok(JobEffects {
        reads: current_uses(asked),
        outputs: vec![FactKey::DeclarationsChecked(owner)],
        ..JobEffects::default()
    })
}

/// Every submitted source's own check, for the first answer. Once an answer
/// stands, a new source takes it back, and only a run can do that.
pub(super) fn check_submissions_gates(world: &World) -> Vec<FactKey> {
    if world.has_fact(&FactKey::SubmissionsChecked) {
        return Vec::new();
    }
    submission_checks(world)
        .filter(|check| !world.has_fact(check))
        .collect()
}

/// Every submitted source's declarations are checked. A program stands on this
/// besides its own code: a declaration that cannot be checked is a fault in the
/// source even when nothing the program runs depends on it.
pub(super) fn check_submissions(world: &World) -> JobEffects {
    let asked = submission_checks(world).collect::<Vec<_>>();
    missing(world, &asked).unwrap_or_else(|| JobEffects {
        reads: current_uses(asked),
        outputs: vec![FactKey::SubmissionsChecked],
        ..JobEffects::default()
    })
}

fn submission_checks(world: &World) -> impl Iterator<Item = FactKey> {
    world.submissions().map(FactKey::DeclarationsChecked)
}

/// Every module the source writes that declares something, defined: a
/// module's own functions and types are noted only as it is defined. A module
/// that declares nothing stays cold.
fn defined_modules(world: &World, owner: SourceOwner) -> Vec<FactKey> {
    world
        .source_declarations(owner)
        .map(|declared| {
            declared
                .modules
                .iter()
                .filter(|module| world.module_writes_declarations(**module))
                .map(|module| FactKey::ModuleDefined(*module))
                .collect()
        })
        .unwrap_or_default()
}

/// What says whether each function the source writes declares a contract
/// (`World::function_declares_contract`): its definition once it has one, its
/// text until then. An edit to either asks the question again.
fn written_functions(world: &World, owner: SourceOwner) -> impl Iterator<Item = FactKey> {
    world
        .source_declarations(owner)
        .into_iter()
        .flat_map(|declared| declared.functions.iter())
        .map(|function| {
            let defined = FactKey::FunctionDefined(*function);
            if world.has_fact(&defined) {
                defined
            } else {
                FactKey::FunctionSource(*function)
            }
        })
}

/// The contract of every function that declares one, the definition of
/// every `@type`, and the types and structs every `@callback` names, each
/// asked once however many declarations name it. A protocol's callbacks are
/// never defined themselves; their signatures are read through the protocol.
fn declarations(world: &World, owner: SourceOwner) -> Vec<FactKey> {
    let Some(declared) = world.source_declarations(owner) else {
        return Vec::new();
    };
    let contracts = declared
        .functions
        .iter()
        .filter(|function| {
            world.function_source_declares_contract(**function) && world.protocol_callback(**function).is_none()
        })
        .map(|function| FactKey::FunctionContract(*function));
    let types = declared.types.iter().map(|name| FactKey::TypeDefined(name.clone()));
    let callback_types = world
        .declared_callbacks(owner)
        .flat_map(|callback| callback.types.iter().map(|name| FactKey::TypeDefined(name.clone())));
    let callback_structs = world
        .declared_callbacks(owner)
        .flat_map(|callback| callback.structs.iter().map(|module| FactKey::StructDefined(*module)));
    let mut asked = Vec::new();
    for fact in contracts.chain(types).chain(callback_types).chain(callback_structs) {
        if !asked.contains(&fact) {
            asked.push(fact);
        }
    }
    asked
}

/// Each `@callback` names only types the compiler can read, as a `@spec`
/// does: one it cannot is refused under the name, and the compile stops.
fn check_callbacks(world: &mut World, owner: SourceOwner) -> Result<(), TypeExprError> {
    let callbacks = world.declared_callbacks(owner).cloned().collect::<Vec<_>>();
    for callback in &callbacks {
        world.resolve_spec_decl(callback.namespace, &callback.spec)?;
    }
    Ok(())
}

/// The waits for whichever of `facts` are not yet present, if any are not.
/// Those that are present are read: what is asked depends on them.
fn missing(world: &World, facts: &[FactKey]) -> Option<JobEffects> {
    let (reads, waits): (Vec<FactKey>, Vec<FactKey>) = facts.iter().cloned().partition(|fact| world.has_fact(fact));
    (!waits.is_empty()).then(|| JobEffects {
        reads: current_uses(reads),
        waits: current_uses(waits),
        ..JobEffects::default()
    })
}

#[cfg(test)]
#[path = "declarations_test.rs"]
mod declarations_test;
