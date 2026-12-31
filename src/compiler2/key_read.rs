//! How a read of one literal key is answered from what the types know of the
//! base.
//!
//! Every site that reads one literal key of a map asks [`key_read`]: a field
//! read `s.k`, an index read `s[:k]`, `Map.get` and `Map.fetch!` (whose key is
//! pinned to a literal), a map pattern and a struct pattern. A base that is
//! exactly one struct answers a field from the slot the schema gives it and its
//! `__struct__` from the module; a layout the slot does not hold finds the key
//! at run time. A base that is a map naming no module is scanned for the key
//! where the read stands. Every other base finds the key at run time.
//!
//! A key the schema lacks is *not* answered as absent: a struct is known here
//! by the module it names, and a map naming the module may have grown the key.

use fz_runtime::module_name::{ModuleName, STRUCT_MODULE_FIELD};

use super::identity::ModuleId;
use super::types::Ty;
use super::world::World;

/// What the types say a read of one literal key is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum KeyRead {
    /// The base is one struct and the key is `__struct__`: the module's atom.
    Module(ModuleName),
    /// The base is one struct and the key is its field in `slot`.
    Slot {
        module: ModuleName,
        slot: u32,
        field: String,
    },
    /// The base is a map that names no module and the key is an atom other than
    /// `__struct__`: the key is scanned for where the read stands. Whether the
    /// map holds it is not known.
    Scan,
    /// The key is found by name at run time.
    Runtime,
}

/// The one struct `base` is, when its type admits exactly one and that module
/// declares a struct.
pub(crate) fn known_struct(world: &World, base: &Ty) -> Option<ModuleId> {
    let name = world.types().sole_struct(base)?;
    let module = world.module_named(&name)?;
    world.struct_def(module).map(|_| module)
}

/// How a read of the atom key `key` of a `base` is answered.
pub(crate) fn key_read(world: &World, base: &Ty, key: &str) -> KeyRead {
    let Some(module) = known_struct(world, base) else {
        let types = world.types();
        let plain = types.plain_map();
        return if key != STRUCT_MODULE_FIELD && types.is_subtype(base, &plain) {
            KeyRead::Scan
        } else {
            KeyRead::Runtime
        };
    };
    let name = world
        .module_name(module)
        .unwrap_or_else(|| panic!("struct module {} should have a name", module.as_u32()))
        .clone();
    if key == STRUCT_MODULE_FIELD {
        return KeyRead::Module(name);
    }
    match world
        .struct_def_fields(module)
        .and_then(|fields| fields.iter().position(|field| field == key))
    {
        Some(slot) => KeyRead::Slot {
            module: name,
            slot: slot as u32,
            field: key.to_string(),
        },
        None => KeyRead::Runtime,
    }
}

#[cfg(test)]
#[path = "key_read_test.rs"]
mod key_read_test;
