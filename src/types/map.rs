//! Open-shape map keys are concrete singleton values.
//!
//! The atom/int projection lives on [`crate::ground_value::GroundValue`] so
//! that `ground_value` stays the crate's single leaf definition of "a ground
//! literal value" and its narrowings; this module re-exports it rather than
//! keeping a second copy.
pub use crate::ground_value::MapKey;

/// Which part of a map an extern's result lists: the list of its keys, of its
/// values, or of its `{key, value}` entries. The set is closed; a library
/// extern declares one with `reads:`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MapReading {
    Keys,
    Values,
    Entries,
}

impl MapReading {
    /// The name a declaration writes after `reads:`.
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "keys" => Self::Keys,
            "values" => Self::Values,
            "entries" => Self::Entries,
            _ => return None,
        })
    }
}
