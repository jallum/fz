//! The interned set-theoretic type universe used by the Fz compiler.
//!
//! Each [`Types`] owns the [`Ty`] handles it mints. Handle equality is useful
//! within that universe. [`TyCanon`] renders structural identities for
//! comparison across universes, given stable names for callable targets.
//!
//! Callers supply resolved identities and structural [`DispatchDemand`].
//! The universe answers questions about those types, including which arrow
//! identifies a specialization and which runtime predicate a type describes.

mod demand;
mod fast_hash;
pub mod finite_set;
pub mod ground_value;
mod kernel;
pub mod predicate;
pub mod types;

pub use demand::DispatchDemand;
pub use kernel::{
    AnswerCounts, ArrowMatch, ClashDecline, ClashFold, ClashKind, DominanceRefusal, HandleAnswerTally, KeyAt,
    KeyDemand, LaneUnion, LaneVariant, MapDomain, MapKeyKinds, MapLiteralKey, MapReach, MapTypeEntry, MapTypeKey,
    ProtocolDomainObligation, RecursiveEquations, Ty, TyCanon, Types,
};
pub use types::{
    BuiltinOpaque, CallableClause, CallableValueKind, ClosureLitInfo, ClosureTarget, MapKey, MapReading, Sigma,
    TypeVarId,
};

#[cfg(any(test, feature = "test-support"))]
pub use kernel::{ClosureSurfacePos, ComparisonCacheStats, InterningWorkStats, decode_closure_surface_var};

#[cfg(test)]
#[path = "../tests/support/allocation_probe.rs"]
mod allocation_probe;
