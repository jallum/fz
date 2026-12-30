//! Deterministic var-id encoding for a closure's surface arrow.

use super::TypeVarId;
use crate::types::ClosureTarget;

/// The most arguments a function takes. The BEAM's limit, which Elixir states
/// for every `def`, `fn` and capture; the compiler refuses a longer one where
/// it is written.
pub const MAX_ARITY: usize = 255;

/// Deterministic var-id allocation for a closure's surface arrow.
/// Vars in a closure's `(α₀, …, αₙ₋₁) -> β` signature are keyed by `(fn_id,
/// slot)`. Each function owns `SLOTS_PER_FN` ids: one per argument a function
/// can take, then its return.
///
/// Determinism is required for planner fixpoint convergence: re-typing the
/// same MakeClosure during iteration must produce the same Descr. Distinct
/// closure-handles of the same lambda share their vars by construction —
/// they are parametric over the same body.
///
/// The ret slot is fixed rather than "one past the last arg" so that a
/// closure rendered at multiple apparent arities produces a consistent ret
/// var — e.g., the value-form `&fn14:() -> ret` and the called-form
/// `&fn14:(α₀) -> ret` share the same `ret` id rather than aliasing across
/// arg positions.
const RET_SLOT: u32 = MAX_ARITY as u32;
const SLOTS_PER_FN: u32 = RET_SLOT + 1;

/// A closure-surface var is a FREE var: it stays below every tagged range of
/// the id space. The top bit is reserved for structural addresses
/// (`addressed::ADDRESS_TAG`) and the next for recursive binders
/// (`recursive::BINDER_TAG`), so this many functions can own surface vars.
const SURFACE_OWNERS: u32 = super::recursive::BINDER_TAG / SLOTS_PER_FN;

pub fn closure_var_id(fn_id: ClosureTarget, position: usize) -> TypeVarId {
    assert!(
        position < MAX_ARITY,
        "closure_var_id: argument {position} is past the {MAX_ARITY} a function takes; \
         the compiler refuses such a function where it is written"
    );
    slot_id(fn_id, position as u32)
}

/// The dedicated return-var slot for a closure's surface arrow, past every
/// argument slot, so no arity aliases it.
pub(crate) fn closure_ret_var_id(fn_id: ClosureTarget) -> TypeVarId {
    slot_id(fn_id, RET_SLOT)
}

fn slot_id(fn_id: ClosureTarget, slot: u32) -> TypeVarId {
    assert!(
        fn_id.0 < SURFACE_OWNERS,
        "closure_var_id: function {} is past the {SURFACE_OWNERS} functions whose surface vars fit below the binder tag",
        fn_id.0
    );
    TypeVarId(fn_id.0 * SLOTS_PER_FN + slot)
}

/// The structural position a closure-surface var addresses within its owner's
/// arrow: an argument slot, or the dedicated return slot.
#[cfg(any(test, feature = "test-support"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureSurfacePos {
    Arg(u32),
    Ret,
}

/// Invert [`closure_var_id`]/[`closure_ret_var_id`]: recover the owning `ClosureTarget`
/// and structural position packed into a free var id. Returns `None` for a
/// structural address (its tag is set, so it is not a closure-surface free var
/// and never uses this `fn_id * SLOTS_PER_FN + slot` encoding).
///
/// This is the decode half of the closure-var encoding, kept beside the encode
/// half so the stride is defined in exactly one place. It does not by itself
/// prove the id *is* a closure-surface var — a resolver encounter var or
/// typedef param also lives in the untagged space — so callers gate the result
/// against the owner's real arity before trusting the decode.
#[cfg(any(test, feature = "test-support"))]
pub fn decode_closure_surface_var(id: TypeVarId) -> Option<(ClosureTarget, ClosureSurfacePos)> {
    if id.0 & super::addressed::ADDRESS_TAG != 0 {
        return None;
    }
    let fn_id = ClosureTarget(id.0 / SLOTS_PER_FN);
    let pos = id.0 % SLOTS_PER_FN;
    let position = if pos == RET_SLOT {
        ClosureSurfacePos::Ret
    } else {
        ClosureSurfacePos::Arg(pos)
    };
    Some((fn_id, position))
}

#[cfg(test)]
#[path = "closure_surface_var_test.rs"]
mod closure_surface_var_test;
