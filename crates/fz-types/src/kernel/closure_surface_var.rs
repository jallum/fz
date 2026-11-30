//! Deterministic var-id encoding for a closure's surface arrow.

use super::TypeVarId;
use crate::types::ClosureTarget;

/// Deterministic var-id allocation for a closure's surface arrow.
/// Vars in a closure's `(α₀, …, αₙ₋₁) -> β` signature are keyed by `(fn_id,
/// position)`. Arg positions occupy `0..MAX_CLOSURE_ARG_VAR`; ret occupies
/// the dedicated slot at `MAX_CLOSURE_ARG_VAR`.
///
/// Determinism is required for planner fixpoint convergence: re-typing the
/// same MakeClosure during iteration must produce the same Descr. Distinct
/// closure-handles of the same lambda share their vars by construction —
/// they are parametric over the same body.
///
/// The ret slot is dedicated (not just "one past the last arg") so that a
/// closure rendered at multiple apparent arities produces a consistent ret
/// var — e.g., the value-form `&fn14:() -> ret` and the called-form
/// `&fn14:(α₀) -> ret` share the same `ret` id rather than aliasing across
/// arg positions.
const MAX_CLOSURE_ARG_VAR: u32 = 63;
const VAR_STRIDE_PER_FN: u32 = MAX_CLOSURE_ARG_VAR + 1;
pub fn closure_var_id(fn_id: ClosureTarget, position: usize) -> TypeVarId {
    let pos = position as u32;
    assert!(
        pos < VAR_STRIDE_PER_FN,
        "closure_var_id: position {} exceeds stride ({})",
        pos,
        VAR_STRIDE_PER_FN,
    );
    let id = fn_id.0 * VAR_STRIDE_PER_FN + pos;
    // A closure-surface var is a FREE var: it must stay below every tagged
    // range of the id space. The top bit is reserved for structural addresses
    // (`addressed::ADDRESS_TAG`) and the next for recursive binders
    // (`recursive::BINDER_TAG`).
    assert!(
        id < super::recursive::BINDER_TAG,
        "closure-var id collided with the recursive binder tag"
    );
    TypeVarId(id)
}

/// The dedicated return-var slot for a closure's surface arrow.
/// Reserved at position `MAX_CLOSURE_ARG_VAR` so it does not alias arg
/// positions when the same closure is rendered at different apparent
/// arities (value-form vs called-form).
pub(crate) fn closure_ret_var_id(fn_id: ClosureTarget) -> TypeVarId {
    closure_var_id(fn_id, MAX_CLOSURE_ARG_VAR as usize)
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
/// and never uses this `fn_id * 64 + pos` encoding).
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
    let fn_id = ClosureTarget(id.0 / VAR_STRIDE_PER_FN);
    let pos = id.0 % VAR_STRIDE_PER_FN;
    let position = if pos == MAX_CLOSURE_ARG_VAR {
        ClosureSurfacePos::Ret
    } else {
        ClosureSurfacePos::Arg(pos)
    };
    Some((fn_id, position))
}
