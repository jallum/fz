//! Deterministic var-id encoding for a closure's surface arrow.

use super::TypeVarId;
use crate::types::ClosureTarget;

/// Arguments use the source target and parameter position. Return markers
/// have their own tag and use only the source target, so value and called
/// forms of a literal share a result regardless of apparent arity.
const VAR_STRIDE_PER_FN: u32 = 64;
const RETURN_TAG: u32 = 0x2000_0000;
const VARIABLE_TAGS: u32 = RETURN_TAG | super::recursive::BINDER_TAG | super::addressed::ADDRESS_TAG;

pub fn closure_var_id(fn_id: ClosureTarget, position: usize) -> TypeVarId {
    let pos = position as u32;
    assert!(
        pos < VAR_STRIDE_PER_FN,
        "closure_var_id: position {} exceeds stride ({})",
        pos,
        VAR_STRIDE_PER_FN,
    );
    assert!(
        fn_id.0 < RETURN_TAG / VAR_STRIDE_PER_FN,
        "closure argument collided with a variable tag"
    );
    TypeVarId(fn_id.0 * VAR_STRIDE_PER_FN + pos)
}

/// A literal's provisional result is owned by the source target. Its tag
/// distinguishes it from an ordinary variable occupying a result position.
pub(crate) fn closure_ret_var_id(fn_id: ClosureTarget) -> TypeVarId {
    assert!(fn_id.0 < RETURN_TAG, "closure target exceeds the return variable range");
    TypeVarId(RETURN_TAG | fn_id.0)
}

pub(super) fn closure_return_owner(id: TypeVarId) -> Option<ClosureTarget> {
    ((id.0 & VARIABLE_TAGS) == RETURN_TAG).then_some(ClosureTarget(id.0 & !RETURN_TAG))
}

/// The structural position a closure-surface var addresses within its owner's
/// arrow: an argument slot, or the dedicated return slot.
#[cfg(any(test, feature = "test-support"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureSurfacePos {
    Arg(u32),
    Ret,
}

/// Decode a source-owned return or a possible legacy argument. Ordinary free
/// variables share the argument range, so callers check the target's arity.
#[cfg(any(test, feature = "test-support"))]
pub fn decode_closure_surface_var(id: TypeVarId) -> Option<(ClosureTarget, ClosureSurfacePos)> {
    if let Some(owner) = closure_return_owner(id) {
        return Some((owner, ClosureSurfacePos::Ret));
    }
    if id.0 & VARIABLE_TAGS != 0 {
        return None;
    }
    let fn_id = ClosureTarget(id.0 / VAR_STRIDE_PER_FN);
    let pos = id.0 % VAR_STRIDE_PER_FN;
    Some((fn_id, ClosureSurfacePos::Arg(pos)))
}
