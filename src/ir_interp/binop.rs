use super::*;
use crate::fz_ir::{BinOp, FnId, UnOp};
use fz_runtime::any_value::{
    AnyValue as RuntimeAnyValue, Stored, TRUE_ATOM_ID, ValueKind, closure_arity, closure_captured_count, closure_fn_ptr,
};
use fz_runtime::bits::Bin;
use fz_runtime::ir_runtime::{
    fz_closure_get_capture, fz_op_eq_bb, fz_value_cmp_ref, fz_value_eq_ref, fz_value_eq_widening_ref,
};
use fz_runtime::process::Process;
use std::ptr::null_mut;

pub(super) fn eval_binop(proc: *mut Process, op: BinOp, a: AnyValue, b: AnyValue) -> Result<AnyValue, String> {
    // fz-5xp.18 — ordering asks the same runtime function native asks, the way
    // equality already asks `fz_value_eq_ref`. Two hand-rolled implementations
    // of one question is why the doors disagreed on `2 >= 1.0`.
    macro_rules! float_cmp {
        ($op:tt) => {{
            let ordering = interp_cmp(proc, a, b)?;
            Ok(interp_bool_value(ordering $op 0))
        }};
    }
    match op {
        // `==` widens numerics; `===` does not. Two questions, two ops -- they
        // shared one op until fz-5xp.24, and a guard asked the wrong one.
        BinOp::Eq => Ok(interp_bool_value(interp_operator_eq(proc, a, b)?)),
        BinOp::Neq => Ok(interp_bool_value(!interp_operator_eq(proc, a, b)?)),
        BinOp::Identical => Ok(interp_bool_value(interp_value_eq(proc, a, b)?)),
        BinOp::Lt => float_cmp!(<),
        BinOp::Le => float_cmp!(<=),
        BinOp::Gt => float_cmp!(>),
        BinOp::Ge => float_cmp!(>=),
        BinOp::And => Ok(interp_bool_value(
            boolean_operand(a, "and")? && boolean_operand(b, "and")?,
        )),
        BinOp::Or => Ok(interp_bool_value(
            boolean_operand(a, "or")? || boolean_operand(b, "or")?,
        )),
    }
}

pub(super) fn eval_unop(op: UnOp, a: AnyValue) -> Result<AnyValue, String> {
    match op {
        UnOp::Neg => match a {
            AnyValue::Int(value) => Ok(AnyValue::Int(-value)),
            AnyValue::Float(value) => Ok(AnyValue::Float(-value)),
            _ => Err(format!("`-` on {}", a.render(null_mut()))),
        },
        UnOp::Not => Ok(interp_bool_value(!boolean_operand(a, "not")?)),
    }
}

/// The operands of `and`, `or` and `not` as they reach the IR are booleans:
/// the language-level operators branch on their left operand and halt on a
/// non-boolean before any of these are made. One that arrives anyway is a
/// broken plan, so it is named rather than coerced.
fn boolean_operand(value: AnyValue, operator: &str) -> Result<bool, String> {
    if value.is_atom_id(TRUE_ATOM_ID) {
        Ok(true)
    } else if value.is_false() {
        Ok(false)
    } else {
        Err(format!("`{operator}` on the non-boolean {}", value.render(null_mut())))
    }
}

/// The `==` OPERATOR: numbers compare by value, so `1 == 1.0` is true, and so
/// are `[1] == [1.0]` and `%{a: 1} == %{a: 1.0}`.
///
/// One implementation, shared by the `fz_op_eq`/`fz_op_neq` externs and by
/// `BinOp::Eq` -- which is what a GUARD lowers to. Two numbers are compared as
/// numbers; everything else recurses through the runtime's widening
/// comparator.
pub(super) fn interp_operator_eq(proc: *mut Process, a: AnyValue, b: AnyValue) -> Result<bool, String> {
    Ok(match (a, b) {
        (AnyValue::Int(left), AnyValue::Int(right)) => left == right,
        (AnyValue::Float(left), AnyValue::Float(right)) => left == right,
        (AnyValue::Int(integer), AnyValue::Float(float)) | (AnyValue::Float(float), AnyValue::Int(integer)) => {
            fz_runtime::term::compare_int_float(integer, float).is_eq()
        }
        _ => {
            if let Some((left, right)) = binary_pair(proc, a, b)? {
                return Ok(fz_op_eq_bb(proc, left, right) != 0);
            }
            let [a_word, a_kind] = stored_words(proc, a)?;
            let [b_word, b_kind] = stored_words(proc, b)?;
            fz_value_eq_widening_ref(proc, a_word, a_kind, b_word, b_kind) != 0
        }
    })
}

/// The tagged words of `a` and `b` when both are binaries or bitstrings, which
/// the `fz_op_*_bb` functions compare.
fn binary_pair(proc: *mut Process, a: AnyValue, b: AnyValue) -> Result<Option<(u64, u64)>, String> {
    let binary_word = |value: AnyValue| -> Result<Option<u64>, String> {
        Ok(match value.value(proc)? {
            RuntimeAnyValue::HeapRef(word) if word.tag().is_binary_repr() => Some(word.raw_word()),
            _ => None,
        })
    };
    Ok(binary_word(a)?.zip(binary_word(b)?))
}

/// Compare unboxed numeric lanes without allocating scalar adapters.
pub(super) fn interp_cmp(proc: *mut Process, a: AnyValue, b: AnyValue) -> Result<i64, String> {
    Ok(match (a, b) {
        (AnyValue::Int(left), AnyValue::Int(right)) => left.cmp(&right) as i64,
        (AnyValue::Float(left), AnyValue::Float(right)) => {
            left.partial_cmp(&right)
                .ok_or_else(|| "nonfinite float is not a language value".to_string())? as i64
        }
        (AnyValue::Int(left), AnyValue::Float(right)) => fz_runtime::term::compare_int_float(left, right) as i64,
        (AnyValue::Float(left), AnyValue::Int(right)) => {
            fz_runtime::term::compare_int_float(right, left).reverse() as i64
        }
        _ => {
            if let Some((left, right)) = binary_pair(proc, a, b)? {
                return Ok(unsafe { Bin::of_binary(left).cmp(&Bin::of_binary(right)) } as i64);
            }
            let [a_word, a_kind] = stored_words(proc, a)?;
            let [b_word, b_kind] = stored_words(proc, b)?;
            fz_value_cmp_ref(proc, a_word, a_kind, b_word, b_kind)
        }
    })
}

pub(super) fn interp_value_eq(proc: *mut Process, a: AnyValue, b: AnyValue) -> Result<bool, String> {
    match (a, b) {
        (AnyValue::Null, AnyValue::Null) => Ok(true),
        (AnyValue::Int(a), AnyValue::Int(b)) => Ok(a == b),
        // Structural identity, not `==`: a pinned match, `Enum.member?/2`, `--`
        // and a container element all ask whether two values are the SAME
        // value, and `1` is not `1.0`. The `==` operator widens elsewhere.
        (AnyValue::Int(_), AnyValue::Float(_)) | (AnyValue::Float(_), AnyValue::Int(_)) => Ok(false),
        // Identity, not `==`: `0.0` and `-0.0` are equal numbers but different
        // values, and `===` must say so.
        (AnyValue::Float(a), AnyValue::Float(b)) => Ok(a.to_bits() == b.to_bits()),
        (AnyValue::Atom(a), AnyValue::Atom(b)) => Ok(a == b),
        (AnyValue::EmptyList, AnyValue::EmptyList) => Ok(true),
        (a, b) => {
            if let Some((left, right)) = binary_pair(proc, a, b)? {
                return Ok(fz_op_eq_bb(proc, left, right) != 0);
            }
            let [a_word, a_kind] = stored_words(proc, a)?;
            let [b_word, b_kind] = stored_words(proc, b)?;
            Ok(fz_value_eq_ref(proc, a_word, a_kind, b_word, b_kind) != 0)
        }
    }
}

/// The word a container stores for `value` and its kind: how a runtime entry
/// takes a `stored_value` operand, whatever its kind, without a box.
pub(super) fn stored_words(proc: *mut Process, value: AnyValue) -> Result<[u64; 2], String> {
    let Stored { word, kind } = Stored::of(value.value(proc)?);
    Ok([word, kind])
}

/// Read an interp-side closure value. The interpreter stores the body FnId
/// in the closure code-pointer word; captures are normal env fields.
pub(super) fn unpack_closure(v: RuntimeAnyValue) -> Result<(FnId, Vec<AnyValue>), String> {
    let p = (v.kind() == ValueKind::CLOSURE)
        .then(|| v.heap_addr())
        .flatten()
        .ok_or_else(|| format!("call_closure on non-closure value: {:?}", v))?;
    let fn_id = FnId(unsafe { closure_fn_ptr(p) } as u32);
    let cap_count = unsafe { closure_captured_count(p) };
    let closure_ref = v.ref_word().raw_word();
    let captured: Vec<AnyValue> = (0..cap_count)
        .map(|i| {
            let capture = fz_closure_get_capture(closure_ref, i as u64);
            interp_value_from_stored(capture, "call_closure capture")
        })
        .collect::<Result<_, _>>()?;
    Ok((fn_id, captured))
}

/// How many arguments the callable `v` takes, or `None` for a value that is no
/// function.
pub(super) fn callable_arity(v: AnyValue, proc: *mut Process) -> Result<Option<usize>, String> {
    match v {
        AnyValue::FnRef(_, arity, _) => Ok(Some(usize::from(arity))),
        other => {
            let value = other.value(proc)?;
            let closure = (value.kind() == ValueKind::CLOSURE)
                .then(|| value.heap_addr())
                .flatten();
            Ok(closure.map(|address| usize::from(unsafe { closure_arity(address) })))
        }
    }
}

pub(super) fn unpack_callable(v: AnyValue, proc: *mut Process) -> Result<(FnId, Vec<AnyValue>), String> {
    match v {
        AnyValue::FnRef(fn_id, _, _) => Ok((fn_id, Vec::new())),
        other => unpack_closure(other.value(proc)?),
    }
}
