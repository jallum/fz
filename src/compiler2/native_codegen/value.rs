//! Codegen value representations and coercion helpers.

use super::*;
use crate::fast_hash::HashMap;
use crate::fz_ir::{BlockId, Var};
use crate::types::Types;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use fz_runtime::any_value::{AnyValue, AnyValueRef, AnyValueRefPacking, FALSE_ATOM_ID, TRUE_ATOM_ID, ValueKind};

/// Output of `lower_prim`. Generic values leave primitives as high-bit
/// `AnyValueRef` words; typed fast paths can stay raw when the typer proves
/// the lane is narrower than `any`.
pub(crate) enum LowerOut {
    ValueRef(ir::Value),
    ValueRefWord(ir::Value),
    Strict(CodegenValue),
    StrictConst(AnyValue),
    RawF64(ir::Value),
    RawI64(ir::Value),
    /// Unit-return extern whose dest var is dead — no CLIF value emitted.
    DeadUnit,
    /// Raw i1 from a boolean prim whose var is in `VarUses::branch_only`; tagged form is
    /// never materialised unless tagged_get is called, which emits bool_to_fz lazily
    /// at the use site.
    Condition(ir::Value),
}

impl LowerOut {
    pub(crate) fn value(&self) -> ir::Value {
        match self {
            LowerOut::ValueRef(v)
            | LowerOut::ValueRefWord(v)
            | LowerOut::RawF64(v)
            | LowerOut::RawI64(v)
            | LowerOut::Condition(v) => *v,
            LowerOut::Strict(v) => v.value(),
            LowerOut::StrictConst(_) | LowerOut::DeadUnit => {
                panic!("literal-only LowerOut has no ir::Value")
            }
        }
    }
    pub(crate) fn is_raw_f64(&self) -> bool {
        matches!(self, LowerOut::RawF64(_))
    }
    pub(crate) fn is_raw_i64(&self) -> bool {
        matches!(self, LowerOut::RawI64(_))
    }
    pub(crate) fn is_condition(&self) -> bool {
        matches!(self, LowerOut::Condition(_))
    }
}

pub(crate) fn strict_const_value(b: &mut FunctionBuilder<'_>, value: AnyValue) -> CodegenValue {
    CodegenValue::known(b.ins().iconst(types::I64, value.raw() as i64), value.kind())
}

#[derive(Clone, Copy)]
pub(crate) enum ClosureCapture {
    RefWord(ir::Value),
    RawInt(ir::Value),
    RawF64(ir::Value),
    RawAtom(ir::Value),
    Destination(ir::Value),
    /// A word and the kind it is read as, held as the slot's raw word and
    /// kind byte.
    Stored {
        word: ir::Value,
        kind: ir::Value,
    },
}

pub(crate) fn closure_capture_for_var<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    var_env: &HashMap<u32, CodegenValue>,
    v: u32,
) -> ClosureCapture {
    match *var_env.get(&v).expect("unbound closure capture var") {
        CodegenValue::RawInt(value) => {
            let raw = if let Some(&n) = body.cache.raw_int_consts.get(&v) {
                cached_iconst(body.b, body.cache, n)
            } else {
                value
            };
            ClosureCapture::RawInt(raw)
        }
        CodegenValue::RawF64(value) => ClosureCapture::RawF64(value),
        CodegenValue::RawAtom(value) => ClosureCapture::RawAtom(value),
        CodegenValue::Stored { word, kind } => ClosureCapture::Stored { word, kind },
        CodegenValue::Known { payload, kind } if kind == ValueKind::INT => ClosureCapture::RawInt(payload),
        CodegenValue::Known { payload, kind } if kind == ValueKind::FLOAT => {
            let raw = body.b.ins().bitcast(types::F64, MemFlagsData::new(), payload);
            ClosureCapture::RawF64(raw)
        }
        CodegenValue::Known { payload, kind } if kind == ValueKind::ATOM => ClosureCapture::RawAtom(payload),
        _ => {
            let value_ref = body.tagged_var(var_env, v);
            ClosureCapture::RefWord(value_ref)
        }
    }
}

pub(crate) fn closure_capture_for_var_as<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    var_env: &HashMap<u32, CodegenValue>,
    v: u32,
    repr: ArgRepr,
) -> ClosureCapture {
    let binding = *var_env.get(&v).expect("unbound closure capture var");
    match repr {
        ArgRepr::RawInt => ClosureCapture::RawInt(body.coerce_binding_to(binding, repr)),
        ArgRepr::RawF64 => ClosureCapture::RawF64(body.coerce_binding_to(binding, repr)),
        ArgRepr::RawAtom => ClosureCapture::RawAtom(body.coerce_binding_to(binding, repr)),
        ArgRepr::Destination => ClosureCapture::Destination(body.coerce_binding_to(binding, ArgRepr::RawInt)),
        ArgRepr::ValueRef => ClosureCapture::RefWord(body.tagged_var(var_env, v)),
        ArgRepr::Stored => {
            let [word, kind] = stored_parts(body, binding);
            ClosureCapture::Stored { word, kind }
        }
        ArgRepr::Condition => unreachable!("closure captures are never condition-only"),
    }
}

pub(crate) fn emit_empty_list_value_ref_word(b: &mut FunctionBuilder<'_>, cache: &mut CodegenCache) -> ir::Value {
    let word = AnyValueRef::empty_list().raw_word();
    cached_iconst(b, cache, word as i64)
}

pub(crate) fn strict_bool(b: &mut FunctionBuilder<'_>, value: ir::Value) -> CodegenValue {
    let true_raw = b.ins().iconst(types::I64, TRUE_ATOM_ID as i64);
    let false_raw = b.ins().iconst(types::I64, FALSE_ATOM_ID as i64);
    CodegenValue::known(b.ins().select(value, true_raw, false_raw), ValueKind::ATOM)
}

/// The boolean `condition` as the binding a consumer reads: the raw condition
/// when every use of the variable is a branch on it, the atom boolean
/// otherwise.
pub(crate) fn condition_value(b: &mut FunctionBuilder<'_>, condition: ir::Value, branch_only: bool) -> CodegenValue {
    if branch_only {
        CodegenValue::Condition(condition)
    } else {
        strict_bool(b, condition)
    }
}

pub(crate) fn binding_for_var(var_env: &HashMap<u32, CodegenValue>, v: u32) -> CodegenValue {
    *var_env.get(&v).expect("unbound var")
}

pub(crate) fn expected_runtime_value_kind<T: Types<Ty = Ty>>(
    t: &mut T,
    value_types: &HashMap<Var, Ty>,
    v: Var,
) -> Option<ValueKind> {
    if ty_is_int(t, value_types, v) {
        Some(ValueKind::INT)
    } else if ty_is_float(t, value_types, v) {
        Some(ValueKind::FLOAT)
    } else if ty_is_atom(t, value_types, v) {
        Some(ValueKind::ATOM)
    } else if ty_is_list(t, value_types, v)
        || ty_is_empty_list(t, value_types, v)
        || ty_is_non_empty_list(t, value_types, v)
    {
        Some(ValueKind::LIST)
    } else if ty_is_map(t, value_types, v) {
        Some(ValueKind::MAP)
    } else if ty_is_tuple(t, value_types, v) {
        Some(ValueKind::STRUCT)
    } else {
        None
    }
}

/// The ref word a stored pair spells when its kind is a heap kind: the kind
/// over the word. A scalar kind spells no ref; only a branch on the kind may
/// read the result.
pub(crate) fn heap_ref_of_stored(b: &mut FunctionBuilder<'_>, word: ir::Value, kind: ir::Value) -> ir::Value {
    let kind_bits = b
        .ins()
        .ishl_imm_u(kind, i64::from(AnyValueRefPacking::current().tag_shift()));
    b.ins().bor(kind_bits, word)
}

pub(crate) fn known_list_ref_for_var(
    var_env: &HashMap<u32, CodegenValue>,
    b: &mut FunctionBuilder<'_>,
    cache: &mut CodegenCache,
    block_id: BlockId,
    v: u32,
) -> ir::Value {
    let key = (block_id, v);
    if let Some(&list_ref) = cache.known_list_refs.get(&key) {
        return list_ref;
    }
    if let Some(CodegenValue::AnyRef(value)) = var_env.get(&v).copied() {
        cache.known_list_refs.insert(key, value);
        return value;
    }
    if let Some(CodegenValue::Stored { word, kind }) = var_env.get(&v).copied() {
        // The value is known to be a list, so its stored word is the list's
        // payload and its kind names the list: the kind over the word is the ref.
        let list_ref = heap_ref_of_stored(b, word, kind);
        cache.known_list_refs.insert(key, list_ref);
        return list_ref;
    }
    let Some(CodegenValue::Known {
        kind: ValueKind::LIST, ..
    }) = var_env.get(&v).copied()
    else {
        panic!("known_list_ref_for_var requires a list ref");
    };
    let list_ref = emit_empty_list_value_ref_word(b, cache);
    cache.known_list_refs.insert(key, list_ref);
    list_ref
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum CodegenValue {
    AnyRef(ir::Value),
    /// A value whose kind the compiler knows: the word a container stores for
    /// it, and the kind as a constant.
    Known {
        payload: ir::Value,
        kind: ValueKind,
    },
    /// A value whose kind is read when it runs: the word a container stores
    /// for it, and its kind as an `I64`. It is `Known` with the kind in a
    /// register.
    Stored {
        word: ir::Value,
        kind: ir::Value,
    },
    RawInt(ir::Value),
    RawF64(ir::Value),
    RawAtom(ir::Value),
    Condition(ir::Value),
}

impl CodegenValue {
    /// The binding the leading words of `values` spell in `repr`.
    pub(crate) fn from_abi_values(values: &[ir::Value], repr: ArgRepr) -> Self {
        match repr {
            ArgRepr::ValueRef => Self::AnyRef(values[0]),
            ArgRepr::RawInt => Self::RawInt(values[0]),
            ArgRepr::RawF64 => Self::RawF64(values[0]),
            ArgRepr::RawAtom => Self::RawAtom(values[0]),
            ArgRepr::Destination => Self::RawInt(values[0]),
            ArgRepr::Stored => Self::Stored {
                word: values[0],
                kind: values[1],
            },
            ArgRepr::Condition => Self::Condition(values[0]),
        }
    }

    pub(crate) fn known(payload: ir::Value, kind: ValueKind) -> Self {
        Self::Known { payload, kind }
    }

    pub(crate) fn any_ref(value: ir::Value) -> Self {
        Self::AnyRef(value)
    }

    pub(crate) fn value(self) -> ir::Value {
        match self {
            Self::AnyRef(value)
            | Self::RawInt(value)
            | Self::RawF64(value)
            | Self::RawAtom(value)
            | Self::Condition(value)
            | Self::Known { payload: value, .. } => value,
            Self::Stored { .. } => panic!("a stored value is two words, not one"),
        }
    }

    pub(crate) fn repr(self) -> ArgRepr {
        match self {
            Self::AnyRef(_) | Self::Known { .. } => ArgRepr::ValueRef,
            Self::RawInt(_) => ArgRepr::RawInt,
            Self::RawF64(_) => ArgRepr::RawF64,
            Self::RawAtom(_) => ArgRepr::RawAtom,
            Self::Stored { .. } => ArgRepr::Stored,
            Self::Condition(_) => ArgRepr::Condition,
        }
    }
}

pub(crate) fn known_kind_ref_tag(b: &mut FunctionBuilder<'_>, _payload: ir::Value, kind: ValueKind) -> ir::Value {
    b.ins().iconst(types::I8, kind.tag() as i64)
}

/// The tagged ref to the program's one static closure for callable boundary
/// `spec_id`.
pub(crate) fn static_closure_ref<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    env: &CodegenEnv<'_>,
    spec_id: u32,
) -> Result<ir::Value, CodegenError> {
    let data_id = *env
        .static_closure_data_ids
        .get(&spec_id)
        .ok_or_else(|| CodegenError::new(format!("no static closure object for callable boundary {spec_id}")))?;
    Ok(body.static_object_ref(data_id, ValueKind::CLOSURE))
}
