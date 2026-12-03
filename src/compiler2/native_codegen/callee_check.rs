//! What a call through a value tests before it jumps to the value's code.
//!
//! A call whose callee is not named at compile time reads the code address
//! out of the value it is handed. What the call tests first is decided once,
//! from the callee's type, as a `CalleeCheck`, and this module emits exactly
//! that: nothing for a callee proven to be a closure of the call's arity, the
//! arity for a function of unproven arity, the kind and then the arity for any
//! other value. A failed test raises `{:badfun, value}` for a value that is no
//! function and `{:badarity, {function, args}}` for a function of another
//! arity, both through `fz_raise_bad_call`, and what follows is what follows
//! any raise.
//!
//! How the callee is held may know more than the type: a value held as a
//! closure reference needs no kind test whatever the check says. It may never
//! know less: a callee held as a number, an atom or any other kind that is no
//! closure, under a check that does not expect a non-function, contradicts the
//! type and is a compiler error rather than a raise.

use super::recipe::constant_of;
use super::*;
use crate::fast_hash::HashMap;
use crate::fz_ir::{CalleeCheck, Var};
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, condcodes::IntCC, types};
use cranelift_module::Module;
use fz_runtime::any_value::{CLOSURE_LAYOUT_ARITY_SHIFT, Stored, ValueKind};
use fz_runtime::failure::fz_raise_bad_call;
use std::mem::{align_of, offset_of, size_of};

/// A callee that has passed its tests: the reference to hand the callee as its
/// own closure and the address of its code.
pub(super) struct CheckedCallee {
    pub reference: ir::Value,
    pub code: ir::Value,
}

/// The callee `closure` names, tested as `check` says for being a function of
/// `args.len()` parameters, or `None` when the callee is held as a value that
/// is no function and the block has already ended in the raise.
pub(super) fn checked_callee<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    var_env: &HashMap<u32, CodegenValue>,
    closure: &Var,
    args: &[Var],
    check: CalleeCheck,
) -> Result<Option<CheckedCallee>, CodegenError> {
    let callee = binding_for_var(var_env, closure.0);
    let Some(held) = Held::of(body, callee) else {
        if check != CalleeCheck::KindAndArity {
            return Err(CodegenError::new(format!(
                "a call checked as {check:?} holds its callee as a value that is no function"
            )));
        }
        raise_bad_call(body, var_env, callee, args);
        return Ok(None);
    };
    let reference = held.reference(body);
    if check == CalleeCheck::Proven {
        let address = access_pointer(body.b, reference);
        let code = body.closure_code_at(address);
        return Ok(Some(CheckedCallee { reference, code }));
    }
    let refused = body.b.create_block();
    body.b.set_cold_block(refused);
    if check == CalleeCheck::KindAndArity {
        held.branch_unless_closure(body, reference, refused);
    }
    let (address, passed) = branch_unless_arity(body, reference, args.len(), refused);

    body.b.switch_to_block(refused);
    body.b.seal_block(refused);
    raise_bad_call(body, var_env, callee, args);
    body.b.switch_to_block(passed);
    body.b.seal_block(passed);
    let code = body.closure_code_at(address);
    Ok(Some(CheckedCallee { reference, code }))
}

/// How the callee is held, which says what is known of its kind.
enum Held {
    /// A reference the holder knows is a closure's.
    Closure(ir::Value),
    /// A reference of any kind.
    Reference(ir::Value),
    /// A stored word and the kind that travels with it.
    Stored { word: ir::Value, kind: ir::Value },
}

impl Held {
    /// How a callee is held, or `None` when the way it is held says it is no
    /// function.
    fn of<M: Module>(body: &mut CodegenFn<'_, '_, M>, callee: CodegenValue) -> Option<Self> {
        match callee {
            CodegenValue::RawInt(_)
            | CodegenValue::RawF64(_)
            | CodegenValue::RawAtom(_)
            | CodegenValue::Condition(_) => None,
            CodegenValue::Known {
                kind: ValueKind::CLOSURE,
                ..
            } => Some(Self::Closure(body.value_as_any_ref(callee))),
            CodegenValue::Known { .. } => None,
            CodegenValue::AnyRef(reference) => Some(Self::Reference(reference)),
            CodegenValue::Stored { word, kind } => match constant_of(body.b, kind) {
                Some(tag) if tag == i64::from(ValueKind::CLOSURE.tag()) => {
                    Some(Self::Closure(body.value_as_any_ref(callee)))
                }
                Some(_) => None,
                None => Some(Self::Stored { word, kind }),
            },
        }
    }

    /// The callee's reference, taken as a closure's when the check says it is
    /// one.
    fn reference<M: Module>(&self, body: &mut CodegenFn<'_, '_, M>) -> ir::Value {
        match *self {
            Self::Closure(reference) | Self::Reference(reference) => reference,
            Self::Stored { word, .. } => {
                let payload = payload_field(body.b, word);
                ref_under_known_kind(body.b, payload, ValueKind::CLOSURE)
            }
        }
    }

    /// Branch to `refused` unless the callee is a closure; a callee held as
    /// one is known to be.
    fn branch_unless_closure<M: Module>(
        &self,
        body: &mut CodegenFn<'_, '_, M>,
        reference: ir::Value,
        refused: ir::Block,
    ) {
        let closure_tag = i64::from(ValueKind::CLOSURE.tag());
        match *self {
            Self::Closure(_) => {}
            Self::Reference(_) => {
                let kind = kind_field(body.b, reference);
                branch_on_kind(body, kind, closure_tag, refused);
            }
            Self::Stored { kind, .. } => branch_on_kind(body, kind, closure_tag, refused),
        }
    }
}

fn branch_on_kind<M: Module>(body: &mut CodegenFn<'_, '_, M>, kind: ir::Value, tag: i64, refused: ir::Block) {
    let matches = body.b.ins().icmp_imm_s(IntCC::Equal, kind, tag);
    let continues = body.b.create_block();
    body.b.ins().brif(matches, continues, &[], refused, &[]);
    body.b.switch_to_block(continues);
    body.b.seal_block(continues);
}

/// Branch to `refused` unless the function `reference` names takes `arity`
/// parameters, to the block that continues otherwise. Answer that block and the
/// address of the function's object.
fn branch_unless_arity<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    reference: ir::Value,
    arity: usize,
    refused: ir::Block,
) -> (ir::Value, ir::Block) {
    let address = access_pointer(body.b, reference);
    let layout = body.b.ins().uload32(MemFlagsData::trusted(), address, 0);
    let held = body.b.ins().ushr_imm_u(layout, i64::from(CLOSURE_LAYOUT_ARITY_SHIFT));
    let fits = body.b.ins().icmp_imm_s(IntCC::Equal, held, arity as i64);
    let passed = body.b.create_block();
    body.b.ins().brif(fits, passed, &[], refused, &[]);
    (address, passed)
}

/// Raise for the call of `callee` with `args`, the arguments laid out as the
/// words and kinds a container stores them as.
fn raise_bad_call<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    var_env: &HashMap<u32, CodegenValue>,
    callee: CodegenValue,
    args: &[Var],
) {
    let [callee_word, callee_kind] = stored_parts(body, callee);
    let listed = args_array(body, var_env, args);
    let count = body.b.ins().iconst(types::I64, args.len() as i64);
    let process = body.process_arg();
    runtime_call!(
        body,
        fz_raise_bad_call,
        [process, callee_word, callee_kind, listed, count]
    );
    continue_after_raise(body);
}

fn args_array<M: Module>(
    body: &mut CodegenFn<'_, '_, M>,
    var_env: &HashMap<u32, CodegenValue>,
    args: &[Var],
) -> ir::Value {
    if args.is_empty() {
        return body.b.ins().iconst(types::I64, 0);
    }
    let slot = body.b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        (args.len() * size_of::<Stored>()) as u32,
        align_of::<Stored>().trailing_zeros() as u8,
    ));
    for (index, arg) in args.iter().enumerate() {
        let [word, kind] = stored_parts(body, binding_for_var(var_env, arg.0));
        let base = index * size_of::<Stored>();
        body.b
            .ins()
            .stack_store(types::I64, word, slot, (base + offset_of!(Stored, word)) as i32);
        body.b
            .ins()
            .stack_store(types::I64, kind, slot, (base + offset_of!(Stored, kind)) as i32);
    }
    body.b.ins().stack_addr(types::I64, slot, 0)
}

#[cfg(test)]
#[path = "callee_check_test.rs"]
mod callee_check_test;
