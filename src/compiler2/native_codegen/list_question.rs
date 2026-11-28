//! The question a clause asks of a list: is it `[]`, or is it a cons cell?
//!
//! One implementation serves every site that asks it, whether the value is held
//! as a ref word or as a stored pair, in a function body or in a receive's
//! dispatch.

use super::*;
use cranelift_codegen::ir::{self, InstBuilder, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use fz_runtime::any_value::{AnyValueRef, ValueKind};

/// Which of the two shapes of a list the clause is after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ListQuestion {
    Empty,
    Cons,
}

/// What the compiler knows of the value before the question is asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ListEvidence {
    /// Every value of its type is a list, so its kind is not asked.
    Proven,
    /// The value may be of any kind, so `[]` and a cons are told from a
    /// non-list by the kind as well.
    Unproven,
}

/// The `I8` flag answering `question` of `value`.
///
/// The empty list is the one ref word whose kind is `LIST` and whose address is
/// null. No other value shares that word, and a literal marker is only ever set
/// on a non-null address, so the word compare alone says `[]`; when the type
/// proves a list, the null address says it. A stored pair holds the empty list
/// as the word `0` under the `LIST` kind.
pub(crate) fn list_flag(
    b: &mut FunctionBuilder<'_>,
    value: CodegenValue,
    question: ListQuestion,
    evidence: ListEvidence,
) -> ir::Value {
    match value {
        CodegenValue::AnyRef(value_ref) => ref_list_flag(b, value_ref, question, evidence),
        CodegenValue::Stored { word, kind } => stored_list_flag(b, word, kind, question, evidence),
        CodegenValue::Known {
            kind: ValueKind::LIST, ..
        } => {
            let is_empty = question == ListQuestion::Empty;
            b.ins().iconst(types::I8, i64::from(is_empty))
        }
        CodegenValue::Known { .. }
        | CodegenValue::RawInt(_)
        | CodegenValue::RawF64(_)
        | CodegenValue::RawAtom(_)
        | CodegenValue::Condition(_) => b.ins().iconst(types::I8, 0),
    }
}

fn ref_list_flag(
    b: &mut FunctionBuilder<'_>,
    value_ref: ir::Value,
    question: ListQuestion,
    evidence: ListEvidence,
) -> ir::Value {
    let cond = match question {
        ListQuestion::Empty => IntCC::Equal,
        ListQuestion::Cons => IntCC::NotEqual,
    };
    match (question, evidence) {
        // Every value is a list, so `[]` is the one whose address is null: one
        // `tst` of the address field, with no constant to hold.
        (_, ListEvidence::Proven) => {
            let address = address_field(b, value_ref);
            b.ins().icmp_imm_s(cond, address, 0)
        }
        (ListQuestion::Empty, ListEvidence::Unproven) => ref_vs_empty_word(b, value_ref, cond),
        (ListQuestion::Cons, ListEvidence::Unproven) => {
            let kind = kind_field(b, value_ref);
            let is_list = b.ins().icmp_imm_s(IntCC::Equal, kind, ValueKind::LIST.tag() as i64);
            let not_empty = ref_vs_empty_word(b, value_ref, cond);
            b.ins().band(is_list, not_empty)
        }
    }
}

fn ref_vs_empty_word(b: &mut FunctionBuilder<'_>, value_ref: ir::Value, cond: IntCC) -> ir::Value {
    let empty_word = b.ins().iconst(types::I64, AnyValueRef::empty_list().raw_word() as i64);
    b.ins().icmp(cond, value_ref, empty_word)
}

fn stored_list_flag(
    b: &mut FunctionBuilder<'_>,
    word: ir::Value,
    kind: ir::Value,
    question: ListQuestion,
    evidence: ListEvidence,
) -> ir::Value {
    let cond = match question {
        ListQuestion::Empty => IntCC::Equal,
        ListQuestion::Cons => IntCC::NotEqual,
    };
    let payload = b.ins().icmp_imm_s(cond, word, 0);
    match evidence {
        ListEvidence::Proven => payload,
        ListEvidence::Unproven => {
            let is_list = b.ins().icmp_imm_s(IntCC::Equal, kind, ValueKind::LIST.tag() as i64);
            b.ins().band(is_list, payload)
        }
    }
}

#[cfg(test)]
#[path = "list_question_test.rs"]
mod list_question_test;
