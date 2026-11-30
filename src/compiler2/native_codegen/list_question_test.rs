use super::*;
use cranelift_codegen::ir::{Function, Signature, UserFuncName};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::FunctionBuilderContext;
use fz_runtime::any_value::AnyValueRefPacking;

/// The CLIF of asking `question` of a value of two `i64` words, held as a ref
/// in the first or as a stored pair.
fn asked_of(held_as_ref: bool, question: ListQuestion, evidence: ListEvidence) -> String {
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.extend([ir::AbiParam::new(types::I64); 2]);
    signature.returns.push(ir::AbiParam::new(types::I8));
    let mut func = Function::with_name_signature(UserFuncName::default(), signature);
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let [word, kind] = [b.block_params(entry)[0], b.block_params(entry)[1]];
    let value = if held_as_ref {
        CodegenValue::AnyRef(word)
    } else {
        CodegenValue::Stored { word, kind }
    };
    let flag = list_flag(&mut b, value, question, evidence);
    b.ins().return_(&[flag]);
    b.func.display().to_string()
}

fn ops(clif: &str, op: &str) -> usize {
    let needle = format!(" = {op} ");
    clif.lines().filter(|line| line.contains(&needle)).count()
}

/// A ref the type proves a list is `[]` when its address is null, and a cons
/// when it is not: one test of the address field, with no constant and no kind.
#[test]
fn a_ref_proven_a_list_is_empty_when_its_address_is_null() {
    for (question, compare) in [(ListQuestion::Empty, "icmp eq"), (ListQuestion::Cons, "icmp ne")] {
        let clif = asked_of(true, question, ListEvidence::Proven);
        assert_eq!(ops(&clif, compare), 1, "{question:?}:\n{clif}");
        assert_eq!(
            ops(&clif, "band"),
            1,
            "{question:?}: the address field is read:\n{clif}"
        );
        assert_eq!(ops(&clif, "ushr"), 0, "{question:?}: no kind is cut:\n{clif}");
    }
}

/// A ref nothing proves a list is `[]` only when it is the one empty word: an
/// atom or an integer with a null payload shares the address, not the word.
#[test]
fn a_ref_not_proven_a_list_is_empty_when_it_is_the_empty_word_and_nothing_else_is_read() {
    let clif = asked_of(true, ListQuestion::Empty, ListEvidence::Unproven);
    assert_eq!(ops(&clif, "icmp eq"), 1, "{clif}");
    assert_eq!(ops(&clif, "ushr") + ops(&clif, "band"), 0, "no kind is cut:\n{clif}");
}

/// A ref nothing proves a list is a cons only when its kind is `LIST` as well:
/// an atom or an integer is not one though its word is not the empty word.
#[test]
fn a_ref_not_proven_a_list_is_a_cons_only_when_its_kind_is_list_too() {
    let clif = asked_of(true, ListQuestion::Cons, ListEvidence::Unproven);
    assert_eq!(ops(&clif, "ushr"), 1, "the kind is read once:\n{clif}");
    assert_eq!(ops(&clif, "icmp ne"), 1, "{clif}");
    let literal_clear = usize::from(AnyValueRefPacking::current().literal_bit_above_kind());
    assert_eq!(
        ops(&clif, "band"),
        1 + literal_clear,
        "the two tests are joined, and the literal bit is cleared only where it sits above the kind:\n{clif}"
    );
}

/// A stored pair holds `[]` as the word zero under the `LIST` kind. A pair the
/// type proves a list has no kind to ask, so its word says it.
#[test]
fn a_stored_pair_proven_a_list_is_asked_its_word_alone() {
    for (question, compare) in [(ListQuestion::Empty, "icmp eq"), (ListQuestion::Cons, "icmp ne")] {
        let clif = asked_of(false, question, ListEvidence::Proven);
        assert_eq!(ops(&clif, compare), 1, "{question:?}:\n{clif}");
        assert_eq!(ops(&clif, "band"), 0, "{question:?}: the kind is not asked:\n{clif}");
    }
}

/// A stored pair nothing proves a list is `[]` or a cons only under the `LIST`
/// kind, so a zero integer is neither.
#[test]
fn a_stored_pair_not_proven_a_list_is_asked_its_kind_and_its_word() {
    for question in [ListQuestion::Empty, ListQuestion::Cons] {
        let clif = asked_of(false, question, ListEvidence::Unproven);
        assert_eq!(
            ops(&clif, "icmp eq") + ops(&clif, "icmp ne"),
            2,
            "{question:?}:\n{clif}"
        );
        assert_eq!(
            ops(&clif, "band"),
            1,
            "{question:?}: the two answers are joined:\n{clif}"
        );
    }
}
