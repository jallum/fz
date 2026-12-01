//! The code of a list head read, lane by lane: which loads each lane needs
//! and that none of them tests a kind to decide how to read the word.

use super::*;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{Module as _, default_libcall_names};
use fz_runtime::counting::Counting;

/// What `read_head` emits for the list the function is given, as CLIF.
fn head_read(lane: ValueLane) -> String {
    clif_of(|body, list| read_head(body, list, lane))
}

/// The CLIF of a function of one parameter, a list's ref word, that returns
/// what `read` answers from it.
fn clif_of(read: impl FnOnce(&mut CodegenFn<'_, '_, cranelift_object::ObjectModule>, ir::Value) -> LowerOut) -> String {
    let isa = host_isa_for(CodeHome::Executable);
    let object = cranelift_object::ObjectBuilder::new(isa, "list_cell_test", default_libcall_names())
        .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    ctx.func.signature.params.push(ir::AbiParam::new(types::I64));
    let mut fbctx = FunctionBuilderContext::new();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let mut cache = CodegenCache::default();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let list = b.block_params(entry)[0];
    let scope = SiteScope {
        sites: &sites,
        function: "list_cell_test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let answers = match read(&mut body, list) {
        LowerOut::RawF64(word) | LowerOut::RawI64(word) | LowerOut::ValueRefWord(word) => vec![word],
        LowerOut::Strict(CodegenValue::RawAtom(word)) => vec![word],
        LowerOut::Strict(CodegenValue::Stored { word, kind }) => vec![word, kind],
        _ => unreachable!("a head read answers a lane"),
    };
    let returns: Vec<_> = answers.iter().map(|value| body.b.func.dfg.value_type(*value)).collect();
    body.b
        .func
        .signature
        .returns
        .extend(returns.into_iter().map(ir::AbiParam::new));
    body.b.ins().return_(&answers);
    b.finalize(module.target_config());
    ctx.func.display().to_string()
}

fn count(clif: &str, op: &str) -> usize {
    let needle = format!(" = {op}");
    clif.lines().filter(|line| line.contains(&needle)).count()
}

/// Intent: a head of one scalar kind is the cell's first word and nothing
/// else; the link is not read.
#[test]
fn an_int_float_or_atom_head_is_one_load() {
    for lane in [ValueLane::Int, ValueLane::Float, ValueLane::Atom] {
        let clif = head_read(lane);
        assert_eq!(count(&clif, "load"), 1, "{lane:?}:\n{clif}");
    }
    assert!(
        head_read(ValueLane::Float).contains("load.f64"),
        "a float head is loaded as an F64"
    );
}

/// Intent: a head that may be a number beside another kind is the cell's word
/// and the kind its link holds, with no ref built and taken apart, no kind test
/// and no select.
#[test]
fn a_stored_head_is_the_cells_word_and_the_kind_in_its_link() {
    let clif = head_read(ValueLane::Stored);
    assert_eq!(count(&clif, "load"), 2, "{clif}");
    for op in ["select", "brif", "ushr"] {
        let expected = usize::from(op == "ushr");
        assert_eq!(count(&clif, op), expected, "{op}:\n{clif}");
    }
}

/// Intent: the head a runtime type test asks about is read as the cell's word
/// and the kind its link holds, whatever the kind: no slot is named, no ref is
/// built for a number and no runtime call unboxes anything.
#[test]
fn a_head_a_type_test_asks_about_is_the_cells_word_and_kind() {
    let clif = clif_of(|body, list| LowerOut::Strict(proven_cons_head(body, list)));
    assert_eq!(count(&clif, "load"), 2, "{clif}");
    for op in ["select", "call", "call_indirect"] {
        assert_eq!(count(&clif, op), 0, "{op}:\n{clif}");
    }
}
