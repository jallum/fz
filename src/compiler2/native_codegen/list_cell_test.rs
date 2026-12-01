//! The code of a list head read, lane by lane: which loads each lane needs
//! and that none of them tests for a boxed scalar except the reference lane.

use super::*;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{Module as _, default_libcall_names};
use fz_runtime::counting::Counting;

/// What `read_head` emits for the list the function is given, as CLIF.
fn head_read(lane: ValueLane) -> String {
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
    let answers = match read_head(&mut body, list, lane) {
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
/// and the kind its link holds, with no ref built and taken apart, no test for
/// a boxed scalar and no select.
#[test]
fn a_stored_head_is_the_cells_word_and_the_kind_in_its_link() {
    let clif = head_read(ValueLane::Stored);
    assert_eq!(count(&clif, "load"), 2, "{clif}");
    for op in ["select", "brif", "ushr"] {
        let expected = usize::from(op == "ushr");
        assert_eq!(count(&clif, op), expected, "{op}:\n{clif}");
    }
}

/// Intent: a head read for a ref names the cell's own slot when it is a boxed
/// scalar, so the reference lane chooses between the slot and the word.
#[test]
fn a_reference_head_chooses_the_cells_slot_or_its_word_by_the_kind() {
    let clif = head_read(ValueLane::Reference);
    assert_eq!(count(&clif, "load"), 2, "{clif}");
    assert_eq!(count(&clif, "select"), 1, "{clif}");
}
