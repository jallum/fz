//! The order in which a list reuse row tests its source cell, read from the
//! CLIF it emits for an int head.

use super::recipe::emit_reuse;
use super::*;
use cranelift_codegen::ir::{InstructionData, Opcode, condcodes::IntCC};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module as _, default_libcall_names};
use fz_runtime::counting::Counting;

/// The row `fz_list_reuse_or_cons_parts` emits for a function of the source
/// cell, the head word and the tail, with the permission to rewrite a constant.
fn reuse_row(rewrite: bool) -> ir::Function {
    let isa = host_isa_for(CodeHome::Executable);
    let object = cranelift_object::ObjectBuilder::new(isa, "list_reuse_test", default_libcall_names())
        .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    ctx.func.signature.params = vec![ir::AbiParam::new(types::I64); 3];
    ctx.func.signature.returns = vec![ir::AbiParam::new(types::I64)];
    let mut fbctx = FunctionBuilderContext::new();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let mut cache = CodegenCache::default();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let [source, head, tail] = [0, 1, 2].map(|at| b.block_params(entry)[at]);
    let scope = SiteScope {
        sites: &sites,
        function: "list_reuse_test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let process = body.process_arg();
    let kind = body.b.ins().iconst(types::I64, i64::from(ValueKind::INT.tag()));
    let list_kind = body.b.ins().iconst(types::I64, i64::from(ValueKind::LIST.tag()));
    let permission = body.b.ins().iconst(types::I64, i64::from(rewrite));
    let answer = emit_reuse(
        &mut body,
        "fz_list_reuse_or_cons_parts",
        &[process, source, head, kind, tail, list_kind, permission],
    );
    body.b.ins().return_(&[answer]);
    b.finalize(module.target_config());
    ctx.func
}

fn compares(func: &ir::Function, block: ir::Block) -> bool {
    func.layout.block_insts(block).any(|inst| {
        matches!(
            func.dfg.insts[inst],
            InstructionData::IntCompare { cond: IntCC::Equal, .. }
        )
    })
}

/// How many words the block writes to memory.
fn stores(func: &ir::Function, block: ir::Block) -> usize {
    func.layout
        .block_insts(block)
        .filter(|inst| func.dfg.insts[*inst].opcode() == Opcode::Store)
        .count()
}

/// The blocks that compare the cell with the replacement.
fn comparing_blocks(func: &ir::Function) -> Vec<ir::Block> {
    func.layout.blocks().filter(|block| compares(func, *block)).collect()
}

/// The two blocks `block` branches to, the one that compares first.
fn compare_then_other(func: &ir::Function, block: ir::Block) -> (ir::Block, ir::Block) {
    let successors: Vec<_> = func.block_successors(block).collect();
    let [a, b] = successors[..] else {
        panic!("{block} does not branch two ways:\n{func}")
    };
    match (compares(func, a), compares(func, b)) {
        (true, false) => (a, b),
        (false, true) => (b, a),
        both => panic!("exactly one of {a} and {b} compares, not {both:?}:\n{func}"),
    }
}

/// Intent: a cell the construction may rewrite is tested for sharing and age
/// before anything is compared, so the common cell, young and unshared, is
/// stored into with no comparison on the way, and the comparison remains on
/// the shared arm and the old arm.
#[test]
fn a_cell_that_may_be_rewritten_is_tested_for_sharing_and_age_before_it_is_compared() {
    let func = reuse_row(true);
    let entry = func.layout.entry_block().expect("an entry block");
    assert!(!compares(&func, entry), "the alias test comes first:\n{func}");

    let (shared, age) = compare_then_other(&func, entry);
    assert!(
        !compares(&func, age),
        "the age test comes before any comparison:\n{func}"
    );

    let (old, young) = compare_then_other(&func, age);
    assert_eq!(
        stores(&func, young),
        3,
        "the young arm writes the head word, the link word and counts the hit:\n{func}"
    );
    let comparing = comparing_blocks(&func);
    assert!(
        comparing.len() == 2 && comparing.contains(&shared) && comparing.contains(&old),
        "only the shared arm and the old arm compare:\n{func}"
    );
}

/// Intent: without permission to rewrite, the comparison is first and only.
#[test]
fn a_cell_that_may_not_be_rewritten_is_compared_first_and_once() {
    let func = reuse_row(false);
    let entry = func.layout.entry_block().expect("an entry block");
    assert_eq!(
        comparing_blocks(&func),
        [entry],
        "the comparison is the entry's:\n{func}"
    );
}
