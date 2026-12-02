//! A back edge's reduction check is the hand-written sequence: the count is
//! loaded, lowered and stored, and one branch on its sign bit ends the quantum.

use super::*;
use crate::compiler2::native_codegen::{CodeHome, CodegenCache, SiteScope, SiteTable, isa_flags};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use fz_runtime::counting::Counting;
use std::cell::RefCell;

/// What the block does with the process register before its check.
#[derive(Clone, Copy)]
enum Block {
    /// The check is the block's first use of the process.
    ChecksFirst,
    /// The block already read a word of the process.
    AlreadyReadTheProcess,
}

/// The machine code of a function that checks once and answers whether the
/// quantum is spent, compiled for `triple`, one instruction per line.
fn a_check_compiled_for(triple: &str, block: Block) -> Vec<String> {
    let triple: target_lexicon::Triple = triple.parse().expect("a target triple");
    let isa = cranelift_codegen::isa::lookup(triple.clone())
        .expect("the target is compiled into the test build")
        .finish(isa_flags(CodeHome::Executable, triple.architecture))
        .expect("the target's ISA");
    let object = ObjectBuilder::new(isa, "reduction_check_test", default_libcall_names()).expect("an object builder");
    let mut module = ObjectModule::new(object);
    let mut sig = module.make_signature();
    sig.returns = vec![ir::AbiParam::new(types::I64)];
    let id = module
        .declare_function("checks_once", Linkage::Export, &sig)
        .expect("declare the function");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    ctx.set_disasm(true);
    let mut fbctx = FunctionBuilderContext::new();
    let config = module.target_config();
    let sites = RefCell::new(SiteTable::declare(&mut module, Counting::NONE).expect("declare the site counters"));
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        b.seal_block(entry);
        let mut cache = CodegenCache::default();
        let scope = SiteScope {
            sites: &sites,
            function: "checks_once",
        };
        let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
        let already_read = match block {
            Block::ChecksFirst => None,
            Block::AlreadyReadTheProcess => {
                let process = body.process_arg();
                Some(body.b.ins().load(types::I64, MemFlagsData::trusted(), process, 64))
            }
        };
        let spent = spend_one_reduction(&mut body);
        let yields = body.b.create_block();
        let proceeds = body.b.create_block();
        body.b.ins().brif(spent.quantum_is_spent, yields, &[], proceeds, &[]);
        body.b.switch_to_block(yields);
        body.b.seal_block(yields);
        body.b.set_cold_block(yields);
        let count = body.b.ins().sextend(types::I64, spent.count);
        body.b.ins().return_(&[count]);
        body.b.switch_to_block(proceeds);
        body.b.seal_block(proceeds);
        let answer = already_read.unwrap_or_else(|| body.b.ins().iconst(types::I64, 0));
        body.b.ins().return_(&[answer]);
        b.finalize(config);
    }
    module.define_function(id, &mut ctx).expect("define the function");
    let disassembly = ctx
        .compiled_code()
        .and_then(|code| code.vcode.clone())
        .expect("the function's disassembly");
    disassembly
        .split("block0:\n")
        .nth(1)
        .expect("the function has an entry block")
        .lines()
        .take_while(|line| line.starts_with("  "))
        .map(|line| line.trim().to_string())
        .collect()
}

fn mnemonics(lines: &[String]) -> Vec<&str> {
    lines.iter().map(|line| line.split(' ').next().unwrap()).collect()
}

/// On aarch64 the check is five instructions: the copy of the process
/// register, the load, the subtract, the store and one branch on bit 31, the
/// count's sign. No compare stands between the store and the branch.
#[test]
fn an_aarch64_check_branches_on_the_sign_bit_of_the_count_it_stored() {
    let check = a_check_compiled_for("aarch64-apple-darwin", Block::ChecksFirst);
    assert_eq!(
        mnemonics(&check),
        ["mov", "ldr", "sub", "str", "tbnz"],
        "{}",
        check.join("\n")
    );
    assert!(check[4].contains("#31"), "the branch tests the sign bit: {}", check[4]);
}

/// A block that already holds the process pointer pays four: the copy of the
/// process register is the block's, not the check's.
#[test]
fn an_aarch64_check_in_a_block_that_read_the_process_adds_four_instructions() {
    let check = a_check_compiled_for("aarch64-apple-darwin", Block::AlreadyReadTheProcess);
    assert_eq!(
        mnemonics(&check),
        ["mov", "ldr", "ldr", "sub", "str", "tbnz"],
        "{}",
        check.join("\n")
    );
}

/// On x86-64 the check is seven instructions, as many as a compare with zero
/// would take: the copy of the process register, the load, a copy the
/// two-operand subtract needs, the subtract, the store, the test of the sign
/// bit and the branch.
#[test]
fn an_x86_64_check_tests_the_sign_bit_of_the_count_it_stored() {
    let check = a_check_compiled_for("x86_64-unknown-linux-gnu", Block::ChecksFirst);
    assert_eq!(
        mnemonics(&check),
        ["movq", "movl", "movq", "subl", "movl", "testl", "jnz"],
        "{}",
        check.join("\n")
    );
    assert!(
        check[5].contains("$0x80000000"),
        "the test is of the sign bit: {}",
        check[5]
    );
}
