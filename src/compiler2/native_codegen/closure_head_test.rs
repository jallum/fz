use super::super::clif::fn_addr;
use super::super::closure::{FrameHome, place_cont_closure, push_handler_record};
use super::super::{ArgRepr, CodeHome, CodegenCache, FrameShape, SiteScope, SiteTable, host_isa_for};
use super::*;
use cranelift_codegen::ir::AbiParam;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use fz_runtime::any_value::ClosureDenotationId;
use fz_runtime::counting::Counting;
use std::cell::RefCell;

/// The machine code of a function whose body `build` emits, compiled for the
/// host as `fz2 build` compiles a program, with `resume` a function the body
/// may name as a closure's code.
fn machine_code(build: impl FnOnce(&mut CodegenFn<'_, '_, ObjectModule>, FuncId)) -> String {
    let isa = host_isa_for(CodeHome::Executable);
    let object =
        ObjectBuilder::new(isa, "closure_head_test", default_libcall_names()).expect("an object builder for the host");
    let mut module = ObjectModule::new(object);
    let mut sig = module.make_signature();
    sig.returns = vec![AbiParam::new(types::I64)];
    let resume = module
        .declare_function("resume", Linkage::Import, &sig)
        .expect("declare the resume function");
    let id = module
        .declare_function("builds_closures", Linkage::Export, &sig)
        .expect("declare the function under test");
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    ctx.set_disasm(true);
    let mut fbctx = FunctionBuilderContext::new();
    let config = module.target_config();
    let sites = RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.switch_to_block(entry);
        b.seal_block(entry);
        let mut cache = CodegenCache::default();
        let scope = SiteScope {
            sites: &sites,
            function: "builds_closures",
        };
        let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
        build(&mut body, resume);
        let zero = body.b.ins().iconst(types::I64, 0);
        body.b.ins().return_(&[zero]);
        b.finalize(config);
    }
    module
        .define_function(id, &mut ctx)
        .expect("define the function under test");
    ctx.compiled_code()
        .and_then(|code| code.vcode.clone())
        .expect("the compiled function's disassembly")
}

fn lines_with(code: &str, needle: &str) -> usize {
    code.lines().filter(|line| line.contains(needle)).count()
}

/// How the host's code writes a closure head: the 16-byte load from the head
/// image, the 16-byte store into the closure, and the instruction that would
/// put a 64-bit header word together in a register instead.
struct HeadCopy {
    load: &'static str,
    store: &'static str,
    wide_constant: &'static str,
}

#[cfg(target_arch = "aarch64")]
const HOST: HeadCopy = HeadCopy {
    load: "ldr q",
    store: "str q",
    wide_constant: "movk",
};

#[cfg(target_arch = "x86_64")]
const HOST: HeadCopy = HeadCopy {
    load: "movdqu (",
    store: "movdqu %xmm",
    wide_constant: "movabs",
};

/// Asserts that the code writes `heads` closure heads, each copied from its
/// read-only image with one 16-byte load and one 16-byte store, and never
/// puts a header word together in a register.
fn assert_heads_copied(code: &str, heads: usize) {
    assert_eq!(lines_with(code, HOST.load), heads, "one 16-byte load per head:\n{code}");
    assert_eq!(
        lines_with(code, HOST.store),
        heads,
        "one 16-byte store per head:\n{code}"
    );
    assert_eq!(
        lines_with(code, HOST.wide_constant),
        0,
        "no header word built in a register:\n{code}"
    );
}

/// A continuation frame takes its header and resume address from one
/// read-only head, wherever it is placed.
#[test]
fn a_frame_copies_its_head_in_one_load_and_one_store() {
    for home in [FrameHome::Heap, FrameHome::Region] {
        let code = machine_code(|body, resume| {
            place_cont_closure(body, home, &FrameShape::resume([ArgRepr::ValueRef; 2]), resume);
        });
        assert_heads_copied(&code, 1);
    }
}

/// A closure's code address reaches its head as the function it names, so
/// the address is never formed in a register to be stored: the only symbol
/// addresses the code forms are the site counter's and the head's.
#[test]
fn a_closure_copies_its_head_and_forms_no_code_address() {
    let code = machine_code(|body, resume| {
        let arity = body.b.ins().iconst(types::I32, 2);
        let captures = body.b.ins().iconst(types::I32, 3);
        let halt_kind = body.b.ins().iconst(types::I32, 0);
        let code = fn_addr(body.jmod, resume, body.b);
        body.alloc_closure(ClosureDenotationId::user(5), arity, captures, halt_kind, code);
    });
    assert_heads_copied(&code, 1);
    assert_eq!(
        lines_with(&code, "load_ext_name"),
        2,
        "the counter's base and the head's:\n{code}"
    );
}

/// A `try`'s handler record is a continuation's image on the handler stack,
/// and its head is written the same way.
#[test]
fn a_handler_record_copies_its_head_in_one_load_and_one_store() {
    let code = machine_code(|body, resume| {
        let outer = body.b.ins().iconst(types::I64, 0);
        push_handler_record(body, outer, resume, &FrameShape::resume([]), &[]);
    });
    assert_heads_copied(&code, 1);
}

/// Sites with the same header and code share one head; a different header
/// or different code is a different head.
#[test]
fn equal_heads_are_one_object() {
    let isa = host_isa_for(CodeHome::Executable);
    let object =
        ObjectBuilder::new(isa, "closure_head_test", default_libcall_names()).expect("an object builder for the host");
    let mut module = ObjectModule::new(object);
    let sig = module.make_signature();
    let first = module
        .declare_function("first", Linkage::Import, &sig)
        .expect("declare first");
    let second = module
        .declare_function("second", Linkage::Import, &sig)
        .expect("declare second");
    let mut heads = ClosureHeads::default();
    let mut head = |header, code| heads.object(&mut module, header, code).expect("a head object");
    let shared = head(0x10_0000, first);
    assert_eq!(head(0x10_0000, first), shared, "same header and code");
    assert_ne!(head(0x20_0000, first), shared, "another header");
    assert_ne!(head(0x10_0000, second), shared, "other code");
}
