//! The register the assembly installs the process in is the register
//! Cranelift pins. Generated code that reads its pinned register answers the
//! pointer the entry wrapper was given, and the register it reads is the one
//! the target names.

use super::{Host, Target};
use crate::ir_codegen::backend::{Backend, JitBackend};
use cranelift_codegen::ir::{self, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use fz_runtime::process::Process;
use fz_runtime::target;

/// A JIT-compiled function that answers its pinned register, with the code it
/// compiled to.
struct Probe {
    _backend: JitBackend,
    code: *const u8,
    disassembly: String,
}

fn probe() -> Probe {
    let mut backend = JitBackend::new();
    let module = backend.module_mut();
    let mut ctx = module.make_context();
    ctx.set_disasm(true);
    let mut signature = module.make_signature();
    signature.params = vec![ir::AbiParam::new(types::I64)];
    signature.returns = vec![ir::AbiParam::new(types::I64)];
    ctx.func.signature = signature.clone();
    let mut fbctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let process = b.ins().get_pinned_reg(types::I64);
        b.ins().return_(&[process]);
        b.finalize(module.target_config());
    }
    let id = module
        .declare_function("pinned_register_probe", Linkage::Export, &signature)
        .expect("declare the probe");
    module.define_function(id, &mut ctx).expect("define the probe");
    let disassembly = ctx
        .compiled_code()
        .and_then(|compiled| compiled.vcode.clone())
        .expect("the probe's disassembly");
    module.finalize_definitions().expect("finalize the probe");
    let code = module.get_finalized_function(id);
    Probe {
        _backend: backend,
        code,
        disassembly,
    }
}

#[test]
fn generated_code_reads_the_process_the_entry_wrapper_installed() {
    let probe = probe();
    let mut stand_in = 0u64;
    let process = &mut stand_in as *mut u64 as *mut Process;
    let answered = unsafe { target::call1(probe.code, process, 0) };
    assert_eq!(answered as usize, process as usize);
}

#[test]
fn the_register_cranelift_reads_is_the_one_the_target_names() {
    let probe = probe();
    assert!(
        probe.disassembly.contains(Host::PINNED_REGISTER),
        "the target names {}, but the probe compiled to:\n{}",
        Host::PINNED_REGISTER,
        probe.disassembly
    );
}
