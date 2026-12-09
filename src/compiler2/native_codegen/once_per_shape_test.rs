use super::*;
use crate::compiler2::native_codegen::clif::jit_builder;
use cranelift_codegen::ir::{self, InstBuilder, SourceLoc, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::Linkage;

type Sharing<'m> = OncePerShape<&'m mut JITModule>;

fn word_to_word(module: &Sharing<'_>) -> ir::Signature {
    let mut signature = module.make_signature();
    signature.params.push(ir::AbiParam::new(types::I64));
    signature.returns.push(ir::AbiParam::new(types::I64));
    signature
}

/// The function `name` of one word, declared in `module`, whose source lies
/// at `source` and whose result `body` builds.
fn function(
    module: &mut Sharing<'_>,
    name: &str,
    source: u32,
    body: impl FnOnce(&mut Sharing<'_>, &mut FunctionBuilder<'_>, ir::Value) -> ir::Value,
) -> (FuncId, Context) {
    let signature = word_to_word(module);
    let id = module
        .declare_function(name, Linkage::Local, &signature)
        .expect("declare the function");
    let mut ctx = module.make_context();
    ctx.func.signature = signature;
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.set_srcloc(SourceLoc::new(source));
    let argument = b.block_params(entry)[0];
    let result = body(module, &mut b, argument);
    b.ins().return_(&[result]);
    b.seal_all_blocks();
    b.finalize(module.target_config());
    (id, ctx)
}

/// Declares and defines the function `name`, and says how it was defined.
fn define(
    module: &mut Sharing<'_>,
    name: &str,
    source: u32,
    body: impl FnOnce(&mut Sharing<'_>, &mut FunctionBuilder<'_>, ir::Value) -> ir::Value,
) -> (FuncId, Defined) {
    let (id, mut ctx) = function(module, name, source, body);
    (id, module.define(id, &mut ctx).expect("define the function"))
}

fn adding(amount: i64) -> impl FnOnce(&mut Sharing<'_>, &mut FunctionBuilder<'_>, ir::Value) -> ir::Value {
    move |_, b, argument| b.ins().iadd_imm_s(argument, amount)
}

fn calling(callee: FuncId) -> impl FnOnce(&mut Sharing<'_>, &mut FunctionBuilder<'_>, ir::Value) -> ir::Value {
    move |module, b, argument| {
        let callee = module.declare_func_in_func(callee, b.func);
        let call = b.ins().call(callee, &[argument]);
        b.inst_results(call)[0]
    }
}

fn run(module: &JITModule, id: FuncId, argument: i64) -> i64 {
    let code = module.get_finalized_function(id);
    let function: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(code) };
    function(argument)
}

/// Two functions that differ only in whom they call, and in where their source
/// lies, are one shape. The second is not compiled again, and it still calls
/// its own callee: the shared bytes are bound to each function's own names.
#[test]
fn a_second_function_of_a_shape_reuses_the_code_and_calls_its_own_callee() {
    let mut jit = JITModule::new(jit_builder());
    let mut module = OncePerShape::new(&mut jit);
    let (add_one, _) = define(&mut module, "add_one", 10, adding(1));
    let (add_two, _) = define(&mut module, "add_two", 20, adding(2));

    let (calls_one, first) = define(&mut module, "calls_one", 30, calling(add_one));
    let (calls_two, second) = define(&mut module, "calls_two", 4_000, calling(add_two));

    assert_eq!(first.machine_code, MachineCode::Compiled);
    assert_eq!(
        second,
        Defined {
            machine_code: MachineCode::Reused,
            code_bytes: first.code_bytes
        }
    );
    jit.finalize_definitions().expect("finalize the functions");
    assert_eq!((run(&jit, calls_one, 40), run(&jit, calls_two, 40)), (41, 42));
}

/// A function whose instructions differ is a shape of its own, however alike
/// it looks: sharing follows what decides the machine code and nothing else.
#[test]
fn a_function_that_differs_in_one_constant_is_compiled_for_itself() {
    let mut jit = JITModule::new(jit_builder());
    let mut module = OncePerShape::new(&mut jit);
    let (add_one, first) = define(&mut module, "add_one", 10, adding(1));
    let (add_two, second) = define(&mut module, "add_two", 10, adding(2));

    assert_eq!(
        (first.machine_code, second.machine_code),
        (MachineCode::Compiled, MachineCode::Compiled)
    );
    jit.finalize_definitions().expect("finalize the functions");
    assert_eq!((run(&jit, add_one, 40), run(&jit, add_two, 40)), (41, 42));
}

/// Code that knows the module only as a Cranelift `Module` defines through the
/// same door, so its functions are remembered and shared like any other.
#[test]
fn a_function_defined_through_the_module_interface_is_shared_too() {
    let mut jit = JITModule::new(jit_builder());
    let mut module = OncePerShape::new(&mut jit);
    let (add_one, _) = define(&mut module, "add_one", 10, adding(1));
    let (calls_one, mut through_the_interface) = function(&mut module, "calls_one", 30, calling(add_one));
    Module::define_function(&mut module, calls_one, &mut through_the_interface).expect("define the function");

    let (calls_one_again, again) = define(&mut module, "calls_one_again", 30, calling(add_one));

    assert_eq!(again.machine_code, MachineCode::Reused);
    jit.finalize_definitions().expect("finalize the functions");
    assert_eq!((run(&jit, calls_one, 40), run(&jit, calls_one_again, 40)), (41, 41));
}
