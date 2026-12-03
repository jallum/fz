//! A function body to lower into, for the tests that read or lower one value.

use super::*;
use crate::fast_hash::HashMap;
use cranelift_frontend::FunctionBuilder;
use fz_runtime::counting::Counting;

/// Runs `read` against a lone variable bound to `value`, inside a function
/// that exists only to give the reader a builder.
pub(super) fn read_var_as(
    value: impl FnOnce(&mut FunctionBuilder<'_>) -> CodegenValue,
    read: impl FnOnce(&mut CodegenFn<'_, '_, cranelift_object::ObjectModule>, &HashMap<u32, CodegenValue>),
) {
    use cranelift_module::{Module as _, default_libcall_names};
    let isa = super::host_isa_for(super::CodeHome::Executable);
    let object = cranelift_object::ObjectBuilder::new(isa, "lane_reader_test", default_libcall_names())
        .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    let mut fbctx = cranelift_frontend::FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.switch_to_block(entry);
    b.seal_block(entry);
    let value = value(&mut b);
    let mut cache = CodegenCache::default();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let scope = SiteScope {
        sites: &sites,
        function: "test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    read(&mut body, &HashMap::from_iter([(0, value)]));
}
