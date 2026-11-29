use super::*;
use crate::compiler2::native_codegen::runtime_call::runtime_func_ref;
use cranelift_jit::JITModule;
use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use fz_runtime::ir_runtime::fz_type_of;

fn executable_module() -> ObjectModule {
    let object = ObjectBuilder::new(host_isa_for(CodeHome::Executable), "clif_test", default_libcall_names())
        .expect("an object builder for the host");
    ObjectModule::new(object)
}

/// Whether a function of `module` calls `fz_type_of` through a near reference.
fn runtime_call_is_near<M: Module>(mut module: M) -> bool {
    let mut ctx = module.make_context();
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.switch_to_block(entry);
    let mut cache = CodegenCache::default();
    let sites = std::cell::RefCell::new(SiteTable::declare(&mut module).expect("declare the site counters"));
    let scope = SiteScope {
        sites: &sites,
        function: "test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let callee = runtime_func_ref!(body, fz_type_of(_));
    body.b.func.dfg.ext_funcs[callee].colocated
}

/// An executable is linked with the runtime archive, so the linker places
/// every helper within a direct branch's reach: the call is one `bl`.
#[test]
fn an_executable_calls_a_runtime_helper_by_a_direct_branch() {
    assert!(runtime_call_is_near(executable_module()));
}

/// JIT code lives in its own arena, which may lie beyond a direct branch's
/// reach of the runtime in the process image, so it calls through an address.
#[test]
fn code_in_this_process_calls_a_runtime_helper_through_its_address() {
    assert!(!runtime_call_is_near(JITModule::new(jit_builder())));
}

/// The CLIF of searching a map ref for an atom key and answering the value's
/// word, its kind and the absent answer `absent`.
fn key_search(absent: Absent, proven_map: bool) -> String {
    use cranelift_codegen::ir::{Function, Signature, UserFuncName};
    use cranelift_codegen::isa::CallConv;
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.extend([ir::AbiParam::new(types::I64); 3]);
    signature.returns.extend([ir::AbiParam::new(types::I64); 2]);
    let mut func = Function::with_name_signature(UserFuncName::default(), signature);
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let [process, map_ref, key] = [0, 1, 2].map(|at| b.block_params(entry)[at]);
    let lookup = Lookup {
        key_word: key,
        key_kind: ValueKind::ATOM,
        absent,
        proven_map,
    };
    let search = WordKeyFind::emit(&mut b, process, map_ref, lookup);
    let answer = [(); 2].map(|_| b.ins().iconst(types::I64, 0));
    let [word, kind] = search.finish(&mut b, answer);
    b.ins().return_(&[word, kind]);
    b.func.display().to_string()
}

fn ops(clif: &str, op: &str) -> usize {
    let needle = format!(" = {op} ");
    clif.lines().filter(|line| line.contains(&needle)).count()
}

/// A search ends in the value as the map stores it, a word and its kind, and
/// so does the runtime's answer to the slow block: no ref is built for the
/// caller to take apart, so nothing selects a payload and nothing tags one.
#[test]
fn a_key_search_ends_in_the_stored_word_and_kind_without_building_a_ref() {
    let clif = key_search(Absent::NOTHING, false);
    assert_eq!(ops(&clif, "select"), 0, "no payload is chosen for a ref:\n{clif}");
    assert_eq!(ops(&clif, "bor"), 0, "no tag is joined to a payload:\n{clif}");
}

/// A key that is not there is answered with the constants the caller names,
/// and the kind that marks no value is the one a matcher tests.
#[test]
fn a_key_search_answers_an_absent_key_with_the_constants_it_was_given() {
    let nothing = key_search(Absent::NOTHING, false);
    let nil = key_search(
        Absent {
            word: u64::from(fz_runtime::any_value::NIL_ATOM_ID),
            kind: ValueKind::ATOM,
        },
        false,
    );
    assert_ne!(nothing, nil, "the absent answer is part of the code");
    assert!(
        nothing.contains(&format!("iconst.i64 {}", ValueKind::NULL.tag())),
        "{nothing}"
    );
}

/// A value the types prove is a map is searched without being asked its kind:
/// the search starts at the header.
#[test]
fn a_key_search_of_a_proven_map_does_not_ask_its_kind() {
    let asked = key_search(Absent::NOTHING, false);
    let proven = key_search(Absent::NOTHING, true);
    let kind_tests = |clif: &str| {
        clif.lines()
            .filter(|line| line.contains(" = icmp eq ") && line.ends_with(&format!("= {}", ValueKind::MAP.tag())))
            .count()
    };
    assert_eq!(kind_tests(&asked), 1, "{asked}");
    assert_eq!(kind_tests(&proven), 0, "{proven}");
}
