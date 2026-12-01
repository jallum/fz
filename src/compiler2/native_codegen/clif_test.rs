use super::*;
use crate::compiler2::native_codegen::runtime_call::runtime_func_ref;
use crate::types::ValueLane;
use cranelift_jit::JITModule;
use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use fz_runtime::counting::Counting;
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
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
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

/// The CLIF of making the ref of a stored pair whose kind is `known`, or, for
/// `None`, a kind that arrives as a parameter.
fn stored_ref_clif(known: Option<ValueKind>) -> String {
    use cranelift_codegen::ir::{Function, Signature, UserFuncName};
    use cranelift_codegen::isa::CallConv;
    let mut module = executable_module();
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.extend([ir::AbiParam::new(types::I64); 3]);
    signature.returns.push(ir::AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), signature);
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let [process, word, arriving_kind] = [0, 1, 2].map(|at| b.block_params(entry)[at]);
    let kind = match known {
        Some(kind) => b.ins().iconst(types::I64, i64::from(kind.tag())),
        None => arriving_kind,
    };
    let mut cache = CodegenCache::default();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let scope = SiteScope {
        sites: &sites,
        function: "test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let made = stored_ref_of(&mut body, process, word, kind);
    body.b.ins().return_(&[made]);
    body.b.func.display().to_string()
}

/// Whether each call of `clif` sits in a block marked cold. The function
/// calls nothing but the runtime's `fz_stored_ref`.
fn stored_ref_call_blocks(clif: &str) -> Vec<bool> {
    let mut cold = false;
    let mut found = Vec::new();
    for line in clif.lines() {
        if line.starts_with("block") && line.ends_with(':') {
            cold = line.trim_end_matches(':').ends_with(" cold");
        } else if line.contains(" call fn") {
            found.push(cold);
        }
    }
    found
}

/// A stored pair whose kind is known when compiling to be one that packs is its
/// word under that kind: no runtime call and no branch.
#[test]
fn a_ref_of_a_stored_pair_of_a_known_packing_kind_calls_nothing_and_branches_nowhere() {
    for kind in (0..=u8::MAX)
        .filter_map(ValueKind::new)
        .filter(|kind| kind.packs_into_ref())
    {
        let clif = stored_ref_clif(Some(kind));
        assert!(
            stored_ref_call_blocks(&clif).is_empty(),
            "{kind:?} is packed where it stands:\n{clif}"
        );
        assert_eq!(
            ops(&clif, "bor"),
            1,
            "{kind:?} is its word under its kind bits:\n{clif}"
        );
        assert!(!clif.contains("brif"), "{kind:?} takes no branch:\n{clif}");
    }
}

/// A stored pair whose kind is known to be a number needs a box, so the runtime
/// makes it, in straight-line code.
#[test]
fn a_ref_of_a_stored_pair_of_a_known_number_kind_calls_the_runtime_without_a_branch() {
    for kind in [ValueKind::INT, ValueKind::FLOAT, ValueKind::REF] {
        let clif = stored_ref_clif(Some(kind));
        assert_eq!(stored_ref_call_blocks(&clif), [false], "{kind:?}:\n{clif}");
        assert!(!clif.contains("brif"), "{kind:?} takes no branch:\n{clif}");
    }
}

/// A kind that names no value is never packed: a destination or the unassigned
/// kind code goes to the runtime, which refuses it.
#[test]
fn a_ref_of_a_stored_pair_of_a_known_kind_without_a_value_is_left_to_the_runtime() {
    for kind in [
        ValueKind::DESTINATION,
        ValueKind::new(0xC).expect("the unassigned kind code"),
    ] {
        let clif = stored_ref_clif(Some(kind));
        assert_eq!(stored_ref_call_blocks(&clif), [false], "{kind:?}:\n{clif}");
    }
}

/// A stored pair whose kind arrives at run time is tested against one mask of
/// the kinds that pack: a hit is the word under its kind bits, a miss goes to
/// the one runtime call, in a cold block.
#[test]
fn a_ref_of_a_stored_pair_of_an_unknown_kind_branches_once_to_a_cold_runtime_call() {
    let clif = stored_ref_clif(None);
    let mask: u64 = (0..=u8::MAX)
        .filter_map(ValueKind::new)
        .filter(|kind| kind.packs_into_ref())
        .fold(0, |mask, kind| mask | 1 << kind.tag());
    assert_eq!(
        stored_ref_call_blocks(&clif),
        [true],
        "one call, in a cold block:\n{clif}"
    );
    assert_eq!(clif.matches("brif ").count(), 1, "one branch:\n{clif}");
    assert!(
        clif.lines()
            .filter(|line| line.trim_start().starts_with("brif "))
            .all(|line| !line.contains('(')),
        "the branch carries no block argument:\n{clif}"
    );
    assert!(
        clif.contains(&format!("iconst.i64 {mask:#x}")),
        "the kinds that pack are one mask:\n{clif}"
    );
}

/// The machine code of a function that adds one to its argument and calls
/// nothing, compiled for `triple`.
fn code_of_a_function_that_calls_nothing(triple: &str) -> Vec<u8> {
    let triple: target_lexicon::Triple = triple.parse().expect("a target triple");
    let isa = cranelift_codegen::isa::lookup(triple.clone())
        .expect("the target is compiled into the test build")
        .finish(isa_flags(CodeHome::Executable, triple.architecture))
        .expect("the target's ISA");
    let mut func = ir::Function::with_name_signature(
        ir::UserFuncName::default(),
        Signature {
            params: vec![ir::AbiParam::new(types::I64)],
            returns: vec![ir::AbiParam::new(types::I64)],
            call_conv: isa.default_call_conv(),
        },
    );
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let argument = b.block_params(entry)[0];
    let answer = b.ins().iadd_imm_s(argument, 1);
    b.ins().return_(&[answer]);
    b.finalize(isa.frontend_config());
    let mut ctx = cranelift_codegen::Context::for_function(func);
    ctx.compile(&*isa, &mut Default::default())
        .expect("the function compiles")
        .code_buffer()
        .to_vec()
}

/// On aarch64 a function that calls nothing is its own instructions: here the
/// add and the return, eight bytes, with no frame record saved and restored
/// around them.
#[test]
fn an_aarch64_function_that_calls_nothing_has_no_frame_record() {
    let code = code_of_a_function_that_calls_nothing("aarch64-apple-darwin");
    assert_eq!(code.len(), 8, "the function is an add and a return: {code:02x?}");
}

/// On x86-64 every function saves the frame pointer first (`push rbp`), which
/// that backend's tail call relies on.
#[test]
fn an_x86_64_function_saves_its_frame_pointer() {
    let code = code_of_a_function_that_calls_nothing("x86_64-unknown-linux-gnu");
    assert_eq!(code[0], 0x55, "the function begins with `push rbp`: {code:02x?}");
}

/// The CLIF of a function of one parameter, a lambda's ref word, that returns
/// what `read` emits from it.
fn lambda_capture_clif(read: impl FnOnce(&mut CodegenFn<'_, '_, ObjectModule>, ir::Value) -> Vec<ir::Value>) -> String {
    use cranelift_codegen::ir::{Function, Signature, UserFuncName};
    use cranelift_codegen::isa::CallConv;
    let mut module = executable_module();
    let mut signature = Signature::new(CallConv::SystemV);
    signature.params.push(ir::AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::default(), signature);
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let closure_ref = b.block_params(entry)[0];
    let mut cache = CodegenCache::default();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let scope = SiteScope {
        sites: &sites,
        function: "test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let values = read(&mut body, closure_ref);
    for value in &values {
        let ty = body.b.func.dfg.value_type(*value);
        body.b.func.signature.returns.push(ir::AbiParam::new(ty));
    }
    body.b.ins().return_(&values);
    body.b.func.display().to_string()
}

/// A capture whose type travels as a ref admits no number, so its ref is its
/// word under its kind: no kind is tested for a slot to name, and nothing
/// selects between a slot address and the word.
#[test]
fn a_lambda_capture_that_travels_as_a_ref_is_its_word_under_its_kind() {
    let clif = lambda_capture_clif(|body, closure_ref| {
        vec![
            body.closure_capture_as_binding(closure_ref, 1, ArgRepr::ValueRef)
                .value(),
        ]
    });
    assert_eq!(ops(&clif, "select"), 0, "no slot address is chosen for a ref:\n{clif}");
    assert_eq!(ops(&clif, "uload8.i64"), 1, "the kind byte is read once:\n{clif}");
    let shift = format!("= {}", AnyValueRefPacking::current().tag_shift());
    assert!(
        clif.lines()
            .any(|line| line.contains(" = ishl ") && line.ends_with(&shift)),
        "the kind is moved into the tag field:\n{clif}"
    );
}

/// A capture that may be a number is answered as the word its slot holds and
/// the kind byte beside it, both loaded in place.
#[test]
fn a_lambda_capture_that_may_be_a_number_is_its_word_and_its_kind() {
    let clif = lambda_capture_clif(|body, closure_ref| {
        let LowerOut::Strict(CodegenValue::Stored { word, kind }) =
            body.closure_capture_in_lane(closure_ref, 0, ValueLane::Stored)
        else {
            panic!("the stored lane answers a pair")
        };
        vec![word, kind]
    });
    assert_eq!(
        ops(&clif, "select"),
        0,
        "nothing chooses between word and slot:\n{clif}"
    );
    assert_eq!(ops(&clif, "bor"), 0, "no ref is built:\n{clif}");
    assert_eq!(ops(&clif, "uload8.i64"), 1, "the kind byte is read:\n{clif}");
}

/// A capture a plan proves to be a float is one float load of its slot: the
/// kind byte is never read.
#[test]
fn a_lambda_capture_that_is_a_float_is_one_float_load() {
    let clif = lambda_capture_clif(|body, closure_ref| {
        vec![body.closure_capture_in_lane(closure_ref, 0, ValueLane::Float).value()]
    });
    assert_eq!(ops(&clif, "load.f64"), 1, "the slot is read as a float:\n{clif}");
    assert_eq!(ops(&clif, "uload8.i64"), 0, "the kind byte is not read:\n{clif}");
}
