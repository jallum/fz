use super::*;

/// A cursor is the binary's reference word and its bit position, so a C
/// signature gives it two integer lanes: the count a runtime function such as
/// `fz_bitstring_byte_extent(u64, u64)` is declared with.
#[test]
fn a_binary_cursor_occupies_two_integer_lanes_of_a_c_signature() {
    let lanes: Vec<_> = ExternTy::BinaryCursor.param_lanes().collect();
    assert_eq!(lanes, [types::I64, types::I64]);
}

/// The lane count of a parameter is the word count its wire classes name, so
/// the signature and the argument list a call marshals cannot disagree.
#[test]
fn a_parameter_has_a_lane_for_each_word_it_is_passed_in() {
    for ty in [
        ExternTy::I64,
        ExternTy::I32,
        ExternTy::F64,
        ExternTy::Bool,
        ExternTy::Any,
        ExternTy::Binary,
        ExternTy::CString,
        ExternTy::BinaryCursor,
    ] {
        assert_eq!(ty.param_lanes().count(), ty.wire().count(), "{ty:?}");
    }
    assert_eq!(ExternTy::StoredValue.param_lanes().count(), 2);
}

/// A result carries no more words than a parameter of the same class does, and
/// none when it carries no value, so a signature built from either rule
/// cannot disagree with the call that fills it.
#[test]
fn a_result_has_the_lanes_of_the_words_it_comes_back_in() {
    assert_eq!(
        ExternTy::StoredValue.return_lanes().collect::<Vec<_>>(),
        [types::I64, types::I64]
    );
    assert_eq!(ExternTy::F64.return_lanes().collect::<Vec<_>>(), [types::F64]);
    assert_eq!(ExternTy::I32.return_lanes().collect::<Vec<_>>(), [types::I32]);
    assert_eq!(ExternTy::Any.return_lanes().count(), 1);
    assert_eq!(ExternTy::Unit.return_lanes().count(), 0);
    assert_eq!(ExternTy::Never.return_lanes().count(), 0);
}

mod stored_return {
    use super::*;
    use cranelift_codegen::ir::InstBuilder;
    use cranelift_frontend::FunctionBuilderContext;
    use cranelift_jit::JITModule;
    use cranelift_module::{Linkage, Module};
    use fz_runtime::any_value::{Stored, ValueKind};

    extern "C" fn answer_int(n: u64) -> Stored {
        Stored::of_parts(n, ValueKind::INT)
    }

    extern "C" fn answer_float(n: u64) -> Stored {
        Stored::of_parts(f64::from_bits(n).to_bits(), ValueKind::FLOAT)
    }

    extern "C" fn answer_atom(n: u64) -> Stored {
        Stored::of_parts(n, ValueKind::ATOM)
    }

    extern "C" fn answer_pid(n: u64) -> Stored {
        Stored::of_parts(n, ValueKind::PID)
    }

    type CallsThrough = unsafe extern "C" fn(callee: u64, argument: u64) -> Stored;

    /// A function `(callee, argument) -> (word, kind)` that calls `callee`
    /// through a signature whose results are `ExternTy::StoredValue`'s return
    /// lanes, under the host's default calling convention, and hands both
    /// results back. It is the shape the native extern call emits.
    fn compile_call_through_stored_signature(module: &mut JITModule) -> CallsThrough {
        let mut caller = module.make_signature();
        caller.params.extend([ir::AbiParam::new(types::I64); 2]);
        caller
            .returns
            .extend(ExternTy::StoredValue.return_lanes().map(ir::AbiParam::new));
        let id = module
            .declare_function("calls_through_stored_signature", Linkage::Export, &caller)
            .expect("declare the caller");
        let mut fbctx = FunctionBuilderContext::new();
        emit_fn_body(module, &mut fbctx, caller, id, |module, b| {
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let [callee, argument] = *b.block_params(entry) else {
                unreachable!("two parameters")
            };
            let mut callee_signature = module.make_signature();
            callee_signature.params.push(ir::AbiParam::new(types::I64));
            callee_signature
                .returns
                .extend(ExternTy::StoredValue.return_lanes().map(ir::AbiParam::new));
            let signature = b.import_signature(callee_signature);
            let call = b.ins().call_indirect(signature, callee, &[argument]);
            let results = b.inst_results(call).to_vec();
            b.ins().return_(&results);
        })
        .expect("define the caller");
        module.finalize_definitions().expect("finalize");
        // Safety: the body just emitted takes two words and returns two, which
        // is how the host's C convention spells this signature.
        unsafe { std::mem::transmute::<*const u8, CallsThrough>(module.get_finalized_function(id)) }
    }

    /// A declared extern that returns `stored_value` has two integer returns,
    /// which a C function answering a two-word `Stored` fills in the host's
    /// convention: x0:x1 on AArch64 and rax:rdx on x86-64. CI runs this under
    /// SysV x86-64 and a local macOS under apple_aarch64, so both conventions
    /// are checked where they run.
    #[test]
    fn two_integer_returns_read_the_word_and_kind_a_c_function_answers() {
        let mut module = JITModule::new(jit_builder());
        let call = compile_call_through_stored_signature(&mut module);
        let float = 2.5_f64;
        let cases: [(extern "C" fn(u64) -> Stored, u64, Stored); 4] = [
            (answer_int, 7, Stored::of_parts(7, ValueKind::INT)),
            (
                answer_float,
                float.to_bits(),
                Stored::of_parts(float.to_bits(), ValueKind::FLOAT),
            ),
            (answer_atom, 41, Stored::of_parts(41, ValueKind::ATOM)),
            (answer_pid, 0xabc, Stored::of_parts(0xabc, ValueKind::PID)),
        ];
        for (callee, argument, expected) in cases {
            let answered = unsafe { call(callee as usize as u64, argument) };
            assert_eq!(answered, expected, "kind {}", expected.kind);
        }
    }
}
