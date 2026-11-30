use super::*;
use fz_runtime::counting::Counting;
use std::str::FromStr;

fn classify(target: &str, fields: [ExternTy; 2]) -> Result<[ir::Type; 2], CodegenError> {
    c_pair_return_types(&Triple::from_str(target).expect("valid target triple"), fields)
}

#[test]
fn x86_64_uses_each_field_natural_return_bank_on_linux_and_darwin() {
    for target in ["x86_64-unknown-linux-gnu", "x86_64-apple-darwin"] {
        assert_eq!(
            classify(target, [ExternTy::I64, ExternTy::Bool]).unwrap(),
            [types::I64, types::I64]
        );
        assert_eq!(
            classify(target, [ExternTy::I64, ExternTy::F64]).unwrap(),
            [types::I64, types::F64]
        );
        assert_eq!(
            classify(target, [ExternTy::F64, ExternTy::Bool]).unwrap(),
            [types::F64, types::I64]
        );
        assert_eq!(
            classify(target, [ExternTy::F64, ExternTy::F64]).unwrap(),
            [types::F64, types::F64]
        );
    }
}

#[test]
fn aarch64_only_uses_float_banks_for_a_float_hfa() {
    for target in ["aarch64-unknown-linux-gnu", "aarch64-apple-darwin"] {
        assert_eq!(
            classify(target, [ExternTy::F64, ExternTy::F64]).unwrap(),
            [types::F64, types::F64]
        );
        assert_eq!(
            classify(target, [ExternTy::I64, ExternTy::F64]).unwrap(),
            [types::I64, types::I64]
        );
        assert_eq!(
            classify(target, [ExternTy::F64, ExternTy::Bool]).unwrap(),
            [types::I64, types::I64]
        );
    }
}

#[test]
fn unsupported_target_abi_is_refused_before_emitting_a_call() {
    assert!(classify("x86_64-pc-windows-msvc", [ExternTy::I64, ExternTy::F64]).is_err());
    assert!(classify("x86_64-unknown-freebsd", [ExternTy::I64, ExternTy::F64]).is_err());
    assert!(classify("aarch64-pc-windows-msvc", [ExternTy::F64, ExternTy::I64]).is_err());
    assert!(classify("riscv64gc-unknown-linux-gnu", [ExternTy::I64, ExternTy::I64]).is_err());
}

/// Runs `read` against a lone variable bound to `value`, inside a function
/// that exists only to give the reader a builder.
fn read_var_as(
    value: impl FnOnce(&mut FunctionBuilder<'_>) -> CodegenValue,
    read: impl FnOnce(&mut CodegenFn<'_, '_, cranelift_object::ObjectModule>, &HashMap<u32, CodegenValue>),
) {
    use cranelift_module::{Module as _, default_libcall_names};
    let isa = super::super::host_isa_for(super::super::CodeHome::Executable);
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

/// An integer read of a float-lane value refuses, and so does a float read of
/// an integer-lane value: a lane is never reinterpreted as another.
#[test]
#[should_panic(expected = "cannot read raw i64 from non-integer value")]
fn a_float_lane_value_is_refused_by_the_integer_reader() {
    read_var_as(
        |b| CodegenValue::RawF64(b.ins().f64const(1.5)),
        |body, env| {
            body.as_raw_i64(env, 0);
        },
    );
}

#[test]
#[should_panic(expected = "cannot read raw f64 from non-float value")]
fn an_integer_lane_value_is_refused_by_the_float_reader() {
    read_var_as(
        |b| CodegenValue::RawInt(b.ins().iconst(types::I64, 1)),
        |body, env| {
            body.as_raw_f64(env, 0);
        },
    );
}

/// Calling an extern takes a near reference in an executable, but a near
/// address is pc-relative and cannot name a function in a shared library. A
/// function that both calls an extern and takes its address therefore holds
/// two references to it: a near one for the call and a far one for the address.
#[test]
fn an_extern_called_and_addressed_in_one_function_is_called_near_and_addressed_far() {
    use cranelift_module::{Module as _, default_libcall_names};
    let isa = super::super::host_isa_for(super::super::CodeHome::Executable);
    let object = cranelift_object::ObjectBuilder::new(isa, "extern_refs_test", default_libcall_names())
        .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    let mut fbctx = cranelift_frontend::FunctionBuilderContext::new();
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
    let eid = ExternId(0);
    let sig = body.jmod.make_signature();

    let called = extern_call_ref(&mut body, eid, "strlen", &sig).unwrap();
    let address = foreign_symbol_addr(&mut body, eid, "strlen").unwrap();
    let addressed = match body.b.func.dfg.insts[body.b.func.dfg.value_def(address).unwrap_inst()] {
        ir::InstructionData::FuncAddr { func_ref, .. } => func_ref,
        ref other => panic!("an extern's address is a func_addr, not {other:?}"),
    };

    let ext_funcs = &body.b.func.dfg.ext_funcs;
    assert!(ext_funcs[called].colocated);
    assert!(!ext_funcs[addressed].colocated);
}

/// Headers a binary can hold: every length bit set and clear, the clear
/// nibble, and the shared mark above the field.
fn binary_headers() -> Vec<u64> {
    let mut headers = vec![0, BITSTRING_HEADER_LEN_MASK, u64::MAX, !BITSTRING_HEADER_LEN_MASK];
    headers.extend((0..64).map(|bit| 1u64 << bit));
    headers.extend((0..64).map(|bit| (0x5a5a_5a5a_5a5a_5a50u64).rotate_left(bit)));
    headers
}

/// The length is the header's mask-then-shift; the emitted shift pair names
/// the same bits, whichever bits sit around the field.
#[test]
fn the_bit_len_shift_pair_extracts_the_field_the_mask_and_shift_names() {
    for header in binary_headers() {
        let by_mask = (header & BITSTRING_HEADER_LEN_MASK) >> BITSTRING_BIT_LEN_SHIFT;
        let by_shifts = (header << HEADER_BITS_ABOVE_LEN) >> HEADER_LEN_RIGHT_SHIFT;
        assert_eq!(by_shifts, by_mask, "header {header:#x}");
    }
}

/// A length read is two shifts and no mask, which the target lowers to one
/// bit-field extract.
#[test]
fn a_binary_length_read_is_a_shift_left_and_a_shift_right() {
    let mut ctx = cranelift_codegen::Context::new();
    let mut fbctx = cranelift_frontend::FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_param(entry, types::I64);
    b.switch_to_block(entry);
    let header = b.block_params(entry)[0];
    bit_len_of_header(&mut b, header);
    let opcodes: Vec<_> = b
        .func
        .layout
        .block_insts(entry)
        .map(|inst| b.func.dfg.insts[inst].opcode())
        .filter(|opcode| !matches!(opcode, ir::Opcode::Iconst))
        .collect();
    assert_eq!(opcodes, [ir::Opcode::Ishl, ir::Opcode::Ushr]);
}
