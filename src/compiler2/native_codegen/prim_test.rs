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

/// Compiles a one-argument function whose body `lower` builds from the argument
/// held as a raw integer, runs it on `argument` and answers the word it returns.
fn run_on_raw_int(
    argument: i64,
    lower: impl FnOnce(&mut CodegenFn<'_, '_, JitModuleOf>, ir::Value) -> ir::Value,
) -> i64 {
    use crate::ir_codegen::backend::{Backend, JitBackend};
    use cranelift_module::Module as _;
    use fz_runtime::pinned_abi;
    use fz_runtime::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, Node, Process};
    use std::{cell::RefCell, rc::Rc};
    let mut backend = JitBackend::new();
    let module = backend.module_mut();
    let mut ctx = module.make_context();
    let mut fbctx = cranelift_frontend::FunctionBuilderContext::new();
    let mut sig = module.make_signature();
    sig.params = vec![ir::AbiParam::new(types::I64)];
    sig.returns = vec![ir::AbiParam::new(types::I64)];
    ctx.func.signature = sig.clone();
    let sites = RefCell::new(SiteTable::declare(module, Counting::MEMORY).expect("declare the site counters"));
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let argument = b.block_params(entry)[0];
        let mut cache = CodegenCache::default();
        let scope = SiteScope {
            sites: &sites,
            function: "constant_compare",
        };
        let mut body = CodegenFn::new(&mut b, module, &mut cache, scope);
        let result = lower(&mut body, argument);
        body.b.ins().return_(&[result]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
    }
    let id = module
        .declare_function("constant_compare", cranelift_module::Linkage::Export, &sig)
        .expect("declare the function");
    module.define_function(id, &mut ctx).expect("define the function");
    sites.into_inner().define(module).expect("define the site counters");
    module.finalize_definitions().expect("finalize the function");
    let code = module.get_finalized_function(id);
    let schemas = Rc::new(RefCell::new(fz_runtime::heap::SchemaRegistry::new()));
    let mut process = Process::with_node(Rc::new(Node::empty()), schemas, 0, DEFAULT_REDUCTIONS_PER_QUANTUM);
    unsafe { pinned_abi::call1(code, &mut process, argument as u64) }
}

type JitModuleOf = <crate::ir_codegen::backend::JitBackend as crate::ir_codegen::backend::Backend>::Module;

/// A constant whose type was never recorded is an integer all the same: it
/// compares with a raw integer as that integer held raw does, for every
/// comparison, with the constant on either side. The comparison asks for no
/// one-word reference of an integer, which has none.
#[test]
fn an_integer_constant_of_no_recorded_type_compares_as_the_raw_integer_it_is() {
    let ops = [
        BinOp::Eq,
        BinOp::Neq,
        BinOp::Identical,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
    ];
    let constant = 2;
    for op in ops {
        for constant_on_right in [true, false] {
            for argument in [1, 2, 3] {
                let compare = |typed: bool| {
                    run_on_raw_int(argument, |body, raw| {
                        let raw_constant = body.b.ins().iconst(types::I64, constant);
                        let constant_value = if typed {
                            CodegenValue::RawInt(raw_constant)
                        } else {
                            CodegenValue::known(raw_constant, ValueKind::INT)
                        };
                        let (left, right) = if constant_on_right { (0, 1) } else { (1, 0) };
                        let var_env = HashMap::from_iter([(left, CodegenValue::RawInt(raw)), (right, constant_value)]);
                        let mut types = crate::compiler2::types::Types::new();
                        let value_types = HashMap::default();
                        let (a, b) = (Var(left), Var(right));
                        let out = match op {
                            BinOp::Eq | BinOp::Neq | BinOp::Identical => {
                                lower_eq_binop(body, &mut types, &value_types, &var_env, op, a, b, Var(2))
                            }
                            _ => lower_cmp_binop(body, &mut types, &value_types, &var_env, op, a, b, Var(2)),
                        }
                        .expect("a comparison of two integers lowers");
                        out.value()
                    })
                };
                assert_eq!(
                    compare(false),
                    compare(true),
                    "{op:?} on {argument} and the constant {constant}, constant on the right: {constant_on_right}"
                );
            }
        }
    }
}

/// How a raw scalar of a given kind is held: as a constant of no recorded
/// type (`Known`) or as the unboxed lane value (`Raw`).
#[derive(Clone, Copy, Debug)]
enum Held {
    KnownInt,
    KnownAtom,
    RawInt,
    RawAtom,
}

const HELD: [Held; 4] = [Held::KnownInt, Held::KnownAtom, Held::RawInt, Held::RawAtom];

impl Held {
    fn kind(self) -> ValueKind {
        match self {
            Held::KnownInt | Held::RawInt => ValueKind::INT,
            Held::KnownAtom | Held::RawAtom => ValueKind::ATOM,
        }
    }

    fn bind(self, word: ir::Value) -> CodegenValue {
        match self {
            Held::KnownInt => CodegenValue::known(word, ValueKind::INT),
            Held::KnownAtom => CodegenValue::known(word, ValueKind::ATOM),
            Held::RawInt => CodegenValue::RawInt(word),
            Held::RawAtom => CodegenValue::RawAtom(word),
        }
    }
}

const EQUALITIES: [BinOp; 3] = [BinOp::Eq, BinOp::Neq, BinOp::Identical];

fn lowers_equality_of(
    body: &mut CodegenFn<'_, '_, impl cranelift_module::Module>,
    op: BinOp,
    (left, left_word): (Held, ir::Value),
    (right, right_word): (Held, ir::Value),
) -> LowerOut {
    let var_env = HashMap::from_iter([(0, left.bind(left_word)), (1, right.bind(right_word))]);
    let mut types = crate::compiler2::types::Types::new();
    lower_eq_binop(
        body,
        &mut types,
        &HashMap::default(),
        &var_env,
        op,
        Var(0),
        Var(1),
        Var(2),
    )
    .expect("an equality of two raw scalars lowers")
}

/// Two raw scalars are decided where they are held: the words are compared, or
/// the kinds already say they differ. Neither asks the runtime, whichever way
/// each scalar is held and whichever equality is asked.
#[test]
fn an_equality_of_two_raw_scalars_calls_no_runtime_function() {
    for left in HELD {
        for right in HELD {
            for op in EQUALITIES {
                read_var_as(
                    |b| CodegenValue::RawInt(b.ins().iconst(types::I64, 0)),
                    |body, _| {
                        let (l, r) = (body.b.ins().iconst(types::I64, 3), body.b.ins().iconst(types::I64, 3));
                        lowers_equality_of(body, op, (left, l), (right, r));
                        let func = &body.b.func;
                        let calls = func
                            .layout
                            .blocks()
                            .flat_map(|block| func.layout.block_insts(block))
                            .filter(|inst| func.dfg.insts[*inst].opcode().is_call())
                            .count();
                        assert_eq!(calls, 0, "{op:?} of {left:?} and {right:?} calls the runtime");
                    },
                );
            }
        }
    }
}

/// Two raw scalars are equal exactly when their kinds and words are: `1` is
/// not `:a` however the atom's word compares, under `==` and `===` alike; `!=`
/// answers the opposite.
#[test]
fn an_equality_of_two_raw_scalars_is_equal_when_kind_and_word_are() {
    let (true_word, false_word) = (TRUE_ATOM_ID as i64, FALSE_ATOM_ID as i64);
    for left in HELD {
        for right in HELD {
            for op in EQUALITIES {
                for (left_word, right_word) in [(3, 3), (3, 4)] {
                    let equal = left.kind() == right.kind() && left_word == right_word;
                    let wanted = if matches!(op, BinOp::Eq | BinOp::Identical) {
                        equal
                    } else {
                        !equal
                    };
                    let answer = run_on_raw_int(0, |body, _| {
                        let l = body.b.ins().iconst(types::I64, left_word);
                        let r = body.b.ins().iconst(types::I64, right_word);
                        lowers_equality_of(body, op, (left, l), (right, r)).value()
                    });
                    assert_eq!(
                        answer,
                        if wanted { true_word } else { false_word },
                        "{op:?} of {left:?} {left_word} and {right:?} {right_word}"
                    );
                }
            }
        }
    }
}
