//! The emitters answer what the runtime's `bs_field_end` and `fz_bs_read_int_ref`
//! answer, which is what the interpreter runs: a field the runtime says ends at
//! a position fits and next is that position, and a field it refuses does not
//! fit. Each case compiles the emitters into a function and calls it on the
//! same field, position and binary the runtime is asked about.

use super::*;
use crate::compiler2::native_codegen::clif::jit_builder;
use crate::compiler2::native_codegen::prim::emit_binary_base;
use cranelift_codegen::ir::{self, AbiParam, InstBuilder, MemFlagsData, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{Linkage, Module};
use fz_runtime::heap::{Heap, SchemaRegistry};
use fz_runtime::ir_runtime::{bs_field_end, fz_bs_read_float_ref, fz_bs_read_int_ref};
use std::cell::RefCell;
use std::rc::Rc;

const NO_END: i64 = -1;

/// How a case names its size: not at all, as a literal the code knows, or as an
/// operand the function is handed.
#[derive(Clone, Copy, Debug)]
enum SizeKind {
    Absent,
    Literal(u32),
    Runtime,
}

#[derive(Clone, Copy, Debug)]
struct Case {
    ty: BitType,
    size: SizeKind,
    unit: Option<u32>,
    signed: bool,
    endian: Endian,
    is_last: bool,
}

type Extent = extern "C" fn(size: u64, pos: u64, bit_len: u64, out: *mut [i64; 2]);

struct Compiled {
    module: JITModule,
    next: u32,
}

impl Compiled {
    fn new() -> Self {
        Self {
            module: JITModule::new(jit_builder()),
            next: 0,
        }
    }

    fn define(&mut self, build: impl FnOnce(&mut FunctionBuilder<'_>, &[ir::Value])) -> cranelift_module::FuncId {
        let mut ctx = self.module.make_context();
        let mut fbctx = FunctionBuilderContext::new();
        let mut sig = self.module.make_signature();
        sig.params.extend([AbiParam::new(types::I64); 4]);
        ctx.func.signature = sig.clone();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let params = b.block_params(entry).to_vec();
            build(&mut b, &params);
            b.ins().return_(&[]);
            b.finalize(self.module.target_config());
        }
        let name = format!("bit_match_parity_{}", self.next);
        self.next += 1;
        let id = self
            .module
            .declare_function(&name, Linkage::Export, &sig)
            .expect("declare the test function");
        self.module
            .define_function(id, &mut ctx)
            .expect("define the test function");
        self.module.clear_context(&mut ctx);
        id
    }

    /// A function of (size, pos, bit_len, out) that stores, through `out`, whether
    /// the field fits and where it ends.
    fn extent(&mut self, case: Case) -> cranelift_module::FuncId {
        self.define(|b, params| {
            let &[size, pos, bit_len, out] = params else {
                unreachable!("four parameters")
            };
            let field = OperandField {
                ty: case.ty,
                size: match case.size {
                    SizeKind::Absent => None,
                    SizeKind::Literal(n) => Some(SizeOperand::Literal(n)),
                    SizeKind::Runtime => Some(SizeOperand::Runtime(size)),
                },
                endian: case.endian,
                signed: case.signed,
                unit: case.unit,
                is_last: case.is_last,
            };
            let fits = field_fits(b, pos, bit_len, &field);
            let fits = b.ins().uextend(types::I64, fits);
            let reaches_end = field.size.is_none() && matches!(case.ty, BitType::Binary | BitType::Bits);
            let end = if reaches_end {
                bit_len
            } else {
                match match_field_extent(b, &field) {
                    MatchExtent::Bits(_) => field_next(b, pos, &field),
                    _ => pos,
                }
            };
            b.ins().store(MemFlagsData::trusted(), fits, out, 0);
            b.ins().store(MemFlagsData::trusted(), end, out, 8);
        })
    }
}

fn literal_binary(heap: &mut Heap, bit_len: u64) -> u64 {
    let bytes: Vec<u8> = (0..bit_len.div_ceil(8))
        .map(|i| (i as u8).wrapping_mul(37) ^ 0xa5)
        .collect();
    heap.alloc_bitstring(&bytes, bit_len).ref_word().raw_word()
}

/// A binary whose every byte is 1, which every 16, 32 and 64-bit pattern reads
/// as a finite float: the emitters ask a float's width alone, so the bounds
/// matrix compares them with the runtime where the runtime's finite test never
/// answers differently.
fn finite_float_binary(heap: &mut Heap, bit_len: u64) -> u64 {
    let bytes = vec![1u8; bit_len.div_ceil(8) as usize];
    heap.alloc_bitstring(&bytes, bit_len).ref_word().raw_word()
}

fn heap() -> Heap {
    Heap::new(1 << 16, Rc::new(RefCell::new(SchemaRegistry::new())))
}

const SIZES: [u32; 10] = [0, 1, 7, 8, 16, 32, 33, 64, 65, 100];
const UNITS: [Option<u32>; 4] = [None, Some(1), Some(8), Some(32)];
const BIT_LENS: [u64; 9] = [0, 1, 7, 8, 24, 33, 64, 65, 200];

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for ty in [BitType::Integer, BitType::Float, BitType::Binary, BitType::Bits] {
        for unit in UNITS {
            for (signed, endian) in [(false, Endian::Big), (true, Endian::Little), (false, Endian::Native)] {
                for is_last in [false, true] {
                    let sizes = std::iter::once(SizeKind::Absent)
                        .chain(std::iter::once(SizeKind::Runtime))
                        .chain(SIZES.iter().map(|n| SizeKind::Literal(*n)));
                    for size in sizes {
                        cases.push(Case {
                            ty,
                            size,
                            unit,
                            signed,
                            endian,
                            is_last,
                        });
                    }
                }
            }
        }
    }
    cases
}

fn sizes_asked(case: Case) -> Vec<u32> {
    match case.size {
        SizeKind::Absent => vec![0],
        SizeKind::Literal(n) => vec![n],
        SizeKind::Runtime => SIZES.to_vec(),
    }
}

/// A field fits where the runtime says it ends, and its next position is that
/// end, for every kind, size, unit, sign, byte order, position and length.
#[test]
fn the_bounds_emitters_answer_what_the_runtimes_field_end_answers() {
    let mut jit = Compiled::new();
    let all = cases();
    let ids: Vec<_> = all.iter().map(|case| jit.extent(*case)).collect();
    jit.module.finalize_definitions().expect("finalize the test functions");
    let mut heap = heap();
    let sources: Vec<(u64, u64)> = BIT_LENS
        .iter()
        .map(|bit_len| (*bit_len, literal_binary(&mut heap, *bit_len)))
        .collect();
    let finite_floats: Vec<(u64, u64)> = BIT_LENS
        .iter()
        .map(|bit_len| (*bit_len, finite_float_binary(&mut heap, *bit_len)))
        .collect();

    let mut compared = 0;
    for (case, id) in all.iter().zip(ids) {
        let code = jit.module.get_finalized_function(id);
        let compiled: Extent = unsafe { std::mem::transmute(code) };
        let spec = fz_bs_field_spec(
            case.ty.tag(),
            !matches!(case.size, SizeKind::Absent) as u32,
            case.unit.unwrap_or(case.ty.default_unit()),
            case.endian.tag(),
            case.signed as u32,
            case.is_last as u32,
        );
        let sources = if case.ty == BitType::Float {
            &finite_floats
        } else {
            &sources
        };
        for size in sizes_asked(*case) {
            let width = if matches!(case.size, SizeKind::Absent) {
                8
            } else {
                u64::from(size)
            } * u64::from(case.unit.unwrap_or(1));
            if case.ty == BitType::Integer && fz_runtime::bitstr::integer_needs_range_check(width, case.signed) {
                continue;
            }
            for (bit_len, source) in sources {
                for pos in (0..=*bit_len).filter(|pos| [0, 1, 3, 8, 11].contains(pos) || pos + 8 > *bit_len) {
                    let mut answer = [0i64; 2];
                    compiled(u64::from(size), pos, *bit_len, &mut answer);
                    let wanted = bs_field_end(spec, size, pos, *source);
                    let fits = answer[0] & 1 == 1;
                    assert_eq!(
                        fits,
                        wanted.is_some(),
                        "{case:?} size {size} at bit {pos} of {bit_len}: the runtime ends it at {wanted:?}"
                    );
                    if let Some(end) = wanted {
                        assert_eq!(
                            answer[1] as u64, end,
                            "{case:?} size {size} at bit {pos} of {bit_len}: the next position"
                        );
                    }
                    compared += 1;
                }
            }
        }
    }
    assert!(compared > 100_000, "the matrix compares {compared} questions");
}

/// A value that is not a binary has the length -1, which no sized field fits.
#[test]
fn a_length_of_minus_one_fits_no_sized_field() {
    let mut jit = Compiled::new();
    let sized: Vec<Case> = cases()
        .into_iter()
        .filter(|case| !matches!(case.size, SizeKind::Absent) && matches!(case.ty, BitType::Integer | BitType::Float))
        .collect();
    let ids: Vec<_> = sized.iter().map(|case| jit.extent(*case)).collect();
    jit.module.finalize_definitions().expect("finalize the test functions");
    for (case, id) in sized.iter().zip(ids) {
        let compiled: Extent = unsafe { std::mem::transmute(jit.module.get_finalized_function(id)) };
        for size in sizes_asked(*case) {
            let mut answer = [0i64; 2];
            compiled(u64::from(size), 0, NO_END as u64, &mut answer);
            assert_eq!(answer[0] & 1, 0, "{case:?} size {size} fits a length of -1");
        }
    }
}

type Read = extern "C" fn(source: u64, pos: u64, bytes: u64, out: *mut [i64; 2]);

/// A whole-byte integer is the bytes the runtime reads, on a byte boundary and
/// off it, and a load at a fixed byte offset is the read at that bit.
#[test]
fn the_byte_loads_read_what_the_runtime_reads() {
    let mut jit = Compiled::new();
    let mut ids = Vec::new();
    for bytes in 1u8..=7 {
        ids.push((
            bytes,
            jit.define(|b, params| {
                let &[source, pos, _, out] = params else {
                    unreachable!("four parameters")
                };
                let base = emit_binary_base(b, source);
                let at_bit = int_read_at_bit(b, base, pos, bytes);
                let byte_pos = b.ins().ushr_imm_u(pos, 3);
                let from_first_byte = big_endian_load_at(b, base, byte_pos, bytes);
                b.ins().store(MemFlagsData::trusted(), at_bit, out, 0);
                b.ins().store(MemFlagsData::trusted(), from_first_byte, out, 8);
            }),
        ));
    }
    jit.module.finalize_definitions().expect("finalize the test functions");
    let mut heap = heap();
    let source = literal_binary(&mut heap, 20 * 8);
    for (bytes, id) in ids {
        let compiled: Read = unsafe { std::mem::transmute(jit.module.get_finalized_function(id)) };
        let spec = fz_bs_field_spec(0, 1, 8, Endian::Big.tag(), 0, 0);
        for pos in 0..=(20 - u64::from(bytes) - 1) * 8 {
            let mut answer = [0i64; 2];
            compiled(source, pos, 0, &mut answer);
            let wanted = fz_bs_read_int_ref(source, pos, spec, u32::from(bytes));
            assert_eq!(answer[0], wanted, "{bytes} bytes at bit {pos}");
            if pos % 8 == 0 {
                assert_eq!(answer[1], wanted, "{bytes} bytes loaded at byte {}", pos / 8);
            }
        }
    }
}

/// `big_endian_load` at a byte offset the code does not know when it is emitted.
fn big_endian_load_at(b: &mut FunctionBuilder<'_>, base: ir::Value, byte_pos: ir::Value, bytes: u8) -> ir::Value {
    let address = b.ins().iadd(base, byte_pos);
    big_endian_load(b, address, 0, bytes)
}

/// The value of a float at a known byte offset, and whether it is finite.
fn float_reader(jit: &mut Compiled, byte_offset: u32, bits: u8, endian: Endian) -> cranelift_module::FuncId {
    jit.define(|b, params| {
        let &[source, _, _, out] = params else {
            unreachable!("four parameters")
        };
        let base = emit_binary_base(b, source);
        let float = float_read_at_byte(b, base, byte_offset, bits, endian);
        let word = b.ins().bitcast(types::I64, MemFlagsData::new(), float);
        let finite = float_is_finite(b, float);
        let finite = b.ins().uextend(types::I64, finite);
        b.ins().store(MemFlagsData::trusted(), word, out, 0);
        b.ins().store(MemFlagsData::trusted(), finite, out, 8);
    })
}

/// The inline float read is the runtime decoder: it reads the same value from
/// the same bytes in each byte order and at each byte offset, and it calls a
/// float finite exactly when the runtime holds the field.
#[test]
fn the_inline_float_read_is_the_runtimes_decoder_including_what_it_refuses() {
    let patterns64: [f64; 12] = [
        1.5,
        -0.0,
        0.0,
        5e-324,
        -5e-324,
        f64::MAX,
        f64::MIN_POSITIVE,
        0.1,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff0_0000_0000_0001),
    ];
    let patterns32: [f32; 11] = [
        1.5,
        -0.0,
        0.0,
        1e-45,
        f32::MAX,
        f32::MIN_POSITIVE,
        0.1,
        f32::NAN,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::from_bits(0x7f80_0001),
    ];
    let mut jit = Compiled::new();
    let mut readers = Vec::new();
    for (bits, endian, byte_offset) in [32u8, 64]
        .into_iter()
        .flat_map(|bits| [Endian::Big, Endian::Little, Endian::Native].map(move |endian| (bits, endian)))
        .flat_map(|(bits, endian)| [0u32, 1, 3].map(move |offset| (bits, endian, offset)))
    {
        readers.push((
            bits,
            endian,
            byte_offset,
            float_reader(&mut jit, byte_offset, bits, endian),
        ));
    }
    jit.module.finalize_definitions().expect("finalize the test functions");
    let mut heap = heap();
    let mut compared = 0;
    for (bits, endian, byte_offset, id) in readers {
        let compiled: Read = unsafe { std::mem::transmute(jit.module.get_finalized_function(id)) };
        let spec = fz_bs_field_spec(BitType::Float.tag(), 1, 1, endian.tag(), 0, 0);
        let words: Vec<u64> = match bits {
            64 => patterns64.iter().map(|f| f.to_bits()).collect(),
            _ => patterns32.iter().map(|f| u64::from(f.to_bits())).collect(),
        };
        for word in words {
            let field = match (bits, endian.is_big()) {
                (64, true) => word.to_be_bytes().to_vec(),
                (64, false) => word.to_le_bytes().to_vec(),
                (_, true) => (word as u32).to_be_bytes().to_vec(),
                (_, false) => (word as u32).to_le_bytes().to_vec(),
            };
            let mut bytes = vec![0xa5u8; byte_offset as usize];
            bytes.extend(field);
            bytes.extend([0x5a; 2]);
            let bit_len = bytes.len() as u64 * 8;
            let source = heap.alloc_bitstring(&bytes, bit_len).ref_word().raw_word();
            let mut answer = [0i64; 2];
            compiled(source, 0, 0, &mut answer);
            let pos = u64::from(byte_offset) * 8;
            let held = bs_field_end(spec, u32::from(bits), pos, source);
            let finite = answer[1] & 1 == 1;
            assert_eq!(
                finite,
                held.is_some(),
                "{bits} bits {endian:?} at byte {byte_offset}: {word:#x}"
            );
            if finite {
                let wanted = fz_bs_read_float_ref(source, pos, spec, u32::from(bits));
                assert_eq!(
                    answer[0] as u64,
                    wanted.to_bits(),
                    "{bits} bits {endian:?} at byte {byte_offset}: {word:#x}"
                );
            }
            compared += 1;
        }
    }
    assert!(compared > 150, "{compared} reads compared");
}
