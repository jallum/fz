use super::*;
use crate::any_value::{
    AnyValue, AnyValueRef, AnyValueRefPacking, EMPTY_LIST_BITS, SlotLayout, ValueKind, heap_object_word,
    lambda_size_for_count, list_addr_from_tagged, map_count, map_entry, struct_is_shared,
};
use crate::bits::{BINVIEW_BYTES, Bin};
use crate::exec_ctx::Argv;
use crate::heap::{Schema, SchemaRegistry};
use crate::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, Process, YIELD_REASON_REDUCTIONS};
use crate::resource::ResourceHandle;
use std::cell::RefCell;
use std::rc::Rc;

/// Run `f` with a fresh Process. The process is threaded explicitly — the
/// runtime no longer has an ambient `CURRENT_PROCESS`, so BIFs and helpers
/// take it as a parameter.
fn with_process<R>(f: impl FnOnce(&mut Process) -> R) -> R {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut proc = Box::new(Process::new(schemas));
    f(&mut proc)
}

#[test]
fn scheduler_exports_forward_exact_words_and_send_forwards_the_message_as_its_word_and_kind() {
    #[derive(Default)]
    struct Calls {
        closure: u64,
        receiver: u32,
        message: Option<Stored>,
    }

    extern "C" fn spawn(_sender: *mut Process, scheduler: *mut (), closure: u64) -> u32 {
        let calls = unsafe { &mut *(scheduler as *mut Calls) };
        calls.closure = closure;
        37
    }

    extern "C" fn send(_sender: *mut Process, scheduler: *mut (), receiver: u32, word: u64, kind: u64) {
        let calls = unsafe { &mut *(scheduler as *mut Calls) };
        calls.receiver = receiver;
        calls.message = Some(Stored { word, kind });
    }

    with_process(|process| {
        let process_ptr = process as *mut Process;
        let closure = process
            .heap
            .alloc_list_cons_int(1, AnyValueRef::empty_list())
            .expect("representative boxed closure lane")
            .raw_word();
        let mut calls = Calls::default();
        let mut ctx = ExecCtx {
            scheduler: &mut calls as *mut Calls as *mut (),
            spawn: Some(spawn),
            send: Some(send),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;

        assert_eq!(fz_spawn(process_ptr, closure), 37);
        let number = Stored::of(AnyValue::Int(41));
        fz_send(process_ptr, 41, number.word, number.kind);
        assert_eq!(calls.closure, closure);
        assert_eq!(calls.receiver, 41);
        assert_eq!(calls.message, Some(number), "a number is sent as its word and kind");
    });
}

#[test]
fn total_arithmetic_exports_return_initialized_result_and_canonical_status_at_boundaries() {
    assert_eq!(
        fz_op_neg_i(i64::MIN),
        FzIntegerArithmeticResult {
            result: i64::MIN,
            failed: 1,
        }
    );
    assert_eq!(
        fz_op_add_ii(i64::MAX, 1),
        FzIntegerArithmeticResult {
            result: i64::MIN,
            failed: 1,
        }
    );
    assert_eq!(
        fz_op_sub_ii(i64::MIN, 1),
        FzIntegerArithmeticResult {
            result: i64::MAX,
            failed: 1,
        }
    );
    assert_eq!(
        fz_op_mul_ii(i64::MAX, 2),
        FzIntegerArithmeticResult { result: -2, failed: 1 }
    );
    assert_eq!(fz_op_div_ii(1, 0), FzIntegerArithmeticResult { result: 0, failed: 1 });
    assert_eq!(
        fz_op_div_ii(i64::MIN, -1),
        FzIntegerArithmeticResult { result: 0, failed: 1 }
    );
    assert_eq!(fz_op_rem_ii(1, 0), FzIntegerArithmeticResult { result: 0, failed: 1 });
    assert_eq!(
        fz_op_rem_ii(i64::MIN, -1),
        FzIntegerArithmeticResult { result: 0, failed: 0 }
    );
    for failed in [
        fz_op_add_ff(f64::MAX, f64::MAX),
        fz_op_div_ii_to_float(1, 0),
        fz_op_div_ii_to_float(1, -0),
        fz_op_div_ff(1.0, -0.0),
        fz_op_rem_ff(1.0, 0.0),
    ] {
        assert_eq!(failed, FzFloatArithmeticResult { result: 0.0, failed: 1 });
    }
    assert_eq!(
        fz_op_rem_ff(-7.5, 2.0),
        FzFloatArithmeticResult {
            result: -1.5,
            failed: 0
        }
    );
    assert_eq!(fz_op_neg_f(0.0).to_bits(), (-0.0f64).to_bits());
}

/// Intent: `abs` and the float-to-integer conversions report failure exactly
/// where the answer does not fit a 64-bit integer, and answer as Elixir does
/// everywhere else: half away from zero, and `-0.0` as zero.
#[test]
fn abs_and_float_conversions_fail_only_outside_the_integer_range() {
    let ok = |result| FzIntegerArithmeticResult { result, failed: 0 };
    let failed = FzIntegerArithmeticResult { result: 0, failed: 1 };
    assert_eq!(fz_op_abs_i(-3), ok(3));
    assert_eq!(fz_op_abs_i(i64::MAX), ok(i64::MAX));
    assert_eq!(
        fz_op_abs_i(i64::MIN),
        FzIntegerArithmeticResult {
            result: i64::MIN,
            failed: 1
        }
    );
    assert_eq!(fz_op_abs_f(-0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(fz_op_abs_f(-2.5), 2.5);

    assert_eq!(fz_op_round_f(2.5), ok(3));
    assert_eq!(fz_op_round_f(-2.5), ok(-3));
    assert_eq!(fz_op_round_f(0.5), ok(1));
    assert_eq!(fz_op_round_f(-0.5), ok(-1));
    assert_eq!(fz_op_round_f(-0.0), ok(0));
    assert_eq!(fz_op_trunc_f(-2.7), ok(-2));
    assert_eq!(fz_op_trunc_f(-0.5), ok(0));
    assert_eq!(fz_op_floor_f(-2.5), ok(-3));
    assert_eq!(fz_op_floor_f(2.5), ok(2));
    assert_eq!(fz_op_ceil_f(-0.5), ok(0));
    assert_eq!(fz_op_ceil_f(2.5), ok(3));

    assert_eq!(fz_op_trunc_f(-9223372036854775808.0), ok(i64::MIN));
    assert_eq!(fz_op_trunc_f(9223372036854774784.0), ok(9223372036854774784));
    for outside in [9223372036854775808.0, -9223372036854777856.0, 1.0e300, -1.0e300] {
        assert_eq!(fz_op_trunc_f(outside), failed, "{outside}");
        assert_eq!(fz_op_round_f(outside), failed, "{outside}");
        assert_eq!(fz_op_floor_f(outside), failed, "{outside}");
        assert_eq!(fz_op_ceil_f(outside), failed, "{outside}");
    }
    assert_eq!(fz_op_round_f(9223372036854775807.5), failed);
}

fn map_int_value_by_atom_name(process: &Process, map_ref_word: u64, name: &str) -> i64 {
    let map_ref = AnyValueRef::from_raw_word(map_ref_word).expect("stats map ref");
    let map_addr = map_ref.map_addr().expect("stats map addr");
    let count = unsafe { map_count(map_addr as *const u8) };
    for i in 0..count {
        let (key, value) = unsafe { map_entry(map_addr as *const u8, i) };
        if key.kind() == ValueKind::ATOM && process.node.atom_name(key.raw() as u32).as_deref() == Some(name) {
            if let AnyValue::Int(value) = value {
                return value;
            }
            panic!("stats key {name} was not an integer: {value:?}");
        }
    }
    panic!("stats key {name} not found");
}

fn range_ref(process: &mut Process, first: i64, last: i64, step: i64) -> u64 {
    let schema_id = process.heap.register_schema(Schema::range());
    let p = process.heap.alloc_struct(schema_id);
    unsafe { process.heap.write_field_slot(p, 0, AnyValue::int(first)) };
    unsafe { process.heap.write_field_slot(p, 8, AnyValue::int(last)) };
    unsafe { process.heap.write_field_slot(p, 16, AnyValue::int(step)) };
    AnyValueRef::from_heap_object(ValueKind::STRUCT, p)
        .expect("range ref")
        .raw_word()
}

#[test]
fn range_constructor_reuses_schema_and_renders_like_elixir() {
    with_process(|process| {
        let process_ptr = process as *mut Process;

        let ascending = range_ref(process, 1, 10, 1);
        let stepped = range_ref(process, 1, 10, 2);
        let descending = range_ref(process, 10, 1, -1);

        assert_eq!(
            process.heap.schemas_registry().borrow().len(),
            crate::heap::SchemaRegistry::new().len() + 1,
            "all ranges share the canonical Range schema"
        );
        assert_eq!(
            render_value(
                process_ptr,
                AnyValue::from_ref(AnyValueRef::from_raw_word(ascending).unwrap()).unwrap()
            ),
            "1..10"
        );
        assert_eq!(
            render_value(
                process_ptr,
                AnyValue::from_ref(AnyValueRef::from_raw_word(stepped).unwrap()).unwrap()
            ),
            "1..10//2"
        );
        assert_eq!(
            render_value(
                process_ptr,
                AnyValue::from_ref(AnyValueRef::from_raw_word(descending).unwrap()).unwrap()
            ),
            "10..1//-1"
        );
    });
}

#[test]
fn range_equality_comes_from_struct_fields() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        let a = range_ref(process, 1, 3, 1);
        let b = range_ref(process, 1, 3, 1);
        let c = range_ref(process, 1, 3, 2);

        let [b_word, b_kind] = stored(AnyValue::from_ref(AnyValueRef::from_raw_word(b).unwrap()).unwrap());
        let [a_word, a_kind] = stored(AnyValue::from_ref(AnyValueRef::from_raw_word(a).unwrap()).unwrap());
        let [c_word, c_kind] = stored(AnyValue::from_ref(AnyValueRef::from_raw_word(c).unwrap()).unwrap());

        assert_eq!(fz_value_eq_ref(process_ptr, a_word, a_kind, b_word, b_kind), 1);
        assert_eq!(fz_value_eq_ref(process_ptr, a_word, a_kind, c_word, c_kind), 0);
    });
}

#[test]
fn system_alloc_stats_returns_pre_materialization_snapshot() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut proc_owned = Process::new(schemas);
    let process = &mut proc_owned;
    let _ = process.heap.alloc_list_cons_slot(AnyValue::int(1), EMPTY_LIST_BITS);

    let stats_ref = fz_system_alloc_stats(process);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "allocs"), 1);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "list_cons_allocs"), 1);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "map_allocs"), 0);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "scheduler_yields"), 0);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "interpreter_yields"), 0);
    assert_eq!(
        map_int_value_by_atom_name(process, stats_ref, "reductions_remaining"),
        DEFAULT_REDUCTIONS_PER_QUANTUM as i64
    );
    assert_eq!(
        map_int_value_by_atom_name(process, stats_ref, "reductions_per_quantum"),
        DEFAULT_REDUCTIONS_PER_QUANTUM as i64
    );
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "reductions_executed"), 0);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "reduction_yields"), 0);
    assert_eq!(map_int_value_by_atom_name(process, stats_ref, "yield_reasons"), 0);
    assert_eq!(
        map_int_value_by_atom_name(process, stats_ref, "max_yield_continuation_bytes"),
        0
    );
    assert_eq!(
        map_int_value_by_atom_name(process, stats_ref, "min_yield_continuation_margin_before_bytes",),
        0
    );
    assert_eq!(
        map_int_value_by_atom_name(process, stats_ref, "min_yield_continuation_margin_after_bytes"),
        0
    );

    // The map the call returns is allocated after its snapshot: the heap now
    // counts the map's own objects, which the returned `map_allocs` and
    // `allocs` did not. How many objects the map takes depends on its size, so
    // the test states the relation, not a count.
    let after = process.heap.node.alloc_stats();
    assert_eq!(after.list_cons.allocs, 1);
    assert!(
        after.map.allocs >= 1,
        "the returned map is allocated after the snapshot"
    );
    assert_eq!(
        after.total.allocs,
        after.list_cons.allocs + after.map.allocs,
        "the cons and the map's objects are the only allocations"
    );
}

/// Valid UTF-8 byte-aligned bitstring → 1.
#[test]
fn fz_bitstring_valid_utf8_accepts_byte_aligned_utf8() {
    with_process(|process| {
        let bytes = "héllo".as_bytes();
        let bits = fz_alloc_bitstring_const(
            process,
            bytes.as_ptr() as u64,
            bytes.len() as u64,
            (bytes.len() * 8) as u64,
        );
        assert_eq!(fz_bitstring_valid_utf8(bits), 1);
    });
}

#[test]
fn utf8_prefix_names_the_first_impossible_byte() {
    let cases: &[(&[u8], Result<usize, usize>)] = &[
        (&[], Ok(0)),
        (&[0x7f], Ok(1)),
        (&[0xc2, 0x80], Ok(2)),
        (&[0xe0, 0xa0, 0x80], Ok(3)),
        (&[0xed, 0x9f, 0xbf], Ok(3)),
        (&[0xf0, 0x90, 0x80, 0x80], Ok(4)),
        (&[0xf4, 0x8f, 0xbf, 0xbf], Ok(4)),
        (&[0x80], Err(0)),
        (&[0xc0, 0x80], Err(0)),
        (&[0xc2, b'A'], Err(1)),
        (&[0xe0, 0x80, 0x80], Err(1)),
        (&[0xed, 0xa0, 0x80], Err(1)),
        (&[0xe1, 0x80, b'A'], Err(2)),
        (&[0xf0, 0x80, 0x80, 0x80], Err(1)),
        (&[0xf4, 0x90, 0x80, 0x80], Err(1)),
        (&[0xf1, 0x80, 0x80, b'A'], Err(3)),
        (&[0xc2], Err(1)),
        (&[0xe1, 0x80], Err(2)),
    ];

    for &(bytes, expected) in cases {
        assert_eq!(utf8_prefix(bytes), expected, "bytes={bytes:?}");
    }
}

#[test]
fn utf8_prefix_accepts_every_unicode_scalar() {
    let mut buffer = [0; 4];
    for scalar in 0..=char::MAX as u32 {
        let Some(codepoint) = char::from_u32(scalar) else {
            continue;
        };
        let encoded = codepoint.encode_utf8(&mut buffer);
        assert_eq!(utf8_prefix(encoded.as_bytes()), Ok(encoded.len()), "U+{scalar:04X}");
    }
}

#[test]
fn utf8_scalar_at_reads_every_unicode_scalar_at_any_bit_offset() {
    let mut buffer = [0; 4];
    for scalar in 0..=char::MAX as u32 {
        let Some(codepoint) = char::from_u32(scalar) else {
            continue;
        };
        let encoded = codepoint.encode_utf8(&mut buffer).as_bytes();
        let bits = encoded.len() as u64 * 8;
        assert_eq!(utf8_scalar_at(encoded, 0, bits), Some((scalar, bits)), "U+{scalar:04X}");
    }
    // U+00E9 (C3 A9) written after three bits of padding.
    let unaligned = [0b0001_1000, 0b0111_0101, 0b0010_0000];
    assert_eq!(utf8_scalar_at(&unaligned, 3, 19), Some((0xe9, 16)));
    assert_eq!(
        utf8_scalar_at(&unaligned, 3, 18),
        None,
        "a truncated bit is a truncated sequence"
    );
}

/// The scalar of the utf16 or utf32 field (`ty`) at the start of `bytes`, and its bits.
fn decoded_scalar(ty: BitType, endian: Endian, bytes: &[u8], pos: u64) -> Option<(u32, u64)> {
    let spec = fz_bs_field_spec(ty.tag(), 0, 1, endian.tag(), 0, 0);
    match decode_field(spec, 0, pos, bytes, bytes.len() as u64 * 8)? {
        (Decoded::Scalar(scalar), bits) => Some((scalar, bits)),
        (Decoded::Float(_), _) => unreachable!("a utf field decodes to a scalar"),
    }
}

#[test]
fn a_utf16_field_is_one_unit_or_a_surrogate_pair_in_its_byte_order() {
    let big = |bytes: &[u8]| decoded_scalar(BitType::Utf16, Endian::Big, bytes, 0);
    let little = |bytes: &[u8]| decoded_scalar(BitType::Utf16, Endian::Little, bytes, 0);
    assert_eq!(big(&[0x00, 0xe9]), Some((0xe9, 16)));
    assert_eq!(little(&[0xe9, 0x00]), Some((0xe9, 16)));
    assert_eq!(big(&[0xd8, 0x3d, 0xde, 0x00]), Some((0x1f600, 32)));
    assert_eq!(little(&[0x3d, 0xd8, 0x00, 0xde]), Some((0x1f600, 32)));
    assert_eq!(big(&[0xd7, 0xff]), Some((0xd7ff, 16)));
    assert_eq!(big(&[0xe0, 0x00]), Some((0xe000, 16)));
    assert_eq!(big(&[0xff, 0xfe]), Some((0xfffe, 16)));
    assert_eq!(big(&[0xdb, 0xff, 0xdf, 0xff]), Some((0x10ffff, 32)));
    let refused: &[&[u8]] = &[
        &[],
        &[0x00],
        &[0xd8, 0x00],
        &[0xd8, 0x00, 0x00, 0x41],
        &[0xdc, 0x00],
        &[0xdc, 0x00, 0xd8, 0x00],
        &[0xd8, 0x3d, 0xde],
    ];
    for bytes in refused {
        assert_eq!(big(bytes), None, "{bytes:?}");
    }
}

#[test]
fn a_utf32_field_is_one_scalar_value_in_its_byte_order() {
    let big = |bytes: &[u8]| decoded_scalar(BitType::Utf32, Endian::Big, bytes, 0);
    assert_eq!(big(&[0, 0, 0, 0xe9]), Some((0xe9, 32)));
    assert_eq!(big(&[0, 0x10, 0xff, 0xff]), Some((0x10ffff, 32)));
    assert_eq!(
        decoded_scalar(BitType::Utf32, Endian::Little, &[0xe9, 0, 0, 0], 0),
        Some((0xe9, 32))
    );
    let refused: &[&[u8]] = &[
        &[],
        &[0, 0, 0],
        &[0, 0, 0xd8, 0],
        &[0, 0, 0xdf, 0xff],
        &[0, 0x11, 0, 0],
        &[0xff; 4],
    ];
    for bytes in refused {
        assert_eq!(big(bytes), None, "{bytes:?}");
    }
}

#[test]
fn a_utf16_field_reads_at_any_bit_offset() {
    // U+00E9 written after four bits of padding.
    let bytes = [0x00, 0x0e, 0x90];
    assert_eq!(decoded_scalar(BitType::Utf16, Endian::Big, &bytes, 4), Some((0xe9, 16)));
}

/// The float of `bits` bits at the start of `bytes` (`size` None: the default 64).
fn decoded_float(size: Option<u32>, endian: Endian, bytes: &[u8]) -> Option<(f64, u64)> {
    let spec = fz_bs_field_spec(BitType::Float.tag(), size.is_some() as u32, 1, endian.tag(), 0, 0);
    match decode_field(spec, size.unwrap_or(0), 0, bytes, bytes.len() as u64 * 8)? {
        (Decoded::Float(value), bits) => Some((value, bits)),
        (Decoded::Scalar(_), _) => unreachable!("a float field decodes to a float"),
    }
}

#[test]
fn a_float_field_is_a_finite_16_32_or_64_bit_float_or_a_size_of_zero() {
    let be = Endian::Big;
    assert_eq!(decoded_float(None, be, &1.5f64.to_be_bytes()), Some((1.5, 64)));
    assert_eq!(decoded_float(Some(32), be, &1.5f32.to_be_bytes()), Some((1.5, 32)));
    assert_eq!(decoded_float(Some(16), be, &[0x3e, 0x00]), Some((1.5, 16)));
    assert_eq!(decoded_float(Some(16), Endian::Little, &[0x00, 0x3e]), Some((1.5, 16)));
    assert_eq!(decoded_float(Some(0), be, &[]), Some((0.0, 0)));
    assert_eq!(decoded_float(Some(16), be, &[0x00, 0x01]), Some((2f64.powi(-24), 16)));
    let negative_zero = decoded_float(None, be, &(-0.0f64).to_be_bytes()).expect("-0.0 is finite");
    assert!(negative_zero.0.is_sign_negative() && negative_zero.0 == 0.0);
    for size in [Some(1), Some(8), Some(24), Some(65), Some(128)] {
        assert_eq!(decoded_float(size, be, &[0; 17]), None, "size {size:?}");
    }
    let refused: [(Option<u32>, Vec<u8>); 7] = [
        (None, f64::NAN.to_be_bytes().to_vec()),
        (None, f64::INFINITY.to_be_bytes().to_vec()),
        (None, f64::NEG_INFINITY.to_be_bytes().to_vec()),
        (Some(32), f32::NAN.to_be_bytes().to_vec()),
        (Some(32), f32::INFINITY.to_be_bytes().to_vec()),
        (Some(16), vec![0x7c, 0x00]),
        (None, vec![0; 7]),
    ];
    for (size, bytes) in refused {
        assert_eq!(decoded_float(size, be, &bytes), None, "size {size:?} bytes {bytes:?}");
    }
}

#[test]
fn utf8_scalar_at_misses_what_elixir_rejects() {
    let rejected: &[&[u8]] = &[
        &[],
        &[0x80],
        &[0xc0, 0x80],
        &[0xe0, 0x80, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf8, 0x88, 0x80, 0x80, 0x80],
        &[0xe2, 0x82],
    ];
    for bytes in rejected {
        assert_eq!(
            utf8_scalar_at(bytes, 0, bytes.len() as u64 * 8),
            None,
            "bytes={bytes:?}"
        );
    }
}

#[test]
fn fz_bitstring_utf8_prefix_exposes_width_or_encoded_error_offset() {
    with_process(|process| {
        let cases: &[(&[u8], i64)] = &[
            (&[0xf0, 0x9f, 0x98, 0x80], 4),
            (&[0xff], -1),
            (&[0xc2, b'A'], -2),
            (&[0xe1, 0x80, b'A'], -3),
            (&[0xf1, 0x80, 0x80, b'A'], -4),
            (&[0xe1, 0x80], -3),
        ];

        for &(bytes, expected) in cases {
            let bits = fz_alloc_bitstring_const(
                process,
                bytes.as_ptr() as u64,
                bytes.len() as u64,
                (bytes.len() * 8) as u64,
            );
            assert_eq!(fz_bitstring_utf8_prefix(bits), expected, "bytes={bytes:?}");
        }
    });
}

#[test]
fn yield_mid_flight_report_stashes_runnable_closure() {
    with_process(|process| {
        let bits = process
            .heap
            .alloc_closure_slots(crate::any_value::ClosureDenotationId::user(0), 0, 0, 0);
        let closure_addr = closure_addr_from_tagged(bits).expect("closure addr");
        let closure_ref = AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure_addr)
            .expect("closure ref")
            .raw_word();
        let ret = fz_yield_mid_flight_report(process, closure_ref, -1, YIELD_REASON_REDUCTIONS as u32);
        assert_eq!(ret as u64, YIELD_PTR);
        assert_eq!(
            process.runnable_closure().map(|closure| closure.addr()),
            Some(closure_addr)
        );
        assert_eq!(process.counters.scheduler_yields, 1);
        assert_eq!(process.reductions_remaining, -1);
        assert_eq!(process.counters.reduction_yields, 1);
        assert_eq!(process.yield_reasons, YIELD_REASON_REDUCTIONS);
        assert_eq!(
            process.counters.max_yield_continuation_bytes,
            lambda_size_for_count(0) as u64
        );
        assert!(process.counters.min_yield_continuation_margin_after_bytes > 0);
    });
}

/// Invalid byte sequence → 0.
#[test]
fn fz_bitstring_valid_utf8_rejects_bad_bytes() {
    with_process(|process| {
        let bytes = [0xffu8, 0xffu8];
        let bits = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 2, 16);
        assert_eq!(fz_bitstring_valid_utf8(bits), 0);
    });
}

/// Non-byte-aligned bitstring → 0 even if the byte payload would
/// be valid UTF-8 — UTF-8 is byte-oriented.
#[test]
fn fz_bitstring_valid_utf8_rejects_non_byte_aligned() {
    with_process(|process| {
        let bytes = *b"h";
        let bits = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 1, 7);
        assert_eq!(fz_bitstring_valid_utf8(bits), 0);
    });
}

/// Brand-mint is identity at the bits level.
#[test]
fn fz_brand_bitstring_as_utf8_is_identity() {
    assert_eq!(fz_brand_bitstring_as_utf8(0x1234_5678_9abc_def0), 0x1234_5678_9abc_def0);
    assert_eq!(fz_brand_bitstring_as_utf8(0), 0);
}

#[test]
fn ref_projection_helpers_load_scalar_payloads() {
    let int_slot = -42_i64 as u64;
    let float_slot = 3.5_f64.to_bits();
    let int_ref = AnyValueRef::from_scalar_slot(ValueKind::INT, &int_slot).expect("int ref");
    let float_ref = AnyValueRef::from_scalar_slot(ValueKind::FLOAT, &float_slot).expect("float ref");
    let atom_ref = AnyValueRef::atom(17);

    assert_eq!(fz_type_of(int_ref.raw_word()), ValueKind::INT.tag());
    assert_eq!(fz_unbox_int(int_ref.raw_word()), -42);
    assert_eq!(fz_unbox_float(float_ref.raw_word()), 3.5);
    assert_eq!(fz_unbox_atom(atom_ref.raw_word()), 17);
}

/// A value as the two words an entry takes it in: its stored word and kind.
fn stored(value: AnyValue) -> [u64; 2] {
    let Stored { word, kind } = Stored::of(value);
    [word, kind]
}

/// One single-key read through `fz_map_read`, the key given as its value.
fn read_key(process: *mut Process, subject: u64, key: AnyValue, read_as: u64) -> Stored {
    let [key_word, key_kind] = stored(key);
    fz_map_read(process, subject, key_word, key_kind, read_as)
}

#[test]
fn a_put_binds_a_key_to_a_value_each_given_as_word_and_kind() {
    with_process(|process| {
        let key = AnyValue::atom(process.node.intern_atom("key"));
        let [key_word, key_kind] = stored(key);
        let [value_word, value_kind] = stored(AnyValue::int(42));
        let map = fz_map_put(
            process,
            fz_map_empty(process),
            key_word,
            key_kind,
            value_word,
            value_kind,
        );
        assert_eq!(read_key(process, map, key, read_as::GET), Stored::of(AnyValue::int(42)));
    });
}

#[test]
fn a_put_of_an_integer_or_a_float_allocates_only_the_map() {
    with_process(|process| {
        let key = AnyValue::atom(process.node.intern_atom("key"));
        let [key_word, key_kind] = stored(key);
        let empty = fz_map_empty(process);
        for value in [AnyValue::int(i64::MAX), AnyValue::float(2.5)] {
            let before = process.heap.node.alloc_stats();
            let [value_word, value_kind] = stored(value);
            let _ = fz_map_put(process, empty, key_word, key_kind, value_word, value_kind);
            let after = process.heap.node.alloc_stats();
            assert_eq!(
                after.total.allocs - before.total.allocs,
                1,
                "a scalar crosses as its word, so the put makes the map and no box for {value:?}"
            );
        }
    });
}

/// Every comparison entry answers for a pair given as two (word, kind) pairs,
/// and none boxes an operand.
#[test]
fn a_comparison_takes_each_operand_as_word_and_kind_and_boxes_nothing() {
    with_process(|process| {
        let atom = AnyValue::atom(process.node.intern_atom("a"));
        let other_atom = AnyValue::atom(process.node.intern_atom("b"));
        let one = AnyValue::int(1);
        let one_float = AnyValue::float(1.0);
        let cases = [
            // (left, right, `==`, `===`, ordering under widening)
            (one, one, true, true, 0),
            (one, one_float, true, false, 0),
            (one_float, one, true, false, 0),
            (one, AnyValue::float(2.5), false, false, -1),
            (AnyValue::float(2.5), one, false, false, 1),
            (one, atom, false, false, -1),
            (atom, one, false, false, 1),
            (atom, other_atom, false, false, -1),
            (atom, atom, true, true, 0),
        ];
        for (left, right, loose, strict, ordering) in cases {
            let [lw, lk] = stored(left);
            let [rw, rk] = stored(right);
            let before = process.heap.node.alloc_stats();
            let answers = [
                fz_value_eq_widening_ref(process, lw, lk, rw, rk),
                fz_value_eq_ref(process, lw, lk, rw, rk),
                fz_op_eq(process, lw, lk, rw, rk),
                fz_op_neq(process, lw, lk, rw, rk),
                fz_op_identical(process, lw, lk, rw, rk),
                fz_op_not_identical(process, lw, lk, rw, rk),
            ];
            let compared = fz_value_cmp_ref(process, lw, lk, rw, rk);
            let after = process.heap.node.alloc_stats();
            assert_eq!(
                answers,
                [
                    u64::from(loose),
                    u64::from(strict),
                    u64::from(loose),
                    u64::from(!loose),
                    u64::from(strict),
                    u64::from(!strict)
                ],
                "{left:?} against {right:?}"
            );
            assert_eq!(compared, ordering, "{left:?} against {right:?}");
            assert_eq!(
                after.total.allocs, before.total.allocs,
                "{left:?} and {right:?} cross as words, unboxed"
            );
        }
    });
}

/// What each comparison entry answers for a pair, and how many times the
/// general comparator was asked to answer it.
struct Answers {
    ordering: i64,
    equality: [u64; 4],
    comparator_calls: usize,
}

fn answers_for(process: &mut Process, left: AnyValue, right: AnyValue) -> Answers {
    let [lw, lk] = stored(left);
    let [rw, rk] = stored(right);
    crate::term::tests::COMPARISON_CALLS.with(|calls| calls.set(0));
    let ordering = fz_value_cmp_ref(process, lw, lk, rw, rk);
    let equality = [
        fz_op_eq(process, lw, lk, rw, rk),
        fz_op_neq(process, lw, lk, rw, rk),
        fz_op_identical(process, lw, lk, rw, rk),
        fz_op_not_identical(process, lw, lk, rw, rk),
    ];
    Answers {
        ordering,
        equality,
        comparator_calls: crate::term::tests::COMPARISON_CALLS.with(|calls| calls.get()),
    }
}

fn expected_equality(equal: bool) -> [u64; 4] {
    [u64::from(equal), u64::from(!equal), u64::from(equal), u64::from(!equal)]
}

/// Intent: two integers, or two atoms, are answered from their stored words:
/// the general comparator is never asked, and the answers are the integers'
/// order and the atoms' name order.
#[test]
fn two_ints_or_two_atoms_are_answered_from_their_words_without_the_comparator() {
    with_process(|process| {
        let ints = [
            i64::MIN,
            i64::MIN + 1,
            -1_000_000_007,
            -1,
            0,
            1,
            255,
            i64::MAX - 1,
            i64::MAX,
        ];
        for left in ints {
            for right in ints {
                let answers = answers_for(process, AnyValue::int(left), AnyValue::int(right));
                assert_eq!(answers.ordering, left.cmp(&right) as i64, "{left} vs {right}");
                assert_eq!(answers.equality, expected_equality(left == right), "{left} vs {right}");
                assert_eq!(answers.comparator_calls, 0, "{left} vs {right}");
            }
        }

        // Interned in reverse of name order, so id order is not name order;
        // some share their first eight bytes, one holds a NUL, `true`,
        // `false` and `nil` are the atoms every program has, and the last is
        // interned while the process runs.
        let names = [
            "",
            "a",
            "a\0",
            "a\0b",
            "eight888",
            "eight888a",
            "eight888b",
            "eight889",
            "false",
            "nil",
            "true",
            "zebra",
        ];
        let mut atoms: Vec<(&str, AnyValue)> = names
            .iter()
            .rev()
            .map(|name| (*name, AnyValue::atom(process.node.intern_atom(name))))
            .collect();
        atoms.push((
            "runtime-interned",
            AnyValue::atom(process.node.intern_atom("runtime-interned")),
        ));
        for (left_name, left) in &atoms {
            for (right_name, right) in &atoms {
                let answers = answers_for(process, *left, *right);
                assert_eq!(
                    answers.ordering,
                    left_name.cmp(right_name) as i64,
                    "{left_name:?} vs {right_name:?}"
                );
                assert_eq!(
                    answers.equality,
                    expected_equality(left_name == right_name),
                    "{left_name:?} vs {right_name:?}"
                );
                assert_eq!(answers.comparator_calls, 0, "{left_name:?} vs {right_name:?}");
            }
        }
    });
}

/// Intent: a pair that is not two ints or two atoms is still the general
/// comparator's, and answers as it did: a mixed int and float widens under
/// `==` and not under `===`; kinds order by category.
#[test]
fn a_pair_of_unlike_kinds_is_still_answered_by_the_comparator() {
    with_process(|process| {
        let atom = AnyValue::atom(process.node.intern_atom("a"));
        let cases = [
            (AnyValue::int(1), AnyValue::float(1.0), [1, 0, 0, 1], 0),
            (AnyValue::float(1.0), AnyValue::float(1.0), [1, 0, 1, 0], 0),
            (AnyValue::int(2), AnyValue::float(1.5), [0, 1, 0, 1], 1),
            (AnyValue::int(i64::MAX), atom, [0, 1, 0, 1], -1),
            (atom, AnyValue::int(i64::MAX), [0, 1, 0, 1], 1),
            (atom, AnyValue::float(1.0), [0, 1, 0, 1], 1),
        ];
        for (left, right, equality, ordering) in cases {
            let answers = answers_for(process, left, right);
            assert_eq!(answers.equality, equality, "{left:?} vs {right:?}");
            assert_eq!(answers.ordering, ordering, "{left:?} vs {right:?}");
            assert!(
                answers.comparator_calls > 0,
                "{left:?} vs {right:?} is the comparator's"
            );
        }
    });
}

/// Intent: over random ints and random atoms, the answers from stored words
/// are exactly the general comparator's.
#[test]
fn the_word_answers_agree_with_the_comparator_over_random_ints_and_atoms() {
    with_process(|process| {
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut values = Vec::new();
        for _ in 0..60 {
            let bits = next();
            values.push(AnyValue::int(
                (bits >> (next() % 64)) as i64 * if bits & 1 == 0 { 1 } else { -1 },
            ));
            // Two letters and a NUL over up to twelve bytes make names that
            // share eight-byte prefixes, or end where another continues.
            let name: String = (0..next() % 13)
                .map(|_| ['a', 'b', '\0'][(next() % 3) as usize])
                .collect();
            values.push(AnyValue::atom(process.node.intern_atom(&name)));
        }
        let registry = process.heap.schemas_registry();
        for left in &values {
            for right in &values {
                let answers = answers_for(process, *left, *right);
                for mode in [NumericMode::Widening, NumericMode::Strict] {
                    let schemas = registry.borrow();
                    let comparator = TermComparator::new(&process.node, &schemas);
                    assert_eq!(
                        answers.ordering,
                        comparator.compare(*left, *right, NumericMode::Widening) as i64
                    );
                    let equal = comparator.equal(*left, *right, mode);
                    let index = if mode == NumericMode::Widening { 0 } else { 2 };
                    assert_eq!(
                        answers.equality[index],
                        u64::from(equal),
                        "{left:?} vs {right:?} at {index}"
                    );
                    assert_eq!(answers.equality[index + 1], u64::from(!equal));
                }
            }
        }
    });
}

#[test]
fn inspect_takes_its_value_as_word_and_kind_and_boxes_nothing() {
    with_process(|process| {
        let options = AnyValueRef::empty_list().raw_word();
        for (value, text) in [
            (AnyValue::int(i64::MAX), "9223372036854775807"),
            (AnyValue::float(2.5), "2.5"),
            (AnyValue::atom(NIL_ATOM_ID), "nil"),
        ] {
            let [word, kind] = stored(value);
            let before = process.heap.node.alloc_stats();
            let plain = fz_inspect(process, word, kind);
            let limited = fz_inspect_with(process, word, kind, options);
            let after = process.heap.node.alloc_stats();
            for rendered in [plain, limited] {
                let rendered = any_value_from_ref_word(rendered, "inspect");
                assert_eq!(
                    crate::any_value::debug::render_value(process, rendered),
                    format!("\"{text}\""),
                    "{value:?}"
                );
            }
            assert_eq!(
                after.scalar_box.allocs, before.scalar_box.allocs,
                "{value:?} crosses as its word, unboxed"
            );
        }
    });
}

#[test]
fn a_struct_field_and_a_closure_capture_take_their_value_as_word_and_kind_and_box_nothing() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let pair = schemas.borrow_mut().register(Schema::tuple_of_arity(2));
    let mut process = Box::new(Process::new(schemas));
    let process: &mut Process = &mut process;
    let child = tuple_ref(process, pair, &[AnyValue::int(1), AnyValue::int(2)]);
    let values = [
        AnyValue::int(i64::MAX),
        AnyValue::float(2.5),
        AnyValue::atom(7),
        AnyValue::from_ref(child).expect("child"),
    ];
    let object = process.heap.alloc_struct(pair);
    let object_ref = AnyValueRef::from_heap_object(ValueKind::STRUCT, object as *const u8).expect("object");
    let layout = SlotLayout::of(2);
    let closure_bits =
        process
            .heap
            .alloc_closure_slots(crate::any_value::ClosureDenotationId::user(0), 0, values.len(), 0);
    let closure_ref = AnyValueRef::from_heap_object(
        ValueKind::CLOSURE,
        closure_addr_from_tagged(closure_bits).expect("closure addr"),
    )
    .expect("closure ref");
    for (index, value) in values.into_iter().enumerate() {
        let [word, kind] = stored(value);
        let slot = index % 2;
        let before = process.heap.node.alloc_stats();
        fz_struct_store_ref(
            process,
            object_ref.raw_word(),
            SlotLayout::slot_offset(slot) as u32,
            layout.kind_offset(slot) as u32,
            word,
            kind,
        );
        fz_closure_set_capture_ref(process, closure_ref.raw_word(), index as u64, word, kind);
        let after = process.heap.node.alloc_stats();
        assert_eq!(
            after.total.allocs, before.total.allocs,
            "{value:?} is stored as its word and kind, boxed nowhere"
        );
        assert_eq!(
            process.heap.read_field_slot(object, (slot * 8) as u32),
            value,
            "the struct field reads back {value:?}"
        );
        assert_eq!(
            fz_closure_get_capture(closure_ref.raw_word(), index as u64).value("capture"),
            value,
            "the capture reads back {value:?}"
        );
    }
    assert!(is_shared(child), "a struct stored into a struct field is shared");
}

#[test]
fn a_lookup_takes_its_key_as_word_and_kind_and_boxes_nothing() {
    with_process(|process| {
        let found = AnyValue::atom(process.node.intern_atom("found"));
        let [found_word, found_kind] = stored(found);
        let keys = [AnyValue::int(i64::MAX), AnyValue::float(2.5), AnyValue::atom(7)];
        let map = keys.iter().fold(fz_map_empty(process), |map, key| {
            let [key_word, key_kind] = stored(*key);
            fz_map_put(process, map, key_word, key_kind, found_word, found_kind)
        });
        for key in keys {
            let [key_word, key_kind] = stored(key);
            let before = process.heap.node.alloc_stats();
            let got = read_key(process, map, key, read_as::GET);
            assert_eq!(got, Stored::of(found), "Map.get finds {key:?}");
            let matched = read_key(process, map, key, read_as::MATCHER);
            assert_eq!(matched, Stored::of(found), "a pinned key matches {key:?}");
            let without = fz_map_delete(process, map, key_word, key_kind);
            assert_eq!(fz_map_count(process, without), 2, "Map.delete drops {key:?}");
            let after = process.heap.node.alloc_stats();
            assert_eq!(
                after.total.allocs - before.total.allocs,
                1,
                "only the map Map.delete answers is made; {key:?} crosses as its word, unboxed"
            );
        }
        let missing = AnyValue::int(8);
        assert_eq!(
            read_key(process, map, missing, read_as::GET),
            Stored::of(AnyValue::nil_atom())
        );
        assert_eq!(
            read_key(process, map, missing, read_as::MATCHER).kind,
            u64::from(ValueKind::NULL.tag()),
            "a miss in a pattern answers no value"
        );
    });
}

/// The `fz_op_*_bb` functions of two binaries agree, for every pair and every
/// operator, with the generic comparator the other value kinds go through: the
/// bit-level term order and equality, a prefix before what it begins, and the
/// padding of a partial last byte ignored. `===` and `!==` take `==` and `!=`.
#[test]
fn binary_comparison_functions_agree_with_the_generic_comparator() {
    with_process(|process| {
        let samples: [(&[u8], u64); 8] = [
            (b"", 0),
            (b"a", 8),
            (b"ab", 16),
            (b"abc", 24),
            (b"b", 8),
            (&[0b1000_0000], 1),
            (&[0b1000_1111], 1),
            (&[0b1000_0000], 4),
        ];
        let words: Vec<u64> = samples
            .iter()
            .map(|(bytes, bits)| process.heap.alloc_bitstring(bytes, *bits).ref_word().raw_word())
            .collect();
        let kind = ValueKind::BITSTRING.tag() as u64;
        for &left in &words {
            for &right in &words {
                let ordering = fz_value_cmp_ref(process, left, kind, right, kind);
                let equal = fz_value_eq_widening_ref(process, left, kind, right, kind) != 0;
                let answers = [
                    fz_op_eq_bb(process, left, right),
                    fz_op_neq_bb(process, left, right),
                    fz_op_lt_bb(process, left, right),
                    fz_op_lte_bb(process, left, right),
                    fz_op_gt_bb(process, left, right),
                    fz_op_gte_bb(process, left, right),
                ];
                assert_eq!(
                    answers,
                    [equal, !equal, ordering < 0, ordering <= 0, ordering > 0, ordering >= 0].map(u64::from),
                    "{left:#x} against {right:#x}"
                );
            }
        }
    });
}

/// Small (<= threshold) payload allocates inline Bitstring.
#[test]
fn alloc_bitstring_const_small_payload_is_inline() {
    with_process(|process| {
        let bytes: [u8; 3] = [0xaa, 0xbb, 0xcc];
        let ref_word = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 3, 24);
        let bitstring_ref = AnyValueRef::from_raw_word(ref_word).expect("bitstring ref");
        let addr = bitstring_ref.bitstring_addr().expect("bitstring addr");
        let bits = heap_object_word(addr, ValueKind::BITSTRING);
        unsafe {
            assert_eq!(
                bitstring_ref.tag(),
                ValueKind::BITSTRING,
                "small payload should pick the inline Bitstring kind"
            );
            assert_eq!(Bin::of_binary(bits).bit_len(), 24);
            let bp = Bin::of_binary(bits).ptr();
            assert_eq!(from_raw_parts(bp, 3), &bytes);
        }
    });
}

/// `fz_alloc_binview_from_static` retains the static
/// SharedBin's anchor (climbing 1 → 2), allocates a BinView that
/// owns the new edge, and returns it as a tagged BinView pointer. When
/// the holding heap drops, the anchor is preserved (refcount stays
/// at 1) — the static SharedBin lives forever.
#[test]
fn alloc_binview_from_static_preserves_anchor() {
    use crate::bits::SharedBin;
    use crate::sync::{AtomicUsize, Ordering};
    // Construct a "static" SharedBin by hand. Its destructor is a
    // noop pointer so the test owns its lifetime explicitly.
    static PAYLOAD: [u8; 8] = [0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe];
    unsafe extern "C" fn noop(_: *mut SharedBin) {}
    let mut sb = SharedBin {
        refcount: AtomicUsize::new(1),
        bytes_ptr: PAYLOAD.as_ptr(),
        bytes_len: PAYLOAD.len(),
        destructor: noop,
        room: 0,
    };
    let sb_ptr = &mut sb as *mut SharedBin;
    with_process(|process| {
        let ref_word = fz_alloc_binview_from_static(process, sb_ptr as u64, 64);
        let binview_ref = AnyValueRef::from_raw_word(ref_word).expect("binview ref");
        let addr = binview_ref.binview_addr().expect("binview addr");
        let bits = heap_object_word(addr, ValueKind::BINVIEW);
        unsafe {
            assert_eq!(binview_ref.tag(), ValueKind::BINVIEW);
            assert_eq!(object_size(bits), BINVIEW_BYTES);
            assert_eq!(Bin::of_binary(bits).bit_len(), 64);
            let bp = Bin::of_binary(bits).ptr();
            assert_eq!(from_raw_parts(bp, 8), &PAYLOAD[..]);
            // retain climbed anchor 1 -> 2.
            assert_eq!(sb.refcount.load(Ordering::Relaxed), 2);
        }
        // When the with_process drops the temp Process, the heap drop
        // releases the BinView's edge, returning refcount to the
        // anchor value 1.
    });
    assert_eq!(sb.refcount.load(Ordering::Relaxed), 1, "anchor preserved");
}

/// Large (> threshold) payload routes through BinView / SharedBin.
#[test]
fn alloc_bitstring_const_large_payload_is_binview() {
    with_process(|process| {
        let payload: Vec<u8> = (0..70u8).collect(); // 70 > SHARED_BIN_THRESHOLD_BYTES (64)
        let ref_word = fz_alloc_bitstring_const(process, payload.as_ptr() as u64, payload.len() as u64, 70 * 8);
        let binview_ref = AnyValueRef::from_raw_word(ref_word).expect("binview ref");
        let addr = binview_ref.binview_addr().expect("binview addr");
        let bits = heap_object_word(addr, ValueKind::BINVIEW);
        unsafe {
            assert_eq!(binview_ref.tag(), ValueKind::BINVIEW);
            assert_eq!(object_size(bits), BINVIEW_BYTES);
            assert_eq!(Bin::of_binary(bits).bit_len(), 70 * 8);
            let bp = Bin::of_binary(bits).ptr();
            assert_eq!(from_raw_parts(bp, payload.len()), payload.as_slice());
        }
    });
}

fn list_ref_from_bits(bits: u64) -> AnyValueRef {
    let addr = list_addr_from_tagged(bits).expect("list addr");
    AnyValueRef::from_heap_object(ValueKind::LIST, addr).expect("list ref")
}

/// The word a list `bits` is passed as to an entry that takes a tail: its address.
fn list_tail_word(bits: u64) -> u64 {
    list_addr_from_tagged(bits).expect("list addr") as u64
}

/// Intent: a retention site handed a head and a tail it read from a cell by
/// their stored words keeps that cell when neither changed, and allocates or
/// rewrites by permission when the head did.
#[test]
fn list_retention_reuses_the_cell_a_stored_head_and_tail_were_read_from() {
    let reuse = |process: &mut Process, source: u64, head: Stored, tail: Stored, permission: u64| {
        fz_list_reuse_or_cons_parts(process, source, head.word, head.kind, tail.word, tail.kind, permission)
    };
    with_process(|process| {
        let source = process.heap.alloc_list_cons_slot(AnyValue::int(42), EMPTY_LIST_BITS);
        let source_ref = list_ref_from_bits(source);
        let head = fz_list_head(source_ref.raw_word());
        let tail = fz_list_tail(source_ref.raw_word());
        process
            .heap
            .mark_published_ref_aliased(source_ref)
            .expect("share source");
        let result = reuse(process, source_ref.raw_word(), head, tail, 0);
        assert_eq!(result, source_ref.raw_word(), "unchanged shared cell survives");
        let other = process.heap.alloc_list_cons_slot(AnyValue::int(7), EMPTY_LIST_BITS);
        let changed_head = fz_list_head(list_ref_from_bits(other).raw_word());
        let result = reuse(process, source_ref.raw_word(), changed_head, tail, 1);
        assert_ne!(result, source_ref.raw_word(), "shared changed source allocates");
        for permission in [0, 1] {
            let source = process.heap.alloc_list_cons_slot(AnyValue::int(42), EMPTY_LIST_BITS);
            let source = list_ref_from_bits(source).raw_word();
            let result = reuse(process, source, changed_head, tail, permission);
            assert_eq!(
                result == source,
                permission == 1,
                "only explicit permission rewrites an unshared changed cell"
            );
        }
    });
}

#[test]
fn list_reuse_or_cons_parts_answers_the_source_on_a_hit_and_a_new_cell_otherwise() {
    with_process(|process| {
        let old_tail = process.heap.alloc_list_cons_slot(AnyValue::int(1), EMPTY_LIST_BITS);
        let new_tail = process.heap.alloc_list_cons_slot(AnyValue::int(2), EMPTY_LIST_BITS);
        let source = process.heap.alloc_list_cons_slot(AnyValue::int(0), old_tail);
        let reused_word = fz_list_reuse_or_cons_parts(
            process as *mut Process,
            list_ref_from_bits(source).raw_word(),
            7,
            ValueKind::ATOM.tag() as u64,
            list_tail_word(new_tail),
            ValueKind::LIST.tag() as u64,
            1,
        );

        assert_eq!(reused_word, list_ref_from_bits(source).raw_word());

        let old_tail = process.heap.alloc_list_cons_slot(AnyValue::int(3), EMPTY_LIST_BITS);
        let new_tail = process.heap.alloc_list_cons_slot(AnyValue::int(4), EMPTY_LIST_BITS);
        let source = process.heap.alloc_list_cons_slot(AnyValue::int(9), old_tail);
        let source_ref = list_ref_from_bits(source);
        process
            .heap
            .mark_published_ref_aliased(source_ref)
            .expect("publish source");
        let fallback_word = fz_list_reuse_or_cons_parts(
            process as *mut Process,
            source_ref.raw_word(),
            11,
            ValueKind::INT.tag() as u64,
            list_tail_word(new_tail),
            ValueKind::LIST.tag() as u64,
            1,
        );

        assert_ne!(fallback_word, source_ref.raw_word());
    });
}

fn point_process() -> (Box<Process>, u32) {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let process = Box::new(Process::new(schemas));
    let point = process.heap.register_schema(Schema::named_struct(
        crate::module_name::ModuleName::from_segments(vec!["Point".to_string()]),
        ["x".to_string(), "y".to_string()],
    ));
    (process, point)
}

fn is_shared(value: AnyValueRef) -> bool {
    unsafe { struct_is_shared(value.struct_addr().expect("struct")) }
}

#[test]
fn a_struct_update_rewrites_its_base_only_when_permitted_and_unshared() {
    let (mut process, point) = point_process();
    let process_ptr: *mut Process = &mut *process;
    let unshared = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    let rewritten = fz_struct_reuse_or_copy(process_ptr, unshared.raw_word(), 2, 1);
    assert_eq!(
        rewritten,
        unshared.raw_word(),
        "nothing else holds the base, so it is the update"
    );

    let refused = fz_struct_reuse_or_copy(process_ptr, unshared.raw_word(), 2, 0);
    assert_ne!(
        refused,
        unshared.raw_word(),
        "without the compiler's permission the update copies"
    );

    let shared = tuple_ref(&mut process, point, &[AnyValue::int(3), AnyValue::int(4)]);
    fz_mark_published_ref_aliased(process_ptr, shared.raw_word());
    let copied = fz_struct_reuse_or_copy(process_ptr, shared.raw_word(), 2, 1);
    assert_ne!(
        copied,
        shared.raw_word(),
        "a shared base is copied even with permission"
    );
    let copy = AnyValueRef::from_raw_word(copied).expect("copy ref");
    assert!(!is_shared(copy), "the copy is fresh, so the next update may rewrite it");
    assert_eq!(
        process.heap.read_struct_field_stored(copy, 8),
        Ok(Stored::of(AnyValue::int(4))),
        "the copy keeps the fields the update does not replace"
    );
}

#[test]
fn a_struct_becomes_shared_wherever_a_second_holder_can_appear() {
    let (mut process, point) = point_process();
    let process_ptr: *mut Process = &mut *process;
    let fresh = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    assert!(!is_shared(fresh), "a struct is born unshared");

    let passed = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    fz_mark_published_ref_aliased(process_ptr, passed.raw_word());
    assert!(is_shared(passed), "a struct passed to a call the caller still holds");

    let field = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    let outer = process.heap.alloc_struct(point);
    let layout = SlotLayout::of(2);
    let [field_word, field_kind] = stored(AnyValue::from_ref(field).expect("field"));
    fz_struct_store_ref(
        process_ptr,
        AnyValueRef::from_heap_object(ValueKind::STRUCT, outer as *const u8)
            .expect("outer")
            .raw_word(),
        SlotLayout::slot_offset(0) as u32,
        layout.kind_offset(0) as u32,
        field_word,
        field_kind,
    );
    assert!(is_shared(field), "a struct stored into another struct");

    let head = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    process
        .heap
        .alloc_list_cons_any(AnyValue::from_ref(head).expect("head"), AnyValue::EmptyList);
    assert!(is_shared(head), "a struct stored as a list head");
}

/// A collection copies the shared mark with a struct and adds none.
#[test]
fn a_collection_leaves_a_structs_shared_mark_as_it_found_it() {
    let (mut process, point) = point_process();
    let own = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    let published = tuple_ref(&mut process, point, &[AnyValue::int(3), AnyValue::int(4)]);
    unsafe { crate::any_value::share_struct(published.struct_addr().unwrap()) };
    let mut roots = [own, published];

    process.collect_stats(&mut roots);

    assert!(!is_shared(roots[0]), "an unshared survivor is unshared after");
    assert!(is_shared(roots[1]), "a shared survivor stays shared");
}

/// The age table keeps an update out of an old struct: the copy holds the new
/// field, so the next minor collection finds what it names. Written in place,
/// the old struct would name a young list that no minor collection looks for.
#[test]
fn an_update_of_an_old_unshared_struct_copies_and_the_next_minor_collection_keeps_the_new_field() {
    let (mut process, point) = point_process();
    let process_ptr: *mut Process = &mut *process;
    let kept = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    let mut roots = [kept];
    process.collect_stats(&mut roots);
    let old = roots[0];
    assert!(!crate::heap::arena::range().is_young(old.struct_addr().unwrap()));

    let updated = fz_struct_reuse_or_copy(process_ptr, old.raw_word(), 2, 1);

    assert_ne!(updated, old.raw_word(), "an update of an old struct copies");
    assert_eq!(process.heap.old_targets_copied(), 1);
    let list = process.heap.alloc_list_cons_any(AnyValue::int(9), AnyValue::EmptyList);
    let layout = SlotLayout::of(2);
    let [word, kind] = stored(AnyValue::from_ref(list).expect("list"));
    fz_struct_store_ref(
        process_ptr,
        updated,
        SlotLayout::slot_offset(0) as u32,
        layout.kind_offset(0) as u32,
        word,
        kind,
    );
    let mut roots = [AnyValueRef::from_raw_word(updated).expect("copy ref")];
    process.collect_stats(&mut roots);
    let field = process.heap.read_struct_field_stored(roots[0], 0).expect("field");
    assert_eq!(
        list_head_stored(field.heap_ref()).map(|head| head.value("head")),
        Ok(AnyValue::int(9)),
        "the stored list survived the minor collection"
    );
}

#[test]
fn an_update_of_a_young_unshared_struct_after_a_collection_rewrites_it_in_place() {
    let (mut process, point) = point_process();
    let process_ptr: *mut Process = &mut *process;
    let kept = tuple_ref(&mut process, point, &[AnyValue::int(1), AnyValue::int(2)]);
    process.collect_stats(&mut [kept]);
    let young = tuple_ref(&mut process, point, &[AnyValue::int(5), AnyValue::int(6)]);

    let updated = fz_struct_reuse_or_copy(process_ptr, young.raw_word(), 2, 1);

    assert_eq!(updated, young.raw_word(), "a young unshared struct is a reuse hit");
    assert_eq!(process.heap.old_targets_copied(), 0);
}

fn tuple_ref(process: &mut Process, schema_id: u32, fields: &[AnyValue]) -> AnyValueRef {
    let tuple = process.heap.alloc_struct(schema_id);
    for (index, field) in fields.iter().enumerate() {
        unsafe { process.heap.write_field_slot(tuple, (index * 8) as u32, *field) };
    }
    AnyValueRef::from_heap_object(ValueKind::STRUCT, tuple as *const u8).expect("tuple object")
}

#[test]
fn tuple_primitives_answer_for_every_value_they_are_handed() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let pair = process.heap.register_schema(Schema::tuple_of_arity(2));
    let named = process.heap.register_schema(Schema::named_struct(
        crate::module_name::ModuleName::from_segments(vec!["Point".to_string()]),
        ["x".to_string(), "y".to_string()],
    ));
    let process_ptr: *mut Process = &mut *process;
    let tuple = tuple_ref(&mut process, pair, &[AnyValue::int(7), AnyValue::int(8)]);
    let record = tuple_ref(&mut process, named, &[AnyValue::int(1), AnyValue::int(2)]);
    let integer = process.heap.box_any_value_ref(AnyValue::int(5));

    assert_eq!(fz_tuple_size(process_ptr, tuple.raw_word()), 2);
    assert_eq!(fz_tuple_size(process_ptr, record.raw_word()), -1);
    assert_eq!(fz_tuple_size(process_ptr, integer.raw_word()), -1);

    assert_eq!(
        fz_tuple_elem(process_ptr, tuple.raw_word(), 1),
        Stored::of(AnyValue::int(8))
    );
    for outside in [
        (tuple.raw_word(), 2),
        (tuple.raw_word(), -1),
        (record.raw_word(), 0),
        (integer.raw_word(), 0),
    ] {
        assert_eq!(
            fz_tuple_elem(process_ptr, outside.0, outside.1),
            Stored::of(AnyValue::nil_atom()),
            "outside the tuple the answer is nil"
        );
    }
}

/// Intent: a tuple field is answered as the word and kind the tuple stores, so
/// an integer, a float, an atom and a list each come back as themselves and no
/// ref names a slot; an index outside the tuple, or a subject that is no tuple,
/// answers nil's stored form.
#[test]
fn tuple_elem_answers_each_field_as_its_stored_word_and_kind() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let four = process.heap.register_schema(Schema::tuple_of_arity(4));
    let process_ptr: *mut Process = &mut *process;
    let list = process
        .heap
        .alloc_list_cons_int(1, AnyValueRef::empty_list())
        .expect("list");
    let fields = [
        AnyValue::int(1),
        AnyValue::float(2.5),
        AnyValue::atom(NIL_ATOM_ID),
        AnyValue::from_ref(list).expect("list value"),
    ];
    let tuple = tuple_ref(&mut process, four, &fields);

    for (index, field) in fields.iter().enumerate() {
        assert_eq!(
            fz_tuple_elem(process_ptr, tuple.raw_word(), index as i64),
            Stored::of(*field),
            "field {index}"
        );
    }

    let nil = Stored::of(AnyValue::nil_atom());
    let integer = process.heap.box_any_value_ref(AnyValue::int(5));
    assert_eq!(fz_tuple_elem(process_ptr, tuple.raw_word(), 4), nil);
    assert_eq!(fz_tuple_elem(process_ptr, tuple.raw_word(), -1), nil);
    assert_eq!(fz_tuple_elem(process_ptr, integer.raw_word(), 0), nil);
}

#[test]
fn list_to_tuple_builds_a_tuple_of_the_given_arity_in_list_order() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let process_ptr: *mut Process = &mut *process;
    let mut list = AnyValueRef::empty_list();
    for value in (1..=3).rev() {
        list = process.heap.alloc_list_cons_int(value, list).expect("list");
    }

    let tuple = fz_list_to_tuple(process_ptr, list.raw_word(), 3);

    assert_eq!(fz_tuple_size(process_ptr, tuple), 3);
    for index in 0..3 {
        assert_eq!(
            fz_tuple_elem(process_ptr, tuple, index),
            Stored::of(AnyValue::int(index + 1))
        );
    }

    let empty = fz_list_to_tuple(process_ptr, AnyValueRef::empty_list().raw_word(), 0);
    assert_eq!(fz_tuple_size(process_ptr, empty), 0);
}

#[test]
fn tuple_put_copies_the_tuple_and_leaves_the_original_alone() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let pair = schemas.borrow_mut().register(Schema::tuple_of_arity(2));
    let mut process = Box::new(Process::new(schemas));
    let process_ptr: *mut Process = &mut *process;
    let tuple = tuple_ref(&mut process, pair, &[AnyValue::int(7), AnyValue::int(8)]);
    let list = process
        .heap
        .alloc_list_cons_int(3, AnyValueRef::empty_list())
        .expect("list");
    let integer = Stored::of(AnyValue::int(5));
    let list_value = Stored::of(AnyValue::from_ref(list).expect("list value"));

    let replaced = AnyValueRef::from_raw_word(fz_tuple_put(
        process_ptr,
        tuple.raw_word(),
        1,
        list_value.word,
        list_value.kind,
    ))
    .expect("tuple ref");
    assert_ne!(replaced.raw_word(), tuple.raw_word(), "the update is a copy");
    assert_eq!(fz_tuple_size(process_ptr, replaced.raw_word()), 2);
    let read = |tuple: AnyValueRef, index| fz_tuple_elem(process_ptr, tuple.raw_word(), index);
    assert_eq!(
        read(replaced, 0),
        Stored::of(AnyValue::int(7)),
        "the other field is kept"
    );
    assert_eq!(read(replaced, 1), list_value, "the list is stored and readable");
    assert_eq!(
        read(tuple, 1),
        Stored::of(AnyValue::int(8)),
        "the original keeps its field"
    );

    let again = AnyValueRef::from_raw_word(fz_tuple_put(
        process_ptr,
        replaced.raw_word(),
        0,
        integer.word,
        integer.kind,
    ))
    .expect("tuple ref");
    assert_eq!(read(again, 0), Stored::of(AnyValue::int(5)));
    assert_eq!(read(replaced, 0), Stored::of(AnyValue::int(7)));

    let not_a_tuple = process.heap.box_any_value_ref(AnyValue::int(5));
    for outside in [
        (tuple.raw_word(), 2),
        (tuple.raw_word(), -1),
        (not_a_tuple.raw_word(), 0),
    ] {
        assert_eq!(
            fz_tuple_put(process_ptr, outside.0, outside.1, integer.word, integer.kind),
            nil_atom_ref().raw_word(),
            "outside the tuple the answer is nil"
        );
    }
}

#[test]
fn list_length_counts_a_proper_list_and_refuses_every_other_value() {
    with_process(|process| {
        let mut list = AnyValueRef::empty_list();
        assert_eq!(
            fz_list_length(list.raw_word()),
            FzIntegerArithmeticResult { result: 0, failed: 0 }
        );
        for head in [3, 2, 1] {
            list = process.heap.alloc_list_cons_int(head, list).expect("cons");
        }
        assert_eq!(
            fz_list_length(list.raw_word()),
            FzIntegerArithmeticResult { result: 3, failed: 0 }
        );

        let integer = process.heap.box_any_value_ref(AnyValue::int(5));
        assert_eq!(fz_list_length(integer.raw_word()).failed, 1);
    });
}

fn binary_bytes(word: u64) -> Vec<u8> {
    unsafe { Bin::of_binary(word) }.bytes().to_vec()
}

fn alloc_binary(process: &mut Process, bytes: &[u8]) -> u64 {
    process
        .heap
        .alloc_bitstring(bytes, (bytes.len() * 8) as u64)
        .ref_word()
        .raw_word()
}

#[test]
fn binary_copy_writes_the_repetitions_into_one_inline_binary() {
    with_process(|process| {
        let subject = alloc_binary(process, b"ab");
        let copy = fz_binary_copy(process, subject, 3);
        assert_eq!(binary_bytes(copy), b"ababab");
        assert_eq!(process.heap.node.alloc_stats().shared_bin.allocs, 0);
    });
}

#[test]
fn binary_copy_of_a_large_result_is_one_shared_buffer_of_the_exact_size() {
    with_process(|process| {
        let subject = alloc_binary(process, &[5u8; 100]);
        let before = process.heap.node.alloc_stats().shared_bin.bytes;
        let copy = fz_binary_copy(process, subject, 7);
        assert_eq!(binary_bytes(copy), vec![5u8; 700]);
        assert_eq!(process.heap.node.alloc_stats().shared_bin.bytes - before, 700);
    });
}

#[test]
fn binary_copy_by_zero_or_of_nothing_is_the_empty_binary() {
    with_process(|process| {
        let subject = alloc_binary(process, b"abc");
        assert_eq!(binary_bytes(fz_binary_copy(process, subject, 0)), b"");
        let empty = alloc_binary(process, b"");
        assert_eq!(binary_bytes(fz_binary_copy(process, empty, 9)), b"");
    });
}

#[test]
fn binary_part_is_the_bytes_from_the_start_for_the_size() {
    with_process(|process| {
        let subject = alloc_binary(process, b"abcd");
        assert_eq!(binary_bytes(fz_binary_part(process, subject, 1, 2)), b"bc");
        assert_eq!(binary_bytes(fz_binary_part(process, subject, 4, 0)), b"");
    });
}

#[test]
fn binary_part_of_a_large_window_is_a_view_on_the_source_buffer() {
    with_process(|process| {
        let subject = alloc_binary(process, &[3u8; 200]);
        let part = fz_binary_part(process, subject, 10, 100);
        assert_eq!(binary_bytes(part), vec![3u8; 100]);
        assert_eq!(fz_binary_referenced_size(part), 200);
    });
}

#[test]
fn referenced_size_of_an_inline_binary_is_its_own_size() {
    with_process(|process| {
        let subject = alloc_binary(process, b"hello");
        assert_eq!(fz_binary_referenced_size(subject), 5);
    });
}

#[test]
fn referenced_size_of_a_view_is_the_whole_buffer() {
    with_process(|process| {
        let whole = alloc_binary(process, &[1u8; 200]);
        let view = unsafe { process.heap.slice(whole, 400, 1200) };
        let view = view.ref_word().raw_word();
        assert_eq!(binary_bytes(view).len(), 150);
        assert_eq!(fz_binary_referenced_size(view), 200);
        assert_eq!(fz_binary_referenced_size(whole), 200);
    });
}

fn list_of_binaries(mut word: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    loop {
        let list = AnyValueRef::from_raw_word(word).expect("a list");
        if list.is_empty_list() {
            return out;
        }
        out.push(binary_bytes(
            list_head_stored(list).expect("head").heap_ref().raw_word(),
        ));
        word = list_tail_stored(list).expect("tail").heap_ref().raw_word();
    }
}

#[test]
fn system_argv_lists_each_driver_argument_as_a_binary_of_its_exact_bytes() {
    let argv = Argv::new(vec![
        b"--flag=1".to_vec(),
        Vec::new(),
        vec![0xff, 0xfe],
        "é ü".as_bytes().to_vec(),
    ]);
    with_process(|process| {
        let mut ctx = ExecCtx {
            argv: &argv,
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        let list = fz_system_argv(process);
        assert_eq!(
            list_of_binaries(list),
            [
                b"--flag=1".to_vec(),
                Vec::new(),
                vec![0xff, 0xfe],
                "é ü".as_bytes().to_vec()
            ]
        );
    });
}

#[test]
fn system_argv_is_the_empty_list_when_the_driver_gave_no_arguments() {
    with_process(|process| {
        let mut ctx = ExecCtx::empty();
        process.ctx = &mut ctx;
        assert!(list_of_binaries(fz_system_argv(process)).is_empty());
    });
}

#[test]
fn a_module_name_atom_renders_as_its_alias_like_elixir_inspect() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        // A linked module seeds the reserved ids first; this bare process does not.
        for reserved in ["nil", "true", "false"] {
            process.node.intern_atom(reserved);
        }
        let render = |name: &str| render_value(process_ptr, AnyValue::atom(process.node.intern_atom(name)));

        assert_eq!(render("Elixir.Foo.Bar"), "Foo.Bar");
        assert_eq!(render("Elixir"), "Elixir");
        assert_eq!(
            render("Foo"),
            ":Foo",
            "a capitalised atom outside the Elixir root is a plain atom"
        );
        assert_eq!(render("ok"), ":ok");
    });
}

#[test]
fn float_prefix_reads_elixirs_prefix_and_reports_its_length() {
    let cases: &[(&str, Option<(f64, usize)>)] = &[
        ("1e3", Some((1000.0, 3))),
        ("1.", Some((1.0, 1))),
        ("1.e3", Some((1.0, 1))),
        (".5", None),
        ("1.5x", Some((1.5, 3))),
        ("+1.5", Some((1.5, 4))),
        ("-2.5e-3", Some((-0.0025, 7))),
        ("1e", Some((1.0, 1))),
        ("1e+", Some((1.0, 1))),
        ("1e+2x", Some((100.0, 4))),
        ("1_000.5", Some((1.0, 1))),
        ("", None),
        ("-", None),
        ("1e400", None),
        ("0.1", Some((0.1, 3))),
        ("1.5.5", Some((1.5, 3))),
    ];
    for (text, expected) in cases {
        assert_eq!(float_prefix(text.as_bytes()), *expected, "{text:?}");
    }
}

unsafe extern "C" {
    fn fopen(path: *const std::ffi::c_char, mode: *const std::ffi::c_char) -> *mut std::ffi::c_void;
    fn fclose(stream: *mut std::ffi::c_void) -> std::ffi::c_int;
    fn fgetc(stream: *mut std::ffi::c_void) -> std::ffi::c_int;
}

fn lines_of(contents: &[u8]) -> Vec<Vec<u8>> {
    let path = std::env::temp_dir().join(format!("fz_read_line_{}_{}.tmp", std::process::id(), contents.len()));
    std::fs::write(&path, contents).expect("write temp file");
    let c_path = std::ffi::CString::new(path.to_str().expect("utf8 path")).expect("no NUL");
    let stream = unsafe { fopen(c_path.as_ptr(), c"rb".as_ptr()) };
    assert!(!stream.is_null(), "fopen {path:?}");
    let mut lines = Vec::new();
    loop {
        let line = read_line_bytes(stream);
        if line.is_empty() {
            break;
        }
        lines.push(line);
    }
    unsafe { fclose(stream) };
    std::fs::remove_file(&path).expect("remove temp file");
    lines
}

#[test]
fn read_line_folds_crlf_to_lf_and_keeps_blank_and_unterminated_lines() {
    let cases: &[(&[u8], &[&[u8]])] = &[
        (b"a\nb\n\nc", &[b"a\n", b"b\n", b"\n", b"c"]),
        (b"a\r\nb\n", &[b"a\n", b"b\n"]),
        (b"a\r", &[b"a\r"]),
        (b"a\r\r\n", &[b"a\r\n"]),
        (b"a\rb\n", &[b"a\rb\n"]),
        (b"\r\n", &[b"\n"]),
        (b"", &[]),
        (b"x", &[b"x"]),
    ];
    for (contents, expected) in cases {
        let expected: Vec<Vec<u8>> = expected.iter().map(|line| line.to_vec()).collect();
        assert_eq!(lines_of(contents), expected, "{contents:?}");
    }
}

fn rest_of(contents: &[u8], skipped: usize) -> Vec<u8> {
    let path = std::env::temp_dir().join(format!("fz_read_rest_{}_{}.tmp", std::process::id(), contents.len()));
    std::fs::write(&path, contents).expect("write temp file");
    let c_path = std::ffi::CString::new(path.to_str().expect("utf8 path")).expect("no NUL");
    let stream = unsafe { fopen(c_path.as_ptr(), c"rb".as_ptr()) };
    assert!(!stream.is_null(), "fopen {path:?}");
    for _ in 0..skipped {
        assert_ne!(unsafe { fgetc(stream) }, -1, "skipped bytes exist");
    }
    let rest = read_rest_bytes(stream);
    unsafe { fclose(stream) };
    std::fs::remove_file(&path).expect("remove temp file");
    rest
}

fn pattern(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

#[test]
fn read_rest_returns_every_byte_at_and_around_a_block_boundary() {
    for len in [
        0,
        1,
        READ_BLOCK_BYTES - 1,
        READ_BLOCK_BYTES,
        READ_BLOCK_BYTES + 1,
        2 * READ_BLOCK_BYTES,
        4 * READ_BLOCK_BYTES + 1_000,
    ] {
        let contents = pattern(len);
        assert_eq!(rest_of(&contents, 0), contents, "{len} bytes");
    }
}

#[test]
fn read_rest_keeps_crlf_nul_and_high_bytes_and_starts_at_the_stream_position() {
    let contents = b"a\r\nb\0\xff\x80\r";
    assert_eq!(rest_of(contents, 0), contents);
    assert_eq!(rest_of(contents, 3), &contents[3..]);
    assert_eq!(rest_of(contents, contents.len()), b"");
}

#[test]
fn read_rest_entry_allocates_the_bytes_as_one_binary() {
    let contents = pattern(READ_BLOCK_BYTES + 1);
    let path = std::env::temp_dir().join(format!("fz_read_rest_entry_{}.tmp", std::process::id()));
    std::fs::write(&path, &contents).expect("write temp file");
    let c_path = std::ffi::CString::new(path.to_str().expect("utf8 path")).expect("no NUL");
    let stream = unsafe { fopen(c_path.as_ptr(), c"rb".as_ptr()) };
    assert!(!stream.is_null(), "fopen {path:?}");
    with_process(|process| {
        let binary = fz_file_read_rest(process, stream as u64);
        assert_eq!(unsafe { Bin::of_binary(binary) }.bytes(), contents.as_slice());
    });
    unsafe { fclose(stream) };
    std::fs::remove_file(&path).expect("remove temp file");
}

#[test]
fn a_struct_answers_its_module_and_a_map_answers_its_struct_entry() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let named = process.heap.register_schema(Schema::named_struct(
        crate::module_name::ModuleName::from_segments(vec!["Point".to_string()]),
        ["x".to_string()],
    ));
    let record = tuple_ref(&mut process, named, &[AnyValue::int(1)]);
    let key = AnyValue::atom(process.node.intern_atom("__struct__"));
    let module = process.node.intern_atom("Elixir.Oops");
    let map_bits = process.heap.alloc_map_slots(&[(key, AnyValue::atom(module))]);
    let map = AnyValueRef::from_heap_object(
        ValueKind::MAP,
        crate::any_value::map_addr_from_tagged(map_bits).unwrap(),
    )
    .expect("map ref");
    let process_ptr: *mut Process = &mut *process;

    let of_struct = read_key(process_ptr, record.raw_word(), key, read_as::GET);
    let of_map = read_key(process_ptr, map.raw_word(), key, read_as::GET);

    let point = process.node.intern_atom("Elixir.Point");
    assert_eq!(of_struct, Stored::of(AnyValue::atom(point)));
    assert_eq!(of_map, Stored::of(AnyValue::atom(module)));
}

/// Compiled code calls `fz_handler_reserve` only when the handler stack is
/// full; the bytes it answers become the innermost record once compiled code
/// writes the record's trailer.
#[test]
fn handler_reserve_answers_the_bytes_that_become_the_innermost_record() {
    with_process(|process| {
        let record = fz_handler_reserve(process, 32) as *mut u8;
        unsafe { (record.add(24) as *mut u64).write(32) };

        assert_eq!(
            process.handlers.innermost(),
            Some(crate::handler_stack::Innermost::Compiled(record))
        );
        process.pop_handler();
        assert_eq!(process.handlers.innermost(), None);
    });
}

/// Byte length of the first grapheme of `bytes`, asked through the extern.
fn first_grapheme_size(bytes: &[u8]) -> i64 {
    with_process(|process| {
        let bits = fz_alloc_bitstring_const(
            process,
            bytes.as_ptr() as u64,
            bytes.len() as u64,
            bytes.len() as u64 * 8,
        );
        fz_grapheme_size(process, bits)
    })
}

/// Whether `bytes` is printable, asked through the extern.
fn binary_is_printable(bytes: &[u8]) -> bool {
    with_process(|process| {
        let bits = fz_alloc_bitstring_const(
            process,
            bytes.as_ptr() as u64,
            bytes.len() as u64,
            bytes.len() as u64 * 8,
        );
        fz_binary_printable(process, bits) == 1
    })
}

/// Intent: a binary is printable when it is valid UTF-8 whose codepoints all
/// print, so bytes that are not UTF-8 never are.
#[test]
fn a_binary_is_printable_when_it_is_valid_utf8_of_printable_codepoints() {
    assert!(binary_is_printable(b""));
    assert!(binary_is_printable("a\n\u{7F}\u{E9}".as_bytes()));
    assert!(!binary_is_printable(&[0xEF, 0xBF, 0xBF]));
    assert!(!binary_is_printable(&[0xC2, 0x80]));
    assert!(!binary_is_printable(&[0xE9]));
    assert!(!binary_is_printable(&[0x00]));
}

/// A grapheme is an extended grapheme cluster, so the first one of each
/// string below spans every codepoint a reader sees as one character.
#[test]
fn grapheme_size_spans_the_whole_extended_cluster() {
    let cases: [(&str, i64); 7] = [
        ("abc", 1),
        ("\r\nx", 2),
        ("e\u{301}x", 3),
        ("\u{1F468}\u{200D}\u{1F469}\u{200D}\u{1F467}x", 18),
        ("\u{1F1EB}\u{1F1F7}\u{1F1EB}", 8),
        ("\u{1100}\u{1161}\u{11A8}x", 9),
        ("\u{0915}\u{094D}\u{0937}x", 9),
    ];
    for (text, expected) in cases {
        assert_eq!(first_grapheme_size(text.as_bytes()), expected, "{text:?}");
    }
}

/// An invalid byte is its own grapheme, and a cluster never runs across one.
#[test]
fn grapheme_size_treats_an_invalid_byte_as_its_own_grapheme() {
    assert_eq!(first_grapheme_size(&[0xFF]), 1);
    assert_eq!(first_grapheme_size(&[0xFF, b'a']), 1);
    assert_eq!(first_grapheme_size(&[b'e', 0xCC, 0x81, 0xC3]), 3);
}

#[test]
fn fixed_notation_rounds_the_exact_value_and_sends_a_tie_away_from_zero() {
    let cases: &[(f64, usize, &str)] = &[
        (0.05, 0, "0"),
        (0.05, 1, "0.1"),
        (2.675, 1, "2.7"),
        (2.675, 3, "2.675"),
        (2.675, 2, "2.67"),
        (-0.04, 0, "-0"),
        (-0.04, 3, "-0.040"),
        (1.0e10, 1, "10000000000.0"),
        (123456.789, 0, "123457"),
        (9.99, 1, "10.0"),
        (99.5, 0, "100"),
        (2.5, 0, "3"),
        (0.125, 2, "0.13"),
        (-2.5, 0, "-3"),
        (0.0, 2, "0.00"),
    ];
    for &(value, decimals, expected) in cases {
        assert_eq!(fixed_notation(value, decimals), expected, "{value} at {decimals}");
    }
}

#[test]
fn fixed_notation_spells_the_smallest_float_in_full() {
    let text = fixed_notation(f64::from_bits(1), 253);
    assert_eq!(text.len(), "0.".len() + 253);
    assert!(text.bytes().all(|b| b == b'0' || b == b'.'));
}

/// Intent: a pid and a reference inspect in the shape Elixir prints, alone and
/// as a list element, and a protocol error names each by its Elixir kind.
#[test]
fn a_pid_and_a_reference_render_in_elixir_shapes() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        let pid = AnyValue::Opaque(ValueKind::PID, 7);
        let reference = AnyValue::Opaque(ValueKind::REF, (3 << 32) | 9);
        assert_eq!(render_value(process_ptr, pid), "#PID<0.7.0>");
        assert_eq!(render_value(process_ptr, reference), "#Reference<0.0.3.9>");
        assert_eq!(
            render_value(
                process_ptr,
                AnyValue::Opaque(ValueKind::PID, (2 << crate::proc_table::SLOT_BITS) | 5)
            ),
            "#PID<0.5.2>",
            "a pid's generation is its serial"
        );

        let tail = process.heap.alloc_list_cons_slot(reference, EMPTY_LIST_BITS);
        let list = process.heap.alloc_list_cons_slot(pid, tail);
        let list = AnyValue::decode_tagged_heap_bits(list).unwrap();
        assert_eq!(
            render_value(process_ptr, list),
            "[#PID<0.7.0>, #Reference<0.0.3.9>]",
            "a cons cell holds a pid or a reference in its own kind"
        );
    });
}

/// Compiled code asks `fz_heap_room` only when its inline bump found the tip
/// full: the answer is room in a fresh tip,
/// which the heap then bumps from.
#[test]
fn fz_heap_room_places_beyond_a_full_tip() {
    with_process(|process| {
        let full = process.heap.bytes_remaining_in_block();
        process.heap.alloc(full);
        let process_ptr: *mut Process = process;

        unsafe { fz_heap_room(process_ptr, 48) };

        let process = unsafe { &mut *process_ptr };
        let placed = process.cold_answer as *mut u8;
        assert!(
            crate::heap::arena::range().is_young(placed),
            "the object is in the young generation"
        );
        let next = process.heap.alloc(16);
        assert_eq!(
            next,
            unsafe { placed.add(48) },
            "the fresh tip's bump follows the object"
        );
    });
}

/// A huge object is parked alone in a block of its own.
#[test]
fn fz_heap_room_parks_a_huge_object_alone() {
    with_process(|process| {
        let full = process.heap.bytes_remaining_in_block();
        process.heap.alloc(full);
        let huge = full * 8;
        let process_ptr: *mut Process = process;

        unsafe { fz_heap_room(process_ptr, huge) };

        let process = unsafe { &mut *process_ptr };
        let placed = process.cold_answer as *mut u8;
        assert!(crate::heap::arena::range().is_young(placed));
        assert!(
            process.heap.bytes_used() >= huge,
            "the heap holds the huge object's block"
        );
    });
}

/// A body frame of `slots` raw words, its first holding `value`, and the
/// reference word that names it.
fn body_frame_holding(process: &mut Process, slots: usize, value: i64) -> u64 {
    let shape = crate::any_value::ContinuationShape {
        words: slots,
        refs: 0,
        pairs: 0,
    };
    let bits = process.heap.alloc_continuation_slots(shape);
    let address = closure_addr_from_tagged(bits).expect("frame address");
    let frame = AnyValueRef::from_heap_object(ValueKind::CLOSURE, address)
        .expect("frame ref")
        .raw_word();
    unsafe { crate::any_value::continuation_word_slot(address, 0).write(value as u64) };
    frame
}

fn first_capture(frame: u64) -> i64 {
    let address = closure_addr_from_ref_word(frame, "test frame");
    unsafe { crate::any_value::continuation_word_slot(address, 0).read() as i64 }
}

/// Compiled code writes a frame where it is when the age test, read through
/// the heap's age bias, says the frame is young. A tip frame reads young, and
/// so does a frame too large for the tip, which sits alone in a parked young
/// block, so neither is copied.
#[test]
fn a_body_frame_in_a_young_block_reads_young_to_the_age_test_compiled_code_makes() {
    with_process(|process| {
        let in_tip = body_frame_holding(process, 4, 7);
        let tip_room = process.heap.bytes_remaining_in_block();
        let parked_alone = body_frame_holding(process, 8_000, 8);
        assert_eq!(
            process.heap.bytes_remaining_in_block(),
            tip_room,
            "the large frame is parked alone and leaves the tip untouched"
        );

        for frame in [in_tip, parked_alone] {
            let address = closure_addr_from_ref_word(frame, "young frame");
            assert!(
                process.heap.is_young(address),
                "a frame the collector has not kept reads young"
            );
        }
        assert_eq!(process.heap.old_targets_copied(), 0);
    });
}

/// A collection keeps a frame in an old block. A write into it would name a
/// young object from an object the next minor collection does not look inside,
/// so the write goes to a copy at the tip that holds everything the frame did.
#[test]
fn a_body_frame_a_collection_kept_is_copied_to_the_tip_before_a_write() {
    with_process(|process| {
        let frame = body_frame_holding(process, 4, 7);
        let mut roots = [AnyValueRef::from_raw_word(frame).expect("frame root")];
        process.heap.collect_stats(&mut roots);
        let kept = roots[0].raw_word();
        let kept_address = closure_addr_from_ref_word(kept, "kept frame");
        assert!(
            !crate::heap::arena::range().is_young(kept_address),
            "the collection kept the frame old"
        );

        let written = fz_frame_for_write(process, kept);

        let written_address = closure_addr_from_ref_word(written, "written frame");
        assert_ne!(written, kept);
        assert!(
            crate::heap::arena::range().is_young(written_address),
            "the copy is at the tip"
        );
        assert_eq!(first_capture(written), 7, "the copy holds what the frame held");
        assert_eq!(process.heap.old_targets_copied(), 1);
    });
}

/// A byte-aligned field taken from the middle of a shared binary is a view of
/// the source's bytes: nothing is copied into a new buffer.
#[test]
fn reading_a_middle_binary_field_of_a_shared_source_builds_a_view() {
    with_process(|process| {
        let bytes: Vec<u8> = (0..200u8).collect();
        let source = process.heap.alloc_bitstring(&bytes, 200 * 8);
        let source_ref = source.ref_word().raw_word();
        let before = process.heap.node.alloc_stats();
        let spec = fz_bs_field_spec(2, 1, 8, 0, 0, 0);
        let field = fz_bs_read_binary_ref(process, source_ref, 50 * 8, spec, 100);
        let after = process.heap.node.alloc_stats();
        let word = AnyValueRef::from_raw_word(field).unwrap().heap_object_word().unwrap();
        unsafe {
            assert_eq!(Bin::of_binary(word).bit_len(), 100 * 8);
            assert_eq!(from_raw_parts(Bin::of_binary(word).ptr(), 100), &bytes[50..150]);
        }
        assert_eq!(
            after.shared_bin.allocs, before.shared_bin.allocs,
            "no bytes were copied"
        );
        assert_eq!(after.binview.allocs, before.binview.allocs + 1);
    });
}

/// A literal baked into the module is viewed in place, and the heap counts
/// its stub under its own site.
#[test]
fn a_static_literal_counts_as_its_own_stub_site() {
    use crate::bits::SharedBin;
    use crate::heap::{StubCounts, StubSite};
    use crate::sync::AtomicUsize;
    static PAYLOAD: [u8; 4] = [1, 2, 3, 4];
    unsafe extern "C" fn noop(_: *mut SharedBin) {}
    let mut sb = SharedBin {
        refcount: AtomicUsize::new(1),
        bytes_ptr: PAYLOAD.as_ptr(),
        bytes_len: PAYLOAD.len(),
        destructor: noop,
        room: 0,
    };
    with_process(|process| {
        let word = fz_alloc_binview_from_static(process, &mut sb as *mut SharedBin as u64, 32);
        let mut roots = [AnyValueRef::from_raw_word(word).expect("binview ref")];
        let stats = process.heap.collect_stats(&mut roots);
        let mut expected = StubCounts::default();
        expected.record(StubSite::StaticLiteral);
        assert_eq!(stats.stubs_made, expected);
        assert_eq!(stats.binrefs_made, expected);
        assert_eq!(stats.stubs_survived, expected);
    });
}

/// A sizeless last `binary` field is the rest of the source and holds whole
/// bytes; a sizeless last `bits` field is the rest at any length.
#[test]
fn a_binary_rest_must_end_on_a_byte_boundary_and_a_bits_rest_need_not() {
    let rest = |ty_tag: u32| fz_bs_field_spec(ty_tag, 0, if ty_tag == 2 { 8 } else { 1 }, 0, 0, 1);
    let (binary, bits) = (rest(2), rest(3));
    let bytes = [1u8, 2];

    assert_eq!(field_end(binary, 0, 8, &bytes, 16), Some(16), "from a byte boundary");
    assert_eq!(field_end(binary, 0, 3, &bytes, 16), None, "13 bits left");
    assert_eq!(field_end(binary, 0, 8, &bytes, 11), None, "3 bits left");
    assert_eq!(
        field_end(binary, 0, 3, &bytes, 11),
        Some(11),
        "8 bits left, between bytes"
    );
    assert_eq!(field_end(bits, 0, 3, &bytes, 16), Some(16));
    assert_eq!(field_end(bits, 0, 8, &bytes, 11), Some(11));
}

/// `byte_size` counts the bytes that hold a bitstring, so a partial last byte
/// counts, and a cursor counts the bytes that hold what is left of its source.
#[test]
fn byte_extent_rounds_a_partial_last_byte_up() {
    with_process(|process| {
        let bytes = [1u8, 2];
        let whole = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 2, 16);
        let partial = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 2, 11);
        assert_eq!(fz_bitstring_byte_extent(whole, 0), 2);
        assert_eq!(fz_bitstring_byte_extent(partial, 0), 2);
        assert_eq!(fz_bitstring_byte_extent(partial, 3), 1);
        assert_eq!(fz_bitstring_byte_extent(partial, 11), 0);
    });
}

/// `bit_size` counts the bits of a bitstring, a partial last byte only by the
/// bits it holds, and a cursor counts the bits left of its source.
#[test]
fn bit_extent_counts_every_bit_and_a_cursor_what_is_left() {
    with_process(|process| {
        let bytes = [1u8, 2];
        let whole = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 2, 16);
        let partial = fz_alloc_bitstring_const(process, bytes.as_ptr() as u64, 2, 11);
        assert_eq!(fz_bitstring_bit_extent(whole, 0), 16);
        assert_eq!(fz_bitstring_bit_extent(partial, 0), 11);
        assert_eq!(fz_bitstring_bit_extent(partial, 3), 8);
        assert_eq!(fz_bitstring_bit_extent(partial, 11), 0);
    });
}

#[test]
fn a_function_reports_the_number_of_arguments_it_takes_not_counting_its_captures() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        let none = process
            .heap
            .alloc_closure(crate::any_value::ClosureDenotationId::user(0), 0, 0, 0, 0x1234, &[]);
        let two_with_a_capture = process.heap.alloc_closure(
            crate::any_value::ClosureDenotationId::user(1),
            2,
            1,
            0,
            0x1234,
            &[AnyValue::int(9)],
        );

        assert_eq!(fz_function_arity(process_ptr, none), 0);
        assert_eq!(fz_function_arity(process_ptr, two_with_a_capture), 2);
    });
}

#[test]
fn a_named_function_reports_its_module_name_and_arity_and_a_lambda_reports_nothing() {
    use crate::function_denotation::{FunctionDenotation, FunctionOrigin, LambdaOccurrence};
    use crate::module_name::ModuleName;
    use std::sync::Arc;

    with_process(|process| {
        let named_id = crate::any_value::ClosureDenotationId::user(0);
        let lambda_id = crate::any_value::ClosureDenotationId::user(1);
        let top_level_id = crate::any_value::ClosureDenotationId::user(2);
        let named = Arc::new(FunctionDenotation::named(
            Some(ModuleName::from_segments(vec!["Shop".into(), "Cart".into()])),
            "total".into(),
            2,
        ));
        let lambda = Arc::new(FunctionDenotation {
            origin: FunctionOrigin::Generated {
                owner: Arc::clone(&named),
                occurrence: LambdaOccurrence::from_u32(0),
            },
            arity: 1,
        });
        let top_level = Arc::new(FunctionDenotation::named(None, "main".into(), 0));
        process.node.register_closure_denotation(named_id, named);
        process.node.register_closure_denotation(lambda_id, lambda);
        process.node.register_closure_denotation(top_level_id, top_level);
        let process_ptr = process as *mut Process;
        let closure = |process: &mut Process, id, arity| process.heap.alloc_closure(id, arity, 0, 0, 0x1234, &[]);

        let named = closure(process, named_id, 2);
        let answer = fz_function_name(process_ptr, named);
        assert_eq!(fz_tuple_size(process_ptr, answer), 3, "a named function is a 3-tuple");
        let field = |index| fz_tuple_elem(process_ptr, answer, index).value("a function name field");
        let atom = |process: &Process, value: AnyValue| {
            let AnyValue::Atom(id) = value else {
                panic!("{value:?} is no atom")
            };
            process.node.atom_name(id).unwrap().to_string()
        };
        assert_eq!(atom(process, field(0)), "Elixir.Shop.Cart");
        assert_eq!(atom(process, field(1)), "total");
        assert_eq!(field(2), AnyValue::int(2));

        for (id, arity) in [(lambda_id, 1), (top_level_id, 0)] {
            let unnamed = closure(process, id, arity);
            assert_eq!(
                fz_function_name(process_ptr, unnamed),
                nil_atom_ref().raw_word(),
                "only a named function in a module can be written `&Mod.fun/arity`",
            );
        }
    });
}

/// The text of the binary a ref word names.
fn binary_text(word: u64) -> String {
    String::from_utf8(unsafe { Bin::of_binary(word) }.bytes().to_vec()).unwrap()
}

/// Intent: `unescape_string` answers the binary itself when every escape is
/// well formed, and `{:error, message}` (the atom, then the binary) when one
/// is not, so the library declares `binary | {:error, binary}` and re-matches
/// nothing.
#[test]
fn unescaping_answers_the_binary_or_an_error_tuple_that_carries_the_message() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        let ask = |process: &mut Process, text: &[u8]| {
            let input = process
                .alloc_bitstring(text, (text.len() * 8) as u64)
                .ref_word()
                .raw_word();
            fz_unescape_string(process as *mut Process, input)
        };

        let answer = ask(process, b"a\\nb");
        assert_eq!(binary_text(answer), "a\nb");

        let answer = ask(process, b"\\xZ");
        assert_eq!(fz_tuple_size(process_ptr, answer), 2);
        let AnyValue::Atom(tag) = fz_tuple_elem(process_ptr, answer, 0).value("the error tag") else {
            panic!("the tag is an atom")
        };
        assert_eq!(process.node.atom_name(tag).unwrap(), "error");
        let AnyValue::HeapRef(message) = fz_tuple_elem(process_ptr, answer, 1).value("the error message") else {
            panic!("the message is a binary")
        };
        assert!(binary_text(message.raw_word()).contains("\\x"));
    });
}

/// A context whose compiler answers the code and ast its `output_context`
/// names.
struct ScriptedCompiler {
    code: u64,
    expanded: Stored,
}

unsafe extern "C" fn scripted_expand(
    script: *const (),
    _ast: Stored,
    _expansion_context: i64,
    answered: *mut Stored,
) -> u64 {
    let script = unsafe { &*(script as *const ScriptedCompiler) };
    unsafe { *answered = script.expanded };
    script.code
}

/// Intent: `fz_macro_expand` answers every alternative of its declared type
/// `{any, boolean} | :awaiting_compiler | :no_compiler`: the call itself with
/// `false` when it is no macro, the expansion with `true`, and an atom naming
/// the compiler's state otherwise.
#[test]
fn a_macro_expansion_answers_a_pair_with_its_flag_or_an_atom_naming_the_compiler_state() {
    use crate::exec_ctx::ExecCtx;
    use crate::output::Expansion;

    with_process(|process| {
        let process_ptr = process as *mut Process;
        let call = process
            .heap
            .alloc_tuple(&[AnyValue::int(1), AnyValue::int(2)])
            .ref_word()
            .raw_word();
        let expansion = process
            .heap
            .alloc_tuple(&[AnyValue::int(3), AnyValue::int(4)])
            .ref_word()
            .raw_word();
        let atom_name = |process: &Process, word: u64| {
            let atom = AnyValueRef::from_raw_word(word).unwrap().load_atom().unwrap() as u32;
            process.node.atom_name(atom).unwrap().to_string()
        };

        let no_compiler = fz_macro_expand(process_ptr, call, 0);
        assert_eq!(atom_name(process, no_compiler), "no_compiler");

        let answer_with = |process: &mut Process, code: u64| {
            let script = ScriptedCompiler {
                code,
                expanded: Stored::of_ref(AnyValueRef::from_raw_word(expansion).unwrap()),
            };
            let mut ctx = ExecCtx {
                output_context: &script as *const ScriptedCompiler as *const (),
                expand: Some(scripted_expand),
                ..ExecCtx::empty()
            };
            process.ctx = &mut ctx;
            let answer = fz_macro_expand(process as *mut Process, call, 0);
            process.ctx = std::ptr::null_mut();
            answer
        };

        let flag = |process: &Process, answer: u64| {
            assert_eq!(fz_tuple_size(process as *const Process as *mut Process, answer), 2);
            fz_tuple_elem(process as *const Process as *mut Process, answer, 1)
        };
        let field_of = |answer: u64, index| fz_tuple_elem(process_ptr, answer, index);
        let stored_ref = |word: u64| Stored::of(AnyValue::from_ref(AnyValueRef::from_raw_word(word).unwrap()).unwrap());
        let unexpanded = answer_with(process, Expansion::NOT_A_MACRO_CODE);
        assert_eq!(
            field_of(unexpanded, 0),
            stored_ref(call),
            "a call that is no macro comes back as received"
        );
        assert_eq!(flag(process, unexpanded), Stored::of(AnyValue::atom(FALSE_ATOM_ID)));

        let expanded = answer_with(process, Expansion::EXPANDED_CODE);
        assert_eq!(field_of(expanded, 0), stored_ref(expansion));
        assert_eq!(
            flag(process, expanded),
            Stored::of(AnyValue::atom(crate::any_value::TRUE_ATOM_ID))
        );

        let asked = answer_with(process, Expansion::ASKED_CODE);
        assert_eq!(atom_name(process, asked), "awaiting_compiler");
    });
}

/// Intent: a macro call the compiler expands to a bare number comes back from
/// `fz_macro_expand` as that number in the answer tuple, with no scalar box
/// made for it, and the call it was given answers as received when it is a
/// number too.
#[test]
fn a_macro_expansion_to_a_bare_number_answers_the_number_without_a_box() {
    use crate::exec_ctx::ExecCtx;
    use crate::output::Expansion;

    with_process(|process| {
        let process_ptr = process as *mut Process;
        let script = ScriptedCompiler {
            code: Expansion::EXPANDED_CODE,
            expanded: Stored::of(AnyValue::float(2.5)),
        };
        let mut ctx = ExecCtx {
            output_context: &script as *const ScriptedCompiler as *const (),
            expand: Some(scripted_expand),
            ..ExecCtx::empty()
        };
        process.ctx = &mut ctx;
        let call = fz_box_int_for_any(process_ptr, 7);
        let boxes_before = process.heap.node.alloc_stats().scalar_box.allocs;
        let answer = fz_macro_expand(process_ptr, call, 0);
        process.ctx = std::ptr::null_mut();

        assert_eq!(fz_tuple_elem(process_ptr, answer, 0), Stored::of(AnyValue::float(2.5)));
        assert_eq!(
            process.heap.node.alloc_stats().scalar_box.allocs,
            boxes_before,
            "answering the number allocates no scalar box"
        );
    });
}

/// Intent: the bit operations answer as Erlang's do on two's complement
/// integers, and a shift fails exactly where its answer needs a bignum.
#[test]
fn bit_operations_follow_twos_complement_and_fail_only_when_a_shift_overflows() {
    let ok = |result| FzIntegerArithmeticResult { result, failed: 0 };
    let failed_with = |result| FzIntegerArithmeticResult { result, failed: 1 };
    assert_eq!(fz_op_band_ii(-1, 0x3FF), 0x3FF);
    assert_eq!(fz_op_bor_ii(1, -4), -3);
    assert_eq!(fz_op_bxor_ii(-1, 5), -6);
    assert_eq!(fz_op_bnot_i(2), -3);
    assert_eq!(fz_op_bnot_i(i64::MIN), i64::MAX);
    assert_eq!(fz_op_bsl_ii(1, 3), ok(8));
    assert_eq!(fz_op_bsl_ii(-1, 63), ok(i64::MIN));
    assert_eq!(fz_op_bsl_ii(1, 62), ok(1 << 62));
    assert_eq!(fz_op_bsl_ii(1, 63), failed_with(i64::MIN));
    assert_eq!(fz_op_bsl_ii(1, 64), failed_with(1));
    assert_eq!(fz_op_bsl_ii(0, i64::MAX), ok(0));
    assert_eq!(fz_op_bsl_ii(-8, -1), ok(-4));
    assert_eq!(fz_op_bsl_ii(5, i64::MIN), ok(0));
    assert_eq!(fz_op_bsl_ii(-5, i64::MIN), ok(-1));
    assert_eq!(fz_op_bsr_ii(-8, 1), ok(-4));
    assert_eq!(fz_op_bsr_ii(8, 2), ok(2));
    assert_eq!(fz_op_bsr_ii(i64::MAX, 200), ok(0));
    assert_eq!(fz_op_bsr_ii(-1, 200), ok(-1));
    assert_eq!(fz_op_bsr_ii(1, -3), ok(8));
    assert_eq!(fz_op_bsr_ii(1, -63), failed_with(i64::MIN));
    assert_eq!(fz_op_bsr_ii(0, i64::MIN), ok(0));
}

/// A process whose node holds a struct `Pt{x, y}` and whose heap holds one
/// such struct, `Pt{x: 10, y: 20}`.
fn with_point<R>(f: impl FnOnce(&mut Process, AnyValueRef) -> R) -> R {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let named = process.heap.register_schema(Schema::named_struct(
        crate::module_name::ModuleName::from_segments(vec!["Pt".to_string()]),
        ["x".to_string(), "y".to_string()],
    ));
    let point = tuple_ref(&mut process, named, &[AnyValue::int(10), AnyValue::int(20)]);
    f(&mut process, point)
}

fn atom(process: &Process, name: &str) -> AnyValue {
    AnyValue::atom(process.node.intern_atom(name))
}

/// A struct answers its fields' words and kinds as stored, `__struct__` as its
/// module, and nothing (nil or no value, by `read_as`) for any other key,
/// including a key that is not an atom.
#[test]
fn a_struct_read_answers_a_field_its_module_and_a_miss_by_read_as() {
    with_point(|process, point| {
        let process_ptr: *mut Process = process;
        let [x, y, module] = [atom(process, "x"), atom(process, "y"), atom(process, "__struct__")];
        let word = point.raw_word();
        for read_as in [read_as::GET, read_as::FIELD, read_as::MATCHER] {
            assert_eq!(read_key(process_ptr, word, x, read_as), Stored::of(AnyValue::int(10)));
            assert_eq!(read_key(process_ptr, word, y, read_as), Stored::of(AnyValue::int(20)));
            assert_eq!(
                read_key(process_ptr, word, module, read_as),
                Stored::of(atom(process, "Elixir.Pt"))
            );
        }
        for absent in [atom(process, "z"), AnyValue::int(10)] {
            assert_eq!(
                read_key(process_ptr, word, absent, read_as::GET),
                Stored::of(AnyValue::nil_atom())
            );
            assert_eq!(
                read_key(process_ptr, word, absent, read_as::FIELD),
                Stored::of(AnyValue::nil_atom())
            );
            assert_eq!(
                read_key(process_ptr, word, absent, read_as::MATCHER).kind,
                u64::from(ValueKind::NULL.tag())
            );
        }
    });
}

/// A struct that has grown a key its schema lacks is a plain map, and is read
/// as one.
#[test]
fn a_struct_grown_into_a_map_is_read_as_a_map() {
    with_point(|process, point| {
        let process_ptr: *mut Process = process;
        let extra = atom(process, "extra");
        let [extra_word, extra_kind] = stored(extra);
        let [value_word, value_kind] = stored(AnyValue::int(5));
        let grown = fz_map_put(
            process_ptr,
            point.raw_word(),
            extra_word,
            extra_kind,
            value_word,
            value_kind,
        );
        let x = atom(process, "x");
        assert_eq!(
            AnyValueRef::from_raw_word(grown).expect("map ref").tag(),
            ValueKind::MAP,
            "a key outside the schema leaves the struct layout"
        );
        assert_eq!(
            read_key(process_ptr, grown, x, read_as::GET),
            Stored::of(AnyValue::int(10))
        );
        assert_eq!(
            read_key(process_ptr, grown, extra, read_as::FIELD),
            Stored::of(AnyValue::int(5))
        );
    });
}

/// A map past the flat limit is a trie; every key reads back, an absent one
/// misses by `read_as`, and the read allocates nothing.
#[test]
fn a_trie_read_answers_every_key_and_allocates_nothing() {
    with_process(|process| {
        let keys: Vec<AnyValue> = (0..41).map(|i| AnyValue::int(i * 7919)).collect();
        let map = keys.iter().fold(fz_map_empty(process), |map, key| {
            let [key_word, key_kind] = stored(*key);
            let [value_word, value_kind] = stored(AnyValue::int(key.raw() as i64 + 1));
            fz_map_put(process, map, key_word, key_kind, value_word, value_kind)
        });
        assert!(
            unsafe { crate::any_value::map_header_is_trie(crate::any_value::map_addr_from_tagged(map).unwrap()) },
            "41 keys make a trie"
        );
        let before = process.heap.node.alloc_stats();
        for key in &keys {
            assert_eq!(
                read_key(process, map, *key, read_as::GET),
                Stored::of(AnyValue::int(key.raw() as i64 + 1))
            );
        }
        assert_eq!(
            read_key(process, map, AnyValue::int(-1), read_as::GET),
            Stored::of(AnyValue::nil_atom())
        );
        assert_eq!(
            read_key(process, map, AnyValue::int(-1), read_as::MATCHER).kind,
            u64::from(ValueKind::NULL.tag())
        );
        let after = process.heap.node.alloc_stats();
        assert_eq!(after.total.allocs, before.total.allocs, "reading allocates nothing");
    });
}

/// A resource has one field, its payload: a field read answers it, `Map.get`
/// answers nil as it does for every key.
#[test]
fn a_resource_read_answers_its_payload_to_a_field_read_and_nil_to_a_get() {
    with_process(|process| {
        let stub = crate::resource::alloc_resource(&mut process.heap, ResourceHandle::new(77, 0xD7));
        let resource = AnyValueRef::from_heap_object(ValueKind::RESOURCE, stub.as_raw() as *const u8)
            .expect("resource ref")
            .raw_word();
        let value = atom(process, "value");
        assert_eq!(
            read_key(process, resource, value, read_as::FIELD),
            Stored::of(AnyValue::int(77))
        );
        assert_eq!(
            read_key(process, resource, value, read_as::GET),
            Stored::of(AnyValue::nil_atom())
        );
    });
}

/// A resource has no field but its payload.
#[test]
#[should_panic(expected = "a resource's one field is its payload")]
fn a_field_read_of_a_resource_names_the_payload_field() {
    with_process(|process| {
        let stub = crate::resource::alloc_resource(&mut process.heap, ResourceHandle::new(77, 0xD7));
        let resource = AnyValueRef::from_heap_object(ValueKind::RESOURCE, stub.as_raw() as *const u8)
            .expect("resource ref")
            .raw_word();
        let [other, kind] = stored(atom(process, "other"));
        map_read_impl(process, resource, other, kind, read_as::FIELD);
    });
}

/// A value that is neither a map, a struct nor a resource is a defect in the
/// caller: typed code tests for a map before it reads one, so the runtime
/// refuses loudly rather than answer from nothing.
#[test]
#[should_panic(expected = "expected a map, a struct or a resource")]
fn reading_a_key_of_a_value_that_is_not_a_map_panics() {
    with_process(|process| {
        let integer = process.heap.box_any_value_ref(AnyValue::int(5)).raw_word();
        let [key, kind] = stored(atom(process, "key"));
        map_read_impl(process, integer, key, kind, read_as::GET);
    });
}

/// Compiled code makes the ref of a kind that `packs_into_ref` itself, as its
/// payload under its kind bits; the runtime must answer the same word, or the
/// two spellings of one value would differ.
#[test]
fn fz_stored_ref_of_a_packing_kind_is_the_payload_under_its_kind_bits() {
    let packing = AnyValueRefPacking::current();
    let words = [
        (ValueKind::NULL, 0),
        (ValueKind::LIST, 0),
        (ValueKind::LIST, 0x1000),
        (ValueKind::MAP, 0x1000),
        (ValueKind::STRUCT, 0x1000),
        (ValueKind::CLOSURE, 0x1000),
        (ValueKind::BITSTRING, 0x1000),
        (ValueKind::BINVIEW, 0x1000),
        (ValueKind::RESOURCE, 0x1000),
        (ValueKind::PID, 7),
        (ValueKind::ATOM, 5),
    ];
    let spelled: Vec<ValueKind> = words.iter().map(|(kind, _)| *kind).collect();
    for tag in 0..=u8::MAX {
        if let Some(kind) = ValueKind::new(tag) {
            assert_eq!(kind.packs_into_ref(), spelled.contains(&kind), "{kind:?}");
        }
    }
    with_process(|process| {
        for (kind, word) in words {
            let packed = (word & packing.payload_mask()) | u64::from(kind.tag()) << packing.tag_shift();
            let made = fz_stored_ref(process, word, u64::from(kind.tag()));
            assert_eq!(made, packed, "{kind:?}");
        }
    });
}

/// A kind that names no value is refused where `fz_stored_ref` reads the pair
/// (the extern function itself aborts on the panic, which no test can catch).
/// Compiled code sends every kind that does not pack there, so a corrupt kind
/// is a loud failure, never a ref.
#[test]
#[should_panic(expected = "a destination is not a value")]
fn a_stored_pair_of_a_destination_spells_no_value() {
    Stored {
        word: 0,
        kind: u64::from(ValueKind::DESTINATION.tag()),
    }
    .value("fz_stored_ref");
}

/// The kind code no kind owns spells no value either.
#[test]
#[should_panic(expected = "names no kind")]
fn a_stored_pair_of_the_unassigned_kind_spells_no_value() {
    Stored {
        word: 0,
        kind: crate::any_value::TAG_UNASSIGNED,
    }
    .value("fz_stored_ref");
}

/// A boolean parameter is a whole word: any nonzero word, not only 1, sets the
/// flag, and the answer is the word the flag held before.
#[test]
fn trap_exit_reads_its_boolean_word_whole() {
    with_process(|process| {
        let process_ptr = process as *mut Process;
        assert_eq!(fz_process_flag_trap_exit(process_ptr, 0), 0);
        assert_eq!(fz_process_flag_trap_exit(process_ptr, 0x100), 0);
        assert!(unsafe { &*process_ptr }.trap_exit);
        assert_eq!(fz_process_flag_trap_exit(process_ptr, 2), 1);
        assert_eq!(fz_process_flag_trap_exit(process_ptr, 0), 1);
        assert!(!unsafe { &*process_ptr }.trap_exit);
    });
}

/// What `fz_map_size_of` and `fz_bitstring_byte_size_of` answer for `value`
/// given as its stored word and kind.
fn size_answers(process: &mut Process, value: AnyValue) -> (i64, i64) {
    let [word, kind] = stored(value);
    let process: *mut Process = process;
    (
        fz_map_size_of(process, word, kind),
        fz_bitstring_byte_size_of(process, word, kind),
    )
}

/// Intent: the size readers are total over the pair they are handed. A number,
/// an atom or a list is no map and no bitstring, so both answer -1, and asking
/// never builds a scalar box to hold the number.
#[test]
fn the_size_readers_answer_minus_one_for_a_value_of_another_kind() {
    with_process(|process| {
        let boxes = |process: &Process| process.heap.node.alloc_stats().scalar_box.allocs;
        let before = boxes(process);
        let list = AnyValue::from_ref(process.heap.alloc_list_cons_any(AnyValue::int(1), AnyValue::EmptyList))
            .expect("a list value");
        let subjects = [
            AnyValue::int(7),
            AnyValue::int(-1),
            AnyValue::float(1.5),
            AnyValue::atom(3),
            AnyValue::EmptyList,
            list,
        ];
        for subject in subjects {
            assert_eq!(size_answers(process, subject), (-1, -1), "{subject:?}");
        }
        assert_eq!(boxes(process), before, "no scalar was boxed to be asked its kind");
    });
}

/// Intent: a map answers its entry count and no byte size, and a binary answers
/// its byte count (a partial last byte counted, a shared view included) and no
/// entry count.
#[test]
fn the_size_readers_answer_the_size_of_a_map_and_of_a_binary() {
    with_process(|process| {
        let one = process.node.intern_atom("one");
        let two = process.node.intern_atom("two");
        let one_key = process.heap.alloc_map_slots(&[(AnyValue::atom(one), AnyValue::int(1))]);
        let two_keys = process.heap.alloc_map_slots(&[
            (AnyValue::atom(one), AnyValue::int(1)),
            (AnyValue::atom(two), AnyValue::int(2)),
        ]);
        let map_value = |bits: u64| {
            let addr = crate::any_value::map_addr_from_tagged(bits).expect("a map word");
            AnyValue::from_ref(AnyValueRef::from_heap_object(ValueKind::MAP, addr).expect("map ref")).expect("a map")
        };
        assert_eq!(size_answers(process, map_value(one_key)), (1, -1));
        assert_eq!(size_answers(process, map_value(two_keys)), (2, -1));

        let inline = alloc_binary(process, b"ab");
        let nine_bits = process.heap.alloc_bitstring(&[0xff, 0x80], 9).ref_word();
        let shared = alloc_binary(process, &[3u8; 200]);
        for (word, bytes) in [(inline, 2), (nine_bits.raw_word(), 2), (shared, 200)] {
            let value = AnyValue::from_ref(any_value_ref_from_word(word, "a binary")).expect("a binary value");
            assert_eq!(size_answers(process, value), (-1, bytes));
        }
    });
}

/// The cell holding `head` in front of `tail`, as a ref word.
fn cell_word(process: &mut Process, head: AnyValue, tail: AnyValue) -> u64 {
    process.heap.alloc_list_cons_any(head, tail).raw_word()
}

/// Intent: a list read answers the head and tail as the word and kind a
/// container stores them as, whatever their kind, so a number is never named
/// by a slot.
#[test]
fn a_list_read_answers_the_stored_word_and_kind_of_each_end() {
    with_process(|process| {
        let inner = process.heap.alloc_list_cons_any(AnyValue::int(1), AnyValue::EmptyList);
        let inner = AnyValue::from_ref(inner).expect("a list value");
        let cases = [
            ("an improper integer pair", AnyValue::int(1), AnyValue::int(2)),
            ("a float", AnyValue::float(1.5), AnyValue::EmptyList),
            ("atoms", AnyValue::atom(7), AnyValue::EmptyList),
            ("a list in a list", inner, AnyValue::EmptyList),
        ];
        for (name, head, tail) in cases {
            let cell = cell_word(process, head, tail);
            assert_eq!(fz_list_head(cell), Stored::of(head), "the head of {name}");
            assert_eq!(fz_list_tail(cell), Stored::of(tail), "the tail of {name}");
        }
    });
}

/// Intent: the tail of a proper list is the next cell's word under the list
/// kind, and the end of the list is the empty list's stored form.
#[test]
fn a_proper_tail_is_the_next_cell_under_the_list_kind() {
    with_process(|process| {
        let last = process.heap.alloc_list_cons_any(AnyValue::int(2), AnyValue::EmptyList);
        let first = cell_word(
            process,
            AnyValue::int(1),
            AnyValue::from_ref(last).expect("a list value"),
        );
        let rest = fz_list_tail(first);
        assert_eq!(rest, Stored::of_ref(last));
        assert_eq!(rest.kind, u64::from(ValueKind::LIST.tag()));
        assert_eq!(fz_list_tail(last.raw_word()), Stored::of(AnyValue::EmptyList));
        assert_eq!(fz_list_tail(last.raw_word()).word, 0);
    });
}

/// Intent: `fz_shallow_valid_ast` judges a value from the word and kind it is
/// handed: an integer, a float, an atom, a list and a pair are quoted code, a
/// map is not, and handing a number allocates no scalar box.
#[test]
fn shallow_valid_ast_judges_a_value_from_its_word_and_kind() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Box::new(Process::new(schemas));
    let pair = process.heap.register_schema(Schema::tuple_of_arity(2));
    let process_ptr: *mut Process = &mut *process;
    let tuple = tuple_ref(&mut process, pair, &[AnyValue::atom(3), AnyValue::int(8)]);
    let list = process.heap.alloc_list_cons_any(AnyValue::int(1), AnyValue::EmptyList);
    let list = AnyValue::from_ref(list).expect("list value");
    let map = {
        let bits = process.heap.alloc_map_slots(&[(AnyValue::atom(1), AnyValue::int(2))]);
        let addr = crate::any_value::map_addr_from_tagged(bits).expect("map addr");
        AnyValueRef::from_heap_object(ValueKind::MAP, addr).expect("map ref")
    };
    let boxes_before = process.heap.node.alloc_stats().scalar_box.allocs;
    let judged = |value: AnyValue| {
        let Stored { word, kind } = Stored::of(value);
        fz_shallow_valid_ast(process_ptr, word, kind)
    };

    assert_eq!(judged(AnyValue::int(41)), 1, "an integer");
    assert_eq!(judged(AnyValue::float(2.5)), 1, "a float");
    assert_eq!(judged(AnyValue::atom(3)), 1, "an atom");
    assert_eq!(judged(list), 1, "a list");
    assert_eq!(judged(AnyValue::from_ref(tuple).expect("tuple value")), 1, "a pair");
    assert_eq!(
        judged(AnyValue::from_ref(map).expect("map value")),
        0,
        "a map is not quoted code"
    );
    assert_eq!(
        process.heap.node.alloc_stats().scalar_box.allocs,
        boxes_before,
        "judging a number boxes nothing"
    );
}
