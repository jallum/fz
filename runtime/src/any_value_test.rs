use super::*;
use std::mem;

/// A destructor word the test never dispatches: the resource only carries it.
const TEST_DESTRUCTOR: u64 = 0xD7;

const LOW_NIBBLE: u64 = 0xF;

fn test_heap() -> Heap {
    Heap::new(4096, Rc::new(RefCell::new(SchemaRegistry::new())))
}

fn list_cell(heap: &mut Heap, head: i64, tail: u64) -> u64 {
    heap.alloc_list_cons_slot(AnyValue::int(head), tail)
}

/// What a link to the list `bits` answers: the next cell's address, 0 for `[]`.
fn proper(bits: u64) -> ListTail {
    ListTail::Proper(list_addr_from_tagged(bits).map_or(0, |addr| addr as u64))
}

/// The kinds no ref names are exactly the integer, float and reference kinds.
#[test]
fn the_kinds_without_a_ref_are_the_integer_the_float_and_the_reference() {
    let numbers: Vec<ValueKind> = (0..=u8::MAX)
        .filter_map(ValueKind::new)
        .filter(|kind| kind.has_no_ref())
        .collect();
    assert_eq!(numbers, [ValueKind::REF, ValueKind::INT, ValueKind::FLOAT]);
}

/// A word whose kind bits spell an integer, a float or a reference is no ref:
/// those values travel as a word and a kind held apart, so reading such a word
/// as a ref is refused rather than answered.
#[test]
fn a_word_whose_kind_bits_spell_a_number_is_no_ref() {
    for kind in [ValueKind::INT, ValueKind::FLOAT, ValueKind::REF] {
        let word = ref_word::pack(kind, 0x4000).raw_word();
        assert_eq!(
            AnyValueRef::from_raw_word(word),
            Err(AnyValueRefError::KindHasNoRef(kind)),
            "{kind:?}"
        );
    }
}

#[test]
fn list_cons_size_is_16() {
    assert_eq!(mem::size_of::<ListCons>(), 16);
}

#[test]
fn list_cons_layout() {
    let mut heap = test_heap();
    let bits = list_cell(&mut heap, 7, EMPTY_LIST);
    let p = list_addr_from_tagged(bits).expect("tagged list ptr");
    unsafe {
        let cons = &*(p as *mut ListCons);
        assert_eq!(cons.head_kind(), ValueKind::INT);
        assert_eq!(cons.head as i64, 7);
        assert_eq!(cons.tail(), proper(EMPTY_LIST));
        assert_eq!(cons.link & LOW_NIBBLE, 0);
        assert_eq!((cons.link & LIST_LINK_KIND_MASK) >> LIST_LINK_KIND_SHIFT, TAG_KIND_INT);
        assert!(!cons.aliased());
    }
}

#[test]
fn list_cons_chain() {
    // [1, 2, 3]
    let mut heap = test_heap();
    let l3 = list_cell(&mut heap, 3, EMPTY_LIST);
    let l2 = list_cell(&mut heap, 2, l3);
    let l1 = list_cell(&mut heap, 1, l2);
    unsafe {
        let c1 = &*(list_addr_from_tagged(l1).unwrap() as *mut ListCons);
        assert_eq!(c1.head_value(), AnyValue::int(1));
        let c2 = &*(c1.tail_cell_addr() as *mut ListCons);
        assert_eq!(c2.head_value(), AnyValue::int(2));
        let c3 = &*(c2.tail_cell_addr() as *mut ListCons);
        assert_eq!(c3.head_value(), AnyValue::int(3));
        assert_eq!(c3.tail(), proper(EMPTY_LIST));
    }
}

#[test]
fn alloc_struct_zeros_payload_and_sets_prefix() {
    let mut heap = test_heap();
    let p = heap.alloc_zeroed_tuple(3);
    unsafe {
        assert_eq!(struct_shape(p), StructShape::Tuple(3));
        assert_eq!(ptr::read(p as *const u64) & LOW_NIBBLE, 0);
        assert_eq!(SlotLayout::of(3).size(), 48);
        let payload = p.add(8);
        for i in 0..24 {
            assert_eq!(*payload.add(i), 0);
        }
    }
}

#[test]
fn allocations_are_sixteen_byte_aligned() {
    let mut heap = test_heap();
    let p = heap.alloc_zeroed_tuple(0);
    assert_eq!((p as u64) & LOW_NIBBLE, 0);
}

#[test]
fn tag_constants_all_distinct() {
    let tags = [
        TAG_NULL,
        TAG_LIST,
        TAG_MAP,
        TAG_STRUCT,
        TAG_CLOSURE,
        TAG_BITSTRING,
        TAG_BINVIEW,
        TAG_RESOURCE,
        TAG_KIND_PID,
        TAG_KIND_REF,
        TAG_KIND_INT,
        TAG_KIND_FLOAT,
        TAG_KIND_ATOM,
    ];
    for (i, a) in tags.iter().enumerate() {
        for b in tags.iter().skip(i + 1) {
            assert_ne!(a, b);
        }
    }
}

#[test]
fn tag_constants_fit_in_4_bits() {
    for tag in [
        TAG_NULL,
        TAG_LIST,
        TAG_MAP,
        TAG_STRUCT,
        TAG_CLOSURE,
        TAG_BITSTRING,
        TAG_BINVIEW,
        TAG_RESOURCE,
        TAG_KIND_PID,
        TAG_KIND_REF,
        TAG_KIND_INT,
        TAG_KIND_FLOAT,
        TAG_KIND_ATOM,
    ] {
        assert!(tag <= KIND_FIELD_MASK);
    }
}

#[test]
fn heap_object_word_carries_kind_above_the_address() {
    let addr = 0x1000 as *const u8;
    for kind in [
        ValueKind::LIST,
        ValueKind::MAP,
        ValueKind::STRUCT,
        ValueKind::CLOSURE,
        ValueKind::BITSTRING,
        ValueKind::BINVIEW,
        ValueKind::RESOURCE,
    ] {
        let bits = heap_object_word(addr, kind);

        assert_eq!(bits, AnyValueRef::from_heap_object(kind, addr).unwrap().raw_word());
        assert_eq!(bits & LOW_NIBBLE, 0, "the low nibble belongs to the forwarding marker");
        assert_eq!(heap_kind_from_tagged(bits), Some(kind));
        assert_eq!(heap_addr_from_tagged(bits), Some(0x1000 as *mut u8));
    }
}

#[test]
fn value_kind_rejects_tags_no_kind_owns() {
    for tag in 0..=15 {
        assert!(ValueKind::new(tag).is_some(), "tag {tag} is a kind");
    }
    assert_eq!(ValueKind::new(16), None);
}

#[test]
fn a_destination_is_a_kind_of_slots_and_never_of_a_ref_word() {
    let kind = ValueKind::DESTINATION;
    assert_eq!(ValueKind::new(TAG_KIND_DESTINATION as u8), Some(kind));
    assert!(
        !kind.is_heap() && !kind.is_scalar(),
        "{kind:?} names no object and holds no scalar"
    );
    let word = (kind.tag() as u64) << ref_word::TAG_SHIFT;
    let carried = AnyValueRef::from_raw_word(word).expect("the tag field is a kind");
    assert!(
        std::panic::catch_unwind(|| AnyValue::from_ref(carried)).is_err(),
        "no ref word decodes to a value of kind {kind:?}"
    );
    assert!(kind.is_destination() && !ValueKind::STRUCT.is_destination());
}

/// Intent: an open struct field or map value is a null reference of a struct,
/// which no decode turns into a value.
#[test]
#[should_panic(expected = "heap value ref: NullAddress")]
fn a_null_reference_of_a_struct_is_not_a_value() {
    let _ = AnyValue::decode_parts(0, ValueKind::STRUCT.tag());
}

/// Intent: the one tag no kind owns survives the infallible kind read and is
/// refused by every decode, so a corrupt word never becomes a value.
#[test]
fn a_ref_word_carrying_the_unassigned_tag_is_refused_as_a_corrupt_word() {
    let word = (TAG_UNASSIGNED << ref_word::TAG_SHIFT) | 0x1000;
    let carried = AnyValueRef::from_raw_word(word).expect("the tag field is a nibble");
    for (what, outcome) in [
        (
            "from_ref",
            std::panic::catch_unwind(|| AnyValue::from_ref(carried)).map(|_| ()),
        ),
        (
            "storage_raw",
            std::panic::catch_unwind(|| carried.storage_raw()).map(|_| ()),
        ),
        (
            "decode_parts",
            std::panic::catch_unwind(|| AnyValue::decode_parts(0x1000, TAG_UNASSIGNED as u8)).map(|_| ()),
        ),
    ] {
        let payload = outcome.expect_err(&format!("{what} of tag 0xC must panic"));
        let text = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or_default();
        assert!(text.contains("tag 0xC names no kind: a corrupt word"), "{what}: {text}");
    }
}

#[test]
#[should_panic(expected = "a destination is not a value")]
fn a_destination_is_not_a_value() {
    let _ = AnyValue::decode_parts(0x1000, ValueKind::DESTINATION.tag());
}

#[test]
fn a_pid_and_a_reference_are_value_kinds_of_their_own() {
    assert_eq!(ValueKind::new(TAG_KIND_PID as u8), Some(ValueKind::PID));
    assert_eq!(ValueKind::new(TAG_KIND_REF as u8), Some(ValueKind::REF));
    assert!(ValueKind::PID.is_scalar() && ValueKind::PID.is_opaque_word());
    assert!(ValueKind::REF.is_scalar() && ValueKind::REF.is_opaque_word());
    assert!(!ValueKind::INT.is_opaque_word());
    assert_ne!(ValueKind::PID, ValueKind::INT);
    assert_ne!(ValueKind::PID, ValueKind::REF);
}

#[test]
fn any_value_constructors_use_canonical_value_kind_tags() {
    let null = AnyValue::null();
    assert_eq!(null.raw(), 0);
    assert_eq!(null.kind(), ValueKind::NULL);

    let int = AnyValue::int(-12);
    assert_eq!(int.raw() as i64, -12);
    assert_eq!(int.kind(), ValueKind::INT);

    let atom = AnyValue::atom(42);
    assert_eq!(atom.raw(), 42);
    assert_eq!(atom.kind(), ValueKind::ATOM);

    let float = AnyValue::float(3.5);
    assert_eq!(f64::from_bits(float.raw()), 3.5);
    assert_eq!(float.kind(), ValueKind::FLOAT);

    let heap = AnyValue::heap_ptr(0x1000 as *mut u8, ValueKind::MAP);
    assert_eq!(heap.raw(), 0x1000);
    assert_eq!(heap.kind(), ValueKind::MAP);
    assert_eq!(
        heap.heap_object_word(),
        Some(heap_object_word(0x1000 as *const u8, ValueKind::MAP))
    );
}

#[test]
fn any_value_round_trip_without_packed_scalar_tags() {
    let values = [
        AnyValue::int(-12),
        AnyValue::atom(42),
        AnyValue::null(),
        AnyValue::bool_atom(true),
        AnyValue::bool_atom(false),
        AnyValue::empty_list(),
    ];

    for value in values {
        let decoded = AnyValue::decode_parts(value.raw(), value.kind().tag()).expect("value slot parts");
        assert_eq!(decoded, value);
    }

    assert_eq!(AnyValue::int(7).raw(), 7);
    assert_eq!(AnyValue::atom(TRUE_ATOM_ID).raw(), TRUE_ATOM_ID as u64);
    assert_eq!(AnyValue::nil_atom().raw(), NIL_ATOM_ID as u64);
    assert_eq!(AnyValue::bool_atom(true).raw(), TRUE_ATOM_ID as u64);
    assert_eq!(AnyValue::bool_atom(false).raw(), FALSE_ATOM_ID as u64);
    assert_eq!(AnyValue::empty_list().raw(), 0);
}

#[test]
fn any_value_decode_parts_rejects_unknown_kind_bytes() {
    assert_eq!(AnyValue::decode_parts(0, 0x10), None);
}

#[test]
fn any_value_decodes_side_band_parts_without_packed_tags() {
    let looks_like_packed_int = 0x11;
    let decoded =
        AnyValue::decode_parts(looks_like_packed_int, ValueKind::LIST.tag()).expect("strict side-band decode");

    assert_eq!(decoded.raw(), looks_like_packed_int);
    assert_eq!(decoded.kind(), ValueKind::LIST);
}

#[test]
fn any_value_decodes_heap_object_words() {
    let decoded = AnyValue::decode_tagged_heap_bits(heap_object_word(0x2000 as *const u8, ValueKind::RESOURCE))
        .expect("heap bits");

    assert_eq!(decoded.raw(), 0x2000);
    assert_eq!(decoded.kind(), ValueKind::RESOURCE);
    assert_eq!(decoded.heap_addr(), Some(0x2000 as *mut u8));
}

#[test]
fn list_cons_stores_canonical_head_kind_in_link_high_bits() {
    let cons = ListCons::new(2.5f64.to_bits(), ValueKind::FLOAT, EMPTY_LIST);

    assert_eq!(cons.head, 2.5f64.to_bits());
    assert_eq!(cons.head_kind(), ValueKind::FLOAT);
    assert_eq!(cons.head_value(), AnyValue::float(2.5));
    assert_eq!(cons.tail(), proper(EMPTY_LIST));
    assert_eq!(cons.link & LOW_NIBBLE, 0);
    assert_eq!(
        (cons.link & LIST_LINK_KIND_MASK) >> LIST_LINK_KIND_SHIFT,
        TAG_KIND_FLOAT
    );
}

#[test]
fn list_link_keeps_alias_bit_in_high_metadata() {
    let mut heap = test_heap();
    let tail = list_cell(&mut heap, 3, EMPTY_LIST);
    let mut cons = ListCons::new(7, ValueKind::INT, tail);

    assert_eq!(cons.tail(), proper(tail));
    assert!(!cons.aliased());

    cons.mark_aliased();

    assert!(cons.aliased());
    assert_eq!(cons.head_kind(), ValueKind::INT);
    assert_eq!(cons.tail(), proper(tail));
    assert_ne!(cons.link & LIST_LINK_ALIAS_MASK, 0);
    assert_eq!(cons.link & LOW_NIBBLE, 0);
}

#[test]
fn a_rewritten_cell_takes_the_new_link_whole_and_loses_a_terminator_flag() {
    let mut heap = test_heap();
    let new_tail = list_cell(&mut heap, 2, EMPTY_LIST);
    let terminator = ListCons::new(3, ValueKind::INT, EMPTY_LIST);
    let mut cons = ListCons::with_link(
        7,
        ListLink::to_terminator(&terminator as *const ListCons as u64, ValueKind::ATOM),
    );
    assert!(matches!(cons.tail(), ListTail::Terminator(_)));

    cons.rewrite(11, ListLink::new(new_tail, ValueKind::FLOAT));

    assert_eq!(cons.head as i64, 11);
    assert_eq!(cons.head_kind(), ValueKind::FLOAT);
    assert!(!cons.aliased());
    assert_eq!(cons.tail(), proper(new_tail));
}

#[test]
fn object_size_returns_list_size() {
    assert_eq!(object_size(heap_object_word(0x1000 as *const u8, ValueKind::LIST)), 16);
}

#[test]
fn object_size_dispatches_from_pointer_tag_and_object_local_metadata() {
    #[repr(align(16))]
    struct AlignedWords([u64; 8]);

    let mut words = AlignedWords([0; 8]);
    let addr = words.0.as_mut_ptr() as *mut u8;
    let write_word0 = |value| unsafe {
        ptr::write(addr as *mut u64, value);
    };

    write_word0(map_header_word(3));
    assert_eq!(
        object_size(heap_object_word(addr, ValueKind::MAP)),
        map_size_for_count(3)
    );

    write_word0(closure_header_word(ClosureDenotationId::user(0), 2, 0, 0));
    assert_eq!(
        object_size(heap_object_word(addr, ValueKind::CLOSURE)),
        lambda_size_for_count(2)
    );

    let frame = ContinuationShape {
        words: 6,
        refs: 2,
        pairs: 1,
    };
    write_word0(frame.header_word(0));
    assert_eq!(
        object_size(heap_object_word(addr, ValueKind::CLOSURE)),
        frame.size(),
        "a continuation is sized by its word count alone: it has no kind bytes"
    );

    write_word0(bitstring_header_word(17));
    assert_eq!(
        object_size(heap_object_word(addr, ValueKind::BITSTRING)),
        bitstring_size_for_bit_len(17)
    );
    assert_eq!(
        object_size(heap_object_word(addr, ValueKind::BINVIEW)),
        crate::bits::BINVIEW_BYTES
    );
    assert_eq!(object_size(heap_object_word(addr, ValueKind::RESOURCE)), 16);
}

#[test]
fn a_fixed_size_kind_is_sized_without_reading_its_object() {
    // The address is never dereferenced: a constant-size kind answers from the
    // kind the caller already holds.
    let nowhere = 0x10 as *const u8;
    let size = |kind| unsafe { object_size_of_kind(kind, nowhere) };
    assert_eq!(size(ValueKind::LIST), 16);
    assert_eq!(size(ValueKind::BINVIEW), crate::bits::BINVIEW_BYTES);
    assert_eq!(size(ValueKind::BINREF), crate::bits::BINREF_BYTES);
    assert_eq!(size(ValueKind::RESOURCE), crate::resource::RESOURCE_STUB_SIZE);
}

#[test]
fn pointers_leave_the_low_nibble_clear() {
    let mut heap = test_heap();
    let p = heap.alloc_zeroed_tuple(0) as u64;
    assert_eq!(p & LOW_NIBBLE, 0);
}

#[test]
fn any_value_recognizes_explicit_list_typed_pointer() {
    let addr = 0x1000 as *mut u8;
    let tv = AnyValue::heap_ptr(addr, ValueKind::LIST);

    assert_eq!(tv.kind(), ValueKind::LIST);
    assert_eq!(tv.heap_addr(), Some(addr));
    assert_eq!(tv.heap_object_word(), Some(heap_object_word(addr, ValueKind::LIST)));
}

/// Float rendering parity with Elixir, pinned against real Elixir output.
///
/// Each row is an f64's exact bits, what `inspect/1` prints for it, and what
/// `Float.to_string/1` prints. Bits rather than decimal literals: a literal is
/// a lossy way to name a float, and the boundaries this table exists to pin are
/// exactly where a rounded literal would name the neighbouring value.
///
/// The sample is a structured sweep across exponents and mantissas plus random
/// bit patterns, so it covers both sides of every boundary where the two
/// notations trade places, the subnormal and finite extremes, and the digit
/// ties where Rust's `Display` and Erlang round differently.
const ELIXIR_FLOAT_RENDERINGS: &[(u64, &str, &str)] = &[
    (0x0000000000000000, "0.0", "0.0"),
    (0x0000000000000001, "5.0e-324", "5.0e-324"),
    (0x000e8f09d04ac28e, "2.0246424726138166e-308", "2.0246424726138166e-308"),
    (0x001043f730b79c5b, "2.2619948670935657e-308", "2.2619948670935657e-308"),
    (0x0014bdd170604f9f, "2.8844573960959986e-308", "2.8844573960959986e-308"),
    (0x0025cb733d4698d4, "6.061859707978443e-308", "6.061859707978443e-308"),
    (0x0040102774164bd7, "1.787079418683294e-307", "1.787079418683294e-307"),
    (0x0047d6432a1278d6, "2.6519500891779037e-307", "2.6519500891779037e-307"),
    (0x004b7660f4163025, "3.055295295940785e-307", "3.055295295940785e-307"),
    (0x006924306beb90fe, "1.1188278295937141e-306", "1.1188278295937141e-306"),
    (0x0075bff865a1e679, "1.93580393144175e-306", "1.93580393144175e-306"),
    (0x007c0082b95dadc5, "2.4922602549421966e-306", "2.4922602549421966e-306"),
    (0x007e138e58d6ca2b, "2.6768876364936465e-306", "2.6768876364936465e-306"),
    (0x0089a43dc47106fe, "4.5643505219345736e-306", "4.5643505219345736e-306"),
    (0x0092f96df60a57a6, "6.755087174403364e-306", "6.755087174403364e-306"),
    (0x00ae31f7fce03d4c, "2.1499689108293193e-305", "2.1499689108293193e-305"),
    (0x00b5d5f10c80035c, "3.1095082295086893e-305", "3.1095082295086893e-305"),
    (0x00bb45e6c8262a82, "3.8838116228704546e-305", "3.8838116228704546e-305"),
    (0x00c61f05e413eb4b, "6.300322231441246e-305", "6.300322231441246e-305"),
    (0x00c84bf286077850, "6.919921133368917e-305", "6.919921133368917e-305"),
    (0x00cb6c7475cdaa95, "7.810515361482627e-305", "7.810515361482627e-305"),
    (0x00cd651b17d766c7, "8.37195813524361e-305", "8.37195813524361e-305"),
    (0x00d2379599ccc38c, "1.0376819686540738e-304", "1.0376819686540738e-304"),
    (0x00d4ec4442ef9e51, "1.1918088894015122e-304", "1.1918088894015122e-304"),
    (0x00f766e7174feed6, "5.332080394177275e-304", "5.332080394177275e-304"),
    (0x00f9cf685b4f9193, "5.880788007836296e-304", "5.880788007836296e-304"),
    (0x0116d74401456949, "2.081695668654857e-303", "2.081695668654857e-303"),
    (0x01340d0a10b46f1f, "7.309690623888644e-303", "7.309690623888644e-303"),
    (0x0134980e59d70434, "7.507657034249667e-303", "7.507657034249667e-303"),
    (0x013a4d21d6104690, "9.588298485202048e-303", "9.588298485202048e-303"),
    (0x0145108d535d6a2a, "1.5358498053672284e-302", "1.5358498053672284e-302"),
    (0x0145eb41060dc5da, "1.5981381869800334e-302", "1.5981381869800334e-302"),
    (0x015cc24f7f19022a, "4.193711284589626e-302", "4.193711284589626e-302"),
    (0x015cced144a3f9e9, "4.2008354629927993e-302", "4.2008354629927993e-302"),
    (0x016a8d517fee4e30, "7.743762118169412e-302", "7.743762118169412e-302"),
    (0x017fb1142101f081, "1.8485451948682363e-301", "1.8485451948682363e-301"),
    (0x0186771832cc0931, "2.620745745532107e-301", "2.620745745532107e-301"),
    (0x01a59ba37fec671b, "1.0082963129055214e-300", "1.0082963129055214e-300"),
    (0x01b164bee6c33172, "1.6232756141933153e-300", "1.6232756141933153e-300"),
    (0x01b45f5f0518d439, "1.9012953794428662e-300", "1.9012953794428662e-300"),
    (0x01b784b569bd4f0a, "2.1948860686376676e-300", "2.1948860686376676e-300"),
    (0x01fb83696c425e5d, "4.108349994179453e-299", "4.108349994179453e-299"),
    (0x01fee7403b834789, "4.6145516558588377e-299", "4.6145516558588377e-299"),
    (0x02055f8b11deb6ed, "6.382990305360517e-299", "6.382990305360517e-299"),
    (0x02373629e01e88d4, "5.545605080711948e-298", "5.545605080711948e-298"),
    (0x026a2f94a131d347, "5.004966298675401e-297", "5.004966298675401e-297"),
    (0x0279a675b62e6839, "9.805180870524466e-297", "9.805180870524466e-297"),
    (0x0286eedc9f17cd4e, "1.7532997534704746e-296", "1.7532997534704746e-296"),
    (0x02b72b1f4f834a23, "1.4170369705048226e-295", "1.4170369705048226e-295"),
    (0x02b8097c043dbe62, "1.470162727580676e-295", "1.470162727580676e-295"),
    (0x02be80553ebcf4eb, "1.8655316734411103e-295", "1.8655316734411103e-295"),
    (0x030a8c607b88eee7, "5.196031004180577e-294", "5.196031004180577e-294"),
    (0x031f86eb944c0200, "1.2340914126809183e-293", "1.2340914126809183e-293"),
    (0x033098d1870d10c0, "2.598677837803238e-293", "2.598677837803238e-293"),
    (0x0334570135e2d3c9, "3.1847272116846657e-293", "3.1847272116846657e-293"),
    (0x03359b37f117c519, "3.383024034167525e-293", "3.383024034167525e-293"),
    (0x033f7a7f9a4b5701, "4.9287681942296286e-293", "4.9287681942296286e-293"),
    (0x0341ac2e2cc9cb75, "5.534191378394011e-293", "5.534191378394011e-293"),
    (0x0342827167df63d8, "5.79628754804084e-293", "5.79628754804084e-293"),
    (0x034af5b2114e0482, "8.442480410726712e-293", "8.442480410726712e-293"),
    (0x03524c6b03848a45, "1.146040330273772e-292", "1.146040330273772e-292"),
    (0x035e8a9b5dd48beb, "1.912817940588642e-292", "1.912817940588642e-292"),
    (0x03666e9e8de6f66c, "2.8098574244062943e-292", "2.8098574244062943e-292"),
    (0x036b1f9ce17269a2, "3.3975022236499412e-292", "3.3975022236499412e-292"),
    (0x03745e20be197b21, "5.102534259570465e-292", "5.102534259570465e-292"),
    (0x03a4de4b58ccd82f, "4.182366114641191e-291", "4.182366114641191e-291"),
    (0x03c68d04ec70950d, "1.8078285137609774e-290", "1.8078285137609774e-290"),
    (0x03d413492b64b4ee, "3.218748134450331e-290", "3.218748134450331e-290"),
    (0x03f3165e90f8624f, "1.2241383682418963e-289", "1.2241383682418963e-289"),
    (0x044c414c5bd0f0d7, "5.798699017309583e-288", "5.798699017309583e-288"),
    (0x0450ef516c703385, "6.950965830564038e-288", "6.950965830564038e-288"),
    (0x046c4792d7429a03, "2.3214918949252853e-287", "2.3214918949252853e-287"),
    (0x046c62429bd0fdcd, "2.3300494029647043e-287", "2.3300494029647043e-287"),
    (0x046c69b8e79842f7, "2.3324422497273505e-287", "2.3324422497273505e-287"),
    (0x04777870fb813991, "3.853416967009622e-287", "3.853416967009622e-287"),
    (0x047e6a1bfeccaf19, "4.993495686474547e-287", "4.993495686474547e-287"),
    (0x048000be7548443d, "5.254761381076845e-287", "5.254761381076845e-287"),
    (0x0499787ce01d348b, "1.6727238822376319e-286", "1.6727238822376319e-286"),
    (0x04a191a1d44e389c, "2.307587082629829e-286", "2.307587082629829e-286"),
    (0x04d0073357003517, "1.6841737645301586e-285", "1.6841737645301586e-285"),
    (0x04d4a48b9a07799c, "2.1690610740165946e-285", "2.1690610740165946e-285"),
    (0x04ecef4e9ca46300, "6.080712899762319e-285", "6.080712899762319e-285"),
    (0x04f9a61aa3528cd1, "1.0780326293308973e-284", "1.0780326293308973e-284"),
    (0x04fd28c42e64e472, "1.2255763250621942e-284", "1.2255763250621942e-284"),
    (0x05001b8c12ccdfcc, "1.3540200862226785e-284", "1.3540200862226785e-284"),
    (0x0519e2fc9e7dfe65, "4.352113788035583e-284", "4.352113788035583e-284"),
    (0x0519f2e9247fa716, "4.3625714383946297e-284", "4.3625714383946297e-284"),
    (0x05264eae1f99ae2d, "7.50070301341017e-284", "7.50070301341017e-284"),
    (0x0532208882fca5f1, "1.2190233278044394e-283", "1.2190233278044394e-283"),
    (0x053f6150c5c955ee, "2.110274507519897e-283", "2.110274507519897e-283"),
    (0x05405f4e3918c77d, "2.2020310926445135e-283", "2.2020310926445135e-283"),
    (0x05554c66eb989c64, "5.729173708162069e-283", "5.729173708162069e-283"),
    (0x05593e64dceaa770, "6.790434299070356e-283", "6.790434299070356e-283"),
    (0x05781b56a2820344, "2.593841730207113e-282", "2.593841730207113e-282"),
    (0x0583a2fa63e26ef4, "4.22572371063569e-282", "4.22572371063569e-282"),
    (0x05b19a867467bcef, "3.030581016268336e-281", "3.030581016268336e-281"),
    (0x05b4e2698fd1caa4, "3.595394457373291e-281", "3.595394457373291e-281"),
    (0x05bab26334996c04, "4.5960388764831595e-281", "4.5960388764831595e-281"),
    (0x05c058f2633e78b6, "5.628647264176332e-281", "5.628647264176332e-281"),
    (0x05d5fbf7456e6c28, "1.5138942593327542e-280", "1.5138942593327542e-280"),
    (0x05ddc8b910eaf17b, "2.0510117594290298e-280", "2.0510117594290298e-280"),
    (0x05e69ad471974d76, "3.1132557136477023e-280", "3.1132557136477023e-280"),
    (0x062912793fd9e421, "5.524917840714163e-279", "5.524917840714163e-279"),
    (0x062a152c848b7d27, "5.7476028282127976e-279", "5.7476028282127976e-279"),
    (0x062fef0bd67b90bd, "7.036947010795291e-279", "7.036947010795291e-279"),
    (0x0643c3e8d2565f93, "1.7421951482131458e-278", "1.7421951482131458e-278"),
    (0x064953a907c0d244, "2.2324117780006655e-278", "2.2324117780006655e-278"),
    (0x06549702d224fb0b, "3.629760531124291e-278", "3.629760531124291e-278"),
    (0x0669d660f41a0ce2, "9.109679621630449e-278", "9.109679621630449e-278"),
    (0x067149e03a42ce49, "1.2191110630925862e-277", "1.2191110630925862e-277"),
    (0x0671d3c3900eb7bb, "1.2570924309615862e-277", "1.2570924309615862e-277"),
    (0x06a1396ce7e4d8e6, "9.716638131228489e-277", "9.716638131228489e-277"),
    (0x06a2acf26257face, "1.0535325071199484e-276", "1.0535325071199484e-276"),
    (0x06a71efc136f4f04, "1.3043112597552383e-276", "1.3043112597552383e-276"),
    (0x06acf819c5b3dc0b, "1.6342167023510943e-276", "1.6342167023510943e-276"),
    (0x06c592fa7ed794e3, "4.8681883410813064e-276", "4.8681883410813064e-276"),
    (0x06e2d511f4f69a94, "1.699798576126368e-275", "1.699798576126368e-275"),
    (0x06edd7c39db4a952, "2.6936053186818976e-275", "2.6936053186818976e-275"),
    (0x06ff7b73fe3ac636, "5.6831560175898657e-275", "5.6831560175898657e-275"),
    (0x07033bc138debf30, "6.94401127046608e-275", "6.94401127046608e-275"),
    (0x07051ed1c7e5a72e, "7.62528130787293e-275", "7.62528130787293e-275"),
    (0x07151e1b9b0eed51, "1.524855540408304e-274", "1.524855540408304e-274"),
    (0x0723b762bd7d7488, "2.847347589212715e-274", "2.847347589212715e-274"),
    (0x07268ed74224bcef, "3.2577219466830815e-274", "3.2577219466830815e-274"),
    (0x07282c9640624976, "3.4911257194974323e-274", "3.4911257194974323e-274"),
    (0x072ddd7c632b0e2e, "4.3129962894087637e-274", "4.3129962894087637e-274"),
    (0x07315185643971be, "5.002104552367679e-274", "5.002104552367679e-274"),
    (0x075cfcd063702716, "3.3490029320944415e-273", "3.3490029320944415e-273"),
    (0x07875a5528cd53a3, "2.1584104967522014e-272", "2.1584104967522014e-272"),
    (0x0787e5cb91c3cf12, "2.208761894999633e-272", "2.208761894999633e-272"),
    (0x078dbe78e66ca243, "2.749120501951145e-272", "2.749120501951145e-272"),
    (0x07b8c9201fddcc3b, "1.8326695747074885e-271", "1.8326695747074885e-271"),
    (0x07c0ff340b643db1, "2.5135256714486654e-271", "2.5135256714486654e-271"),
    (0x07f724038a081cec, "2.7376630884707455e-270", "2.7376630884707455e-270"),
    (0x07f7978ef205607e, "2.7910596661993017e-270", "2.7910596661993017e-270"),
    (0x080d11f4023b0742, "6.878296057928286e-270", "6.878296057928286e-270"),
    (0x081dfed48acf1f62, "1.4194463916021465e-269", "1.4194463916021465e-269"),
    (0x082ffa46027cf43a, "3.0264964786588884e-269", "3.0264964786588884e-269"),
    (0x084560ef04f738a8, "8.093457678090258e-269", "8.093457678090258e-269"),
    (0x0848c05ea8b81e30, "9.370320124046242e-269", "9.370320124046242e-269"),
    (0x084e35c02eda18ec, "1.1436788363169912e-268", "1.1436788363169912e-268"),
    (0x086fd44f8b77583d, "4.819938406516638e-268", "4.819938406516638e-268"),
    (0x0888bbd33802ac3a, "1.4981758991026478e-267", "1.4981758991026478e-267"),
    (0x08a4146906ca775b, "4.865098876587284e-267", "4.865098876587284e-267"),
    (0x08accac821715e4c, "6.976015580222345e-267", "6.976015580222345e-267"),
    (0x08ae355d5a43355c, "7.3191791725750744e-267", "7.3191791725750744e-267"),
    (0x08b7161f42adb538, "1.1187172614637884e-266", "1.1187172614637884e-266"),
    (0x08c28df7cc2a87ed, "1.798227193027e-266", "1.798227193027e-266"),
    (0x08cde4aa935054c9, "2.8971211547010738e-266", "2.8971211547010738e-266"),
    (0x08dd7bbf3a7237a9, "5.7148022860220784e-266", "5.7148022860220784e-266"),
    (0x08f2006aa38b8ef4, "1.395711304629807e-265", "1.395711304629807e-265"),
    (0x08f228b3f1300872, "1.407912480634746e-265", "1.407912480634746e-265"),
    (0x08f9b1cf50299ff7, "1.992164424732987e-265", "1.992164424732987e-265"),
    (0x09030111acc593c2, "2.946882850113105e-265", "2.946882850113105e-265"),
    (0x092907f20ba211e2, "1.5525752669778051e-264", "1.5525752669778051e-264"),
    (0x093fa38e101fe2e4, "3.9248675516841155e-264", "3.9248675516841155e-264"),
    (0x09523c80102d9e6b, "9.04901332691766e-264", "9.04901332691766e-264"),
    (0x09626cff1adfadbf, "1.8286028475512933e-263", "1.8286028475512933e-263"),
    (0x096a7215d17b239b, "2.624508437835992e-263", "2.624508437835992e-263"),
    (0x0978b58229163c60, "4.9043253414401155e-263", "4.9043253414401155e-263"),
    (0x097d1604975ba469, "5.773084456185961e-263", "5.773084456185961e-263"),
    (0x097ee8d59cc0c560, "6.135018987872154e-263", "6.135018987872154e-263"),
    (0x099afc4ddba53f65, "2.1424725837699186e-262", "2.1424725837699186e-262"),
    (0x09b47b0dd0e0d1b2, "6.50411398618021e-262", "6.50411398618021e-262"),
    (0x09b58151f276dfcc, "6.829460408926708e-262", "6.829460408926708e-262"),
    (0x09c8e7a011432d4d, "1.5818182950491725e-261", "1.5818182950491725e-261"),
    (0x09d3b526679c3c18, "2.5034440610204566e-261", "2.5034440610204566e-261"),
    (0x09d631944544ae29, "2.81924533625478e-261", "2.81924533625478e-261"),
    (0x09d6d2504173b6de, "2.8990029984140464e-261", "2.8990029984140464e-261"),
    (0x09e51f8613c20dd4, "5.366513637704379e-261", "5.366513637704379e-261"),
    (0x09e9c90ce3a8ea88, "6.550988665051859e-261", "6.550988665051859e-261"),
    (0x0a16704f8f0ff575, "4.560597213867913e-260", "4.560597213867913e-260"),
    (0x0a2428ba5bba18c7, "8.194543255253052e-260", "8.194543255253052e-260"),
    (0x0a27c26771de3aa7, "9.658041211486997e-260", "9.658041211486997e-260"),
    (0x0a30666e31c1b061, "1.3333087948926848e-259", "1.3333087948926848e-259"),
    (0x0a3787f71529c8ed, "1.913049611937615e-259", "1.913049611937615e-259"),
    (0x0a45afe4768b4a2b, "3.52626397138948e-259", "3.52626397138948e-259"),
    (0x0a6124c0409dbf77, "1.114999590905696e-258", "1.114999590905696e-258"),
    (0x0a688ad8dd1ee14b, "1.5962108571260036e-258", "1.5962108571260036e-258"),
    (0x0a72c98ce4630809, "2.4438145161963857e-258", "2.4438145161963857e-258"),
    (0x0a85955ba9921116, "5.615057215105578e-258", "5.615057215105578e-258"),
    (0x0a881852a8208743, "6.268459985489601e-258", "6.268459985489601e-258"),
    (0x0a8aff1ede378715, "7.023316330412789e-258", "7.023316330412789e-258"),
    (0x0aac138afd47d105, "2.9216904578580222e-257", "2.9216904578580222e-257"),
    (0x0ad36b36290bd734, "1.616612690817672e-256", "1.616612690817672e-256"),
    (0x0ad4ac96d7568332, "1.7211230694630667e-256", "1.7211230694630667e-256"),
    (0x0ada9f20f1064dc0, "2.2162451484037842e-256", "2.2162451484037842e-256"),
    (0x0ae07e00820494c9, "2.7459470997110383e-256", "2.7459470997110383e-256"),
    (0x0ae13680659f7068, "2.865943739238337e-256", "2.865943739238337e-256"),
    (0x0ae86abddecc72e9, "4.065418740934982e-256", "4.065418740934982e-256"),
    (0x0afa79aff3bd8539, "8.816277628762909e-256", "8.816277628762909e-256"),
    (0x0afccf192b89d20b, "9.593377701226513e-256", "9.593377701226513e-256"),
    (0x0b046b93ba2bbf3e, "1.359985155830343e-255", "1.359985155830343e-255"),
    (0x0b14d0e892dcab6f, "2.7726942566219325e-255", "2.7726942566219325e-255"),
    (0x0b3c5a351efe47ca, "1.5106125612336732e-254", "1.5106125612336732e-254"),
    (0x0b44079f8c4030fa, "2.1343705210444052e-254", "2.1343705210444052e-254"),
    (0x0b44b3fc1f6ce58b, "2.206115956584641e-254", "2.206115956584641e-254"),
    (0x0b61852ae5535b43, "7.467794718292409e-254", "7.467794718292409e-254"),
    (0x0b628914b753239e, "7.900549926355208e-254", "7.900549926355208e-254"),
    (0x0b68090255441c17, "1.0244747454226436e-253", "1.0244747454226436e-253"),
    (0x0b74483bd2e088c0, "1.7290116708621678e-253", "1.7290116708621678e-253"),
    (0x0bada2fd0f1cd09d, "2.0211712300769602e-252", "2.0211712300769602e-252"),
    (0x0bafea650d70eb13, "2.176590455314517e-252", "2.176590455314517e-252"),
    (0x0bcd0158ea32c647, "7.912440283949659e-252", "7.912440283949659e-252"),
    (0x0bce029438a2d847, "8.186546006500707e-252", "8.186546006500707e-252"),
    (0x0bd4a849c3d392da, "1.1270385699910007e-251", "1.1270385699910007e-251"),
    (0x0bda57977147709b, "1.4371924514646709e-251", "1.4371924514646709e-251"),
    (0x0bf6ad5011eef04f, "4.948906888726823e-251", "4.948906888726823e-251"),
    (0x0c16d429db754928, "1.9928105276010275e-250", "1.9928105276010275e-250"),
    (0x0c1c06214d921025, "2.446317930268834e-250", "2.446317930268834e-250"),
    (0x0c367f3329e1b881, "7.855354558480357e-250", "7.855354558480357e-250"),
    (0x0c43824061615d60, "1.3623981505964628e-249", "1.3623981505964628e-249"),
    (0x0c541c38ab982f8d, "2.8088001939267156e-249", "2.8088001939267156e-249"),
    (0x0c7df386a94892ef, "1.6733195434058613e-248", "1.6733195434058613e-248"),
    (0x0c8c4c4724bf2d33, "3.1619043125233454e-248", "3.1619043125233454e-248"),
    (0x0c8f866df63e4f4b, "3.52249407030371e-248", "3.52249407030371e-248"),
    (0x0cbab0989d6c5ce3, "2.3857743199735736e-247", "2.3857743199735736e-247"),
    (0x0cbd3e084bc3cb1e, "2.6139381686497215e-247", "2.6139381686497215e-247"),
    (0x0cd667ce4ba72fd9, "8.011208610779446e-247", "8.011208610779446e-247"),
    (0x0cf73ee689e5a92b, "3.3246526800512227e-246", "3.3246526800512227e-246"),
    (0x0d44cc2956b5ae29, "9.518418320684819e-245", "9.518418320684819e-245"),
    (0x0d4f600c105fef32, "1.4359516480219654e-244", "1.4359516480219654e-244"),
    (0x0d6fe23f6b1501cf, "5.836914497111973e-244", "5.836914497111973e-244"),
    (0x0d720f7aa8d09ccc, "6.612603123653075e-244", "6.612603123653075e-244"),
    (0x0d7714361b42f398, "8.450055830605355e-244", "8.450055830605355e-244"),
    (0x0d854cc6eff47e7c, "1.559736717632053e-243", "1.559736717632053e-243"),
    (0x0d8a4b8e6fa04b45, "1.9255244582770005e-243", "1.9255244582770005e-243"),
    (0x0d9404325d14b8f3, "2.9314962440331907e-243", "2.9314962440331907e-243"),
    (0x0da490e3e214333e, "6.023970803161947e-243", "6.023970803161947e-243"),
    (0x0dad12c3f4dfcfcc, "8.51584750350038e-243", "8.51584750350038e-243"),
    (0x0dd798c8828194bd, "5.529384387518936e-242", "5.529384387518936e-242"),
    (0x0dee5de46506cbd3, "1.4231544572427259e-241", "1.4231544572427259e-241"),
    (0x0df139a905a83b7f, "1.614539408238899e-241", "1.614539408238899e-241"),
    (0x0e058daaafb4c8af, "4.0404429860645914e-241", "4.0404429860645914e-241"),
    (0x0e3f1e22c028fedf, "4.66671421690752e-240", "4.66671421690752e-240"),
    (0x0e4231ebaa0ba0c7, "5.457397365910742e-240", "5.457397365910742e-240"),
    (0x0e536ec2df2bb94a, "1.1657239919141182e-239", "1.1657239919141182e-239"),
    (0x0e5c7814e6f2b71a, "1.7077988794373718e-239", "1.7077988794373718e-239"),
    (0x0e8f61e74ac12774, "1.5060524323399492e-238", "1.5060524323399492e-238"),
    (0x0e8fc6dca9d1fe6c, "1.5249783215336014e-238", "1.5249783215336014e-238"),
    (0x0ea31a012c4d029e, "3.666762145950348e-238", "3.666762145950348e-238"),
    (0x0eb1ada71b9d1657, "6.787107032619075e-238", "6.787107032619075e-238"),
    (0x0ec86bfd20cbf35b, "1.8752175312816403e-237", "1.8752175312816403e-237"),
    (0x0ed4d459cec1630b, "3.198763808784565e-237", "3.198763808784565e-237"),
    (0x0ed7de5252f36ddc, "3.665451921099828e-237", "3.665451921099828e-237"),
    (0x0edb96f7778e2e7c, "4.2369234434726024e-237", "4.2369234434726024e-237"),
    (0x0ee88c236d81e4d6, "7.539441856890193e-237", "7.539441856890193e-237"),
    (0x0ef9e76b71d9feba, "1.5912190407476682e-236", "1.5912190407476682e-236"),
    (0x0f0b3393277d2fb2, "3.341840311306923e-236", "3.341840311306923e-236"),
    (0x0f20c432da53e858, "8.239355687539097e-236", "8.239355687539097e-236"),
    (0x0f346dc86d24cba2, "2.007830726551799e-235", "2.007830726551799e-235"),
    (0x0f479ccd8965cdef, "4.641470267608057e-235", "4.641470267608057e-235"),
    (0x0f93a88a38e43b3e, "1.236547026897653e-233", "1.236547026897653e-233"),
    (0x0fa33dae1d400499, "2.4205809427938787e-233", "2.4205809427938787e-233"),
    (0x0fa4dd69db854b59, "2.6248809075349847e-233", "2.6248809075349847e-233"),
    (0x0faa38a4fee18153, "3.2987321436471623e-233", "3.2987321436471623e-233"),
    (0x0fb9365f9c70b981, "6.343624848119044e-233", "6.343624848119044e-233"),
    (0x0fc6037c8c63bc77, "1.1077577833918558e-232", "1.1077577833918558e-232"),
    (0x0fc66ee759d313a5, "1.1288725950221709e-232", "1.1288725950221709e-232"),
    (0x0fe6bbeb37d4c0ee, "4.576045282089644e-232", "4.576045282089644e-232"),
    (0x0ffd3736d535f1cb, "1.1761409004605914e-231", "1.1761409004605914e-231"),
    (0x100cdc201b7d020a, "2.3236335427267919e-231", "2.3236335427267919e-231"),
    (0x1020ebecaef751b5, "5.449720791315861e-231", "5.449720791315861e-231"),
    (0x104d1980c8a4d41d, "3.748699803064164e-230", "3.748699803064164e-230"),
    (0x106058df1ca9c398, "8.423556285488215e-230", "8.423556285488215e-230"),
    (0x10741448b955e7ef, "2.0693334040228794e-229", "2.0693334040228794e-229"),
    (0x107658df92da0645, "2.303062264982446e-229", "2.303062264982446e-229"),
    (0x10822a5f49a13681, "3.744217410664081e-229", "3.744217410664081e-229"),
    (0x109a8e8f9990cd2d, "1.0947635603557826e-228", "1.0947635603557826e-228"),
    (0x10b8f6c651e3d9ab, "4.1163930512218546e-228", "4.1163930512218546e-228"),
    (0x10c45cc9e27de958, "6.71526939118152e-228", "6.71526939118152e-228"),
    (0x10c908850d36c4b9, "8.255645798474133e-228", "8.255645798474133e-228"),
    (0x10e207c5ddda3e80, "2.37847040332292e-227", "2.37847040332292e-227"),
    (0x11079c90b3e48a94, "1.2458862076873421e-226", "1.2458862076873421e-226"),
    (0x1114b6cf6f944b3e, "2.1859961609928796e-226", "2.1859961609928796e-226"),
    (0x1119aabfac900ac5, "2.7086828849449206e-226", "2.7086828849449206e-226"),
    (0x1130d1c2e42c1a04, "7.099916559841523e-226", "7.099916559841523e-226"),
    (0x1139c946585e50cc, "1.0885066999024823e-225", "1.0885066999024823e-225"),
    (0x1172ec673d1c7f1c, "1.2780962694001127e-224", "1.2780962694001127e-224"),
    (0x11989ba965385120, "6.648145217557014e-224", "6.648145217557014e-224"),
    (0x11a1c134d7febfe0, "9.59327461213958e-224", "9.59327461213958e-224"),
    (0x11b095627e3fc9ab, "1.7920920575995526e-223", "1.7920920575995526e-223"),
    (0x11b3b60a343ff309, "2.1300703024963464e-223", "2.1300703024963464e-223"),
    (0x11d13a9a14fa2d13, "7.447338782349294e-223", "7.447338782349294e-223"),
    (0x11e391ad78c74dd1, "1.69177665320213e-222", "1.69177665320213e-222"),
    (0x11e66deedf5783d5, "1.939060571122639e-222", "1.939060571122639e-222"),
    (0x11ea59c930a11403, "2.2780633698075184e-222", "2.2780633698075184e-222"),
    (0x11f4d861e83dc0d0, "3.6042108569358656e-222", "3.6042108569358656e-222"),
    (0x1203b4edc3fa89ee, "6.814724102595579e-222", "6.814724102595579e-222"),
    (0x1208d7ebbc14fcf5, "8.591024331869826e-222", "8.591024331869826e-222"),
    (0x12205decbd41ea2d, "2.2639115485521563e-221", "2.2639115485521563e-221"),
    (0x12237be45df78768, "2.6950714091684894e-221", "2.6950714091684894e-221"),
    (0x1227aba991192332, "3.274173260115735e-221", "3.274173260115735e-221"),
    (0x124f9adebb671e45, "1.7486723675594522e-220", "1.7486723675594522e-220"),
    (0x1254353db8dc9890, "2.2361757668144455e-220", "2.2361757668144455e-220"),
    (0x12548ba2cf2d6415, "2.273520656564413e-220", "2.273520656564413e-220"),
    (0x12605b6362ba0237, "3.620065599410809e-220", "3.620065599410809e-220"),
    (0x12752aad0b572f2a, "9.369067954315417e-220", "9.369067954315417e-220"),
    (0x12a404942319fc61, "7.088451291561908e-219", "7.088451291561908e-219"),
    (0x12cd90a558327b2c, "4.1876596064251003e-218", "4.1876596064251003e-218"),
    (0x12e4e941fae16129, "1.1847625871929254e-217", "1.1847625871929254e-217"),
    (0x130bb54375d170e7, "6.2794161256170226e-217", "6.2794161256170226e-217"),
    (0x131c862ae3206e75, "1.2928702964907436e-216", "1.2928702964907436e-216"),
    (0x1326f7356f9dc0b5, "2.0818624908878626e-216", "2.0818624908878626e-216"),
    (0x13480d29efedd06e, "8.721152100950483e-216", "8.721152100950483e-216"),
    (0x135286d66e3aebca, "1.3435734210459132e-215", "1.3435734210459132e-215"),
    (0x1360ffa670d0f86e, "2.4655119826280456e-215", "2.4655119826280456e-215"),
    (0x137dd525f37eba09, "8.653949572042695e-215", "8.653949572042695e-215"),
    (0x13854099064db441, "1.2329905632444828e-214", "1.2329905632444828e-214"),
    (0x139d310eac6aa5a5, "3.387204704854595e-214", "3.387204704854595e-214"),
    (0x13c3751e239ee996, "1.806175405346591e-213", "1.806175405346591e-213"),
    (0x13c426edfa370db7, "1.870650778237186e-213", "1.870650778237186e-213"),
    (0x13cbcb29021c8c28, "2.5799886755252387e-213", "2.5799886755252387e-213"),
    (0x13dae62c5a36920c, "4.9939139909961664e-213", "4.9939139909961664e-213"),
    (0x13ed10944897eb66, "1.0791948263255249e-212", "1.0791948263255249e-212"),
    (0x13f54c1956096760, "1.5815642347257403e-212", "1.5815642347257403e-212"),
    (0x140137693137c366, "2.557034822076009e-212", "2.557034822076009e-212"),
    (0x140de7408814003c, "4.4413254273326754e-212", "4.4413254273326754e-212"),
    (0x1417338f91c7b197, "6.891875597493676e-212", "6.891875597493676e-212"),
    (0x1417e7c27322b2b9, "7.100966372683896e-212", "7.100966372683896e-212"),
    (0x14420193206f2479, "4.278917779462196e-211", "4.278917779462196e-211"),
    (0x144d376aee31a5e4, "6.942899367510994e-211", "6.942899367510994e-211"),
    (0x14672a9dc0ab9931, "2.202079000193578e-210", "2.202079000193578e-210"),
    (0x14744838ebc85502, "3.855816451425185e-210", "3.855816451425185e-210"),
    (0x147f80e62a1a8d7c, "5.989106103092956e-210", "5.989106103092956e-210"),
    (0x1481072249b0fd7f, "6.474306846773148e-210", "6.474306846773148e-210"),
    (0x1481a88563cefad2, "6.714003477666227e-210", "6.714003477666227e-210"),
    (0x14845418050451a9, "7.729264753019944e-210", "7.729264753019944e-210"),
    (0x14ac3ca2f7a5aa86, "4.2944687686013175e-209", "4.2944687686013175e-209"),
    (0x14bcb8091fbfe229, "8.735558094784039e-209", "8.735558094784039e-209"),
    (0x14bd30809c011221, "8.878694534103332e-209", "8.878694534103332e-209"),
    (0x14c04a3964d525ab, "9.909972557947407e-209", "9.909972557947407e-209"),
    (0x14c20c4bf2243bc6, "1.0979508776038959e-208", "1.0979508776038959e-208"),
    (0x14caca2c580ba970, "1.629751908227734e-208", "1.629751908227734e-208"),
    (0x14ebab0e2a45c130, "6.732768378134368e-208", "6.732768378134368e-208"),
    (0x15229d979ff8c419, "7.24786184071369e-207", "7.24786184071369e-207"),
    (0x152a8118bde90028, "1.031927201090267e-206", "1.031927201090267e-206"),
    (0x15339dd85a5aa68f, "1.5275179874241602e-206", "1.5275179874241602e-206"),
    (0x154ab7edb11b8751, "4.1610657134135833e-206", "4.1610657134135833e-206"),
    (0x155befdabf0e30e2, "8.701651347883191e-206", "8.701651347883191e-206"),
    (0x155cc8e0a851207c, "8.965703038835023e-206", "8.965703038835023e-206"),
    (0x1562de96cee20c14, "1.17547419998473e-205", "1.17547419998473e-205"),
    (0x157af7fe6d56a178, "3.3600318702466826e-205", "3.3600318702466826e-205"),
    (0x157f8a1635c1c229, "3.9294920296248182e-205", "3.9294920296248182e-205"),
    (0x15ae744487a12633, "3.035426562595381e-204", "3.035426562595381e-204"),
    (0x15b448702b9fc96a, "4.043284645982232e-204", "4.043284645982232e-204"),
    (0x15d0a2dc68c852cc, "1.3265280498758356e-203", "1.3265280498758356e-203"),
    (0x15d3e40a9233e018, "1.5860427584409306e-203", "1.5860427584409306e-203"),
    (0x15eab26d2ec033db, "4.257503828170553e-203", "4.257503828170553e-203"),
    (0x15f0dbdd65d74419, "5.377133274401232e-203", "5.377133274401232e-203"),
    (0x15fdafc237330e68, "9.468534511681158e-203", "9.468534511681158e-203"),
    (0x16056a7762b1ade1, "1.366120273007761e-202", "1.366120273007761e-202"),
    (0x160caed64bd028e8, "1.8296872203300763e-202", "1.8296872203300763e-202"),
    (0x161852f8b439d634, "3.1032719447860587e-202", "3.1032719447860587e-202"),
    (0x1619ecdd5ddeb7c2, "3.307546223221788e-202", "3.307546223221788e-202"),
    (0x16329c48dc009fb1, "9.497310696038193e-202", "9.497310696038193e-202"),
    (0x16367eff34241c37, "1.1480208943801857e-201", "1.1480208943801857e-201"),
    (0x1685d567a70a129e, "3.5654840463901025e-200", "3.5654840463901025e-200"),
    (0x168d346d178f13b2, "4.769215800456954e-200", "4.769215800456954e-200"),
    (0x1695ad007ed21037, "7.07942196114434e-200", "7.07942196114434e-200"),
    (0x16a862a5012e65fa, "1.5928743739654147e-199", "1.5928743739654147e-199"),
    (0x16e23f9738f7909d, "1.9072063638810622e-198", "1.9072063638810622e-198"),
    (0x16e72d85b76899ac, "2.4223979031853643e-198", "2.4223979031853643e-198"),
    (0x1705d0a3869289de, "9.119855963930284e-198", "9.119855963930284e-198"),
    (0x170e2032946787fb, "1.2594213150893576e-197", "1.2594213150893576e-197"),
    (0x17138ab6a267f616, "1.633911436016345e-197", "1.633911436016345e-197"),
    (0x1719f57785860fa1, "2.1704430041687697e-197", "2.1704430041687697e-197"),
    (0x1745a702c8dc275b, "1.4483002498980462e-196", "1.4483002498980462e-196"),
    (0x176c0771973171dc, "7.499315554637027e-196", "7.499315554637027e-196"),
    (0x177cb01a4ff7d007, "1.5351174487336755e-195", "1.5351174487336755e-195"),
    (0x177d866551563a8e, "1.5799105183931074e-195", "1.5799105183931074e-195"),
    (0x179931a5d271bfb7, "5.392607963390321e-195", "5.392607963390321e-195"),
    (0x17a4e6478b39c4b8, "8.94683270121127e-195", "8.94683270121127e-195"),
    (0x17b2fd61d21c1eac, "1.6258579655120077e-194", "1.6258579655120077e-194"),
    (0x17b74b4060160ffc, "1.99437108062971e-194", "1.99437108062971e-194"),
    (0x17b9166ad149b524, "2.147936124403436e-194", "2.147936124403436e-194"),
    (0x17c7a93a2bc57aad, "4.0516013405322094e-194", "4.0516013405322094e-194"),
    (0x17d3147fc0c78327, "6.534357086704967e-194", "6.534357086704967e-194"),
    (0x17d57e22d7a1a3c2, "7.360616058091421e-194", "7.360616058091421e-194"),
    (0x17dfb96ff23a14e2, "1.0864649767611288e-193", "1.0864649767611288e-193"),
    (0x17e21d6a9c6b47cc, "1.2407632725519399e-193", "1.2407632725519399e-193"),
    (0x1802ffe7cb55b244, "5.205446010788599e-193", "5.205446010788599e-193"),
    (0x1810f02472cace2c, "9.281247460587583e-193", "9.281247460587583e-193"),
    (0x18135611a939d471, "1.0595319811603943e-192", "1.0595319811603943e-192"),
    (0x181f7dc350719dbe, "1.7255710346704952e-192", "1.7255710346704952e-192"),
    (0x1825f6dcba189067, "2.407078509793742e-192", "2.407078509793742e-192"),
    (0x1826f1fa1204414f, "2.5145776070504015e-192", "2.5145776070504015e-192"),
    (0x1828b894190fb67f, "2.709187019231786e-192", "2.709187019231786e-192"),
    (0x182da14cfa8c8607, "3.24717441114778e-192", "3.24717441114778e-192"),
    (0x1853e3e238f57419, "1.7438184777255012e-191", "1.7438184777255012e-191"),
    (0x1874fe39e39fcc50, "7.36204942147925e-191", "7.36204942147925e-191"),
    (0x187be853597fb1b4, "9.786874755145848e-191", "9.786874755145848e-191"),
    (0x187fdec3577525bb, "1.1176533210282191e-190", "1.1176533210282191e-190"),
    (0x1888dee31c55ffb2, "1.7443753477388407e-190", "1.7443753477388407e-190"),
    (0x18905e9074c41a86, "2.2962294925671883e-190", "2.2962294925671883e-190"),
    (0x189439352479eba4, "2.83686299819264e-190", "2.83686299819264e-190"),
    (0x18950d26b1501993, "2.952997964655511e-190", "2.952997964655511e-190"),
    (0x189dec38d78d3b1c, "4.197436570171701e-190", "4.197436570171701e-190"),
    (0x18bf08a338c19569, "1.7413130932805814e-189", "1.7413130932805814e-189"),
    (0x18cb6a7c614b48b8, "3.0766365845864485e-189", "3.0766365845864485e-189"),
    (0x18f3b68970d32e36, "1.7697674734280497e-188", "1.7697674734280497e-188"),
    (0x2b2bff2ee48e0530, "1.0e-100", "1.0e-100"),
    (0x37d5c72fb1552d83, "1.0e-39", "1.0e-39"),
    (0x380b38fb9daa78e4, "1.0e-38", "1.0e-38"),
    (0x3841039d428a8b8e, "9.999999999999999e-38", "9.999999999999999e-38"),
    (0x38754484932d2e72, "1.0e-36", "1.0e-36"),
    (0x38aa95a5b7f87a0f, "1.0e-35", "1.0e-35"),
    (0x38e09d8792fb4c49, "1.0e-34", "1.0e-34"),
    (0x3914c4e977ba1f5b, "9.999999999999999e-34", "9.999999999999999e-34"),
    (0x3949f623d5a8a732, "9.999999999999999e-33", "9.999999999999999e-33"),
    (0x398039d665896880, "1.0e-31", "1.0e-31"),
    (0x39b4484bfeebc29f, "9.999999999999999e-31", "9.999999999999999e-31"),
    (0x39e95a5efea6b348, "1.0000000000000001e-29", "1.0000000000000001e-29"),
    (0x3a1fb0f6be50601a, "1.0000000000000001e-28", "1.0000000000000001e-28"),
    (0x3a53ce9a36f23c10, "1.0e-27", "1.0e-27"),
    (0x3a88c240c4aecb13, "9.999999999999999e-27", "9.999999999999999e-27"),
    (0x3abef2d0f5da7dd8, "9.999999999999999e-26", "9.999999999999999e-26"),
    (0x3af357c299a88ea8, "1.0000000000000001e-24", "1.0000000000000001e-24"),
    (0x3b282db34012b252, "1.0000000000000001e-23", "1.0000000000000001e-23"),
    (0x3b5e392010175ee6, "1.0e-22", "1.0e-22"),
    (0x3b92e3b40a0e9b4f, "1.0e-21", "1.0e-21"),
    (0x3bc79ca10c924223, "1.0e-20", "1.0e-20"),
    (0x3bfd83c94fb6d2ac, "1.0e-19", "1.0e-19"),
    (0x3c32725dd1d243ac, "1.0e-18", "1.0e-18"),
    (0x3c670ef54646d497, "1.0e-17", "1.0e-17"),
    (0x3c9cd2b297d889bc, "1.0e-16", "1.0e-16"),
    (0x3cd203af9ee75616, "1.0e-15", "1.0e-15"),
    (0x3d06849b86a12b9b, "1.0e-14", "1.0e-14"),
    (0x3d3c25c268497682, "1.0e-13", "1.0e-13"),
    (0x3d719799812dea11, "1.0e-12", "1.0e-12"),
    (0x3d751c51ce3718e1, "1.2e-12", "1.2e-12"),
    (0x3d75a36d735edfe7, "1.23e-12", "1.23e-12"),
    (0x3d75b7ffde92555c, "1.2345678901234001e-12", "1.2345678901234001e-12"),
    (0x3d75b7ffde925671, "1.234567890123456e-12", "1.234567890123456e-12"),
    (0x3d7a636641c4df1a, "1.5e-12", "1.5e-12"),
    (0x3d819799812dea11, "2.0e-12", "2.0e-12"),
    (0x3da5c5345ca8d1a8, "9.9e-12", "9.9e-12"),
    (0x3da5fd7fe1796495, "1.0e-11", "1.0e-11"),
    (0x3daa636641c4df19, "1.1999999999999999e-11", "1.1999999999999999e-11"),
    (0x3dab0c48d03697e0, "1.2299999999999999e-11", "1.2299999999999999e-11"),
    (0x3dab25ffd636eab2, "1.2345678901234e-11", "1.2345678901234e-11"),
    (0x3dab25ffd636ec0c, "1.2345678901234559e-11", "1.2345678901234559e-11"),
    (0x3db07e1fe91b0b70, "1.5e-11", "1.5e-11"),
    (0x3db5fd7fe1796495, "2.0e-11", "2.0e-11"),
    (0x3ddb368173d30612, "9.9e-11", "9.9e-11"),
    (0x3ddb7cdfd9d7bdbb, "1.0e-10", "1.0e-10"),
    (0x3de07e1fe91b0b70, "1.2e-10", "1.2e-10"),
    (0x3de0e7ad82221eed, "1.2300000000000001e-10", "1.2300000000000001e-10"),
    (0x3de0f7bfe5e252b0, "1.2345678901234002e-10", "1.2345678901234002e-10"),
    (0x3de0f7bfe5e25388, "1.234567890123456e-10", "1.234567890123456e-10"),
    (0x3de49da7e361ce4c, "1.5e-10", "1.5e-10"),
    (0x3deb7cdfd9d7bdbb, "2.0e-10", "2.0e-10"),
    (0x3e110210e863e3cc, "9.9e-10", "9.9e-10"),
    (0x3e112e0be826d695, "1.0e-9", "1.0e-9"),
    (0x3e149da7e361ce4c, "1.2e-9", "1.2e-9"),
    (0x3e152198e2aaa6a8, "1.23e-9", "1.23e-9"),
    (0x3e1535afdf5ae75c, "1.2345678901234002e-9", "1.2345678901234002e-9"),
    (0x3e1535afdf5ae86a, "1.234567890123456e-9", "1.234567890123456e-9"),
    (0x3e19c511dc3a41e0, "1.5000000000000002e-9", "1.5000000000000002e-9"),
    (0x3e212e0be826d695, "2.0e-9", "2.0e-9"),
    (0x3e454295227cdcbf, "9.900000000000001e-9", "9.900000000000001e-9"),
    (0x3e45798ee2308c3a, "1.0e-8", "1.0e-8"),
    (0x3e49c511dc3a41df, "1.2e-8", "1.2e-8"),
    (0x3e4a69ff1b555051, "1.23e-8", "1.23e-8"),
    (0x3e4a831bd731a133, "1.2345678901234002e-8", "1.2345678901234002e-8"),
    (0x3e4a831bd731a285, "1.2345678901234561e-8", "1.2345678901234561e-8"),
    (0x3e501b2b29a4692c, "1.5000000000000002e-8", "1.5000000000000002e-8"),
    (0x3e55798ee2308c3a, "2.0e-8", "2.0e-8"),
    (0x3e7a933a6b1c13ee, "9.9e-8", "9.9e-8"),
    (0x3e7ad7f29abcaf48, "1.0e-7", "1.0e-7"),
    (0x3e801b2b29a4692b, "1.2e-7", "1.2e-7"),
    (0x3e80823f71155233, "1.23e-7", "1.23e-7"),
    (0x3e8091f1667f04bf, "1.2345678901234e-7", "1.2345678901234e-7"),
    (0x3e8091f1667f0593, "1.234567890123456e-7", "1.234567890123456e-7"),
    (0x3e8421f5f40d8376, "1.5e-7", "1.5e-7"),
    (0x3e8ad7f29abcaf48, "2.0e-7", "2.0e-7"),
    (0x3eb09c0482f18c75, "9.9e-7", "9.9e-7"),
    (0x3eb0c6f7a0b5ed8d, "1.0e-6", "1.0e-6"),
    (0x3eb421f5f40d8376, "1.2e-6", "1.2e-6"),
    (0x3eb4a2cf4d5aa6bf, "1.2299999999999999e-6", "1.2299999999999999e-6"),
    (0x3eb4b66dc01ec5ef, "1.2345678901234e-6", "1.2345678901234e-6"),
    (0x3eb4b66dc01ec6f7, "1.2345678901234559e-6", "1.2345678901234559e-6"),
    (0x3eb92a737110e454, "1.5e-6", "1.5e-6"),
    (0x3ec0c6f7a0b5ed8d, "2.0e-6", "2.0e-6"),
    (0x3ee4c305a3adef92, "9.9e-6", "9.9e-6"),
    (0x3ee4f8b588e368f1, "1.0e-5", "1.0e-5"),
    (0x3ee92a737110e454, "1.2e-5", "1.2e-5"),
    (0x3ee9cb8320b15070, "1.23e-5", "1.23e-5"),
    (0x3ee9e4093026776c, "1.2345678901234002e-5", "1.2345678901234002e-5"),
    (0x3ee9e409302678b6, "1.2345678901234561e-5", "1.2345678901234561e-5"),
    (0x3eef75104d551d6a, "1.5000000000000002e-5", "1.5000000000000002e-5"),
    (0x3ef4f8b588e368f1, "2.0e-5", "2.0e-5"),
    (0x3f19f3c70c996b77, "9.900000000000001e-5", "9.900000000000001e-5"),
    (0x3f1a36e2eb1c432d, "0.0001", "0.0001"),
    (0x3f1f75104d551d69, "1.2e-4", "1.2e-4"),
    (0x3f201f31f46ed246, "1.23e-4", "1.23e-4"),
    (0x3f202e85be180aa3, "1.2345678901234e-4", "1.2345678901234e-4"),
    (0x3f202e85be180b72, "1.2345678901234562e-4", "1.2345678901234562e-4"),
    (0x3f23a92a30553262, "1.5000000000000001e-4", "1.5000000000000001e-4"),
    (0x3f2a36e2eb1c432d, "0.0002", "0.0002"),
    (0x3f50385c67dfe32a, "9.9e-4", "9.9e-4"),
    (0x3f50624dd2f1a9fc, "0.001", "0.001"),
    (0x3f53a92a30553261, "0.0012", "0.0012"),
    (0x3f5426fe718a86d7, "0.00123", "0.00123"),
    (0x3f543a272d9e0d4c, "0.0012345678901234001", "0.0012345678901234001"),
    (0x3f543a272d9e0e4e, "0.001234567890123456", "0.001234567890123456"),
    (0x3f589374bc6a7efa, "0.0015", "0.0015"),
    (0x3f60624dd2f1a9fc, "0.002", "0.002"),
    (0x3f84467381d7dbf5, "0.0099", "0.0099"),
    (0x3f847ae147ae147b, "0.01", "0.01"),
    (0x3f889374bc6a7efa, "0.012", "0.012"),
    (0x3f8930be0ded288d, "0.0123", "0.0123"),
    (0x3f8948b0f905909f, "0.012345678901234001", "0.012345678901234001"),
    (0x3f8948b0f90591e1, "0.01234567890123456", "0.01234567890123456"),
    (0x3f8eb851eb851eb8, "0.015", "0.015"),
    (0x3f947ae147ae147b, "0.02", "0.02"),
    (0x3fb95810624dd2f2, "0.099", "0.099"),
    (0x3fb999999999999a, "0.1", "0.1"),
    (0x3fbeb851eb851eb8, "0.12", "0.12"),
    (0x3fbf7ced916872b0, "0.123", "0.123"),
    (0x3fbf9add3746f4c7, "0.12345678901234002", "0.12345678901234002"),
    (0x3fbf9add3746f65a, "0.12345678901234561", "0.12345678901234561"),
    (0x3fc3333333333334, "0.15000000000000002", "0.15000000000000002"),
    (0x3fc999999999999a, "0.2", "0.2"),
    (0x3fd5555555555555, "0.3333333333333333", "0.3333333333333333"),
    (0x3fe0000000000000, "0.5", "0.5"),
    (0x3fefae147ae147af, "0.9900000000000001", "0.9900000000000001"),
    (0x3ff0000000000000, "1.0", "1.0"),
    (0x3ff199999999999a, "1.1", "1.1"),
    (0x3ff3333333333333, "1.2", "1.2"),
    (0x3ff3ae147ae147ae, "1.23", "1.23"),
    (0x3ff3c0ca428c58fc, "1.2345678901234", "1.2345678901234"),
    (0x3ff3c0ca428c59f8, "1.234567890123456", "1.234567890123456"),
    (0x3ff6a09e667f3bcd, "1.4142135623730951", "1.4142135623730951"),
    (0x3ff8000000000000, "1.5", "1.5"),
    (0x3ffbb67ae8584caa, "1.7320508075688772", "1.7320508075688772"),
    (0x4000000000000000, "2.0", "2.0"),
    (0x400199999999999a, "2.2", "2.2"),
    (0x4001e3779b97f4a8, "2.23606797749979", "2.23606797749979"),
    (0x4003988e1409212e, "2.449489742783178", "2.449489742783178"),
    (0x4004000000000000, "2.5", "2.5"),
    (0x40052a7fa9d2f8ea, "2.6457513110645907", "2.6457513110645907"),
    (0x4005bf0a8b145769, "2.718281828459045", "2.718281828459045"),
    (0x4006a09e667f3bcd, "2.8284271247461903", "2.8284271247461903"),
    (0x4008000000000000, "3.0", "3.0"),
    (0x400921fb54442d11, "3.14159265358979", "3.14159265358979"),
    (0x40094c583ada5b53, "3.1622776601683795", "3.1622776601683795"),
    (0x400a666666666667, "3.3000000000000003", "3.3000000000000003"),
    (0x400a887293fd6f34, "3.3166247903554", "3.3166247903554"),
    (0x400bb67ae8584caa, "3.4641016151377544", "3.4641016151377544"),
    (0x400cd82b446159f3, "3.605551275463989", "3.605551275463989"),
    (0x400deeea11683f49, "3.7416573867739413", "3.7416573867739413"),
    (0x400efbdeb14f4eda, "3.872983346207417", "3.872983346207417"),
    (0x4010000000000000, "4.0", "4.0"),
    (0x40107e0f66afed07, "4.123105625617661", "4.123105625617661"),
    (0x4010f876ccdf6cd9, "4.242640687119285", "4.242640687119285"),
    (0x40116f8334644df9, "4.358898943540674", "4.358898943540674"),
    (0x401199999999999a, "4.4", "4.4"),
    (0x4011e3779b97f4a8, "4.47213595499958", "4.47213595499958"),
    (0x4012548eb9151e85, "4.58257569495584", "4.58257569495584"),
    (0x4012c2fc595456a7, "4.69041575982343", "4.69041575982343"),
    (0x40132eee75770416, "4.795831523312719", "4.795831523312719"),
    (0x4013988e1409212e, "4.898979485566356", "4.898979485566356"),
    (0x4014000000000000, "5.0", "5.0"),
    (0x401465655f122ff6, "5.0990195135927845", "5.0990195135927845"),
    (0x4014c8dc2e423980, "5.196152422706632", "5.196152422706632"),
    (0x40152a7fa9d2f8ea, "5.291502622129181", "5.291502622129181"),
    (0x40158a68a4a8d9f3, "5.385164807134504", "5.385164807134504"),
    (0x4015e8add236a58f, "5.477225575051661", "5.477225575051661"),
    (0x4016000000000000, "5.5", "5.5"),
    (0x401645640568c1c3, "5.5677643628300215", "5.5677643628300215"),
    (0x4016a09e667f3bcd, "5.656854249492381", "5.656854249492381"),
    (0x4016fa6ea162d0f0, "5.744562646538029", "5.744562646538029"),
    (0x401752e50db3a3a2, "5.830951894845301", "5.830951894845301"),
    (0x4017aa10d193c22d, "5.916079783099616", "5.916079783099616"),
    (0x4018000000000000, "6.0", "6.0"),
    (0x401854bfb363dc39, "6.082762530298219", "6.082762530298219"),
    (0x4018a85c24f70659, "6.164414002968976", "6.164414002968976"),
    (0x4018fae0c15ad38a, "6.244997998398398", "6.244997998398398"),
    (0x40194c583ada5b53, "6.324555320336759", "6.324555320336759"),
    (0x40199ccc999fff00, "6.4031242374328485", "6.4031242374328485"),
    (0x4019ec474a261264, "6.48074069840786", "6.48074069840786"),
    (0x401a3ad12a1da160, "6.557438524302", "6.557438524302"),
    (0x401a666666666667, "6.6000000000000005", "6.6000000000000005"),
    (0x401a887293fd6f34, "6.6332495807108", "6.6332495807108"),
    (0x401ad5336963eefc, "6.708203932499369", "6.708203932499369"),
    (0x401b211b1c70d023, "6.782329983125268", "6.782329983125268"),
    (0x401b6c30b83593e6, "6.855654600401044", "6.855654600401044"),
    (0x401bb67ae8584caa, "6.928203230275509", "6.928203230275509"),
    (0x401c000000000000, "7.0", "7.0"),
    (0x401c48c6001f0ac0, "7.0710678118654755", "7.0710678118654755"),
    (0x401c90d29d2d43ce, "7.14142842854285", "7.14142842854285"),
    (0x401cd82b446159f3, "7.211102550927978", "7.211102550927978"),
    (0x401d1ed52076fbe9, "7.280109889280518", "7.280109889280518"),
    (0x401d64d51e0db1c6, "7.3484692283495345", "7.3484692283495345"),
    (0x401daa2fefaae1d8, "7.416198487095663", "7.416198487095663"),
    (0x401deeea11683f49, "7.483314773547883", "7.483314773547883"),
    (0x401e3307cc56cf5c, "7.54983443527075", "7.54983443527075"),
    (0x401e768d399dc470, "7.615773105863909", "7.615773105863909"),
    (0x401eb97e455b9edb, "7.681145747868608", "7.681145747868608"),
    (0x401eccccccccccce, "7.700000000000001", "7.700000000000001"),
    (0x401efbdeb14f4eda, "7.745966692414834", "7.745966692414834"),
    (0x401f3db2174e7468, "7.810249675906654", "7.810249675906654"),
    (0x401f7efbeb8d4f12, "7.874007874011811", "7.874007874011811"),
    (0x401fbfbf7ebc755f, "7.937253933193772", "7.937253933193772"),
    (0x4020000000000000, "8.0", "8.0"),
    (0x40201fe03f61bad0, "8.06225774829855", "8.06225774829855"),
    (0x40203f81f636b80c, "8.12403840463596", "8.12403840463596"),
    (0x40205ee68efad48b, "8.18535277187245", "8.18535277187245"),
    (0x40207e0f66afed07, "8.246211251235321", "8.246211251235321"),
    (0x40209cfdcd8ed009, "8.306623862918075", "8.306623862918075"),
    (0x4020bbb307acafdb, "8.366600265340756", "8.366600265340756"),
    (0x4020da304d95fb06, "8.426149773176359", "8.426149773176359"),
    (0x4020f876ccdf6cd9, "8.48528137423857", "8.48528137423857"),
    (0x40211687a8ae14a3, "8.54400374531753", "8.54400374531753"),
    (0x40213463fa37014e, "8.602325267042627", "8.602325267042627"),
    (0x4021520cd1372feb, "8.660254037844387", "8.660254037844387"),
    (0x40216f8334644df9, "8.717797887081348", "8.717797887081348"),
    (0x40218cc821d6d3e3, "8.774964387392123", "8.774964387392123"),
    (0x402199999999999a, "8.8", "8.8"),
    (0x4021a9dc8f6df104, "8.831760866327848", "8.831760866327848"),
    (0x4021c6c16b2db870, "8.888194417315589", "8.888194417315589"),
    (0x4023cccccccccccd, "9.9", "9.9"),
    (0x4024000000000000, "10.0", "10.0"),
    (0x4026000000000000, "11.0", "11.0"),
    (0x4028000000000000, "12.0", "12.0"),
    (0x4028333333333334, "12.100000000000001", "12.100000000000001"),
    (0x402899999999999a, "12.3", "12.3"),
    (0x4028b0fcd32f6f3b, "12.345678901234", "12.345678901234"),
    (0x4028b0fcd32f7076, "12.34567890123456", "12.34567890123456"),
    (0x402a666666666667, "13.200000000000001", "13.200000000000001"),
    (0x402c99999999999a, "14.3", "14.3"),
    (0x402e000000000000, "15.0", "15.0"),
    (0x402eccccccccccce, "15.400000000000002", "15.400000000000002"),
    (0x4030800000000000, "16.5", "16.5"),
    (0x403199999999999a, "17.6", "17.6"),
    (0x4032b33333333334, "18.700000000000003", "18.700000000000003"),
    (0x4033cccccccccccd, "19.8", "19.8"),
    (0x4034000000000000, "20.0", "20.0"),
    (0x4034e66666666667, "20.900000000000002", "20.900000000000002"),
    (0x4036000000000000, "22.0", "22.0"),
    (0x403719999999999a, "23.1", "23.1"),
    (0x4038333333333334, "24.200000000000003", "24.200000000000003"),
    (0x40394ccccccccccd, "25.3", "25.3"),
    (0x403a666666666667, "26.400000000000002", "26.400000000000002"),
    (0x403b800000000001, "27.500000000000004", "27.500000000000004"),
    (0x403c99999999999a, "28.6", "28.6"),
    (0x403db33333333334, "29.700000000000003", "29.700000000000003"),
    (0x403eccccccccccce, "30.800000000000004", "30.800000000000004"),
    (0x403fe66666666667, "31.900000000000002", "31.900000000000002"),
    (0x4040800000000000, "33.0", "33.0"),
    (0x40410ccccccccccd, "34.1", "34.1"),
    (0x404199999999999a, "35.2", "35.2"),
    (0x4042266666666667, "36.300000000000004", "36.300000000000004"),
    (0x4042b33333333334, "37.400000000000006", "37.400000000000006"),
    (0x4043400000000000, "38.5", "38.5"),
    (0x4043cccccccccccd, "39.6", "39.6"),
    (0x404459999999999a, "40.7", "40.7"),
    (0x4044e66666666667, "41.800000000000004", "41.800000000000004"),
    (0x4045733333333334, "42.900000000000006", "42.900000000000006"),
    (0x4046000000000000, "44.0", "44.0"),
    (0x40468ccccccccccd, "45.1", "45.1"),
    (0x404719999999999a, "46.2", "46.2"),
    (0x4047a66666666667, "47.300000000000004", "47.300000000000004"),
    (0x4048333333333334, "48.400000000000006", "48.400000000000006"),
    (0x4048c00000000001, "49.50000000000001", "49.50000000000001"),
    (0x40494ccccccccccd, "50.6", "50.6"),
    (0x4049d9999999999a, "51.7", "51.7"),
    (0x404a666666666667, "52.800000000000004", "52.800000000000004"),
    (0x404af33333333334, "53.900000000000006", "53.900000000000006"),
    (0x404b800000000001, "55.00000000000001", "55.00000000000001"),
    (0x404c0ccccccccccd, "56.1", "56.1"),
    (0x404c99999999999a, "57.2", "57.2"),
    (0x404d266666666667, "58.300000000000004", "58.300000000000004"),
    (0x404db33333333334, "59.400000000000006", "59.400000000000006"),
    (0x404e400000000001, "60.50000000000001", "60.50000000000001"),
    (0x404eccccccccccce, "61.60000000000001", "61.60000000000001"),
    (0x404f59999999999a, "62.7", "62.7"),
    (0x404fe66666666667, "63.800000000000004", "63.800000000000004"),
    (0x405039999999999a, "64.9", "64.9"),
    (0x4050800000000000, "66.0", "66.0"),
    (0x4050c66666666667, "67.10000000000001", "67.10000000000001"),
    (0x40510ccccccccccd, "68.2", "68.2"),
    (0x4051533333333334, "69.30000000000001", "69.30000000000001"),
    (0x405199999999999a, "70.4", "70.4"),
    (0x4051e00000000000, "71.5", "71.5"),
    (0x4052266666666667, "72.60000000000001", "72.60000000000001"),
    (0x40526ccccccccccd, "73.7", "73.7"),
    (0x4052b33333333334, "74.80000000000001", "74.80000000000001"),
    (0x4052f9999999999a, "75.9", "75.9"),
    (0x4053400000000000, "77.0", "77.0"),
    (0x4053866666666667, "78.10000000000001", "78.10000000000001"),
    (0x4053cccccccccccd, "79.2", "79.2"),
    (0x4054133333333334, "80.30000000000001", "80.30000000000001"),
    (0x405459999999999a, "81.4", "81.4"),
    (0x4054a00000000000, "82.5", "82.5"),
    (0x4054e66666666667, "83.60000000000001", "83.60000000000001"),
    (0x40552ccccccccccd, "84.7", "84.7"),
    (0x4055733333333334, "85.80000000000001", "85.80000000000001"),
    (0x4055b9999999999a, "86.9", "86.9"),
    (0x4058c00000000000, "99.0", "99.0"),
    (0x4059000000000000, "100.0", "100.0"),
    (0x405e000000000000, "120.0", "120.0"),
    (0x405ec00000000000, "123.0", "123.0"),
    (0x405edd3c07fb4b0a, "123.45678901234001", "123.45678901234001"),
    (0x405edd3c07fb4c94, "123.45678901234561", "123.45678901234561"),
    (0x4062c00000000000, "150.0", "150.0"),
    (0x4069000000000000, "200.0", "200.0"),
    (0x408ef00000000000, "990.0", "990.0"),
    (0x408f400000000000, "1000.0", "1.0e3"),
    (0x4090000000000000, "1024.0", "1024.0"),
    (0x4092c00000000000, "1200.0", "1.2e3"),
    (0x4093380000000000, "1230.0", "1230.0"),
    (0x40934a4584fd0ee6, "1234.5678901234", "1234.5678901234"),
    (0x40934a4584fd0fdc, "1234.567890123456", "1234.567890123456"),
    (0x4097700000000000, "1500.0", "1.5e3"),
    (0x409f400000000000, "2000.0", "2.0e3"),
    (0x40c3560000000000, "9900.0", "9.9e3"),
    (0x40c3880000000000, "10000.0", "1.0e4"),
    (0x40c7700000000000, "12000.0", "1.2e4"),
    (0x40c8060000000000, "12300.0", "1.23e4"),
    (0x40c81cd6e63c52a0, "12345.678901234001", "12345.678901234001"),
    (0x40c81cd6e63c53d3, "12345.67890123456", "12345.67890123456"),
    (0x40cd4c0000000000, "15000.0", "1.5e4"),
    (0x40d3880000000000, "20000.0", "2.0e4"),
    (0x40f0000000000000, "65536.0", "65536.0"),
    (0x40f82b8000000000, "99000.0", "9.9e4"),
    (0x40f86a0000000000, "100000.0", "1.0e5"),
    (0x40fd4c0000000000, "120000.0", "1.2e5"),
    (0x40fe078000000000, "123000.0", "1.23e5"),
    (0x40fe240c9fcb6748, "123456.78901234001", "123456.78901234001"),
    (0x40fe240c9fcb68c8, "123456.7890123456", "123456.7890123456"),
    (0x41024f8000000000, "150000.0", "1.5e5"),
    (0x41086a0000000000, "200000.0", "2.0e5"),
    (0x412e366000000000, "990000.0", "9.9e5"),
    (0x412e848000000000, "1000000.0", "1.0e6"),
    (0x41324f8000000000, "1200000.0", "1.2e6"),
    (0x4132c4b000000000, "1230000.0", "1.23e6"),
    (0x4132d687e3df208d, "1234567.8901234001", "1234567.8901234001"),
    (0x4132d687e3df217d, "1234567.890123456", "1234567.890123456"),
    (0x4136e36000000000, "1500000.0", "1.5e6"),
    (0x413e848000000000, "2000000.0", "2.0e6"),
    (0x4162e1fc00000000, "9900000.0", "9.9e6"),
    (0x416312d000000000, "10000000.0", "1.0e7"),
    (0x4166e36000000000, "12000000.0", "1.2e7"),
    (0x416775dc00000000, "12300000.0", "1.23e7"),
    (0x41678c29dcd6e8b0, "12345678.901234", "12345678.901234"),
    (0x41678c29dcd6e9dc, "12345678.90123456", "12345678.90123456"),
    (0x416c9c3800000000, "15000000.0", "1.5e7"),
    (0x417312d000000000, "20000000.0", "2.0e7"),
    (0x41979a7b00000000, "99000000.0", "9.9e7"),
    (0x4197d78400000000, "100000000.0", "1.0e8"),
    (0x419c9c3800000000, "120000000.0", "1.2e8"),
    (0x419d535300000000, "123000000.0", "1.23e8"),
    (0x419d6f34540ca2dc, "123456789.01234001", "123456789.01234001"),
    (0x419d6f34540ca453, "123456789.0123456", "123456789.0123456"),
    (0x41a1e1a300000000, "150000000.0", "1.5e8"),
    (0x41a7d78400000000, "200000000.0", "2.0e8"),
    (0x41cd8119c0000000, "990000000.0", "9.9e8"),
    (0x41cdcd6500000000, "1000000000.0", "1.0e9"),
    (0x41d1e1a300000000, "1200000000.0", "1.2e9"),
    (0x41d25413e0000000, "1230000000.0", "1.23e9"),
    (0x41d26580b487e5c9, "1234567890.1234", "1234567890.1234"),
    (0x41d26580b487e6b4, "1234567890.123456", "1234567890.123456"),
    (0x41d65a0bc0000000, "1500000000.0", "1.5e9"),
    (0x41ddcd6500000000, "2000000000.0", "2.0e9"),
    (0x420270b018000000, "9900000000.0", "9.9e9"),
    (0x4202a05f20000000, "10000000000.0", "1.0e10"),
    (0x42065a0bc0000000, "12000000000.0", "1.2e10"),
    (0x4206e918d8000000, "12300000000.0", "1.23e10"),
    (0x4206fee0e1a9df3c, "12345678901.234001", "12345678901.234001"),
    (0x4206fee0e1a9e061, "12345678901.23456", "12345678901.23456"),
    (0x420bf08eb0000000, "15000000000.0", "1.5e10"),
    (0x4212a05f20000000, "20000000000.0", "2.0e10"),
    (0x42370cdc1e000000, "99000000000.0", "9.9e10"),
    (0x42374876e8000000, "100000000000.0", "1.0e11"),
    (0x423bf08eb0000000, "120000000000.0", "1.2e11"),
    (0x423ca35f0e000000, "123000000000.0", "1.23e11"),
    (0x423cbe991a14570b, "123456789012.34001", "123456789012.34001"),
    (0x423cbe991a145879, "123456789012.3456", "123456789012.3456"),
    (0x424176592e000000, "150000000000.0", "1.5e11"),
    (0x42474876e8000000, "200000000000.0", "2.0e11"),
    (0x426cd01325800000, "990000000000.0", "9.9e11"),
    (0x426d1a94a2000000, "1000000000000.0", "1.0e12"),
    (0x427176592e000000, "1200000000000.0", "1.2e12"),
    (0x4271e61b68c00000, "1230000000000.0", "1.23e12"),
    (0x4271f71fb04cb667, "1234567890123.4001", "1234567890123.4001"),
    (0x4271f71fb04cb74c, "1234567890123.456", "1234567890123.456"),
    (0x4275d3ef79800000, "1500000000000.0", "1.5e12"),
    (0x427d1a94a2000000, "2000000000000.0", "2.0e12"),
    (0x42a2020bf7700000, "9900000000000.0", "9.9e12"),
    (0x42a2309ce5400000, "10000000000000.0", "1.0e13"),
    (0x42a5d3ef79800000, "12000000000000.0", "1.2e13"),
    (0x42a65fa242f00000, "12300000000000.0", "1.23e13"),
    (0x42a674e79c5fe400, "12345678901234.0", "12345678901234.0"),
    (0x42a674e79c5fe51f, "12345678901234.56", "12345678901234.56"),
    (0x42ab48eb57e00000, "15000000000000.0", "1.5e13"),
    (0x42b2309ce5400000, "20000000000000.0", "2.0e13"),
    (0x42d6828ef54c0000, "99000000000000.0", "9.9e13"),
    (0x42d6bcc41e900000, "100000000000000.0", "1.0e14"),
    (0x42db48eb57e00000, "120000000000000.0", "1.2e14"),
    (0x42dbf78ad3ac0000, "123000000000000.0", "1.23e14"),
    (0x42dc12218377dd00, "123456789012340.0", "123456789012340.0"),
    (0x42dc12218377de40, "123456789012345.0", "123456789012345.0"),
    (0x42dc12218377de67, "123456789012345.61", "123456789012345.61"),
    (0x42e10d9316ec0000, "150000000000000.0", "1.5e14"),
    (0x42e6bcc41e900000, "200000000000000.0", "2.0e14"),
    (0x430c2332b29f0000, "990000000000000.0", "9.9e14"),
    (0x430c6bf526340000, "1000000000000000.0", "1.0e15"),
    (0x43110d9316ec0000, "1200000000000000.0", "1.2e15"),
    (0x43117ab6c44b8000, "1230000000000000.0", "1.23e15"),
    (0x43118b54f22aea20, "1234567890123400.0", "1234567890123400.0"),
    (0x43118b54f22aeb00, "1234567890123456.0", "1234567890123456.0"),
    (0x431550f7dca70000, "1500000000000000.0", "1.5e15"),
    (0x431c6bf526340000, "2000000000000000.0", "2.0e15"),
    (0x434195ffafa36000, "9900000000000000.0", "9.9e15"),
    (0x4341c37937e08000, "1.0e16", "1.0e16"),
    (0x434550f7dca70000, "1.2e16", "1.2e16"),
    (0x4345d964755e6000, "1.23e16", "1.23e16"),
    (0x4345ee2a2eb5a4a8, "1.2345678901234e16", "1.2345678901234e16"),
    (0x4345ee2a2eb5a5c0, "1.234567890123456e16", "1.234567890123456e16"),
    (0x434aa535d3d0c000, "1.5e16", "1.5e16"),
    (0x4351c37937e08000, "2.0e16", "2.0e16"),
    (0x4375fb7f9b8c3800, "9.9e16", "9.9e16"),
    (0x4376345785d8a000, "1.0e17", "1.0e17"),
    (0x437aa535d3d0c000, "1.2e17", "1.2e17"),
    (0x437b4fbd92b5f800, "1.23e17", "1.23e17"),
    (0x437b69b4ba630dd2, "1.2345678901234e17", "1.2345678901234e17"),
    (0x437b69b4ba630f30, "1.234567890123456e17", "1.234567890123456e17"),
    (0x4380a741a4627800, "1.5e17", "1.5e17"),
    (0x4386345785d8a000, "2.0e17", "2.0e17"),
    (0x43ab7a5f826f4600, "9.9e17", "9.9e17"),
    (0x43abc16d674ec800, "1.0e18", "1.0e18"),
    (0x43b0a741a4627800, "1.2e18", "1.2e18"),
    (0x43b111d67bb1bb00, "1.23e18", "1.23e18"),
    (0x43b12210f47de8a4, "1.2345678901234002e18", "1.2345678901234002e18"),
    (0x43b12210f47de97e, "1.234567890123456e18", "1.234567890123456e18"),
    (0x43b4d1120d7b1600, "1.5e18", "1.5e18"),
    (0x43bbc16d674ec800, "2.0e18", "2.0e18"),
    (0x43e12c7bb1858bc0, "9.9e18", "9.9e18"),
    (0x43e158e460913d00, "1.0e19", "1.0e19"),
    (0x43e4d1120d7b1600, "1.2e19", "1.2e19"),
    (0x43e5564c1a9e29c0, "1.23e19", "1.23e19"),
    (0x43e56a95319d62cc, "1.2345678901234e19", "1.2345678901234e19"),
    (0x43e56a95319d63de, "1.234567890123456e19", "1.234567890123456e19"),
    (0x43ea055690d9db80, "1.5e19", "1.5e19"),
    (0x43f158e460913d00, "2.0e19", "2.0e19"),
    (0x4415779a9de6eeb0, "9.9e19", "9.9e19"),
    (0x4415af1d78b58c40, "1.0e20", "1.0e20"),
    (0x441a055690d9db80, "1.2e20", "1.2e20"),
    (0x441aabdf2145b430, "1.23e20", "1.23e20"),
    (0x441ac53a7e04bb7f, "1.2345678901234e20", "1.2345678901234e20"),
    (0x441ac53a7e04bcd5, "1.234567890123456e20", "1.234567890123456e20"),
    (0x442043561a882930, "1.5e20", "1.5e20"),
    (0x4425af1d78b58c40, "2.0e20", "2.0e20"),
    (0x444ad5814560aa5c, "9.9e20", "9.9e20"),
    (0x444b1ae4d6e2ef50, "1.0e21", "1.0e21"),
    (0x4480f0cf064dd592, "1.0e22", "1.0e22"),
    (0x44b52d02c7e14af6, "1.0e23", "1.0e23"),
    (0x44ea784379d99db4, "1.0e24", "1.0e24"),
    (0x45208b2a2c280291, "1.0e25", "1.0e25"),
    (0x4554adf4b7320335, "1.0e26", "1.0e26"),
    (0x4589d971e4fe8402, "1.0e27", "1.0e27"),
    (0x45c027e72f1f1281, "1.0e28", "1.0e28"),
    (0x45f431e0fae6d721, "1.0e29", "1.0e29"),
    (0x46293e5939a08cea, "1.0e30", "1.0e30"),
    (0x465f8def8808b024, "1.0e31", "1.0e31"),
    (0x4693b8b5b5056e17, "1.0e32", "1.0e32"),
    (0x46c8a6e32246c99d, "1.0000000000000001e33", "1.0000000000000001e33"),
    (0x46fed09bead87c04, "1.0000000000000001e34", "1.0000000000000001e34"),
    (0x4733426172c74d82, "1.0e35", "1.0e35"),
    (0x476812f9cf7920e3, "1.0e36", "1.0e36"),
    (0x479e17b84357691c, "1.0000000000000001e37", "1.0000000000000001e37"),
    (0x47d2ced32a16a1b1, "1.0e38", "1.0e38"),
    (0x48078287f49c4a1e, "1.0000000000000001e39", "1.0000000000000001e39"),
    (0x54b249ad2594c37d, "1.0e100", "1.0e100"),
    (0x7e41eb2d66005835, "1.5e300", "1.5e300"),
    (0x7fefffffffffffff, "1.7976931348623157e308", "1.7976931348623157e308"),
    (0x8000000000000000, "-0.0", "-0.0"),
    (0xbe112e0be826d695, "-1.0e-9", "-1.0e-9"),
    (0xc00e000000000000, "-3.75", "-3.75"),
];

#[test]
fn render_float_matches_elixir_inspect() {
    use crate::any_value::debug::render_float;
    let mismatches: Vec<String> = ELIXIR_FLOAT_RENDERINGS
        .iter()
        .filter_map(|(bits, inspected, _)| {
            let rendered = render_float(f64::from_bits(*bits));
            (rendered != *inspected).then(|| format!("{bits:#018x}: fz {rendered} != elixir {inspected}"))
        })
        .collect();
    assert!(
        mismatches.is_empty(),
        "`dbg` renders floats through this, and the oracle twins print with `inspect`:\n{}",
        mismatches.join("\n"),
    );
}

#[test]
fn float_to_string_matches_elixir_float_to_string() {
    use crate::any_value::debug::float_to_string;
    let mismatches: Vec<String> = ELIXIR_FLOAT_RENDERINGS
        .iter()
        .filter_map(|(bits, _, to_string)| {
            let rendered = float_to_string(f64::from_bits(*bits));
            (rendered != *to_string).then(|| format!("{bits:#018x}: fz {rendered} != elixir {to_string}"))
        })
        .collect();
    assert!(
        mismatches.is_empty(),
        "`String.Chars` and interpolation render floats through this:\n{}",
        mismatches.join("\n"),
    );
}

/// The two differ, and only here: a WHOLE float in `[1.0, 1.0e16)` inspects in
/// full and to_strings in whichever notation is shorter. Pinned separately
/// because a future "simplification" that collapses them into one function
/// would still pass the tables above for every other value.
#[test]
fn inspect_and_to_string_differ_only_on_whole_floats_below_1e16() {
    use crate::any_value::debug::{float_to_string, render_float};
    assert_eq!(render_float(1.0e15), "1000000000000000.0");
    assert_eq!(float_to_string(1.0e15), "1.0e15");
    assert_eq!(render_float(1.5e15), "1500000000000000.0");
    assert_eq!(float_to_string(1.5e15), "1.5e15");
    // Not whole: the special case cannot apply, so both take the same form.
    assert_eq!(render_float(123.25), "123.25");
    assert_eq!(float_to_string(123.25), "123.25");
    // At and above the boundary they agree again.
    assert_eq!(render_float(1.0e16), "1.0e16");
    assert_eq!(float_to_string(1.0e16), "1.0e16");
    // Below 1.0 the special case cannot apply.
    assert_eq!(render_float(0.5), "0.5");
    assert_eq!(float_to_string(0.5), "0.5");
}

/// The notation rule is length-based below `1.0e16`, not a magnitude
/// threshold. These two floats share an exponent and render differently, which
/// no threshold can produce -- so a rewrite to `if exponent > N` fails here
/// rather than in an oracle diff months later.
#[test]
fn notation_is_chosen_by_length_not_magnitude() {
    use crate::any_value::debug::float_to_string;
    assert_eq!(float_to_string(1.0e14), "1.0e14");
    assert_eq!(float_to_string(123456789012345.0), "123456789012345.0");
    // A tie goes to positional: `0.0001` and `1.0e-4` are both six characters.
    assert_eq!(float_to_string(0.0001), "0.0001");
    assert_eq!(float_to_string(1.0e-5), "1.0e-5");
}
#[test]
fn float_ingress_rejects_nonfinite_payloads_before_publication() {
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(std::panic::catch_unwind(|| AnyValue::float(value)).is_err());
        assert!(std::panic::catch_unwind(|| AnyValue::decode_parts(value.to_bits(), ValueKind::FLOAT.tag())).is_err());
    }
}

use crate::heap::{Heap, SchemaRegistry};
use crate::resource::{ResourceHandle, alloc_resource};
use std::cell::RefCell;
use std::rc::Rc;

/// The bits of a list link, which holds the widest set of fields a word of
/// this layout carries: the address, the kind field, the alias bit above it
/// and the terminator flag, with the literal bit that a ref word carries.
fn list_link_fields() -> [u64; 5] {
    let kind = ((1u64 << TAG_BITS) - 1) << ref_word::TAG_SHIFT;
    let alias = 1u64 << (ref_word::TAG_SHIFT + TAG_BITS as u8);
    [
        ref_word::ADDRESS_MASK,
        kind,
        alias,
        ref_word::LITERAL_BIT,
        LIST_LINK_TERMINATOR_MASK,
    ]
}

/// One layout serves every processor: the address is bits 0..56, the literal
/// bit is bit 57, the kind is bits 58..61 and nothing sits above the kind, so
/// reading the kind is a shift and the address and the payload are each one
/// run of ones.
#[test]
fn a_ref_word_has_one_layout_whatever_the_processor() {
    assert_eq!(ref_word::TAG_SHIFT, 58);
    assert_eq!(ref_word::LITERAL_BIT, 1 << 57);
    assert_eq!(ref_word::ADDRESS_MASK, (1 << 57) - 1);
    assert_eq!(ref_word::PAYLOAD_MASK, (1 << 58) - 1);
    assert!(
        ref_word::ADDRESS_MASK.count_ones() + ref_word::LITERAL_BIT.count_ones() == ref_word::PAYLOAD_MASK.count_ones()
    );
    assert_eq!(
        ref_word::TAG_SHIFT + TAG_BITS as u8,
        62,
        "the kind field ends at bit 61, leaving bits 62 and 63 zero in a ref word"
    );
}

/// The runtime reads the kind field exactly `TAG_BITS` wide, so the decoder
/// knows the value is below `1 << TAG_BITS` without a range check of its own.
#[test]
fn the_kind_field_is_exactly_as_wide_as_a_kind() {
    assert_eq!(ref_word::kind_field(u64::MAX), KIND_FIELD_MASK);
    assert_eq!(ref_word::kind_field(0x5 << ref_word::TAG_SHIFT), 0x5);
}

/// A list link carries the kind where a ref word does, the alias bit just
/// above it and the terminator flag at the top, and no two fields share a bit.
#[test]
fn a_list_link_stacks_the_alias_and_terminator_above_the_kind() {
    assert_eq!(LIST_LINK_ALIAS_MASK, 1 << 62);
    assert_eq!(LIST_LINK_TERMINATOR_MASK, 1 << 63);
    assert_eq!(
        BINARY_SHARED_MASK, LIST_LINK_ALIAS_MASK,
        "a binary's shared mark is the alias bit"
    );
    let fields = list_link_fields();
    assert_eq!(
        fields.iter().fold(0, |all, field| all | field).count_ones(),
        fields.iter().map(|field| field.count_ones()).sum::<u32>(),
        "no two of the address, kind, alias, literal and terminator bits are one bit"
    );
}

#[test]
fn a_literal_word_reads_as_the_kind_it_names() {
    let literal = ref_word::pack(ValueKind::MAP, 0x1234_5678).word | ref_word::LITERAL_BIT;
    assert_eq!(literal >> ref_word::TAG_SHIFT, u64::from(ValueKind::MAP.tag()));
    assert_eq!(ref_word::tag(AnyValueRef { word: literal }), Ok(ValueKind::MAP));
}

#[test]
fn a_packed_ref_reads_back_its_kind_and_address() {
    let value = ref_word::pack(ValueKind::MAP, 0x1234_5678);
    assert_eq!(value.word >> ref_word::TAG_SHIFT, u64::from(ValueKind::MAP.tag()));
    assert_eq!(value.addr() as usize, 0x1234_5678);
}

#[test]
fn any_value_refs_use_value_kind_tags_directly() {
    let value = ref_word::pack(ValueKind::ATOM, 0x1000);

    assert_eq!(ref_word::tag(value), Ok(ValueKind::ATOM));
    assert_eq!(value.raw_word() >> ref_word::TAG_SHIFT, ValueKind::ATOM.tag() as u64);
}

#[test]
fn empty_list_is_null_address_list_ref() {
    let empty = AnyValueRef::empty_list();

    assert_eq!(empty.tag(), ValueKind::LIST);
    assert!(empty.is_empty_list());
    assert!(!empty.is_heap_root());
    assert_eq!(empty.list_addr(), Ok(ptr::null_mut()));
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::LIST, ptr::null()).expect("empty list ref"),
        empty
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::MAP, ptr::null()),
        Err(AnyValueRefError::NullAddress(ValueKind::MAP))
    );
}

/// The address field is 57 bits wide, the whole of a five-level canonical user
/// address, so a pack and an unpack of its widest addresses lose nothing.
#[test]
fn a_ref_word_preserves_the_widest_address_its_field_holds() {
    let widest = (ref_word::ADDRESS_MASK & !0xF) as usize;
    let value = ref_word::pack(ValueKind::MAP, widest);
    assert_eq!(value.addr() as usize, widest);
    assert!(
        !ref_word::is_literal(value.word),
        "the address field stops below the literal bit"
    );
    assert_eq!(ref_word::tag(value), Ok(ValueKind::MAP));
}

#[test]
fn heap_object_refs_clear_addresses_before_projection() {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut heap = Heap::new(4096, schemas);

    let list_bits = heap.alloc_list_cons_slot(AnyValue::int(1), EMPTY_LIST_BITS);
    let list_addr = list_addr_from_tagged(list_bits).expect("list addr");
    let map_bits = heap.alloc_map_slots(&[(AnyValue::atom(3), AnyValue::int(4))]);
    let map_addr = map_addr_from_tagged(map_bits).expect("map addr");
    let struct_addr = heap.alloc_zeroed_tuple(1);
    let bitstring_addr = heap.alloc_bitstring(&[0xAA], 8).heap_addr().expect("bitstring addr");
    let closure_bits = heap.alloc_closure(crate::any_value::ClosureDenotationId::user(0), 0, 0, 0, 0xfeed, &[]);
    let closure_addr = closure_addr_from_tagged(closure_bits).expect("closure addr");
    let binview_addr = heap
        .alloc_bitstring(&[0u8; 65], 65 * 8)
        .heap_addr()
        .expect("binview addr");
    let resource_addr = alloc_resource(&mut heap, ResourceHandle::new(77, TEST_DESTRUCTOR)).as_raw();

    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr)
            .expect("list ref")
            .list_addr(),
        Ok(list_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::MAP, map_addr)
            .expect("map ref")
            .map_addr(),
        Ok(map_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::STRUCT, struct_addr)
            .expect("struct ref")
            .struct_addr(),
        Ok(struct_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure_addr)
            .expect("closure ref")
            .closure_addr(),
        Ok(closure_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::BITSTRING, bitstring_addr)
            .expect("bitstring ref")
            .bitstring_addr(),
        Ok(bitstring_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::BINVIEW, binview_addr)
            .expect("binview ref")
            .binview_addr(),
        Ok(binview_addr)
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::RESOURCE, resource_addr)
            .expect("resource ref")
            .resource_addr(),
        Ok(resource_addr)
    );

    let packed = AnyValueRef::from_heap_object(ValueKind::BITSTRING, bitstring_addr).expect("bitstring ref");
    assert_eq!(
        heap_object_word(packed.bitstring_addr().expect("bitstring addr"), ValueKind::BITSTRING),
        heap_object_word(bitstring_addr, ValueKind::BITSTRING)
    );
    let packed = AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure_addr).expect("closure ref");
    assert_eq!(
        heap_object_word(packed.closure_addr().expect("closure addr"), ValueKind::CLOSURE),
        heap_object_word(closure_addr, ValueKind::CLOSURE)
    );
}

#[test]
fn bad_heap_projection_reports_expected_and_found_tags() {
    let mut bytes = [0u8; 16];
    let map_ref = AnyValueRef::from_heap_object(ValueKind::MAP, bytes.as_mut_ptr()).expect("map ref");

    assert!(map_ref.is_heap_root());
    assert_eq!(
        map_ref.list_addr(),
        Err(AnyValueRefError::ExpectedTag {
            expected: ValueKind::LIST,
            found: ValueKind::MAP
        })
    );
    assert_eq!(
        AnyValueRef::from_heap_object(ValueKind::INT, bytes.as_mut_ptr()),
        Err(AnyValueRefError::ExpectedHeapObjectTag(ValueKind::INT))
    );
}

/// The literal bit sits just below the kind field in every address word, and the
/// raw address, the kind and the heap/literal distinction are read from it
/// independently of one another.
#[test]
fn the_literal_bit_rides_the_address_word_without_disturbing_kind_or_address() {
    let addr = 0x1234_5670usize as *mut u8;
    let plain = AnyValueRef::from_heap_object(ValueKind::STRUCT, addr).expect("plain ref");
    let literal = plain.literal();

    assert!(!plain.is_literal());
    assert!(literal.is_literal());
    assert_eq!(literal.tag(), ValueKind::STRUCT, "the kind is read around the bit");
    assert_eq!(
        literal.struct_addr(),
        Ok(addr),
        "the raw address is read around the bit"
    );
    assert_ne!(literal, plain, "the bit is part of the word");
    assert_eq!(ref_word::raw_address(literal.raw_word()), addr as usize);
    assert!(ref_word::is_literal(literal.raw_word()));
    assert!(!ref_word::is_literal(plain.raw_word()));
    assert_eq!(literal.literal(), literal, "tagging twice is tagging once");
}

#[test]
fn a_literal_value_stored_in_a_payload_word_keeps_its_bit_and_reports_the_raw_address() {
    let addr = 0x4000usize as *mut u8;
    let literal = AnyValueRef::from_heap_object(ValueKind::CLOSURE, addr)
        .expect("ref")
        .literal();
    let value = AnyValue::HeapRef(literal);

    assert!(ref_word::is_literal(value.raw()));
    assert_eq!(value.heap_addr(), Some(addr));
}

#[test]
fn an_atom_ref_holds_its_id_in_the_address_field() {
    for id in [0u32, 1, 1234, u32::MAX] {
        let atom = AnyValueRef::atom(id);
        assert_eq!(atom.tag(), ValueKind::ATOM);
        assert_eq!(atom.load_atom(), Ok(u64::from(id)));
        assert!(!atom.is_literal());
        assert_eq!(AnyValue::from_ref(atom), Ok(AnyValue::Atom(id)));
        assert_eq!(AnyValue::Atom(id).ref_word(), atom);
        assert_eq!(AnyValueRef::from_raw_word(atom.raw_word()), Ok(atom));
    }
}

#[test]
fn a_pid_ref_holds_its_word_in_the_address_field() {
    for word in [0u64, 1, 1234, u64::from(u32::MAX)] {
        let pid = AnyValue::Opaque(ValueKind::PID, word).ref_word();
        assert_eq!(pid.tag(), ValueKind::PID);
        assert_eq!(pid.load_pid(), Ok(word));
        assert!(!pid.is_literal());
        assert!(!pid.is_heap_root());
        assert_eq!(AnyValue::from_ref(pid), Ok(AnyValue::Opaque(ValueKind::PID, word)));
        assert_eq!(AnyValueRef::from_raw_word(pid.raw_word()), Ok(pid));
    }
}

/// The values a container can hold, one of each kind a `Stored` carries.
fn values_of_every_kind(heap: &mut Heap) -> Vec<AnyValue> {
    let list = AnyValue::decode_tagged_heap_bits(list_cell(heap, 1, EMPTY_LIST)).expect("a list cell");
    vec![
        AnyValue::int(i64::MAX),
        AnyValue::int(-42),
        AnyValue::float(2.5),
        AnyValue::atom(42),
        AnyValue::nil_atom(),
        AnyValue::null(),
        AnyValue::empty_list(),
        list,
    ]
}

#[test]
fn a_stored_value_is_the_word_a_container_keeps_beside_its_kind() {
    let mut heap = test_heap();
    for value in values_of_every_kind(&mut heap) {
        let stored = Stored::of(value);
        assert_eq!(stored.word, value.raw(), "the word of {value:?}");
        assert_eq!(stored.kind, u64::from(value.kind().tag()), "the kind of {value:?}");
        assert_eq!(stored.value("a round trip"), value, "{value:?} comes back whole");
    }
}

#[test]
fn a_stored_value_is_two_words_so_it_returns_in_two_registers() {
    assert_eq!(mem::size_of::<Stored>(), 16);
    assert_eq!(mem::offset_of!(Stored, word), 0);
    assert_eq!(mem::offset_of!(Stored, kind), 8);
}

#[test]
#[should_panic(expected = "a test: kind 16 with word 0x0 spells no value")]
fn a_stored_kind_that_names_no_kind_is_refused_loudly() {
    let _ = Stored { word: 0, kind: 0x10 }.value("a test");
}

#[test]
#[should_panic(expected = "spells no value")]
fn a_stored_kind_wider_than_a_kind_byte_is_refused_loudly() {
    let _ = Stored {
        word: 0,
        kind: u64::from(ValueKind::INT.tag()) | 0x100,
    }
    .value("a test");
}

/// Intent: a link answers one of three things: the next cell of a proper
/// list (0 for the end), a terminator cell behind the flag, or a hole, which
/// is the flag with no cell yet.
#[test]
fn a_link_answers_a_proper_tail_a_terminator_or_a_hole() {
    let mut heap = test_heap();
    let next = list_cell(&mut heap, 3, EMPTY_LIST);
    let next_addr = list_addr_from_tagged(next).unwrap() as u64;
    let terminator = list_cell(&mut heap, 9, EMPTY_LIST);
    let terminator_addr = list_addr_from_tagged(terminator).unwrap() as u64;

    let proper_link = ListLink::new(next, ValueKind::INT);
    assert_eq!(proper_link.tail(), ListTail::Proper(next_addr));
    assert_eq!(ListLink::new(EMPTY_LIST, ValueKind::INT).tail(), ListTail::Proper(0));

    let terminated = ListLink::to_terminator(terminator_addr, ValueKind::INT);
    assert_eq!(terminated.tail(), ListTail::Terminator(terminator_addr));
    assert_eq!(terminated.tail_cell_addr(), terminator_addr);
    assert_eq!(unsafe { terminated.tail().value() }, AnyValue::int(9));

    let hole = ListLink::hole(ValueKind::INT);
    assert_eq!(hole.tail(), ListTail::Hole);
    assert_eq!(hole.tail_cell_addr(), 0);
    for link in [proper_link, terminated, hole] {
        assert_eq!(
            link.head_kind(),
            ValueKind::INT,
            "the flag leaves the head's kind alone"
        );
    }
}

/// Intent: a walk that only counts crosses a list one link at a time. A run
/// is the cells it can cross without leaving the list, and what the last of
/// them links to tells the walk how the list ends.
#[test]
fn a_run_counts_its_cells_and_names_what_ends_it() {
    let mut heap = test_heap();
    let cell = |bits: u64| unsafe { &*(list_addr_from_tagged(bits).unwrap() as *const ListCons) };

    let last = list_cell(&mut heap, 3, EMPTY_LIST);
    let first = {
        let middle = list_cell(&mut heap, 2, last);
        list_cell(&mut heap, 1, middle)
    };
    assert_eq!(unsafe { cell(first).proper_run() }, (3, ListTail::Proper(0)));
    assert_eq!(unsafe { cell(last).proper_run() }, (1, ListTail::Proper(0)));

    let improper = {
        let ends_in_nine = heap.alloc_list_cons_any(AnyValue::int(2), AnyValue::int(9));
        list_cell(&mut heap, 1, ends_in_nine.raw_word())
    };
    let (cells, end) = unsafe { cell(improper).proper_run() };
    assert_eq!(cells, 2, "the terminator cell is not a cell of the list");
    assert!(matches!(end, ListTail::Terminator(_)));
    assert_eq!(unsafe { end.value() }, AnyValue::int(9));
}

/// Intent: a hole names no value, so asking for it fails loudly.
#[test]
#[should_panic(expected = "hole")]
fn the_value_of_a_hole_is_refused() {
    let _ = unsafe { ListLink::hole(ValueKind::INT).tail().value() };
}

/// A header holds the capture count it was given or the build refuses: the
/// check is a real one, not a debug assertion, so a release build cannot pack a
/// count that wraps into the field.
#[test]
fn closure_capture_counts_past_the_header_field_are_refused_in_every_build() {
    let limit = CLOSURE_FLAGS_CAPTURED_MASK as usize;
    assert_eq!(closure_captured_field(0), Ok(0));
    assert_eq!(closure_captured_field(limit), Ok(CLOSURE_FLAGS_CAPTURED_MASK));
    assert_eq!(
        closure_captured_field(limit + 1),
        Err(ClosureCaptureOverflow { count: limit + 1 })
    );
    assert_eq!(
        closure_captured_field(u16::MAX as usize + 1),
        Err(ClosureCaptureOverflow {
            count: u16::MAX as usize + 1
        }),
        "a count past sixteen bits is not truncated to a small one first"
    );

    let packed = std::panic::catch_unwind(|| closure_flags_pack(CLOSURE_FLAGS_CAPTURED_MASK + 1, 0));
    assert!(packed.is_err(), "packing an oversize count must stop, not mask it");
}

/// Intent: a ref word whose tag is a destination is no value. Decoding it as a
/// value, or asking for its storage word, fails loudly instead of being read as
/// a scalar or a heap object.
#[test]
fn a_ref_word_carrying_a_destination_is_refused_wherever_a_value_is_read() {
    let word = ref_word::pack(ValueKind::DESTINATION, 0x1000);
    let decode = std::panic::catch_unwind(|| AnyValue::from_ref(word));
    let storage = std::panic::catch_unwind(|| word.storage_raw());
    for (what, outcome) in [("from_ref", decode.map(|_| ())), ("storage_raw", storage.map(|_| ()))] {
        let payload = outcome.expect_err(&format!("{what} of a destination ref word must panic"));
        let text = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or_default();
        assert!(text.contains("destination"), "{what}: {text}");
    }
}

#[test]
fn a_struct_header_holds_its_field_count_beside_the_other_bits() {
    for fields in [0usize, 1, 3, 100, 8191, 1 << 20] {
        let header = StructShape::Named { schema: 9, fields }.header_word();
        assert_eq!(struct_field_count(header), fields, "{fields} fields");
        assert_eq!(
            struct_map_key_count(header),
            fields + 1,
            "a named struct adds __struct__"
        );
        assert_eq!(struct_layout_of_header(header), SlotLayout::of(fields));
        assert_eq!(header >> STRUCT_HEADER_SCHEMA_SHIFT, 9);
        assert_eq!(header & 0xF, 0, "the forwarding nibble is clear");
        assert_eq!(header & STRUCT_HEADER_NAMED_MASK, STRUCT_HEADER_NAMED_MASK);
        assert_eq!(header & STRUCT_HEADER_SHARED_MASK, 0);
        assert_eq!(StructShape::of_header(header), StructShape::Named { schema: 9, fields });
    }
}

#[test]
fn the_widest_count_and_the_largest_schema_id_keep_to_their_fields() {
    // A tuple can hold more fields than BEAM's 16,777,215, so the count is
    // wide enough that no struct that can be allocated reaches its limit.
    let fields = (1usize << STRUCT_HEADER_COUNT_BITS) - 1;
    let id = STRUCT_SCHEMA_ID_LIMIT - 1;
    let header = StructShape::Named { schema: id, fields }.header_word();
    assert_eq!(struct_field_count(header), fields);
    assert_eq!((header >> STRUCT_HEADER_SCHEMA_SHIFT) as u32, id);
    assert_eq!(header & (STRUCT_HEADER_SHARED_MASK | 0xF), 0);
    let tuple = StructShape::Tuple(fields).header_word();
    assert_eq!(struct_field_count(tuple), fields);
    assert_eq!(tuple & (STRUCT_HEADER_NAMED_MASK | STRUCT_HEADER_SHARED_MASK | 0xF), 0);
}

/// Schema field 0 is a tuple's, so no named struct's header may hold it.
#[test]
#[should_panic(expected = "schema field 0 is a tuple's: named schema ids start at 1")]
fn a_named_struct_of_schema_zero_is_refused() {
    StructShape::Named { schema: 0, fields: 0 }.header_word();
}

#[test]
#[should_panic(expected = "a struct schema id fits its header field")]
fn a_schema_id_past_its_field_is_refused() {
    StructShape::Named {
        schema: STRUCT_SCHEMA_ID_LIMIT,
        fields: 0,
    }
    .header_word();
}

#[test]
#[should_panic(expected = "a struct's field count fits its header field")]
fn a_field_count_past_its_field_is_refused() {
    StructShape::Tuple(1 << STRUCT_HEADER_COUNT_BITS).header_word();
}

#[test]
fn a_tuple_header_holds_its_arity_and_no_schema() {
    let header = StructShape::Tuple(3).header_word();
    assert_eq!(struct_field_count(header), 3);
    assert_eq!(struct_map_key_count(header), 3);
    assert_eq!(header & STRUCT_HEADER_NAMED_MASK, 0);
    assert_eq!(header >> STRUCT_HEADER_SCHEMA_SHIFT, 0);
    assert_eq!(StructShape::of_header(header), StructShape::Tuple(3));
}

#[test]
fn a_tuple_is_recognised_by_its_arity_under_the_tuple_test_mask() {
    let tuple = StructShape::Tuple(2).shared_header_word();
    assert_eq!(tuple & TUPLE_TEST_MASK, tuple_test_word(2));
    assert_ne!(tuple & TUPLE_TEST_MASK, tuple_test_word(3));
    let named = StructShape::Named {
        schema: FIRST_NAMED_SCHEMA_ID,
        fields: 2,
    }
    .header_word();
    assert_ne!(
        named & TUPLE_TEST_MASK,
        tuple_test_word(2),
        "a named struct is not a tuple"
    );
}

#[test]
fn a_shared_struct_header_is_the_header_with_the_shared_bit() {
    let shape = StructShape::Named { schema: 4, fields: 3 };
    assert_eq!(
        shape.shared_header_word(),
        shape.header_word() | STRUCT_HEADER_SHARED_MASK
    );
}
