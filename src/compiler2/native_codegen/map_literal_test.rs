//! A map the compiler emits as read-only data holds the bytes the runtime's
//! builder writes for the same entries. Both are made here for the same keys
//! and values, with the atoms numbered in several orders, and compared over the
//! words a writer stores. The keys are of every literal kind, so the order the
//! compiler gives is held to the order the runtime sorts by.

use super::*;
use crate::ground_value::{GroundValue, entries_in_key_order};
use fz_runtime::any_value::{
    AnyValue, AnyValueRef, FALSE_ATOM_ID, MAP_FLAT_MAX, NIL_ATOM_ID, TRUE_ATOM_ID, map_key_kind, map_values_offset,
};
use fz_runtime::bits::Bin;
use fz_runtime::heap::SchemaRegistry;
use fz_runtime::process::Process;
use std::cell::RefCell;
use std::rc::Rc;

/// A process on a node whose first three atoms are `nil`, `true` and `false`,
/// as the reserved ids of every program's atom table say.
fn process() -> Box<Process> {
    let process = Box::new(Process::new(Rc::new(RefCell::new(SchemaRegistry::new()))));
    for (id, name) in [(NIL_ATOM_ID, "nil"), (TRUE_ATOM_ID, "true"), (FALSE_ATOM_ID, "false")] {
        assert_eq!(process.node.intern_atom(name), id, "{name} has a reserved id");
    }
    process
}

/// The bytes of the map at `reference`, to the end of its last value: the
/// words a writer stores. The pad after them is nothing's.
fn stored_bytes(reference: AnyValueRef, count: usize) -> Vec<u8> {
    let stored = map_values_offset(count) + 8 * count;
    let address = reference.map_addr().expect("a map").cast_const();
    unsafe { std::slice::from_raw_parts(address, stored) }.to_vec()
}

/// A value of each immediate kind a literal can hold, by position.
fn immediate(index: usize, atom: impl Fn(&str) -> AnyValue) -> AnyValue {
    match index % 4 {
        0 => AnyValue::int(index as i64 * 1_000_003 - 7),
        1 => AnyValue::float(index as f64 + 0.25),
        2 => atom("value"),
        _ => AnyValue::empty_list(),
    }
}

/// Intent: a flat map of literal atom keys, written as read-only data in the
/// order the compiler gives, is byte for byte the map the runtime builds from
/// the same entries, however the atoms happen to be numbered and for every size
/// a flat map has.
#[test]
fn a_read_only_map_holds_the_bytes_the_runtime_builder_stores() {
    let names: Vec<String> = (0..=MAP_FLAT_MAX)
        .map(|index| format!("key_{:02}", (index * 7) % 33))
        .collect();
    for interning in [Interning::AsWritten, Interning::Reversed, Interning::Scattered] {
        for count in 0..=MAP_FLAT_MAX {
            let mut process = process();
            let written = &names[..count];
            let interned: Vec<String> = written.iter().cloned().chain(["value".to_string()]).collect();
            let atom_ids = interning.intern(&process, &interned);
            let atom = |name: &str| AnyValue::atom(atom_ids[name]);

            let keys: Vec<GroundValue> = written.iter().cloned().map(GroundValue::Atom).collect();
            let compile_time =
                entries_in_key_order(keys.iter().zip(0..).map(|(key, index)| (Some(key), index))).unwrap_or_default();
            let fields: Vec<_> = compile_time
                .iter()
                .map(|index| {
                    let GroundValue::Atom(name) = &keys[*index] else {
                        unreachable!()
                    };
                    (
                        StaticLiteralField::Scalar(atom(name)),
                        StaticLiteralField::Scalar(immediate(*index, atom)),
                    )
                })
                .collect();
            let image = static_map_image(&fields).expect("a flat map of immediates is read-only data");

            let entries: Vec<_> = (0..count)
                .map(|index| (atom(&written[index]), immediate(index, atom)))
                .collect();
            let runtime = AnyValueRef::from_heap_object(ValueKind::MAP, {
                let word = process.heap.alloc_map_slots(&entries);
                fz_runtime::any_value::map_addr_from_tagged(word).expect("the runtime built a map")
            })
            .expect("a map ref");

            assert_eq!(image.bytes.len(), map_size_for_count(count));
            assert_eq!(
                image.bytes[..map_values_offset(count) + 8 * count],
                stored_bytes(runtime, count),
                "{count} entries, atoms numbered {interning:?}: the words a writer stores"
            );
            assert!(image.addresses.is_empty(), "immediates need no address");
        }
    }
}

/// How a process numbers the names a case uses: the order the ids are handed
/// out in, which decides every atom's id and so what an id-ordered map would be.
#[derive(Clone, Copy, Debug)]
enum Interning {
    AsWritten,
    Reversed,
    Scattered,
}

impl Interning {
    fn intern(self, process: &Process, names: &[String]) -> crate::fast_hash::HashMap<String, u32> {
        let mut order: Vec<&String> = names.iter().collect();
        match self {
            Interning::AsWritten => {}
            Interning::Reversed => order.reverse(),
            Interning::Scattered => order.sort_by_key(|name| name.bytes().map(u64::from).sum::<u64>() % 5),
        }
        order
            .into_iter()
            .map(|name| (name.clone(), process.node.intern_atom(name)))
            .collect()
    }
}

/// Intent: a read-only object an entry holds is named by its address and
/// carries its own kind, in the slot and the tag byte the runtime reads it
/// from; the word is the linker's to fill.
#[test]
fn a_read_only_map_names_a_read_only_object_by_address_and_kind() {
    let objects = StaticObject {
        data_id: cranelift_module::DataId::from_u32(7),
        kind: ValueKind::BITSTRING,
    };
    let fields = [
        (
            StaticLiteralField::Scalar(AnyValue::int(1)),
            StaticLiteralField::Object(objects),
        ),
        (
            StaticLiteralField::Object(objects),
            StaticLiteralField::Scalar(AnyValue::atom(3)),
        ),
    ];
    let image = static_map_image(&fields).expect("objects are read-only data");
    assert_eq!(
        image.addresses.iter().map(|(offset, _)| *offset).collect::<Vec<_>>(),
        [map_values_offset(2), map_keys_offset(2) + 8],
        "the value of the first entry and the key of the second"
    );
    assert_eq!(image.bytes[8], map_pack_tag(ValueKind::INT, ValueKind::BITSTRING));
    assert_eq!(image.bytes[9], map_pack_tag(ValueKind::BITSTRING, ValueKind::ATOM));
    assert_eq!(&image.bytes[map_values_offset(2)..map_values_offset(2) + 8], &[0; 8]);
}

/// Intent: the emitter refuses what the collector would not follow: a heap
/// reference, a missing value, or a map too large to be flat.
#[test]
fn a_read_only_map_refuses_what_is_not_an_immediate_or_a_read_only_object() {
    let mut process = process();
    let heap_ref = process.heap.alloc_bitstring(b"abc", 24);
    for refused in [heap_ref, AnyValue::null()] {
        let fields = [(
            StaticLiteralField::Scalar(AnyValue::int(1)),
            StaticLiteralField::Scalar(refused),
        )];
        assert!(static_map_image(&fields).is_err(), "{refused:?} is not read-only data");
    }
    let too_many: Vec<_> = (0..=MAP_FLAT_MAX as i64)
        .map(|index| {
            (
                StaticLiteralField::Scalar(AnyValue::int(index)),
                StaticLiteralField::Scalar(AnyValue::int(0)),
            )
        })
        .collect();
    assert!(
        static_map_image(&too_many).is_err(),
        "above the flat limit a map is a trie"
    );
}

/// Every kind of literal key, with values that are equal to or near another's:
/// `1` and `1.0`, `0`, `0.0` and `-0.0`, `true` beside `:true`'s neighbours,
/// binaries that share prefixes or are empty, a binary of the same bytes as
/// another spelled as UTF-8, and atoms whose names agree for their first eight
/// bytes. Of each pair the runtime orders, the compiler is asked the same.
fn key_universe() -> Vec<GroundValue> {
    let atoms = [
        "a",
        "b",
        "ab",
        "zeta",
        "Z",
        "abcdefgh",
        "abcdefghi",
        "abcdefghij",
        "\u{e9}",
        "key_01",
        "key_1",
    ];
    let binaries: [&[u8]; 9] = [
        b"",
        b"a",
        b"ab",
        b"abc",
        b"b",
        b"a\0",
        b"\xff",
        b"abcdefghi",
        b"abcdefgh",
    ];
    let ints = [i64::MIN, -5, -1, 0, 1, 2, 7, 1_000_003, i64::MAX];
    let floats = [-1.5, -0.0, 0.0, 1.0, 2.0, 2.5, 7.0, 1e300, -1e300, f64::MIN_POSITIVE];
    ints.map(GroundValue::Int)
        .into_iter()
        .chain(floats.map(GroundValue::from_f64))
        .chain(atoms.map(|name| GroundValue::Atom(name.to_string())))
        .chain([GroundValue::Bool(true), GroundValue::Bool(false), GroundValue::Nil])
        .chain(binaries.map(|bytes| GroundValue::Binary(bytes.to_vec())))
        .chain([
            GroundValue::Utf8Binary(b"ab".to_vec()),
            GroundValue::Utf8Binary(b"".to_vec()),
        ])
        .collect()
}

/// The names of the atoms among `keys`, the reserved three excluded.
fn atom_names(keys: &[GroundValue]) -> Vec<String> {
    keys.iter()
        .filter_map(|key| match key {
            GroundValue::Atom(name) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// A deterministic stream of numbers, so a failing case is the same case again.
struct Lcg(u64);

impl Lcg {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % bound
    }
}

/// Intent: the order the compiler gives a literal's keys is the order the
/// runtime sorts them into, for keys of every literal kind written in any
/// order and sometimes more than once. The compiler's map is read-only data
/// whose every word, kind byte and count equals what the runtime builds from
/// the same writes; a read-only binary is named by address, and the address is
/// of the binary the runtime holds in that slot. A disagreement over any pair
/// of kinds shows as a different slot.
#[test]
fn the_compile_time_key_order_is_the_order_the_runtime_sorts_by() {
    let universe = key_universe();
    let names = atom_names(&universe);
    let mut random = Lcg(0x5eed);
    for interning in [Interning::AsWritten, Interning::Reversed, Interning::Scattered] {
        for count in 1..=MAP_FLAT_MAX {
            for _ in 0..6 {
                let written: Vec<usize> = (0..count).map(|_| random.below(universe.len())).collect();
                assert_compile_time_map_is_runtime_map(&universe, &names, &written, interning);
            }
            let distinct: Vec<usize> = (0..count).map(|slot| (slot * 7 + count) % universe.len()).collect();
            assert_compile_time_map_is_runtime_map(&universe, &names, &distinct, interning);
        }
    }
}

fn assert_compile_time_map_is_runtime_map(
    universe: &[GroundValue],
    names: &[String],
    written: &[usize],
    interning: Interning,
) {
    let mut process = process();
    let atom_ids = interning.intern(&process, names);
    let runtime_key = |process: &mut Process, key: &GroundValue| match key {
        GroundValue::Int(value) => AnyValue::int(*value),
        GroundValue::Float(bits) => AnyValue::float(f64::from_bits(*bits)),
        GroundValue::Atom(name) => AnyValue::atom(atom_ids[name]),
        GroundValue::Bool(value) => AnyValue::bool_atom(*value),
        GroundValue::Nil => AnyValue::nil_atom(),
        GroundValue::Binary(bytes) | GroundValue::Utf8Binary(bytes) => {
            process.heap.alloc_bitstring(bytes, 8 * bytes.len() as u64)
        }
    };
    let literal_key = |at: usize| match &universe[at] {
        GroundValue::Int(value) => StaticLiteralField::Scalar(AnyValue::int(*value)),
        GroundValue::Float(bits) => StaticLiteralField::Scalar(AnyValue::float(f64::from_bits(*bits))),
        GroundValue::Atom(name) => StaticLiteralField::Scalar(AnyValue::atom(atom_ids[name])),
        GroundValue::Bool(value) => StaticLiteralField::Scalar(AnyValue::bool_atom(*value)),
        GroundValue::Nil => StaticLiteralField::Scalar(AnyValue::nil_atom()),
        GroundValue::Binary(_) | GroundValue::Utf8Binary(_) => StaticLiteralField::Object(StaticObject {
            data_id: cranelift_module::DataId::from_u32(at as u32),
            kind: ValueKind::BITSTRING,
        }),
    };
    let what = format!("keys written {written:?}, atoms numbered {interning:?}");

    let ordered = entries_in_key_order(written.iter().map(|&at| (Some(&universe[at]), at))).expect(&what);
    let fields: Vec<_> = ordered
        .iter()
        .map(|&at| {
            (
                literal_key(at),
                StaticLiteralField::Scalar(AnyValue::int(written.iter().rposition(|&w| w == at).unwrap() as i64)),
            )
        })
        .collect();
    let image = static_map_image(&fields).expect("a flat map of immediates and binaries is read-only data");

    let entries: Vec<_> = written
        .iter()
        .enumerate()
        .map(|(position, &at)| (runtime_key(&mut process, &universe[at]), AnyValue::int(position as i64)))
        .collect();
    let word = process.heap.alloc_map_slots(&entries);
    let runtime = AnyValueRef::from_heap_object(
        ValueKind::MAP,
        fz_runtime::any_value::map_addr_from_tagged(word).expect("the runtime built a map"),
    )
    .expect("a map ref");
    let count = ordered.len();
    let built = stored_bytes(runtime, count);

    let words = |bytes: &[u8], from: usize| -> Vec<u64> {
        (0..count)
            .map(|slot| u64::from_le_bytes(bytes[from + 8 * slot..from + 8 * slot + 8].try_into().unwrap()))
            .collect()
    };
    assert_eq!(image.bytes[..8], built[..8], "header, {what}");
    assert_eq!(image.bytes[8..8 + count], built[8..8 + count], "tag bytes, {what}");
    assert_eq!(
        words(&image.bytes, map_values_offset(count)),
        words(&built, map_values_offset(count)),
        "values, {what}"
    );
    let (image_keys, built_keys) = (
        words(&image.bytes, map_keys_offset(count)),
        words(&built, map_keys_offset(count)),
    );
    for (slot, &at) in ordered.iter().enumerate() {
        let kind = map_key_kind(built[8 + slot]);
        if kind == ValueKind::BITSTRING {
            let named = image
                .addresses
                .iter()
                .find(|(offset, _)| *offset == map_keys_offset(count) + 8 * slot)
                .unwrap_or_else(|| panic!("slot {slot} names a read-only binary, {what}"));
            let StaticAddress::Data(data_id) = named.1 else {
                unreachable!()
            };
            let (GroundValue::Binary(want) | GroundValue::Utf8Binary(want)) = &universe[data_id.as_u32() as usize]
            else {
                unreachable!()
            };
            let held = unsafe { Bin::of_stored(built_keys[slot], kind) };
            assert_eq!(
                held.bytes(),
                want.as_slice(),
                "slot {slot} holds the binary of {at}, {what}"
            );
        } else {
            assert_eq!(image_keys[slot], built_keys[slot], "key word of slot {slot}, {what}");
        }
    }
}
