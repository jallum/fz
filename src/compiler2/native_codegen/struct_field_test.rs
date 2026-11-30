//! The machine code of a struct or tuple field read, row by row: how many
//! loads, which are the only instructions each lane needs beyond them, and
//! that a header is decoded once for the fields read from it.

use super::*;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{Module as _, default_libcall_names};
use fz_runtime::any_value::STRUCT_HEADER_FIELD_BITS;
use fz_runtime::counting::Counting;

/// One field read of the object the function is given.
#[derive(Clone, Copy)]
struct Read {
    count: FieldCount,
    index: usize,
    lane: ValueLane,
}

/// What a function that reads fields of its argument compiles to.
struct Emission {
    clif: String,
    #[cfg(target_arch = "aarch64")]
    machine: String,
}

fn emit(reads: &[Read]) -> Emission {
    let isa = host_isa_for(CodeHome::Executable);
    let object = cranelift_object::ObjectBuilder::new(isa, "struct_field_test", default_libcall_names())
        .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    ctx.func.signature.params.push(ir::AbiParam::new(types::I64));
    let mut fbctx = FunctionBuilderContext::new();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let mut cache = CodegenCache::default();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let object = b.block_params(entry)[0];
        let scope = SiteScope {
            sites: &sites,
            function: "struct_field_test",
        };
        let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
        let mut answers = Vec::new();
        for read in reads {
            let out = read_field(&mut body, object, *read);
            answers.extend(out);
        }
        let returns: Vec<_> = answers.iter().map(|value| body.b.func.dfg.value_type(*value)).collect();
        body.b
            .func
            .signature
            .returns
            .extend(returns.into_iter().map(ir::AbiParam::new));
        body.b.ins().return_(&answers);
        b.finalize(module.target_config());
    }
    let clif = ctx.func.display().to_string();
    ctx.set_disasm(true);
    let id = module
        .declare_function(
            "struct_field_test",
            cranelift_module::Linkage::Export,
            &ctx.func.signature,
        )
        .expect("declare the reader");
    module.define_function(id, &mut ctx).expect("define the reader");
    #[cfg(target_arch = "aarch64")]
    let machine = ctx
        .compiled_code()
        .and_then(|code| code.vcode.clone())
        .expect("the disassembly");
    Emission {
        clif,
        #[cfg(target_arch = "aarch64")]
        machine,
    }
}

fn read_field<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    object: ir::Value,
    read: Read,
) -> Vec<ir::Value> {
    match struct_field::read(body, object, read.count, read.index, read.lane) {
        LowerOut::RawF64(word) | LowerOut::RawI64(word) | LowerOut::ValueRefWord(word) => vec![word],
        LowerOut::Strict(CodegenValue::RawAtom(word)) => vec![word],
        LowerOut::Strict(CodegenValue::Stored { word, kind }) => vec![word, kind],
        _ => unreachable!("a field read answers a lane"),
    }
}

fn by_header(index: usize, lane: ValueLane) -> Read {
    Read {
        count: FieldCount::TupleHeader,
        index,
        lane,
    }
}

fn count(clif: &str, op: &str) -> usize {
    let needle = format!(" = {op} ");
    clif.lines().filter(|line| line.contains(&needle)).count()
}

/// Intent: the decode happens once whatever the host: one extract of the
/// count field, however many fields are read.
#[test]
fn a_tuple_header_is_decoded_once_however_many_fields_are_read() {
    let reads = [
        by_header(1, ValueLane::Stored),
        by_header(2, ValueLane::Word),
        by_header(0, ValueLane::Stored),
    ];
    let clif = emit(&reads).clif;
    let extracts = clif
        .matches(&format!("iconst.i64 {}\n", u64::BITS - STRUCT_HEADER_FIELD_BITS))
        .count();
    assert_eq!(extracts, 1, "{clif}");
}

/// Intent: a lane that needs no kind byte does not decode the header, since
/// the word's place does not depend on the arity.
#[test]
fn a_raw_field_of_a_tuple_needs_no_header() {
    let clif = emit(&[by_header(1, ValueLane::Int)]).clif;
    assert_eq!(count(&clif, "ushr"), 0, "{clif}");
    assert_eq!(count(&clif, "call"), 0, "{clif}");
}

/// The machine-code pins read Cranelift's aarch64 disassembly.
#[cfg(target_arch = "aarch64")]
mod aarch64 {
    use super::*;

    /// The mnemonics of the instructions a function runs when no read asks the
    /// runtime: the register shuffles and the frame the calling convention adds
    /// around them are left out, and so is the cold block, which follows `ret`.
    fn instructions(machine: &str) -> Vec<&str> {
        let hot = machine.split("  ret").next().expect("a return");
        hot.lines()
            .map(str::trim)
            .filter(|line| !line.starts_with("unwind") && !line.starts_with("block") && !line.contains("[sp"))
            .filter_map(|line| line.split_whitespace().next())
            .filter(|mnemonic| !matches!(*mnemonic, "mov" | "stp" | "ldp" | "str" | "b"))
            .collect()
    }

    fn known(index: usize, lane: ValueLane) -> Emission {
        emit(&[Read {
            count: FieldCount::Known(3),
            index,
            lane,
        }])
    }

    /// How many runtime calls lie in blocks marked cold.
    fn cold_calls(clif: &str) -> usize {
        clif.split("\n\n")
            .filter(|block| {
                block
                    .trim_start()
                    .lines()
                    .next()
                    .is_some_and(|head| head.contains(" cold"))
            })
            .flat_map(str::lines)
            .filter(|line| line.contains(" = call "))
            .count()
    }

    /// Intent: a field of a type that is one scalar kind is the word at its slot
    /// and nothing else: the object's address and one load.
    #[test]
    fn a_float_int_or_atom_field_is_one_load() {
        for lane in [ValueLane::Float, ValueLane::Int, ValueLane::Atom] {
            assert_eq!(instructions(&known(1, lane).machine), ["and", "ldr"], "{lane:?}");
        }
    }

    /// Intent: a list field is its word under the list kind, with no kind byte
    /// read, since the type says every value is a list.
    #[test]
    fn a_list_field_is_one_load_and_the_list_tag() {
        assert_eq!(instructions(&known(1, ValueLane::List).machine), ["and", "ldr", "orr"]);
    }

    /// Intent: a field that may be a number beside another kind is its word and
    /// its kind byte, the two a container stores, with no ref built to take apart.
    #[test]
    fn a_stored_field_is_its_word_and_its_kind_byte() {
        let emitted = known(1, ValueLane::Stored);
        assert_eq!(instructions(&emitted.machine), ["and", "ldr", "ldrb"]);
        assert_eq!(count(&emitted.clif, "select"), 0, "{}", emitted.clif);
    }

    /// Intent: a field that is no number and no boxed scalar is the two loads
    /// with the kind joined to the word, which is the ref it stands for.
    #[test]
    fn a_field_that_cannot_be_a_boxed_scalar_is_two_loads_and_a_join() {
        assert_eq!(
            instructions(&known(1, ValueLane::Word).machine),
            ["and", "ldr", "ldrb", "orr"]
        );
    }

    /// Intent: a field that may be a boxed scalar is the two loads, then the
    /// kind decides between the ref to its slot and the word under its kind.
    #[test]
    fn a_field_that_may_be_a_boxed_scalar_chooses_its_ref_by_the_kind() {
        let emitted = known(1, ValueLane::Reference);
        assert_eq!(
            instructions(&emitted.machine),
            [
                "and", "ldr", "ldrb", "movz", "lsr", "and", "movn", "and", "add", "and", "subs", "csel", "orr"
            ]
        );
        assert_eq!(count(&emitted.clif, "call"), 0, "no runtime call:\n{}", emitted.clif);
    }

    /// Intent: a tuple whose arity the type does not name reads its arity from
    /// the header with one bit-field extract, takes the cold block only for the
    /// header's all-ones sentinel, and finds the kind byte after the arity.
    #[test]
    fn a_tuple_of_unknown_arity_reads_its_arity_from_the_header() {
        let emitted = emit(&[by_header(1, ValueLane::Stored)]);
        assert_eq!(
            instructions(&emitted.machine),
            [
                "and", "ldr", "ubfm", "movz", "subs", "b.eq", "and", "ldr", "add", "ldrb"
            ]
        );
        assert_eq!(count(&emitted.clif, "call"), 1, "only the cold read:\n{}", emitted.clif);
        assert_eq!(
            cold_calls(&emitted.clif),
            1,
            "the one call is in a cold block:\n{}",
            emitted.clif
        );
    }

    /// Intent: a tuple too large for the header's count field is read in the
    /// cold block as the hot path reads it: the schema answers only the arity
    /// (`fz_tuple_size`), and the word and the kind byte are loaded in place
    /// after it, so the runtime reads no field.
    #[test]
    fn an_oversized_tuple_is_read_in_place_after_the_schema_names_its_arity() {
        let emitted = emit(&[by_header(1, ValueLane::Stored)]);
        let cold: String = emitted
            .clif
            .split("\n\n")
            .filter(|block| block.contains(" cold"))
            .collect();
        assert_eq!(
            cold.matches(" = call ").count(),
            1,
            "the schema's arity is the one ask:\n{}",
            emitted.clif
        );
        assert_eq!(
            cold.matches("load.i64").count(),
            1,
            "the word is loaded in place:\n{}",
            emitted.clif
        );
        assert_eq!(
            cold.matches("uload8.i64").count(),
            1,
            "the kind byte is loaded in place:\n{}",
            emitted.clif
        );
        assert!(
            emitted.machine.contains("bl "),
            "the cold block calls the runtime once:\n{}",
            emitted.machine
        );
    }

    /// Intent: the header is loaded and its arity extracted once for an object:
    /// the second field of it asks only whether the arity is the sentinel.
    #[test]
    fn a_second_field_of_the_same_tuple_reuses_the_decoded_arity() {
        let emitted = emit(&[by_header(1, ValueLane::Stored), by_header(2, ValueLane::Word)]);
        assert_eq!(
            instructions(&emitted.machine),
            [
                "and", "ldr", "ubfm", "movz", "subs", "b.eq", "and", "ldr", "add", "ldrb", "subs", "b.eq", "and",
                "ldr", "add", "ldrb", "orr"
            ]
        );
    }
}
