//! The tuple rows against the runtime functions they stand for, over tuples of
//! 0 to 4 fields and of the arities either side of the header's largest, holding
//! every kind of field, a named struct and values that are no struct at all.

use super::recipe::{Emitted, emit_in_body};
use super::*;
use crate::ir_codegen::backend::{Backend, JitBackend};
use cranelift_codegen::ir::{self, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use fz_runtime::any_value::{AnyValue, AnyValueRef, NIL_ATOM_ID, Stored, ValueKind};
use fz_runtime::counting::Counting;
use fz_runtime::heap::{Schema, SchemaRegistry};
use fz_runtime::ir_runtime::{fz_tuple_elem, fz_tuple_put, fz_tuple_size};
use fz_runtime::process::Process;
use std::cell::RefCell;
use std::rc::Rc;

pub(in crate::compiler2::native_codegen) const TUPLE_SYMBOLS: [&str; 3] =
    ["fz_tuple_size", "fz_tuple_elem", "fz_tuple_put"];

/// A row compiled to a function of `params` words that answers two words.
struct Compiled {
    code: extern "C" fn(*mut Process, u64, u64, u64, u64, *mut [u64; 2]),
    imports: Vec<String>,
    _backend: JitBackend,
}

fn compile(symbol: &str, params: usize) -> Compiled {
    let mut backend = JitBackend::new();
    let module = backend.module_mut();
    let mut ctx = module.make_context();
    let mut fbctx = FunctionBuilderContext::new();
    let mut sig = module.make_signature();
    sig.params = vec![ir::AbiParam::new(types::I64); 6];
    ctx.func.signature = sig.clone();
    let sites = RefCell::new(SiteTable::declare(module, Counting::NONE).expect("declare the site counters"));
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let all = b.block_params(entry).to_vec();
        let (args, out) = (&all[..params], all[5]);
        let mut cache = CodegenCache::default();
        let scope = SiteScope {
            sites: &sites,
            function: "tuple_row_parity",
        };
        let mut body = CodegenFn::new(&mut b, module, &mut cache, scope);
        let [first, second] = match emit_in_body(&mut body, symbol, args) {
            Some(Emitted::Value(word)) => [word, word],
            Some(Emitted::Stored { word, kind }) => [word, kind],
            other => panic!("`{symbol}` answers a word or a stored value, not {other:?}"),
        };
        body.b.ins().store(MemFlagsData::trusted(), first, out, 0);
        body.b.ins().store(MemFlagsData::trusted(), second, out, 8);
        body.b.ins().return_(&[]);
        b.finalize(module.target_config());
    }
    let id = module
        .declare_function("tuple_row_parity", Linkage::Export, &sig)
        .expect("declare the tuple row");
    module.define_function(id, &mut ctx).expect("define the tuple row");
    let imports = module
        .declarations()
        .get_functions()
        .filter(|(_, declaration)| declaration.linkage == Linkage::Import)
        .filter_map(|(_, declaration)| declaration.name.clone())
        .collect();
    module.finalize_definitions().expect("finalize the tuple row");
    let code = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(*mut Process, u64, u64, u64, u64, *mut [u64; 2])>(
            module.get_finalized_function(id),
        )
    };
    Compiled {
        code,
        imports,
        _backend: backend,
    }
}

impl Compiled {
    fn call(&self, process: *mut Process, args: [u64; 4]) -> [u64; 2] {
        let mut answer = [0; 2];
        (self.code)(process, args[0], args[1], args[2], args[3], &mut answer);
        answer
    }
}

/// A process holding tuples of arity 0 to 4 and a named struct, and every
/// word the rows are asked about, each with a name.
fn world() -> (*mut Process, Vec<(&'static str, u64)>, Vec<Stored>) {
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let named = schemas.borrow_mut().register(Schema::named_struct(
        fz_runtime::module_name::ModuleName::from_segments(vec!["Point".to_string()]),
        ["x".to_string(), "y".to_string()],
    ));
    let process = Box::leak(Box::new(Process::new(Rc::clone(&schemas))));
    let list = process
        .heap
        .alloc_list_cons_int(3, AnyValueRef::empty_list())
        .expect("list");
    let inner = {
        let schema = schemas.borrow_mut().tuple(1);
        let object = process.heap.alloc_struct(schema);
        unsafe { process.heap.write_field_slot(object, 0, AnyValue::int(9)) };
        AnyValueRef::from_heap_object(ValueKind::STRUCT, object as *const u8).expect("inner tuple")
    };
    let fields = [
        AnyValue::int(7),
        AnyValue::float(1.5),
        AnyValue::atom(NIL_ATOM_ID),
        AnyValue::from_ref(list).expect("list value"),
        AnyValue::from_ref(inner).expect("tuple value"),
    ];
    let mut words = Vec::new();
    for arity in 0..=4usize {
        let schema = schemas.borrow_mut().tuple(arity);
        let object = process.heap.alloc_struct(schema);
        for index in 0..arity {
            unsafe {
                process
                    .heap
                    .write_field_slot(object, (index * 8) as u32, fields[(index + arity) % fields.len()])
            };
        }
        let tuple = AnyValueRef::from_heap_object(ValueKind::STRUCT, object as *const u8).expect("tuple");
        words.push(("tuple", tuple.raw_word()));
    }
    let record = process.heap.alloc_struct(named);
    let record = AnyValueRef::from_heap_object(ValueKind::STRUCT, record as *const u8).expect("record");
    words.push(("named struct", record.raw_word()));
    for arity in LARGE_ARITIES {
        let schema = schemas.borrow_mut().tuple(arity);
        let object = process.heap.alloc_struct(schema);
        for index in 0..arity {
            unsafe {
                process
                    .heap
                    .write_field_slot(object, (index * 8) as u32, AnyValue::int(index as i64))
            };
        }
        let tuple = AnyValueRef::from_heap_object(ValueKind::STRUCT, object as *const u8).expect("large tuple");
        words.push(("large tuple", tuple.raw_word()));
    }
    words.push(("integer", process.heap.box_any_value_ref(AnyValue::int(5)).raw_word()));
    words.push(("float", process.heap.box_any_value_ref(AnyValue::float(2.5)).raw_word()));
    words.push(("atom", AnyValueRef::atom(NIL_ATOM_ID).raw_word()));
    words.push(("list", list.raw_word()));
    words.push(("empty list", AnyValueRef::empty_list().raw_word()));
    let values = fields.iter().copied().map(Stored::of).collect();
    (process, words, values)
}

/// Arities either side of the one the header cannot hold (`STRUCT_HEADER_ASK_SCHEMA`).
const LARGE_ARITIES: [usize; 4] = [8189, 8190, 8191, 8192];

const INDICES: [i64; 14] = [-1, 0, 1, 2, 3, 4, 5, 8188, 8189, 8190, 8191, 8192, 8193, 9000];

/// The field a runtime ref names, as the word and kind a container stores.
fn stored(word: u64) -> [u64; 2] {
    let value = AnyValue::from_ref(AnyValueRef::from_raw_word(word).expect("ref")).expect("value");
    let stored = Stored::of(value);
    [stored.word, stored.kind]
}

/// Intent: the size row answers the arity of a tuple and -1 for every other
/// value, as the runtime function does, and asks the runtime only for a value the header cannot answer for.
#[test]
fn the_size_row_answers_what_the_runtime_function_answers() {
    let (process, words, _) = world();
    let compiled = compile("fz_tuple_size", 2);
    assert_eq!(compiled.imports, ["fz_tuple_size"], "only the cold ask");
    for (name, word) in words {
        let inline = compiled.call(process, [word, 0, 0, 0])[0];
        assert_eq!(inline as i64, fz_tuple_size(process, word), "size of {name}");
    }
}

/// Intent: the elem row answers the stored word and kind of the field the
/// runtime function names, and `nil` outside the tuple, for every index.
#[test]
fn the_elem_row_answers_what_the_runtime_function_answers() {
    let (process, words, _) = world();
    let compiled = compile("fz_tuple_elem", 3);
    assert_eq!(compiled.imports, ["fz_tuple_size"], "only the cold ask");
    for (name, word) in words {
        for index in INDICES {
            assert_eq!(
                compiled.call(process, [word, index as u64, 0, 0]),
                stored(fz_tuple_elem(process, word, index)),
                "elem {index} of {name}"
            );
        }
    }
}

/// Intent: the put row makes the tuple the runtime function makes: the same
/// fields, the original untouched, `nil` outside the tuple, and the same
/// heap growth, for every value kind put at every index.
#[test]
fn the_put_row_makes_what_the_runtime_function_makes() {
    let (process, words, values) = world();
    let compiled = compile("fz_tuple_put", 5);
    assert_eq!(
        compiled.imports,
        ["fz_tuple_size", "fz_struct_copy", "fz_share_list_spine"],
        "a copy, and the walk that shares a list value"
    );
    for (name, word) in words {
        for index in INDICES {
            for value in &values {
                let before = unsafe { &*process }.heap.bytes_used();
                let expected = fz_tuple_put(process, word, index, value.word, value.kind);
                let runtime_bytes = unsafe { &*process }.heap.bytes_used() - before;
                let before = unsafe { &*process }.heap.bytes_used();
                let inline = compiled.call(process, [word, index as u64, value.word, value.kind])[0];
                let inline_bytes = unsafe { &*process }.heap.bytes_used() - before;
                assert_eq!(inline_bytes, runtime_bytes, "heap growth of put {index} into {name}");
                let size = fz_tuple_size(process, expected);
                assert_eq!(fz_tuple_size(process, inline), size, "arity of put {index} into {name}");
                for at in 0..size.max(0) {
                    assert_eq!(
                        stored(fz_tuple_elem(process, inline, at)),
                        stored(fz_tuple_elem(process, expected, at)),
                        "field {at} of put {index} into {name}"
                    );
                }
                if size < 0 {
                    assert_eq!(inline, expected, "outside the tuple the answer is nil");
                }
            }
        }
    }
}
