//! What a container stores for a value whose kind compiled code knows is what
//! it would read from the value's reference, and sharing such a value marks it
//! unless it is marked already. Each case is compiled into a one-argument
//! function and run on a process.

use super::type_pred::{AdmittedKinds, ShareClass, share_class};
use super::*;
use crate::compiler2::Ty;
use crate::compiler2::types::Types as TypeStore;
use crate::fast_hash::HashMap;
use crate::fz_ir::Var;
use crate::ir_codegen::backend::{Backend, JitBackend};
use crate::types::Types;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use fz_runtime::any_value::{AnyValueRefPacking, MAP_HEADER_FIELD_SHIFT, STRUCT_HEADER_SHARED_MASK};
use fz_runtime::counting::Counting;
use fz_runtime::heap::SchemaRegistry;
use fz_runtime::pinned_abi;
use fz_runtime::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, Node, Process};
use std::cell::RefCell;
use std::rc::Rc;

/// Compile `build`, which gets the function's one argument, into a function
/// returning what `build` returns, and run it on `word`.
fn run(word: u64, build: impl FnOnce(&mut CodegenFn<'_, '_, JitModuleOf>, ir::Value) -> ir::Value) -> i64 {
    let mut backend = JitBackend::new();
    let module = backend.module_mut();
    let mut ctx = module.make_context();
    let mut fbctx = FunctionBuilderContext::new();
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
            function: "support_parity",
        };
        let mut body = CodegenFn::new(&mut b, module, &mut cache, scope);
        let result = build(&mut body, argument);
        body.b.ins().return_(&[result]);
        b.seal_all_blocks();
        b.finalize(module.target_config());
    }
    let id = module
        .declare_function("support_parity", Linkage::Export, &sig)
        .expect("declare the function");
    module.define_function(id, &mut ctx).expect("define the function");
    sites.into_inner().define(module).expect("define the site counters");
    module.finalize_definitions().expect("finalize the function");
    let code = module.get_finalized_function(id);
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let mut process = Process::with_node(Rc::new(Node::empty()), schemas, 0, DEFAULT_REDUCTIONS_PER_QUANTUM);
    unsafe { pinned_abi::call1(code, &mut process, word) }
}

type JitModuleOf = <JitBackend as Backend>::Module;

/// A struct reference at `address`, marked as a literal when `literal`.
fn struct_ref(address: u64, literal: bool) -> u64 {
    let packing = AnyValueRefPacking::current();
    let tag = u64::from(ValueKind::STRUCT.tag()) << packing.tag_shift();
    address | tag | if literal { packing.literal_bit() } else { 0 }
}

/// One when `stored_parts` of `known` is the same word and kind as
/// `stored_parts_of_ref` of `reference`.
fn stored_parts_agree(
    body: &mut CodegenFn<'_, '_, JitModuleOf>,
    known: CodegenValue,
    reference: ir::Value,
) -> ir::Value {
    let [known_word, known_kind] = stored_parts(body, known);
    let [read_word, read_kind] = super::list_cell::stored_parts_of_ref(body.b, reference);
    let same_word = body.b.ins().icmp(IntCC::Equal, known_word, read_word);
    let same_kind = body.b.ins().icmp(IntCC::Equal, known_kind, read_kind);
    let both = body.b.ins().band(same_word, same_kind);
    body.b.ins().uextend(types::I64, both)
}

/// A static tuple's reference, held as a value of known kind, is stored as the
/// reference read at run time is: the address with its literal bit, and its kind.
#[test]
fn a_static_tuple_known_is_stored_as_its_reference_is_read() {
    let word = struct_ref(0x1000, true);
    let agree = run(word, |body, reference| {
        let known = CodegenValue::known(reference, ValueKind::STRUCT);
        stored_parts_agree(body, known, reference)
    });
    assert_eq!(agree, 1);
}

/// The empty list held as a value of known kind is stored as the empty list's
/// reference is read at run time.
#[test]
fn the_empty_list_known_is_stored_as_its_reference_is_read() {
    let agree = run(0, |body, _| {
        let empty = body.empty_list_ref();
        let known = CodegenValue::known(empty, ValueKind::LIST);
        stored_parts_agree(body, known, empty)
    });
    assert_eq!(agree, 1);
}

/// A struct of known kind that is no literal, as a heap value typed by its
/// evidence would be, is marked shared when it is shared; a literal, whose
/// header is marked already, is left as it is.
#[test]
fn sharing_a_known_struct_marks_it_unless_it_is_marked() {
    for (header, literal, expected) in [
        (0u64, false, STRUCT_HEADER_SHARED_MASK),
        (STRUCT_HEADER_SHARED_MASK, true, STRUCT_HEADER_SHARED_MASK),
    ] {
        let object = Box::new(header);
        let word = struct_ref(std::ptr::from_ref(&*object) as u64, literal);
        run(word, |body, reference| {
            body.share(CodegenValue::known(reference, ValueKind::STRUCT));
            body.b.ins().iconst(types::I64, 0)
        });
        assert_eq!(*object & STRUCT_HEADER_SHARED_MASK, expected, "literal: {literal}");
    }
}

/// A reference of `kind` at `address`, carrying no literal bit.
fn kind_ref(address: u64, kind: ValueKind) -> u64 {
    address | (u64::from(kind.tag()) << AnyValueRefPacking::current().tag_shift())
}

/// The class of a value of type `ty`, and how many kind comparisons the code
/// that shares such a value makes, split by the kinds the comparisons name.
fn share_shape(ty: impl FnOnce(&mut TypeStore) -> Ty) -> (ShareClassSummary, Vec<ValueKind>) {
    let mut types = TypeStore::new();
    let ty = ty(&mut types);
    let value = Var(0);
    let value_types: HashMap<Var, Ty> = std::iter::once((value, ty)).collect();
    let class = share_class(&mut types, &value_types, value);
    let summary = ShareClassSummary::of(&class);
    let mut tested = Vec::new();
    run(0, |body, reference| {
        body.share_as(CodegenValue::AnyRef(reference), class);
        let func = &body.b.func;
        let tested_tags: Vec<i64> = func
            .layout
            .blocks()
            .flat_map(|block| func.layout.block_insts(block))
            .filter_map(|inst| match func.dfg.insts[inst] {
                ir::InstructionData::IntCompare {
                    cond: IntCC::Equal,
                    args: [_, constant],
                    ..
                } => func
                    .dfg
                    .value_def(constant)
                    .inst()
                    .and_then(|def| match func.dfg.insts[def] {
                        ir::InstructionData::UnaryImm { imm, .. } => Some(imm.bits()),
                        _ => None,
                    }),
                _ => None,
            })
            .collect();
        for kind in [
            ValueKind::STRUCT,
            ValueKind::BITSTRING,
            ValueKind::BINVIEW,
            ValueKind::LIST,
        ] {
            tested.extend(
                tested_tags
                    .iter()
                    .filter(|tag| **tag == i64::from(kind.tag()))
                    .map(|_| kind),
            );
        }
        body.b.ins().iconst(types::I64, 0)
    });
    (summary, tested)
}

#[derive(Debug, PartialEq)]
enum ShareClassSummary {
    Markless,
    Kind(ValueKind),
    Among(AdmittedKinds),
}

impl ShareClassSummary {
    fn of(class: &ShareClass) -> Self {
        match class {
            ShareClass::Markless => Self::Markless,
            ShareClass::Kind(kind) => Self::Kind(*kind),
            ShareClass::Among(kinds) => Self::Among(*kinds),
        }
    }
}

/// A value typed as a map is a flat or trie map, which carries no mark, or a
/// named struct, which does: sharing it tests for a struct and nothing else.
#[test]
fn a_map_typed_value_is_tested_for_one_kind_only() {
    let (class, tested) = share_shape(|t| t.map_top());
    assert!(matches!(class, ShareClassSummary::Among(_)), "{class:?}");
    assert_eq!(tested, vec![ValueKind::STRUCT]);
}

/// A list or an integer: one test, for the list.
#[test]
fn an_int_or_list_typed_value_is_tested_for_a_list_only() {
    let (_, tested) = share_shape(|t| {
        let int = t.int();
        let any = t.any();
        let list = t.list(any);
        t.union(int, list)
    });
    assert_eq!(tested, vec![ValueKind::LIST]);
}

/// A value of unknown type may be any marked kind: all are tested.
#[test]
fn an_untyped_value_is_tested_for_every_marked_kind() {
    let (class, tested) = share_shape(|t| t.any());
    assert_eq!(class, ShareClassSummary::Among(AdmittedKinds::ALL));
    assert_eq!(
        tested,
        vec![
            ValueKind::STRUCT,
            ValueKind::BITSTRING,
            ValueKind::BINVIEW,
            ValueKind::LIST
        ]
    );
}

/// A value that is only ever an integer or an atom has nothing to test.
#[test]
fn a_type_admitting_no_marked_kind_is_markless() {
    let (class, tested) = share_shape(|t| t.int());
    assert_eq!(class, ShareClassSummary::Markless);
    assert!(tested.is_empty());
}

/// A map-typed lane never writes into a flat map's header, where bit 4 is
/// the low bit of the entry count, and still marks a named struct reached
/// through the same lane.
#[test]
fn sharing_through_a_map_lane_marks_a_struct_and_leaves_a_map_header_alone() {
    let count_bit = 1u64 << MAP_HEADER_FIELD_SHIFT;
    let shared_through_map_lane = |kind: ValueKind, header: u64| {
        let object = Box::new(header);
        let word = kind_ref(std::ptr::from_ref(&*object) as u64, kind);
        let mut types = TypeStore::new();
        let value_types: HashMap<Var, Ty> = std::iter::once((Var(0), types.map_top())).collect();
        let class = share_class(&mut types, &value_types, Var(0));
        run(word, |body, reference| {
            body.share_as(CodegenValue::AnyRef(reference), class);
            body.b.ins().iconst(types::I64, 0)
        });
        *object
    };
    assert_eq!(shared_through_map_lane(ValueKind::MAP, 0), 0);
    assert_eq!(shared_through_map_lane(ValueKind::MAP, 0x20), 0x20);
    assert_eq!(
        shared_through_map_lane(ValueKind::STRUCT, 0) & STRUCT_HEADER_SHARED_MASK,
        STRUCT_HEADER_SHARED_MASK
    );
    assert_eq!(
        count_bit, STRUCT_HEADER_SHARED_MASK,
        "the mark bit is the map header's count bit"
    );
}
