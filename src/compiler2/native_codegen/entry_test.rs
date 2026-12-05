//! What a continuation's entry harness emits for the frame it resumes in. Each
//! test compiles the harness for one frame shape and reads the CLIF it left.

use super::*;
use crate::fz_ir::{Block, BlockId, Term, Var};
use cranelift_codegen::ir::{InstBuilder, InstructionData, Opcode, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use fz_runtime::any_value::CLOSURE_CAPTURES_OFFSET;
use fz_runtime::counting::Counting;
use fz_runtime::process_abi::PROCESS_REGION_TOP_OFFSET;

/// User captures of the frame under test, behind the outer continuation.
const USER_CAPTURES: usize = 2;

/// The frame's slots: the outer continuation and the user captures.
const FRAME_SLOTS: usize = 1 + USER_CAPTURES;

/// How the frame under test holds its slots: every one a ref.
fn frame_shape() -> FrameShape {
    FrameShape::resume([ArgRepr::ValueRef; USER_CAPTURES])
}

/// Emits `harness_cont_fn` for a continuation that takes `USER_CAPTURES`
/// reference captures and no extras, and answers the function it built.
fn resume_entry(in_frame: bool) -> ir::Function {
    let object = cranelift_object::ObjectBuilder::new(
        host_isa_for(CodeHome::Executable),
        "entry_test",
        cranelift_module::default_libcall_names(),
    )
    .expect("an object builder for the host");
    let mut module = cranelift_object::ObjectModule::new(object);
    let mut ctx = module.make_context();
    let mut fbctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
    let entry = b.create_block();
    b.append_block_param(entry, types::I64);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let params = b.block_params(entry).to_vec();
    let mut cache = CodegenCache::default();
    let sites =
        std::cell::RefCell::new(SiteTable::declare(&mut module, Counting::MEMORY).expect("declare the site counters"));
    let scope = SiteScope {
        sites: &sites,
        function: "entry_test",
    };
    let mut body = CodegenFn::new(&mut b, &mut module, &mut cache, scope);
    let entry_blk = Block {
        id: BlockId(0),
        params: (0..USER_CAPTURES as u32).map(Var).collect(),
        stmts: Vec::new(),
        terminator: Term::Goto(BlockId(0), Vec::new()),
    };
    let reprs = [ArgRepr::ValueRef; USER_CAPTURES];
    let mut var_env = HashMap::default();
    let (outer, _) = harness_cont_fn(
        &mut body,
        &entry_blk,
        &params,
        &reprs,
        0,
        &frame_shape(),
        in_frame,
        &mut var_env,
    );
    body.b.ins().return_(&[outer]);
    drop(body);
    b.finalize(module.target_config());
    ctx.func
}

fn instructions(func: &ir::Function) -> impl Iterator<Item = &InstructionData> {
    func.layout
        .blocks()
        .flat_map(|block| func.layout.block_insts(block))
        .map(|inst| &func.dfg.insts[inst])
}

fn header_reads(func: &ir::Function) -> usize {
    instructions(func)
        .filter(|inst| matches!(inst, InstructionData::Load { opcode: Opcode::Uload32, offset, .. } if i32::from(*offset) == 0))
        .count()
}

/// The stores of a value into the region's top word.
fn region_top_stores(func: &ir::Function) -> usize {
    instructions(func)
        .filter(|inst| {
            matches!(inst, InstructionData::Store { opcode: Opcode::Store, offset, .. }
                if i32::from(*offset) == PROCESS_REGION_TOP_OFFSET)
        })
        .count()
}

/// The comparisons and selects of a function: the choices it makes.
fn choices(func: &ir::Function) -> usize {
    instructions(func)
        .filter(|inst| matches!(inst.opcode(), Opcode::Icmp | Opcode::Select | Opcode::Brif))
        .count()
}

/// The resume entry is compiled for one frame shape, so the capture count is
/// a number in the code: the entry reads no word of the frame's header.
#[test]
fn a_resume_entry_of_a_known_frame_shape_does_not_read_the_frame_header() {
    assert_eq!(header_reads(&resume_entry(false)), 0);
}

/// Giving back a resumed frame is one store of the frame's address into the
/// region's top: no size, no compare with a tip, no choice.
#[test]
fn a_resume_entry_releases_its_frame_with_one_store_and_no_choice() {
    let func = resume_entry(false);
    assert_eq!(region_top_stores(&func), 1);
    assert_eq!(choices(&func), 0, "{}", func.display());
}

/// A body frame is shared by every continuation of its body, so no resume
/// releases it.
#[test]
fn a_body_frame_entry_does_not_release_its_frame() {
    assert_eq!(region_top_stores(&resume_entry(true)), 0);
}

/// A shared body frame is wider than the continuation's own captures and is
/// never released at a resume; its reads are compiled for its shape as well, so
/// they read no word of the header.
#[test]
fn a_body_frame_entry_does_not_read_the_frame_header() {
    assert_eq!(header_reads(&resume_entry(true)), 0);
}

/// Every slot of a resumed frame is read as the frame holds it: one load for
/// each ref, with no load of a kind byte.
#[test]
fn a_resume_entry_loads_each_slot_once_and_no_kind_byte() {
    let func = resume_entry(false);
    let frame_loads = |opcode| {
        instructions(&func)
            .filter(|inst| {
                matches!(inst, InstructionData::Load { opcode: o, offset, .. }
                    if *o == opcode && (CLOSURE_CAPTURES_OFFSET..CLOSURE_CAPTURES_OFFSET + 8 * FRAME_SLOTS as i32).contains(&i32::from(*offset)))
            })
            .count()
    };
    assert_eq!(
        frame_loads(Opcode::Load),
        FRAME_SLOTS,
        "one load per slot: the outer continuation and each capture"
    );
    assert_eq!(frame_loads(Opcode::Uload8), 0, "no kind byte is read");
}
