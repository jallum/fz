//! A placement is counted at its own site and nowhere else, its hot path is
//! the bump and nothing more, and a claim the tip refuses is put back: each
//! kind compiled code places inline, compiled into a one-placement function
//! and run on a process whose node holds the module's sites.

use super::*;
use crate::compiler2::target::{Aarch64, X86_64};
use crate::ir_codegen::backend::{Backend, JitBackend};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataId, FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use fz_runtime::counting::Counting;
use fz_runtime::heap::{AllocStat, HeapAllocStats, INLINE_ALLOC_LAYOUT, SchemaRegistry};
use fz_runtime::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, Node, Process};
use fz_runtime::site_table::{Site, SiteTable as RuntimeSiteTable};
use fz_runtime::target;
use std::cell::RefCell;
use std::rc::Rc;

const FUNCTION: &str = "place_parity";

/// The kinds compiled code places inline, each with a size it places.
const PLACED: [(HeapAllocKind, usize); 4] = [
    (HeapAllocKind::Continuation, 48),
    (HeapAllocKind::ListCons, 16),
    (HeapAllocKind::Struct, 32),
    (HeapAllocKind::Closure, 32),
];

/// How full the tip is when the placement runs.
#[derive(Clone, Copy, Debug)]
enum Tip {
    Roomy,
    /// No room: the runtime finds some and the placement is still counted at
    /// its site.
    Full,
}

/// A compiled one-placement function, the process that runs it and the
/// machine code Cranelift emitted for it. The process's node holds the
/// module's one site, as a loaded program's does.
struct OnePlacement {
    process: Process,
    code: *const u8,
    _backend: JitBackend,
}

/// The one placement of `kind` and `size`, defined in `module`: its function,
/// its site counters and the sites they count, and Cranelift's disassembly.
struct Defined {
    function: FuncId,
    counts: Option<DataId>,
    sites: Vec<Site>,
    disassembly: String,
}

fn define_one_placement<M: Module>(module: &mut M, kind: HeapAllocKind, size: usize, counting: Counting) -> Defined {
    define_placement(module, kind, size, counting, |_, _, address| address)
}

/// What a one-placement function answers, from its argument and the address
/// it placed.
type Answer = fn(&mut FunctionBuilder<'_>, ir::Value, ir::Value) -> ir::Value;

/// The argument written into the object and the object's address answered: a
/// value that is needed after the placement, on both of its paths.
fn the_argument_kept_in_the_object(b: &mut FunctionBuilder<'_>, argument: ir::Value, address: ir::Value) -> ir::Value {
    b.ins().store(ir::MemFlagsData::trusted(), argument, address, 0);
    address
}

fn define_placement<M: Module>(
    module: &mut M,
    kind: HeapAllocKind,
    size: usize,
    counting: Counting,
    answer: Answer,
) -> Defined {
    let mut ctx = module.make_context();
    ctx.set_disasm(true);
    let mut fbctx = FunctionBuilderContext::new();
    let mut sig = module.make_signature();
    sig.params = vec![ir::AbiParam::new(types::I64)];
    sig.returns = vec![ir::AbiParam::new(types::I64)];
    ctx.func.signature = sig.clone();
    let sites = RefCell::new(SiteTable::declare(module, counting).expect("declare the site counters"));
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let mut cache = CodegenCache::default();
        let scope = SiteScope {
            sites: &sites,
            function: FUNCTION,
        };
        let mut body = CodegenFn::new(&mut b, module, &mut cache, scope);
        let address = emit_place(&mut body, kind, size);
        let argument = body.b.block_params(entry)[0];
        let answered = answer(body.b, argument, address);
        body.b.ins().return_(&[answered]);
        b.finalize(module.target_config());
    }
    let function = module
        .declare_function(FUNCTION, Linkage::Export, &sig)
        .expect("declare the function");
    module.define_function(function, &mut ctx).expect("define the function");
    let disassembly = ctx
        .compiled_code()
        .and_then(|compiled| compiled.vcode.clone())
        .expect("the function's disassembly");
    let (counts, sites) = sites.into_inner().define(module).expect("define the site counters");
    assert_eq!(
        sites.len(),
        usize::from(counting.memory()),
        "one placement is one site when counting, and none when not"
    );
    Defined {
        function,
        counts,
        sites,
        disassembly,
    }
}

/// A function that places `size` bytes of `kind` once, ready to run.
fn one_placement(kind: HeapAllocKind, size: usize) -> OnePlacement {
    let mut backend = JitBackend::new();
    let module = backend.module_mut();
    let defined = define_one_placement(module, kind, size, Counting::MEMORY);
    module.finalize_definitions().expect("finalize the function");
    let code = module.get_finalized_function(defined.function);
    let (counts, _) = module.get_finalized_data(defined.counts.expect("a counting program defines its counters"));
    let node = Rc::new(Node::empty().with_counting(Counting::MEMORY));
    node.register_sites(unsafe { RuntimeSiteTable::new(defined.sites, counts.cast_mut().cast()) });
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));
    let process = Process::with_node(node, schemas, 0, DEFAULT_REDUCTIONS_PER_QUANTUM);
    OnePlacement {
        process,
        code,
        _backend: backend,
    }
}

/// The machine code of one placement compiled for `triple`, one instruction
/// per line, as Cranelift prints it after register allocation.
fn placement_for(triple: &str) -> String {
    placement_counting_for(triple, Counting::MEMORY).disassembly
}

/// One placement compiled for `triple` by a program that counts `counting`.
fn placement_counting_for(triple: &str, counting: Counting) -> Defined {
    compiled_for(triple, counting, |_, _, address| address)
}

/// One placement that answers `answer`, compiled for `triple` by a program
/// that counts `counting`.
fn compiled_for(triple: &str, counting: Counting, answer: Answer) -> Defined {
    let triple: target_lexicon::Triple = triple.parse().expect("a target triple");
    let isa = cranelift_codegen::isa::lookup(triple.clone())
        .expect("the target is compiled into the test build")
        .finish(if triple.to_string().starts_with("aarch64") {
            isa_flags::<Aarch64>(CodeHome::Executable)
        } else {
            isa_flags::<X86_64>(CodeHome::Executable)
        })
        .expect("the target's ISA");
    let object = ObjectBuilder::new(isa, "place_test", default_libcall_names()).expect("an object builder");
    let mut module = ObjectModule::new(object);
    define_placement(&mut module, HeapAllocKind::ListCons, 16, counting, answer)
}

/// The instructions of the first block, the hot path, by mnemonic and
/// operands. A plain register-to-register move is the allocator's choice of
/// where a value lives and is left out: the bump is what remains.
fn hot_path(disassembly: &str) -> Vec<String> {
    let block = disassembly
        .split("block0:\n")
        .nth(1)
        .expect("the function has an entry block");
    block
        .lines()
        .take_while(|line| line.starts_with("  "))
        .map(str::trim)
        .filter(|line| !is_register_move(line))
        .map(String::from)
        .collect()
}

fn is_register_move(line: &str) -> bool {
    let Some(operands) = line.strip_prefix("mov ").or_else(|| line.strip_prefix("movq ")) else {
        return false;
    };
    let pinned = ["x21", "%r15"];
    !pinned.iter().any(|reg| operands.contains(reg))
        && operands
            .split(", ")
            .all(|operand| operand.starts_with('x') || operand.starts_with('%'))
}

/// On aarch64 the hot path of a placement is six instructions: the copy of the
/// process register, one paired load of the tip and its end, the add, the
/// claim, the compare and the branch to the cold block.
#[test]
fn an_aarch64_placement_claims_the_tip_with_one_paired_load() {
    let hot = hot_path(&placement_for("aarch64-apple-darwin"));
    let mnemonics: Vec<&str> = hot.iter().map(|line| line.split(' ').next().unwrap()).collect();
    assert_eq!(
        mnemonics,
        ["mov", "ldp", "add", "str", "subs", "b.ls"],
        "the hot path is the bump and nothing else:\n{}",
        hot.join("\n")
    );
    assert!(
        hot[0].ends_with(", x21"),
        "the first is the process register's copy: {}",
        hot[0]
    );
}

/// On x86-64 the hot path of a placement is seven instructions: the copy of
/// the process register, the tip and its end as two loads (x86-64 has no
/// paired load), the add, the claim, the compare and the branch.
#[test]
fn an_x86_64_placement_claims_the_tip_before_the_compare() {
    let hot = hot_path(&placement_for("x86_64-unknown-linux-gnu"));
    let mnemonics: Vec<&str> = hot.iter().map(|line| line.split(' ').next().unwrap()).collect();
    assert_eq!(
        mnemonics,
        ["movq", "movq", "movq", "leaq", "movq", "cmpq", "jbe"],
        "the hot path is the bump and nothing else:\n{}",
        hot.join("\n")
    );
    assert!(
        hot[0].contains("%r15,"),
        "the first is the process register's copy: {}",
        hot[0]
    );
}

fn heap_field(process: &Process, offset: usize) -> usize {
    unsafe { *(((&process.heap as *const fz_runtime::heap::Heap).cast::<u8>()).add(offset) as *const usize) }
}

fn tip_room(process: &Process) -> usize {
    heap_field(process, INLINE_ALLOC_LAYOUT.block_end) - tip_top(process)
}

fn tip_top(process: &Process) -> usize {
    heap_field(process, INLINE_ALLOC_LAYOUT.bump_top)
}

/// One inline placement of each kind raises its site's count by one, and the
/// program's total and its kind's figure by that placement, whether the tip
/// had room or the runtime made it.
#[test]
fn one_inline_placement_is_one_count_at_its_site_and_one_in_the_total() {
    for (kind, size) in PLACED {
        for tip in [Tip::Roomy, Tip::Full] {
            let OnePlacement { mut process, code, .. } = one_placement(kind, size);
            if let Tip::Full = tip {
                while tip_room(&process) >= size {
                    process.heap.alloc(16);
                }
            }
            let mut expected = process.node.alloc_stats();
            expected.add(
                kind,
                AllocStat {
                    allocs: 1,
                    bytes: size as u64,
                },
            );

            unsafe { target::call1(code, &mut process, 0) };

            let sites = process.node.alloc_site_counts();
            let compiled: Vec<_> = sites.iter().filter(|site| site.function == FUNCTION).collect();
            assert_eq!(compiled.len(), 1, "{kind:?} on a {tip:?} tip: one site placed");
            assert_eq!(
                (compiled[0].kind, compiled[0].placed),
                (
                    kind,
                    AllocStat {
                        allocs: 1,
                        bytes: size as u64
                    }
                ),
                "{kind:?} on a {tip:?} tip"
            );
            let figure: HeapAllocStats = process.node.alloc_stats();
            assert_eq!(
                figure, expected,
                "{kind:?} on a {tip:?} tip: only its kind and the total rose"
            );
        }
    }
}

/// A placement too large for the next tip is parked alone and leaves the tip
/// as it was. The compiled bump claims the tip before it compares, so this
/// holds only because the cold path puts the claim back before the runtime
/// looks at the tip.
#[test]
fn a_refused_claim_leaves_the_tip_where_it_was() {
    let size = 1 << 26;
    let OnePlacement { mut process, code, .. } = one_placement(HeapAllocKind::Struct, size);
    let (room, top) = (tip_room(&process), tip_top(&process));
    assert!(room < size, "the tip cannot hold the object");

    unsafe { target::call1(code, &mut process, 0) };

    assert_eq!(
        (tip_room(&process), tip_top(&process)),
        (room, top),
        "the object parked alone and the tip did not move"
    );
}

fn instructions(disassembly: &str) -> Vec<&str> {
    disassembly
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.ends_with(':'))
        .collect()
}

/// Intent: a program that does not count memory has no counting code at all.
/// It declares no `.fz_site_counts`, registers no site, and its placement is
/// the bump alone; the same placement in a program that counts declares the
/// counters, registers its site and carries the counter's load, add and store
/// in addition.
#[test]
fn a_placement_with_counting_off_has_no_counting_code() {
    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        let off = placement_counting_for(triple, Counting::NONE);
        let on = placement_counting_for(triple, Counting::MEMORY);

        assert!(off.counts.is_none(), "{triple}: counting off declares no counters");
        assert!(off.sites.is_empty(), "{triple}: counting off registers no site");
        assert!(on.counts.is_some(), "{triple}: counting on declares the counters");
        assert_eq!(on.sites.len(), 1, "{triple}: counting on registers the site");

        let (off_code, on_code) = (instructions(&off.disassembly), instructions(&on.disassembly));
        let memory_operations = |code: &[&str], mnemonics: &[&str]| {
            code.iter()
                .filter(|line| mnemonics.contains(&line.split(' ').next().unwrap()))
                .count()
        };
        let (loads_and_stores, adds): (&[&str], &[&str]) = if triple.starts_with("aarch64") {
            (&["ldr", "str"], &["add"])
        } else {
            (&["movq", "incq", "addq"], &["addq", "incq"])
        };
        assert!(
            off_code.len() < on_code.len(),
            "{triple}: the counter is extra instructions\noff:\n{}\non:\n{}",
            off_code.join("\n"),
            on_code.join("\n")
        );
        assert!(
            memory_operations(&off_code, loads_and_stores) < memory_operations(&on_code, loads_and_stores)
                || memory_operations(&off_code, adds) < memory_operations(&on_code, adds),
            "{triple}: counting on adds the counter's load/add/store to the placement"
        );
        assert!(
            !off.disassembly.contains("fz_site_counts") && !off.disassembly.contains("site_counts"),
            "{triple}: no counter symbol is referenced when counting is off"
        );
    }
}

/// The registers each target's convention has a function save before it may
/// use them, less the one pinned to the process.
fn callee_saved(triple: &str) -> &'static [&'static str] {
    if triple.starts_with("aarch64") {
        &["x19", "x20", "x22", "x23", "x24", "x25", "x26", "x27", "x28"]
    } else {
        &["%rbx", "%r12", "%r13", "%r14"]
    }
}

/// A placement asks the runtime for room only when the tip is full. That call
/// clobbers no register, so a value needed after the placement stays in the
/// register it arrived in and the function saves none: the common path pays
/// nothing for the call it does not make.
#[test]
fn a_placement_saves_no_register_for_its_cold_call() {
    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        let code = compiled_for(triple, Counting::NONE, the_argument_kept_in_the_object).disassembly;
        for register in callee_saved(triple) {
            let named = code.lines().find(|line| {
                line.split(|c: char| !(c.is_alphanumeric() || c == '%'))
                    .any(|word| word == *register)
            });
            assert_eq!(named, None, "{triple} holds a value in {register}:\n{code}");
        }
    }
}
