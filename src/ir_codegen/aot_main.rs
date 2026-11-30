use super::*;
use crate::compiler2::native_codegen::runtime_call::{
    RuntimeCaller, RuntimeFn, runtime_call, runtime_call_ref, runtime_fn_id,
};
use crate::fast_hash::HashMap;
use cranelift_codegen::ir::{self, InstBuilder, Signature, types};
use cranelift_codegen::settings;
use cranelift_codegen::verifier::verify_function;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as ClModule};
use fz_runtime::aot_shim::{
    fz_aot_check_layout, fz_aot_register_closure_denotations, fz_aot_register_named_schemas, fz_aot_register_sites,
    fz_aot_register_tuple_schemas, fz_aot_run_main, fz_aot_set_drain_dtor_entry, fz_aot_set_resume_addr, fz_aot_setup,
};
use fz_runtime::bits::{SHARED_BIN_BYTES, shared_bin_destructor_noop};
use fz_runtime::counting::Counting;
use fz_runtime::layout_fingerprint::RUNTIME_LAYOUT_FINGERPRINT;

/// The C `main` body under construction: the module that declares a symbol
/// and the builder that emits the call, together, so the startup calls reach
/// the runtime through their Rust function items.
struct AotMain<'a, 'fb, M: ClModule> {
    jmod: &'a mut M,
    b: &'a mut FunctionBuilder<'fb>,
    runtime_funcs: HashMap<&'static str, ir::FuncRef>,
}

impl<M: ClModule> RuntimeCaller for AotMain<'_, '_, M> {
    fn runtime_func_ref<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F) -> ir::FuncRef {
        runtime_call_ref(self.jmod, self.b.func, &mut self.runtime_funcs, name, item)
    }

    fn with_builder<R>(&mut self, emit: impl FnOnce(&mut FunctionBuilder<'_>) -> R) -> R {
        emit(self.b)
    }
}

impl<M: ClModule> AotMain<'_, '_, M> {
    /// The address of a Local symbol this object defines.
    fn local_addr(&mut self, id: FuncId) -> ir::Value {
        let fref = self.jmod.declare_func_in_func(id, self.b.func);
        self.b.ins().func_addr(types::I64, fref)
    }

    /// A data symbol's address, or a null word where there is no data.
    fn data_addr(&mut self, data: Option<DataId>) -> ir::Value {
        match data {
            Some(data_id) => {
                let gv = self.jmod.declare_data_in_func(data_id, self.b.func);
                self.b.ins().symbol_value(types::I64, gv)
            }
            None => self.b.ins().iconst(types::I64, 0),
        }
    }

    fn iconst32(&mut self, value: u32) -> ir::Value {
        self.b.ins().iconst(types::I32, value as i64)
    }
}

/// The site counters a program that counts memory carries, and the encoded
/// names of its sites.
pub(crate) struct AotSites {
    pub(crate) counts: DataId,
    pub(crate) names: DataId,
    pub(crate) names_len: u32,
}

/// Emit the AOT C-callable main entry `main(argc, argv)`. Drives the cps-in-clif startup:
/// `fz_aot_check_layout` -> `fz_aot_setup` -> the schema and denotation
/// registrations -> `fz_aot_run_main`.
/// Entry-body addresses (fz_entry_thunk, fz_main_trampoline) are taken via
/// Cranelift `func_addr` against the Local symbols emitted by planned codegen.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_aot_c_main<M: ClModule>(
    jmod: &mut M,
    fbctx: &mut FunctionBuilderContext,
    c_main_id: FuncId,
    c_main_sig: &Signature,
    main_fz_func_id: FuncId,
    main_halt_kind: u32,
    main_trampoline_id: FuncId,
    entry_thunk_id: FuncId,
    atom_blob_data: Option<DataId>,
    atom_blob_len: u32,
    closure_denotations_data: Option<DataId>,
    closure_denotations_len: u32,
    counting: Counting,
    sites: Option<AotSites>,
    tuple_arities_data: Option<DataId>,
    tuple_arities_len: u32,
    named_schemas_data: Option<DataId>,
    named_schemas_len: u32,
    drain_dtor_entry_id: FuncId,
    resume_id: FuncId,
) -> Result<(), CodegenError> {
    let mut ctx = jmod.make_context();
    ctx.func.signature = c_main_sig.clone();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fbctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let [argc, argv] = b.block_params(entry)[..] else {
            unreachable!("the C main signature is (i32 argc, ptr argv)");
        };
        let mut main = AotMain {
            jmod,
            b: &mut b,
            runtime_funcs: HashMap::default(),
        };

        // Refuse a runtime laid out differently before anything reads it.
        let compiled_layout = main.b.ins().iconst(types::I64, RUNTIME_LAYOUT_FINGERPRINT as i64);
        runtime_call!(main, fz_aot_check_layout, [compiled_layout]);

        // Atom blob: symbol address + byte length.
        let atom_blob_addr = main.data_addr(atom_blob_data);
        let atom_blob_len_v = main.iconst32(atom_blob_len);

        // Shim addresses (Local symbols in this object).
        let mt_addr = main.local_addr(main_trampoline_id);
        let et_addr = main.local_addr(entry_thunk_id);
        let main_fp = main.local_addr(main_fz_func_id);

        let counting_v = main.iconst32(counting.bits());
        let setup = runtime_call!(
            main,
            fz_aot_setup,
            [atom_blob_addr, atom_blob_len_v, et_addr, argc, argv, counting_v]
        );
        let proc_v = main.sole_result(setup);

        // Install the same typed source-denotation table used by the compiler
        // before any user closure can participate in term comparison.
        {
            let denotations_addr = main.data_addr(closure_denotations_data);
            let denotations_len = main.iconst32(closure_denotations_len);
            runtime_call!(
                main,
                fz_aot_register_closure_denotations,
                [proc_v, denotations_addr, denotations_len]
            );
        }

        // Name the sites before any compiled code counts at one. A program
        // that does not count memory has none.
        if let Some(sites) = sites {
            let counts_addr = main.data_addr(Some(sites.counts));
            let sites_addr = main.data_addr(Some(sites.names));
            let sites_len = main.iconst32(sites.names_len);
            runtime_call!(
                main,
                fz_aot_register_sites,
                [proc_v, counts_addr, sites_addr, sites_len]
            );
        }

        // Register tuple schemas before any code that might allocate one.
        // Static closures use AllocStruct (not MakeTuple), but keeping schema
        // setup adjacent to process setup preserves invariant ordering. The
        // registry takes one Tuple{N} entry per arity in array order, and that
        // order is the codegen schema iteration order, so the schema ids baked
        // into the CLIF resolve to the same schemas.
        {
            let tuple_arities_addr = main.data_addr(tuple_arities_data);
            let tuple_arities_len_v = main.iconst32(tuple_arities_len);
            runtime_call!(
                main,
                fz_aot_register_tuple_schemas,
                [proc_v, tuple_arities_addr, tuple_arities_len_v]
            );
        }
        {
            let named_schemas_addr = main.data_addr(named_schemas_data);
            let named_schemas_len_v = main.iconst32(named_schemas_len);
            runtime_call!(
                main,
                fz_aot_register_named_schemas,
                [proc_v, named_schemas_addr, named_schemas_len_v]
            );
        }

        // Register the drain-dtor entry shim so the AOT run-queue loop
        // can fire pending dtors at task-exit.
        {
            let drain_addr = main.local_addr(drain_dtor_entry_id);
            runtime_call!(main, fz_aot_set_drain_dtor_entry, [proc_v, drain_addr]);
        }

        // Register the `fz_resume` shim so the AOT run-queue loop can
        // resume `runnable` continuations.
        {
            let resume_addr_v = main.local_addr(resume_id);
            runtime_call!(main, fz_aot_set_resume_addr, [proc_v, resume_addr_v]);
        }

        // fz_aot_run_main(proc, main_fp, main_trampoline_addr, main_halt_kind):
        // wraps main_fp in a synthetic inner closure (via fz_main_trampoline)
        // + entry thunk. The halt kind must match the entry fn's computed
        // halt seam so the root task picks the right halt continuation body.
        let main_halt_kind_v = main.iconst32(main_halt_kind);
        let run_call = runtime_call!(main, fz_aot_run_main, [proc_v, main_fp, mt_addr, main_halt_kind_v]);
        let result = main.sole_result(run_call);
        main.b.ins().return_(&[result]);

        b.seal_all_blocks();
        b.finalize(jmod.target_config());
    }
    let flags = settings::Flags::new(settings::builder());
    verify_function(&ctx.func, &flags).map_err(|e| CodegenError::new(format!("verify C main: {}", e)))?;
    jmod.define_function(c_main_id, &mut ctx)
        .map_err(|e| CodegenError::new(format!("define C main: {}", e)))?;
    jmod.clear_context(&mut ctx);
    Ok(())
}

/// Emit a static `SharedBin` symbol in `.data`, `SHARED_BIN_BYTES` wide:
///
///   offset  0..8   refcount = 1 (LE u64, anchor — never decremented to 0)
///   offset  8..16  bytes_ptr — relocation to the bytes payload symbol
///   offset 16..24  bytes_len (LE u64)
///   offset 24..32  destructor — function-address relocation to noop
///   offset 32..40  room = 0: no capacity beyond the bytes, so nothing appends
///   offset 40..48  padding to the 16-byte alignment, zero
///
/// The alignment is not cosmetic and must match `SharedBin`'s: a BinRef
/// carries this address in the word the collector overwrites with a
/// forwarding marker, and a marker is a set low nibble, so a live pointer's
/// low nibble must be clear.
///
/// The destructor relocation is to `shared_bin_destructor_noop`, declared
/// as `Linkage::Import` so the linker resolves it to the runtime export.
pub(crate) fn define_static_sharedbin<M: ClModule>(
    jmod: &mut M,
    bytes_id: DataId,
    bytes: &[u8],
    idx: usize,
) -> Result<DataId, CodegenError> {
    let sb_name = format!(".fz_bs_sb_{}", idx);
    let sb_id = jmod
        .declare_data(&sb_name, Linkage::Local, /*writable=*/ true, false)
        .map_err(|e| CodegenError::new(format!("declare {}: {}", sb_name, e)))?;
    let mut buf = vec![0u8; SHARED_BIN_BYTES];
    buf[0..8].copy_from_slice(&1u64.to_le_bytes());
    // bytes_ptr at 8..16 — zero placeholder; relocation patches at link.
    buf[16..24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
    // destructor at 24..32 — zero placeholder; function-addr reloc patches.
    // room at 32..40 stays zero: no spare room, so nothing ever writes it.
    // padding at 40..48 stays zero.
    let mut desc = DataDescription::new();
    desc.define(buf.into_boxed_slice());
    desc.set_align(16);
    let bytes_gv = jmod.declare_data_in_data(bytes_id, &mut desc);
    desc.write_data_addr(8, bytes_gv, 0);
    let dtor_id = runtime_fn_id!(jmod, shared_bin_destructor_noop(_));
    let dtor_fref = jmod.declare_func_in_data(dtor_id, &mut desc);
    desc.write_function_addr(24, dtor_fref);
    jmod.define_data(sb_id, &desc)
        .map_err(|e| CodegenError::new(format!("define {}: {}", sb_name, e)))?;
    Ok(sb_id)
}

#[cfg(test)]
#[path = "aot_main_test.rs"]
mod aot_main_test;
