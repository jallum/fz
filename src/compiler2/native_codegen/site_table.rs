//! The sites a module's code contains, and the counters each one increments.
//!
//! Every place the module allocates inline, and every place it reuses an
//! object in place, registers here as it is lowered and gets counter words
//! of its own: one for an allocation, a hit word and a miss word for a
//! reuse. The counters are one writable, zeroed object of the module, defined
//! once every function has been lowered and the number of sites is known.
//!
//! A module built without `memory` counting has no sites: nothing registers,
//! no counters object is declared, and no code increments anything.
//!
//! The table also keeps the read-only head each closure site copies its first
//! two words from (`closure_head`), so every function that places an object
//! reaches both through its `SiteScope`.

use super::CodegenError;
use super::closure_head::ClosureHeads;
use super::fn_ctx::CodegenFn;
use super::static_object::data_addr;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{DataDescription, DataId, Linkage, Module};
use fz_runtime::alloc_site::AllocSite;
use fz_runtime::counting::Counting;
use fz_runtime::reuse_site::{ReuseKind, ReuseSite};
use fz_runtime::site_table::Site;
use std::cell::RefCell;

const COUNTER_BYTES: usize = size_of::<u64>();

/// Where a site registers: the module's table of sites and the name of the
/// function being lowered.
#[derive(Clone, Copy)]
pub(crate) struct SiteScope<'a> {
    pub(crate) sites: &'a RefCell<SiteTable>,
    pub(crate) function: &'a str,
}

/// Where in the counters object a reuse site counts its two outcomes. Both
/// are `None` in a module that does not count memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReuseCounters {
    pub(crate) hits: Option<i32>,
    pub(crate) misses: Option<i32>,
}

pub(crate) struct SiteTable {
    /// The counters object, declared only by a module that counts memory.
    counts: Option<DataId>,
    sites: Vec<Site>,
    words: usize,
    heads: ClosureHeads,
}

impl SiteTable {
    pub(crate) fn declare<M: Module>(jmod: &mut M, counting: Counting) -> Result<Self, CodegenError> {
        let counts = if counting.memory() {
            let counts = jmod
                .declare_data(".fz_site_counts", Linkage::Local, /*writable=*/ true, false)
                .map_err(|e| CodegenError::new(format!("declare site counters: {e}")))?;
            Some(counts)
        } else {
            None
        };
        Ok(Self {
            counts,
            sites: Vec::new(),
            words: 0,
            heads: ClosureHeads::default(),
        })
    }

    /// Whether the module counts memory: its code increments the counters of
    /// its sites, and the runtime counts what it places.
    pub(crate) fn counts_memory(&self) -> bool {
        self.counts.is_some()
    }

    /// Register `site` and answer the byte offset of its first counter.
    fn register(&mut self, site: Site) -> i32 {
        let offset = i32::try_from(self.words * COUNTER_BYTES).expect("site counters fit an i32 offset");
        self.words += site.counter_words();
        self.sites.push(site);
        offset
    }

    /// Register an allocation site and emit the increment of its counter.
    /// A module that does not count memory registers and emits nothing.
    pub(crate) fn count_alloc<M: Module>(&mut self, body: &mut CodegenFn<'_, '_, M>, site: AllocSite) {
        if !self.counts_memory() {
            return;
        }
        let offset = self.register(Site::Alloc(site));
        self.bump(body, offset);
    }

    /// Register a reuse site of `kind` in `function`.
    pub(crate) fn register_reuse(&mut self, kind: ReuseKind, function: &str) -> ReuseCounters {
        if !self.counts_memory() {
            return ReuseCounters {
                hits: None,
                misses: None,
            };
        }
        let hits = self.register(Site::Reuse(ReuseSite {
            kind,
            function: function.to_owned(),
        }));
        ReuseCounters {
            hits: Some(hits),
            misses: Some(hits + COUNTER_BYTES as i32),
        }
    }

    /// The read-only object holding `header` and the address of `code`.
    pub(crate) fn closure_head<M: Module>(
        &mut self,
        jmod: &mut M,
        header: u64,
        code: cranelift_module::FuncId,
    ) -> Result<DataId, CodegenError> {
        self.heads.object(jmod, header, code)
    }

    /// Emit the increment of the counter at `offset`.
    pub(crate) fn bump<M: Module>(&self, body: &mut CodegenFn<'_, '_, M>, offset: i32) {
        self.add(body, offset, |b, old| b.ins().iadd_imm_s(old, 1));
    }

    /// Emit the addition of `amount`, an `I64` that is 0 or 1, to the counter
    /// at `offset`.
    pub(crate) fn bump_by<M: Module>(&self, body: &mut CodegenFn<'_, '_, M>, offset: i32, amount: ir::Value) {
        self.add(body, offset, |b, old| b.ins().iadd(old, amount));
    }

    fn add<M: Module>(
        &self,
        body: &mut CodegenFn<'_, '_, M>,
        offset: i32,
        sum: impl FnOnce(&mut FunctionBuilder<'_>, ir::Value) -> ir::Value,
    ) {
        let counts = self
            .counts
            .expect("only a module that counts memory emits an increment");
        let flags = MemFlagsData::trusted();
        let counts = data_addr(body.jmod, counts, body.b);
        let old = body.b.ins().load(types::I64, flags, counts, offset);
        let new = sum(body.b, old);
        body.b.ins().store(flags, new, counts, offset);
    }

    /// Define the counters, zeroed words for every registered site. A module
    /// that does not count memory has none.
    pub(crate) fn define<M: Module>(self, jmod: &mut M) -> Result<(Option<DataId>, Vec<Site>), CodegenError> {
        let Some(counts) = self.counts else {
            return Ok((None, self.sites));
        };
        let mut desc = DataDescription::new();
        desc.define_zeroinit(self.words.max(1) * COUNTER_BYTES);
        desc.set_align(COUNTER_BYTES as u64);
        jmod.define_data(counts, &desc)
            .map_err(|e| CodegenError::new(format!("define site counters: {e}")))?;
        Ok((Some(counts), self.sites))
    }
}

#[cfg(test)]
#[path = "site_table_test.rs"]
mod site_table_test;
