//! A list cell reused in place, or replaced by a new one.
//!
//! A construction that rebuilds a list cell from the cell it took apart asks
//! `fz_list_reuse_or_cons_parts` (its head given as a payload word and a kind,
//! or as a ref word) which cell
//! holds its answer. Compiled code makes that decision where it stands, in
//! the order the runtime function does:
//!
//! 1. A cell whose head word, head kind and tail already are the new ones is
//!    the answer. The hit is counted and nothing is written.
//! 2. The head is shared, because the cell that holds it is a second holder.
//!    A head that is the source cell itself marks the source, so the source's
//!    alias bit is read after this step and not before.
//! 3. A cell the construction may rewrite, and whose alias bit is clear, is
//!    the answer after its head word and link word are stored. The hit is
//!    counted. Its alias bit is clear, so the link word written is exactly the
//!    one a new cell holds.
//! 4. Otherwise a new cell is placed through `list_cell`, and is the answer.
//!    The miss is counted.
//!
//! Each outcome bumps one counter of the row's own reuse site.
//!
//! Whether the construction may rewrite is a constant the call site passes;
//! the row reads it when the code is emitted. The head's kind is a constant
//! when the call site knows it, and a register read at run time when it does
//! not: a head that may be a number beside another kind. The row takes the
//! head as the cell placer does, so it never needs the kind at compile time.

use super::clif::kind_is_one_of;
use super::list_cell::{
    Head, HeadKind, assert_tail_is_list, cell_address, decode, link_is_shared, link_word, links_agree_but_for_sharing,
    load_head, load_link, place_cell, store_cell,
};
use super::recipe::constant_of;
use super::*;
use cranelift_codegen::ir::{self, BlockArg, InstBuilder, condcodes::IntCC, types};
use fz_runtime::any_value::ValueKind;
use fz_runtime::reuse_site::ReuseKind;

/// How the replacement head reaches the row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReuseLane {
    /// The head is a ref word.
    Ref,
    /// The head is a payload word and its kind, a constant or read at run time.
    Parts,
}

/// The kinds whose objects carry a mark a holder must set.
const MARKED_KINDS: [ValueKind; 4] = [
    ValueKind::LIST,
    ValueKind::STRUCT,
    ValueKind::BITSTRING,
    ValueKind::BINVIEW,
];

/// Answer the ref word of the cell that holds the rebuilt list. `args` are
/// the runtime function's: the process, the source cell's ref, the head (a
/// ref word, or a payload word and its kind), the tail's address and kind
/// (a constant `LIST`) and the rewrite permission.
pub(super) fn emit_list_reuse<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    lane: ReuseLane,
    args: &[ir::Value],
    constant: impl Fn(&CodegenFn<'_, '_, M>, ir::Value) -> i64,
) -> ir::Value {
    let (source, tail, rewrite, head) = match (lane, args) {
        (ReuseLane::Ref, &[_process, source, head, tail, tail_kind, rewrite]) => {
            assert_tail_is_list(body, tail_kind);
            (source, tail, rewrite, Replacement::Ref(head))
        }
        (ReuseLane::Parts, &[_process, source, raw, kind, tail, tail_kind, rewrite]) => {
            assert_tail_is_list(body, tail_kind);
            let kind = match constant_of(body.b, kind) {
                Some(tag) => {
                    let tag = u8::try_from(tag).expect("a head kind fits a byte");
                    HeadKind::Known(ValueKind::new(tag).expect("a head kind"))
                }
                None => HeadKind::Read(kind),
            };
            (source, tail, rewrite, Replacement::Parts(Head { raw, kind }))
        }
        _ => panic!(
            "a list reuse row is given the wrong number of arguments: {}",
            args.len()
        ),
    };
    let may_rewrite = constant(body, rewrite) != 0;
    let counters = body.reuse_site(ReuseKind::List);

    let replacement = head.decode(body);
    let source_address = cell_address(body.b, source);
    let link = link_word(body, &replacement, tail);
    let old_head = load_head(body.b, source_address, types::I64);
    let old_link = load_link(body.b, source_address);
    let same_head = body.b.ins().icmp(IntCC::Equal, old_head, replacement.raw);
    let same_link = links_agree_but_for_sharing(body.b, old_link, link);
    let unchanged = body.b.ins().band(same_head, same_link);

    let done = body.b.create_block();
    body.b.append_block_param(done, types::I64);
    let keep = body.b.create_block();
    let changed = body.b.create_block();
    body.b.ins().brif(unchanged, keep, &[], changed, &[]);

    body.b.switch_to_block(keep);
    body.b.seal_block(keep);
    body.count_reuse(counters.hits);
    body.b.ins().jump(done, &[BlockArg::Value(source)]);

    body.b.switch_to_block(changed);
    body.b.seal_block(changed);
    let current = head.share(body, may_rewrite.then_some((source_address, old_link)));
    let fresh = body.b.create_block();
    if may_rewrite {
        let rewrite = body.b.create_block();
        let age = body.b.create_block();
        let old = body.b.create_block();
        let current = current.expect("a rewrite reads the link as it stands after sharing");
        let aliased = link_is_shared(body.b, current);
        body.b.ins().brif(aliased, fresh, &[], age, &[]);
        body.b.switch_to_block(age);
        body.b.seal_block(age);
        let young = body.emit_is_young(source_address);
        body.b.ins().brif(young, rewrite, &[], old, &[]);
        body.b.switch_to_block(old);
        body.b.seal_block(old);
        body.b.set_cold_block(old);
        body.count_old_target_copied();
        body.b.ins().jump(fresh, &[]);
        body.b.switch_to_block(rewrite);
        body.b.seal_block(rewrite);
        store_cell(body.b, source_address, replacement.raw, link);
        body.count_reuse(counters.hits);
        body.b.ins().jump(done, &[BlockArg::Value(source)]);
    } else {
        body.b.ins().jump(fresh, &[]);
    }

    body.b.switch_to_block(fresh);
    body.b.seal_block(fresh);
    body.count_reuse(counters.misses);
    let cell = place_cell(body, &replacement, tail);
    body.b.ins().jump(done, &[BlockArg::Value(cell)]);

    body.b.switch_to_block(done);
    body.b.seal_block(done);
    body.b.block_params(done)[0]
}

/// The head as the row receives it.
#[derive(Clone, Copy)]
enum Replacement {
    Ref(ir::Value),
    Parts(Head),
}

impl Replacement {
    fn decode<M: cranelift_module::Module>(self, body: &mut CodegenFn<'_, '_, M>) -> Head {
        match self {
            Self::Ref(head) => decode(body, head),
            Self::Parts(head) => head,
        }
    }

    /// Share the head the cell is about to hold. When `source` names the
    /// cell and the link read from it before, answer the link as it stands
    /// afterwards: sharing a head that is the source itself marks it. A head
    /// that is not of a marked kind leaves it as it was.
    fn share<M: cranelift_module::Module>(
        self,
        body: &mut CodegenFn<'_, '_, M>,
        source: Option<(ir::Value, ir::Value)>,
    ) -> Option<ir::Value> {
        let reread = |body: &mut CodegenFn<'_, '_, M>| source.map(|(address, _)| load_link(body.b, address));
        match self {
            Self::Ref(head) => body.share(CodegenValue::AnyRef(head)),
            Self::Parts(Head {
                raw,
                kind: HeadKind::Known(kind),
            }) if MARKED_KINDS.contains(&kind) => {
                let reference = body.heap_ref_word_from_addr(raw, kind);
                body.share_kind(reference, kind);
            }
            Self::Parts(Head {
                kind: HeadKind::Known(_),
                ..
            }) => {}
            Self::Parts(Head {
                raw,
                kind: HeadKind::Read(kind),
            }) => return share_when_marked(body, raw, kind, source),
        }
        reread(body)
    }
}

/// Share the head `raw` whose kind is read at run time, when that kind carries
/// a mark; with `source`, answer the source's link as it stands afterwards,
/// read again only where a head was shared.
fn share_when_marked<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    raw: ir::Value,
    kind: ir::Value,
    source: Option<(ir::Value, ir::Value)>,
) -> Option<ir::Value> {
    let marked = kind_is_one_of(body.b, kind, |kind| MARKED_KINDS.contains(&kind));
    let share = body.b.create_block();
    let done = body.b.create_block();
    if source.is_some() {
        body.b.append_block_param(done, types::I64);
    }
    let unshared: Vec<BlockArg> = source.iter().map(|&(_, old_link)| BlockArg::Value(old_link)).collect();
    body.b.ins().brif(marked, share, &[], done, &unshared);
    body.b.switch_to_block(share);
    body.b.seal_block(share);
    body.share(CodegenValue::Stored { word: raw, kind });
    let reread: Vec<BlockArg> = source
        .iter()
        .map(|&(address, _)| BlockArg::Value(load_link(body.b, address)))
        .collect();
    body.b.ins().jump(done, &reread);
    body.b.switch_to_block(done);
    body.b.seal_block(done);
    source.map(|_| body.b.block_params(done)[0])
}
