//! How a test hands over its answer.
//!
//! A test's answer has one of three readers. A test that ends its block and
//! is read by nothing but the block's `if` branches to the `if`'s successors,
//! so its answer is never a value. A test only branches read, from further
//! away, leaves the raw condition. Any other test leaves the atom boolean.
//! Every test asks here, so a test is written once and each reader gets the
//! cheapest form.

use cranelift_codegen::ir::{self, BlockArg, InstBuilder, types};
use cranelift_module::Module;

use super::fn_ctx::CodegenFn;
use super::value::{LowerOut, strict_bool};
use crate::fast_hash::HashMap;
use crate::fz_ir::{Block, Stmt, Term, Var};

/// The two blocks a test that ends its block chooses between.
#[derive(Clone, Copy)]
pub(crate) struct Branches {
    pub(super) admit: ir::Block,
    pub(super) reject: ir::Block,
}

impl Branches {
    fn inverted(self) -> Self {
        Self {
            admit: self.reject,
            reject: self.admit,
        }
    }
}

/// The tests of `blocks` that branch: each is its block's last statement, the
/// block's `if` is its only reader, and both successors are reachable.
pub(super) fn branching_tests<'a>(
    blocks: impl IntoIterator<Item = &'a Block>,
    branch_only: &crate::ir_dce::VarMarks,
    block_map: &HashMap<u32, ir::Block>,
) -> HashMap<Var, Branches> {
    blocks
        .into_iter()
        .filter_map(|block| {
            let Term::If {
                cond, then_b, else_b, ..
            } = &block.terminator
            else {
                return None;
            };
            let Some(Stmt::Let(tested, _)) = block.stmts.last() else {
                return None;
            };
            (tested == cond && branch_only.contains(*cond)).then_some(())?;
            let branches = Branches {
                admit: *block_map.get(&then_b.0)?,
                reject: *block_map.get(&else_b.0)?,
            };
            Some((*cond, branches))
        })
        .collect()
}

/// Where the ways of a test that answers from more than one block meet: at a
/// block that takes the answer, unless the test branches from each way.
pub(crate) struct Meeting {
    dest: Var,
    join: Option<ir::Block>,
}

impl<M: Module> CodegenFn<'_, '_, M> {
    /// The successors the test that defines `dest` branches to, when it is a
    /// test that branches.
    pub(crate) fn branches_of(&self, dest: Var) -> Option<Branches> {
        self.cache.branches.get(&dest).copied()
    }

    /// The answer `flag` of the test that defines `dest`, in the form its
    /// reader takes.
    pub(crate) fn answer(&mut self, dest: Var, flag: ir::Value) -> LowerOut {
        if let Some(branches) = self.branches_of(dest) {
            self.branch(flag, branches);
            return LowerOut::Branched;
        }
        if self.cache.uses.branch_only.contains(dest) {
            return LowerOut::Condition(flag);
        }
        LowerOut::Strict(strict_bool(self.b, flag))
    }

    /// The answer of a test that is `wanted` when `first` and `second` both
    /// hold and the opposite otherwise. A test that branches asks them one
    /// after the other and never joins them.
    pub(crate) fn answer_both(&mut self, dest: Var, first: ir::Value, second: ir::Value, wanted: bool) -> LowerOut {
        let Some(branches) = self.branches_of(dest) else {
            let both = self.b.ins().band(first, second);
            let flag = if wanted { both } else { self.b.ins().bxor_imm_u(both, 1) };
            return self.answer(dest, flag);
        };
        let branches = if wanted { branches } else { branches.inverted() };
        let second_question = self.b.create_block();
        self.b.ins().brif(first, second_question, &[], branches.reject, &[]);
        self.b.switch_to_block(second_question);
        self.b.seal_block(second_question);
        self.branch(second, branches);
        LowerOut::Branched
    }

    /// Begins a test that answers from more than one block.
    pub(crate) fn meeting(&mut self, dest: Var) -> Meeting {
        let join = self.branches_of(dest).is_none().then(|| {
            let join = self.b.create_block();
            self.b.append_block_param(join, types::I8);
            join
        });
        Meeting { dest, join }
    }

    /// One way of the test answers `flag` and ends its block.
    pub(crate) fn way_answers(&mut self, meeting: &Meeting, flag: ir::Value) {
        match (meeting.join, self.branches_of(meeting.dest)) {
            (Some(join), _) => {
                self.b.ins().jump(join, &[BlockArg::Value(flag)]);
            }
            (None, Some(branches)) => self.branch(flag, branches),
            (None, None) => unreachable!("a test that does not branch meets at a block"),
        }
    }

    /// The answer of the test, once every way has answered.
    pub(crate) fn met(&mut self, meeting: Meeting) -> LowerOut {
        let Some(join) = meeting.join else {
            return LowerOut::Branched;
        };
        self.b.switch_to_block(join);
        self.b.seal_block(join);
        let flag = self.b.block_params(join)[0];
        self.answer(meeting.dest, flag)
    }

    fn branch(&mut self, flag: ir::Value, branches: Branches) {
        self.b.ins().brif(flag, branches.admit, &[], branches.reject, &[]);
    }
}
