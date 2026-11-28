use super::*;
use crate::fz_ir::{BlockId, BranchOrigin, Const, FnBuilder, FnId, Prim, Term};

/// Intent: a value that only travels through block parameters nothing reads is
/// dead, however many blocks it passes through, and one a later block reads is
/// live all the way back to where it was made.
#[test]
fn a_value_forwarded_only_to_unread_block_parameters_is_dead() {
    let mut b = FnBuilder::new(FnId(0), "forwards");
    let entry = b.block(vec![]);
    let (read_param, dropped_param) = (b.fresh_var(), b.fresh_var());
    let join = b.block(vec![read_param, dropped_param]);
    let (kept, forgotten) = (
        b.let_(entry, Prim::Const(Const::Int(1))),
        b.let_(entry, Prim::Const(Const::Int(2))),
    );
    b.set_terminator(entry, Term::Goto(join, vec![kept, forgotten]));
    b.set_terminator(join, Term::Return(read_param));
    let uses = VarUses::of(&b.build());

    assert!(uses.live.contains(kept), "read through its parameter");
    assert!(!uses.live.contains(forgotten), "forwarded to a parameter nothing reads");
    assert!(
        uses.used.contains(forgotten),
        "the argument list alone counts it as used, which is why liveness is its own question"
    );
}

/// Intent: a chain of forwards is followed to its end, in either order the
/// blocks were made in.
#[test]
fn liveness_follows_a_chain_of_forwards_to_the_read() {
    let mut b = FnBuilder::new(FnId(0), "chain");
    let entry = b.block(vec![]);
    let (last_param, middle_param) = (b.fresh_var(), b.fresh_var());
    let last = b.block(vec![last_param]);
    let middle = b.block(vec![middle_param]);
    let made = b.let_(entry, Prim::Const(Const::Int(1)));
    b.set_terminator(entry, Term::Goto(middle, vec![made]));
    b.set_terminator(middle, Term::Goto(last, vec![middle_param]));
    b.set_terminator(last, Term::Return(last_param));
    let live = VarUses::of(&b.build()).live;
    assert!(live.contains(made) && live.contains(middle_param));
}

/// A chain of single-entry blocks, each handing `entry`'s value on to the next,
/// made in chain order, so a scan of the blocks in order meets each hop before
/// the one after it. Returns the builder, the value made in `entry`, every
/// block parameter along the way, and the last block, whose terminator is
/// unset.
fn chain_of_hops(len: usize) -> (FnBuilder, Var, Vec<Var>, BlockId) {
    let mut b = FnBuilder::new(FnId(0), "hops");
    let entry = b.block(vec![]);
    let params: Vec<Var> = (0..len).map(|_| b.fresh_var()).collect();
    let blocks: Vec<BlockId> = params.iter().map(|p| b.block(vec![*p])).collect();
    let made = b.let_(entry, Prim::Const(Const::Int(1)));
    b.set_terminator(entry, Term::Goto(blocks[0], vec![made]));
    for i in 1..len {
        b.set_terminator(blocks[i - 1], Term::Goto(blocks[i], vec![params[i - 1]]));
    }
    (b, made, params, blocks[len - 1])
}

/// Intent: a value handed through single-entry blocks to an `if` stays a raw
/// condition all the way, and one whose last parameter is read as a value is a
/// value all the way back to where it was made.
#[test]
fn a_condition_is_branch_only_through_a_chain_of_hops_until_something_reads_it() {
    let (mut b, made, params, last) = chain_of_hops(4);
    let (yes, no) = (b.block(vec![]), b.block(vec![]));
    b.set_terminator(
        last,
        Term::If {
            cond: params[3],
            then_b: yes,
            else_b: no,
            origin: BranchOrigin::User,
        },
    );
    b.set_terminator(yes, Term::Unreachable);
    b.set_terminator(no, Term::Unreachable);
    let branch_only = VarUses::of(&b.build()).branch_only;
    assert!(branch_only.contains(made) && params.iter().all(|p| branch_only.contains(*p)));

    let (mut b, made, params, last) = chain_of_hops(4);
    b.set_terminator(last, Term::Return(params[3]));
    let branch_only = VarUses::of(&b.build()).branch_only;
    assert!(!branch_only.contains(made) && params.iter().all(|p| !branch_only.contains(*p)));
}

/// Intent: reaching back along a chain of forwards follows each edge once.
/// The blocks are in chain order, the layout in which rescanning every edge
/// until nothing changes advances one link per scan, so a rescan shows here as
/// a count that grows with the square of the chain.
#[test]
fn reaching_back_along_a_long_chain_follows_each_edge_once() {
    let len = 2000;
    let (mut b, made, params, last) = chain_of_hops(len);
    b.set_terminator(last, Term::Return(params[len - 1]));
    let f = b.build();
    assert!(VarUses::of(&f).live.contains(made));
    let reached = Flow::of(&f).reach_back([params[len - 1]], |_| true);
    assert!(reached.vars.contains(made));
    assert!(
        reached.edges_followed <= len,
        "{} edges followed for {len}",
        reached.edges_followed
    );
}
