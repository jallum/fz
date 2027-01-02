use super::*;
use crate::compiler2::FunctionId;
use crate::compiler2::body::{
    CallArg, CallSiteId, ControlDestination, ControlEntryOrigin, DirectCallee, LoweredClause, LoweredEntry,
    LoweredTail, ValueId,
};
use crate::fz_ir::OwnershipMode;

fn id(entry: u32) -> ControlEntryId {
    ControlEntryId::from_u32(entry)
}

fn entry(tail: LoweredTail) -> LoweredEntry {
    LoweredEntry {
        span: crate::source::Span::DUMMY,
        origin: ControlEntryOrigin::Clause,
        params: Vec::new(),
        captures: Vec::new(),
        physical_captures: Vec::new(),
        physical_params: Vec::new(),
        steps: Vec::new(),
        tail,
    }
}

fn call(callsite: u32, dest: ControlDestination) -> LoweredTail {
    LoweredTail::DirectCall {
        value: ValueId::from_u32(10 + callsite),
        callsite: CallSiteId::from_u32(callsite),
        callee: DirectCallee::Function(FunctionId::from_coordinate(0)),
        args: vec![CallArg {
            value: ValueId::from_u32(callsite),
            span: crate::source::Span::DUMMY,
            ascription: None,
            ownership: OwnershipMode::Share,
        }],
        dest,
    }
}

/// Two clauses, entered at 0 and 1. The call ending 1 resumes at 3, and no
/// tail names 2.
fn body_of_four() -> LoweredBody {
    let clause = |entry| LoweredClause {
        span: crate::source::Span::DUMMY,
        params: Vec::new(),
        arguments: Box::default(),
        entry,
    };
    LoweredBody::clauses(
        vec![clause(id(0)), clause(id(1))],
        vec![
            entry(call(0, ControlDestination::Return)),
            entry(call(1, ControlDestination::Deliver(id(3)))),
            entry(call(2, ControlDestination::Return)),
            entry(call(3, ControlDestination::Return)),
        ],
        Vec::new(),
        20,
    )
}

/// An entry keeps the id lowering gave it. A body whose first clause was
/// pruned starts at the surviving clause's entry, under its own id, and its
/// tail still names the entry it resumes at by that entry's own id.
#[test]
fn a_kept_entry_keeps_its_id() {
    let body = body_of_four();
    let pruned = prune_lowered_body(&body, &[1], &[id(1), id(3)]);

    assert_eq!(pruned.clauses[0].entry, id(1));
    assert_eq!(pruned.entries.keys().collect::<Vec<_>>(), [id(1), id(3)]);
    assert_eq!(pruned.entries[&id(1)].tail, call(1, ControlDestination::Deliver(id(3))));
    assert_eq!(pruned.entries[&id(3)].tail, call(3, ControlDestination::Return));
}

/// A dropped entry is absent: nothing counts it, meets it on a walk, or finds
/// it by its id.
#[test]
fn a_dropped_entry_is_absent() {
    let body = body_of_four();
    let pruned = prune_lowered_body(&body, &[1], &[id(1), id(3)]);

    assert_eq!(pruned.entries.len(), 2);
    assert_eq!(pruned.entries.get(&id(2)), None);
    assert!(
        !pruned.values().contains(ValueId::from_u32(12)),
        "the value only the dropped call defines is not a value of the body"
    );
}

/// Control never arrives at the resume of a call that does not return, but the
/// call still names it. It stays under its own id, with nothing left to run.
#[test]
fn an_unreached_entry_a_tail_names_stays_with_nothing_to_run() {
    let body = body_of_four();
    let pruned = prune_lowered_body(&body, &[1], &[id(1)]);

    assert_eq!(pruned.entries.keys().collect::<Vec<_>>(), [id(1), id(3)]);
    assert_eq!(pruned.entries[&id(3)].tail, LoweredTail::Unreachable);
}
