use super::*;
use crate::ast::{Pattern, Spanned};
use crate::compiler2::body::{CaptureOwner, LoweredBody, LoweredClause};
use crate::compiler2::body::{ControlDestination, ControlEntryOrigin, LoweredTail};
use crate::compiler2::body::{ControlDispatch, DispatchBindings, OutcomeEdge};
use crate::dispatch_matrix::pattern::{PatternRow, RowTarget, SourcePatternRows, pattern_dispatch_from_source};
use crate::source::Span;
use std::rc::Rc;

fn id(index: u32) -> ControlEntryId {
    ControlEntryId::from_u32(index)
}

fn holding(captures: &[u32], tail: LoweredTail) -> (LoweredEntry, Vec<ValueId>) {
    (
        LoweredEntry {
            span: Span::DUMMY,
            origin: ControlEntryOrigin::Branch,
            params: Vec::new(),
            captures: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: Vec::new(),
            tail,
        },
        captures.iter().map(|value| ValueId::from_u32(*value)).collect(),
    )
}

fn delivering_to(entry: u32) -> LoweredTail {
    LoweredTail::Value {
        value: ValueId::from_u32(99),
        dest: ControlDestination::Deliver(id(entry)),
    }
}

/// A decision on value 0 that enters `matched` or `missed`.
fn branching_to(matched: ControlEntryId, missed: ControlEntryId) -> LoweredTail {
    let rows = SourcePatternRows::lexical(
        1,
        vec![PatternRow {
            patterns: vec![Spanned::new(Pattern::Bool(true), Span::DUMMY)],
            preconditions: Vec::new(),
            guard: None,
            target: RowTarget::Body(0),
        }],
    );
    let plan = pattern_dispatch_from_source(rows).expect("one row over one input compiles");
    let edge = OutcomeEdge {
        target: matched,
        arguments: Box::default(),
    };
    LoweredTail::Dispatch {
        inputs: vec![ValueId::from_u32(0)],
        bindings: DispatchBindings::default(),
        dispatch: Box::new(ControlDispatch::new(Rc::new(plan), vec![edge], Some(missed))),
    }
}

fn returning() -> LoweredTail {
    LoweredTail::Value {
        value: ValueId::from_u32(99),
        dest: ControlDestination::Return,
    }
}

fn owner(entry: u32, index: usize) -> CaptureOwner {
    CaptureOwner {
        entry: id(entry),
        index,
    }
}

fn recorded(inputs: Vec<(LoweredEntry, Vec<ValueId>)>, starts: &[u32]) -> Vec<LoweredEntry> {
    let mut seeds = Vec::new();
    let entries = inputs
        .into_iter()
        .enumerate()
        .map(|(index, (mut entry, values))| {
            // The condition and return value are local to each test entry.
            entry.params.extend([0, 99].map(ValueId::from_u32));
            seeds.push((id(index as u32), values));
            entry
        })
        .collect();
    let clauses = starts
        .iter()
        .map(|i| LoweredClause {
            span: Span::DUMMY,
            params: vec![],
            arguments: Box::default(),
            entry: id(*i),
        })
        .collect();
    let mut body = LoweredBody::clauses(clauses, entries, vec![], 100);
    super::super::body::record_entry_captures_of(&mut body, seeds);
    let LoweredBody::Clauses { entries, .. } = body;
    entries
}

fn owners_after(inputs: Vec<(LoweredEntry, Vec<ValueId>)>, starts: &[u32]) -> Vec<Vec<CaptureOwner>> {
    recorded(inputs, starts)
        .into_iter()
        .map(|e| e.captures.into_iter().map(EntryCapture::owner).collect())
        .collect()
}

/// A value an entry receives from the only entry that reaches it keeps the
/// first holder as its owner; a value that entry defines itself is its own.
#[test]
fn an_entry_reached_from_one_entry_names_that_entrys_capture_as_owner() {
    let mut parent = holding(&[1, 2], delivering_to(1));
    parent.0.params.push(ValueId::from_u32(3));
    let owners = owners_after(vec![parent, holding(&[2, 3], returning())], &[0]);
    assert_eq!(
        owners,
        vec![vec![owner(0, 0), owner(0, 1)], vec![owner(0, 1), owner(1, 1)]]
    );
}

/// Ownership passes down a chain of entries, whichever order they are stored in.
#[test]
fn ownership_passes_down_a_chain_from_the_first_holder_whatever_the_storage_order() {
    let owners = owners_after(
        vec![
            holding(&[2], returning()),
            holding(&[1, 2], delivering_to(0)),
            holding(&[1, 2], delivering_to(1)),
        ],
        &[2],
    );
    assert_eq!(
        owners,
        vec![
            vec![owner(2, 1)],
            vec![owner(2, 0), owner(2, 1)],
            vec![owner(2, 0), owner(2, 1)]
        ]
    );
}

/// Two entries that reach one entry each hold the value in their own frame, so
/// the entry they reach owns what it captures.
#[test]
fn an_entry_reached_from_two_entries_owns_every_capture() {
    let branch = branching_to(id(1), id(2));
    let owners = owners_after(
        vec![
            holding(&[1], branch),
            holding(&[1], delivering_to(3)),
            holding(&[1], delivering_to(3)),
            holding(&[1], returning()),
        ],
        &[0],
    );
    assert_eq!(owners[3], vec![owner(3, 0)]);
    assert_eq!(owners[1], vec![owner(0, 0)]);
}

/// An entry the body is entered at has a caller outside the body, so it owns
/// its captures even when one entry also reaches it.
#[test]
fn a_clause_entry_owns_every_capture() {
    let owners = owners_after(
        vec![holding(&[1], delivering_to(1)), holding(&[1], returning())],
        &[0, 1],
    );
    assert_eq!(owners, vec![vec![owner(0, 0)], vec![owner(1, 0)]]);
}

#[test]
fn moving_an_inherited_capture_keeps_its_owners_value() {
    let mut entries = recorded(
        vec![holding(&[1, 2], delivering_to(1)), holding(&[1, 2], returning())],
        &[0],
    );
    entries[1].captures.swap(0, 1);
    let owner = entries[1].captures[0].owner();
    assert_eq!(
        entries[1].captures[0].value(),
        entries[owner.entry.as_u32() as usize].captures[owner.index].value()
    );
}

#[test]
fn a_child_inherits_the_value_read_by_its_tail() {
    let mut body = LoweredBody::clauses(
        vec![],
        vec![holding(&[], delivering_to(1)).0, holding(&[], returning()).0],
        vec![],
        100,
    );
    super::super::body::record_entry_captures_of(&mut body, []);
    let LoweredBody::Clauses { entries, .. } = body;
    assert_eq!(entries[1].captures[0].owner(), owner(0, 0));
    assert_eq!(entries[1].captures[0].value(), ValueId::from_u32(99));
}

#[test]
fn rebuilding_after_an_edit_discards_obsolete_captures() {
    let mut body = LoweredBody::clauses(vec![], vec![holding(&[], returning()).0], vec![], 100);
    super::super::body::record_entry_captures_of(&mut body, [(id(0), vec![ValueId::from_u32(1)])]);
    let LoweredBody::Clauses { entries, .. } = &body;
    assert_eq!(entries[0].captures[0].value(), ValueId::from_u32(1));
    super::super::body::record_entry_captures_of(&mut body, []);
    let LoweredBody::Clauses { entries, .. } = body;
    assert_eq!(entries[0].captures.len(), 1);
    assert_eq!(entries[0].captures[0].value(), ValueId::from_u32(99));
    assert_eq!(entries[0].captures[0].owner(), owner(0, 0));
}

#[test]
fn two_edges_from_one_parent_still_inherit() {
    let branch = branching_to(id(1), id(1));
    let rows = owners_after(vec![holding(&[1], branch), holding(&[1], returning())], &[0]);
    assert_eq!(rows[1], vec![owner(0, 0)]);
}
