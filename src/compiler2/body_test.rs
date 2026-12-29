use super::*;
use crate::fz_ir::OwnershipMode;

fn entry(tail: LoweredTail) -> LoweredEntry {
    LoweredEntry {
        span: Span::DUMMY,
        origin: ControlEntryOrigin::Clause,
        params: Vec::new(),
        captures: Vec::new(),
        capture_owners: Vec::new(),
        physical_captures: Vec::new(),
        physical_params: Vec::new(),
        steps: Vec::new(),
        tail,
    }
}

fn arg(value: u32) -> CallArg {
    CallArg {
        value: ValueId::from_u32(value),
        span: crate::source::Span::DUMMY,
        ascription: None,
        ownership: OwnershipMode::Share,
    }
}

fn direct(callsite: u32, args: Vec<CallArg>) -> LoweredEntry {
    entry(LoweredTail::DirectCall {
        value: ValueId::from_u32(100 + callsite),
        callsite: CallSiteId::from_u32(callsite),
        callee: DirectCallee::Function(FunctionId::from_coordinate(0)),
        args,
        dest: ControlDestination::Return,
    })
}

fn closure(callsite: u32, args: Vec<CallArg>) -> LoweredEntry {
    entry(LoweredTail::ClosureCall {
        value: ValueId::from_u32(100 + callsite),
        callsite: CallSiteId::from_u32(callsite),
        callee: ValueId::from_u32(7),
        args,
        dest: ControlDestination::Return,
    })
}

fn body_of(entries: Vec<LoweredEntry>) -> LoweredBody {
    LoweredBody::clauses(Vec::new(), entries, Vec::new(), 10)
}

/// A call site's arguments and input mode are each read from
/// the one entry whose tail makes that call, whatever order the entries hold.
#[test]
fn a_call_sites_facts_come_from_the_entry_that_makes_the_call() {
    let body = body_of(vec![
        closure(1, vec![arg(3), arg(4)]),
        entry(LoweredTail::Unreachable),
        direct(0, vec![arg(5)]),
    ]);
    let (zero, one) = (CallSiteId::from_u32(0), CallSiteId::from_u32(1));

    assert_eq!(body.call_args(zero), Some(&[arg(5)][..]));
    assert_eq!(body.call_args(one), Some(&[arg(3), arg(4)][..]));
    assert_eq!(body.call_input_mode(zero), Some(CallInputMode::Direct));
    assert_eq!(body.call_input_mode(one), Some(CallInputMode::Closure));
}

/// `calls` names every call of the body once, with its arguments.
#[test]
fn calls_lists_every_call_with_its_arguments() {
    let body = body_of(vec![
        direct(0, vec![arg(1)]),
        entry(LoweredTail::Unreachable),
        closure(1, Vec::new()),
    ]);
    let calls = body.calls().collect::<Vec<_>>();
    assert_eq!(
        calls,
        vec![
            (CallSiteId::from_u32(0), &[arg(1)][..]),
            (CallSiteId::from_u32(1), &[][..]),
        ]
    );
}

/// A call-site number the body does not make -- a hole between numbers, or one
/// past the last -- answers `None` everywhere rather than naming another call.
#[test]
fn a_call_site_the_body_does_not_make_has_no_facts() {
    let body = body_of(vec![direct(0, vec![arg(1)]), direct(2, vec![arg(2)])]);
    for absent in [1, 3, 99] {
        let callsite = CallSiteId::from_u32(absent);
        assert_eq!(body.call_args(callsite), None);
        assert_eq!(body.call_input_mode(callsite), None);
    }
    assert_eq!(body.call_args(CallSiteId::from_u32(2)), Some(&[arg(2)][..]));
}

/// Two entries naming one call site would make every answer ambiguous, so
/// building such a body is refused in every build profile.
#[test]
#[should_panic(expected = "named by two entries")]
fn a_body_whose_entries_name_one_call_site_twice_is_refused() {
    body_of(vec![direct(0, vec![arg(1)]), closure(0, vec![arg(2)])]);
}

fn resume_of(value: u32) -> LoweredEntry {
    LoweredEntry {
        origin: ControlEntryOrigin::DeliveredResume {
            value: ValueId::from_u32(value),
        },
        ..entry(LoweredTail::Unreachable)
    }
}

fn delivering(value: u32, to: u32) -> LoweredEntry {
    entry(LoweredTail::Value {
        value: ValueId::from_u32(value),
        dest: ControlDestination::Deliver(ControlEntryId::from_u32(to)),
    })
}

/// What reaches a resume entry is found by the value that entry receives, and
/// lists each source once, whichever entry delivers it.
#[test]
fn a_delivered_value_is_joined_from_every_source_that_delivers_it() {
    let body = body_of(vec![
        delivering(5, 3),
        delivering(6, 3),
        delivering(5, 3),
        resume_of(9),
        entry(LoweredTail::Unreachable),
    ]);

    let joins = delivered_value_joins(&body, None);

    let join = joins.get(&ValueId::from_u32(9)).expect("the resume's value has a join");
    assert_eq!(
        join.sources,
        [5, 6].map(|value| DeliveredValueSource::LocalValue(ValueId::from_u32(value)))
    );
    assert!(
        joins.get(&ValueId::from_u32(5)).is_none(),
        "a source is not itself delivered"
    );
    assert_eq!(joins.len(), 1);
}

/// A resume nothing delivers to joins nothing.
#[test]
fn a_resume_nothing_delivers_to_has_no_join() {
    let body = body_of(vec![resume_of(9)]);

    assert!(delivered_value_joins(&body, None).is_empty());
}

/// How control reaches each entry is read by two answers that must not be
/// short: a resume entry with one delivery is the continuation of one call, and
/// an entry with one way in is walked once, so no one reads what the runtime
/// demand walk would remember about it. A count that is too high only keeps a
/// needless record; one that is too low loses a record someone reads.
mod ways_in {
    use super::*;
    use crate::compiler2::drive_harness::Drive;
    use crate::compiler2::dump::DumpStage;

    /// Fixtures whose executables are edited both ways: `derive_into_body`
    /// appends resume entries and redirects deliveries (770, 1136, 1199), and
    /// `adopt_trimmed_plans` drops the miss edge of a `case` the activation's
    /// types cannot fail and the arm edges of one they cannot win (some of
    /// these drop an edge).
    const EDITED_BOTH_WAYS: [u32; 3] = [770, 1136, 1199];

    #[test]
    fn an_edited_body_never_counts_fewer_ways_into_an_entry_than_its_entries_make() {
        let (mut grown, mut trimmed) = (0, 0);
        for number in EDITED_BOTH_WAYS {
            let settled = Drive::fixture(number).dump_stage(DumpStage::Native);
            for executable in settled.backend_program().executables() {
                let facts = settled
                    .world()
                    .executable_facts(&executable.key)
                    .expect("executable facts");
                let LoweredBody::Clauses { entries, .. } = facts.body();
                for (index, fresh) in count_ways_in(entries).into_iter().enumerate() {
                    let stored = facts.body().ways_in(ControlEntryId::from_u32(index as u32));
                    assert!(
                        stored.deliveries >= fresh.deliveries && stored.branches >= fresh.branches,
                        "fixture {number}, entry {index}: stored {stored:?} is below a recount {fresh:?}"
                    );
                }
                let Some(lowered) = settled
                    .world()
                    .lowered_body_if_defined(executable.key.activation.function)
                else {
                    continue;
                };
                let LoweredBody::Clauses { entries: before, .. } = &*lowered;
                grown += usize::from(entries.len() > before.len());
                trimmed += before
                    .iter()
                    .zip(entries)
                    .filter(|(before, after)| dropped_an_edge(&before.tail, &after.tail))
                    .count();
            }
        }
        assert!(grown > 0, "some executable had resume entries derived into it");
        assert!(trimmed > 0, "some executable adopted a trimmed case plan");
    }

    /// Whether `after` is the dispatch `before` was, with its miss edge or an
    /// arm edge gone: the two things a trimmed plan takes away.
    fn dropped_an_edge(before: &LoweredTail, after: &LoweredTail) -> bool {
        matches!(
            (before, after),
            (LoweredTail::Dispatch { dispatch: before, .. }, LoweredTail::Dispatch { dispatch: after, .. })
                if (before.miss_entry.is_some() && after.miss_entry.is_none())
                    || after.edges().count() < before.edges().count()
        )
    }
}
