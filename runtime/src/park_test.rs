use super::*;
use crate::any_value::{CLOSURE_CAPTURES_OFFSET, ContinuationShape, continuation_word_slot};
use crate::heap::SchemaRegistry;
use crate::region::{HEADER_BYTES, REGION_CHUNK_BYTES};
use std::alloc::{Layout, alloc};
use std::cell::RefCell;
use std::mem::{align_of, size_of, size_of_val};
use std::ptr::{copy_nonoverlapping, null_mut};
use std::rc::Rc;

/// A receive site that lives for the rest of the test process, laid out the
/// way codegen emits one: the record, then its clauses. `after` is the after
/// body's code.
pub(crate) fn leaked_site(
    matcher: MatcherFn,
    after: Option<usize>,
    pinned_count: u32,
    pinned_offset: u32,
    clauses: &[ReceiveClause],
) -> &'static ReceiveSite {
    let after_code = after.unwrap_or(0);
    let layout = Layout::from_size_align(
        size_of::<ReceiveSite>() + size_of_val(clauses),
        align_of::<ReceiveSite>(),
    )
    .expect("site layout");
    // SAFETY: the allocation holds the record and `clauses.len()` clauses behind it, and is never freed.
    unsafe {
        let site = alloc(layout) as *mut ReceiveSite;
        site.write(ReceiveSite {
            matcher,
            after_code,
            clause_count: clauses.len() as u32,
            pinned_count,
            pinned_offset,
            root_arity: clauses.iter().map(|c| c.root_count).max().unwrap_or(0),
        });
        copy_nonoverlapping(clauses.as_ptr(), site.add(1) as *mut ReceiveClause, clauses.len());
        &*site
    }
}

/// A receive frame on `region`, laid out the way codegen builds one: a null
/// outer continuation and the receive's ref `captures`, then the stored pairs
/// the receive's pinned values are, then the `raws` the outcome bodies read bare.
pub(crate) fn frame_of(region: &mut Region, captures: &[AnyValueRef], pinned: &[Stored], raws: &[u64]) -> AnyValueRef {
    let shape = ContinuationShape {
        words: 1 + captures.len() + 2 * pinned.len() + raws.len(),
        refs: 1 + captures.len(),
        pairs: pinned.len(),
    };
    let frame = region.push(shape.size());
    // SAFETY: `frame` is a new region frame of `shape`.
    unsafe {
        (frame as *mut u64).write(shape.header_word(0));
        let word = |at| continuation_word_slot(frame, at);
        word(0).write(AnyValueRef::null().raw_word());
        for (i, capture) in captures.iter().enumerate() {
            word(1 + i).write(capture.raw_word());
        }
        for (i, stored) in pinned.iter().enumerate() {
            word(shape.refs + 2 * i).write(stored.word);
            word(shape.refs + 2 * i + 1).write(stored.kind);
        }
        for (i, raw) in raws.iter().enumerate() {
            word(shape.raw_start() + i).write(*raw);
        }
    }
    AnyValueRef::from_heap_object(ValueKind::CLOSURE, frame).expect("frame ref")
}

/// The word at `at` of a continuation closure.
fn word_at(closure: AnyValueRef, at: usize) -> u64 {
    let addr = closure.closure_addr().expect("closure addr");
    // SAFETY: `at` lies within the live continuation.
    unsafe { continuation_word_slot(addr, at).read() }
}

/// The shape a continuation closure's header records.
fn shape_of(closure: AnyValueRef) -> ContinuationShape {
    // SAFETY: `closure` is a live continuation.
    unsafe { ContinuationShape::of(closure.closure_addr().expect("closure addr")) }
}

/// The atom id the ref word at `at` names.
fn atom_at(closure: AnyValueRef, at: usize) -> u64 {
    AnyValueRef::from_raw_word(word_at(closure, at))
        .expect("a ref word")
        .load_atom()
        .expect("an atom ref")
}

/// Where a frame made by [`frame_of`] holds its pinned values: behind the
/// outer continuation, its `captures` and the `kept` pairs that are not pinned.
pub(crate) fn pinned_offset(captures: usize, kept: usize) -> u32 {
    (CLOSURE_CAPTURES_OFFSET as usize + 8 * (1 + captures) + 16 * kept) as u32
}

/// The code word of a closure.
pub(crate) fn code_of(closure: AnyValueRef) -> usize {
    let addr = closure.closure_addr().expect("closure addr");
    // SAFETY: a closure's code word is its second word.
    unsafe { read(addr.add(8) as *const u64) as usize }
}

/// A clause whose arguments are its roots, one for one.
fn clause(code: usize, root_count: u32) -> ReceiveClause {
    ReceiveClause {
        code,
        projector: None,
        root_count,
        argument_count: root_count,
    }
}

fn int_stored(n: i64) -> Stored {
    Stored::of(AnyValue::Int(n))
}

fn fresh_process() -> Process {
    Process::new(Rc::new(RefCell::new(SchemaRegistry::new())))
}

fn record(site: &'static ReceiveSite, frame: AnyValueRef) -> ParkRecord {
    ParkRecord {
        site,
        frame,
        after_deadline_ms: None,
        after_timer_id: None,
    }
}

/// Matches a message equal to the pinned value and binds it.
extern "C" fn pinned_eq_matcher(msg_word: u64, msg_kind: u64, pinned: *const Stored, out: *mut Stored) -> u32 {
    let msg = Stored {
        word: msg_word,
        kind: msg_kind,
    };
    // SAFETY: the sites this matcher serves pin one value.
    let want = unsafe { *pinned };
    if msg.value("int msg") != want.value("int pinned") {
        return 0;
    }
    unsafe { *out = msg };
    1
}

/// Always picks the second clause, after writing one value into the buffer.
extern "C" fn second_clause(word: u64, kind: u64, _pinned: *const Stored, out: *mut Stored) -> u32 {
    unsafe { *out = Stored { word, kind } };
    2
}

/// The matcher is handed the frame's pinned values, which are its last pairs:
/// a capture that equals the message is not mistaken for one.
#[test]
fn the_matcher_reads_the_pinned_values_behind_the_frames_captures() {
    let mut process = fresh_process();
    let site = leaked_site(pinned_eq_matcher, None, 1, pinned_offset(1, 0), &[clause(0x10, 1)]);
    let frame = frame_of(&mut process.region, &[AnyValueRef::atom(7)], &[int_stored(42)], &[]);
    let park = record(site, frame);

    let mut roots = Roots::new();
    let (clause_idx, bound) =
        unsafe { park.try_match(null_mut(), int_stored(42), &mut roots) }.expect("42 is the pinned value");
    assert_eq!(clause_idx, 0);
    assert_eq!(bound.len(), 1);
    assert_eq!(bound[0].value("root"), AnyValue::Int(42));
    assert!(
        unsafe { park.try_match(null_mut(), int_stored(7), &mut roots) }.is_none(),
        "7 is a capture, not the pinned value"
    );
}

#[test]
fn a_hit_hands_back_only_the_winning_clauses_roots() {
    let mut process = fresh_process();
    let site = leaked_site(second_clause, None, 0, 0, &[clause(0x10, 1), clause(0x20, 0)]);
    let park = record(site, frame_of(&mut process.region, &[], &[], &[]));

    let mut roots = Roots::new();
    let (clause_idx, bound) = unsafe { park.try_match(null_mut(), int_stored(99), &mut roots) }.expect("match");
    assert_eq!(clause_idx, 1);
    assert!(bound.is_empty(), "the second clause has no roots");
}

/// The outcome closure is the frame re-cut for the winning clause: that
/// clause's code, the outer continuation and the captured refs first, the
/// arguments as stored pairs ahead of the captured pairs, the raw words last
/// and untouched. Pinned values are for the matcher only and do not travel.
#[test]
fn an_outcome_closure_is_the_winning_clauses_code_over_the_frame_without_its_pinned_values() {
    const RAW: u64 = 0x5eed_5eed_5eed_5eed;
    let mut process = fresh_process();
    let site = leaked_site(
        pinned_eq_matcher,
        None,
        1,
        pinned_offset(1, 1),
        &[clause(0x10, 0), clause(0xbeef, 1)],
    );
    let kept = int_stored(5);
    let frame = frame_of(
        &mut process.region,
        &[AnyValueRef::atom(7)],
        &[kept, int_stored(42)],
        &[RAW],
    );
    let park = record(site, frame);

    let outcome = park.outcome_closure(&mut process, 1, &[int_stored(99)]);

    assert_eq!(code_of(outcome), 0xbeef);
    let shape = shape_of(outcome);
    assert_eq!((shape.refs, shape.pairs, shape.words), (2, 2, 7));
    assert_eq!(
        word_at(outcome, 0),
        AnyValueRef::null().raw_word(),
        "outer continuation"
    );
    assert_eq!(atom_at(outcome, 1), 7, "captured ref");
    assert_eq!(
        (word_at(outcome, 2), word_at(outcome, 3)),
        (99, ValueKind::INT.tag() as u64),
        "bound value"
    );
    assert_eq!(
        (word_at(outcome, 4), word_at(outcome, 5)),
        (kept.word, kept.kind),
        "captured pair"
    );
    assert_eq!(word_at(outcome, 6), RAW, "raw word");
}

/// Writes the second root, then the first, as the clause's two arguments.
extern "C" fn swap_projector(roots: *const Stored, out: *mut Stored) -> u32 {
    unsafe {
        *out = *roots.add(1);
        *out.add(1) = *roots;
    }
    1
}

/// A clause with a projector hands the receiver's heap and the roots to it,
/// and the outcome closure holds what it wrote, not the roots.
#[test]
fn an_outcome_closure_holds_the_arguments_the_projector_reads_out_of_the_roots() {
    let mut process = fresh_process();
    let projecting = ReceiveClause {
        code: 0xcafe,
        projector: Some(swap_projector),
        root_count: 2,
        argument_count: 2,
    };
    let site = leaked_site(pinned_eq_matcher, None, 0, 0, &[projecting]);
    let park = record(site, frame_of(&mut process.region, &[], &[], &[]));

    let outcome = park.outcome_closure(&mut process, 0, &[int_stored(1), int_stored(2)]);

    assert_eq!(word_at(outcome, 1), 2, "first argument");
    assert_eq!(word_at(outcome, 3), 1, "second argument");
}

#[test]
fn an_after_closure_is_the_after_bodys_code_over_the_captures() {
    let mut process = fresh_process();
    let site = leaked_site(
        pinned_eq_matcher,
        Some(0xaf7e),
        1,
        pinned_offset(1, 0),
        &[clause(0x10, 1)],
    );
    let frame = frame_of(&mut process.region, &[AnyValueRef::atom(7)], &[int_stored(42)], &[]);
    let park = record(site, frame);
    assert!(park.has_after());

    let after = park.after_closure(&mut process.region);

    assert_eq!(code_of(after), 0xaf7e);
    let shape = shape_of(after);
    assert_eq!((shape.refs, shape.pairs, shape.words), (2, 0, 2));
    assert_eq!(atom_at(after, 1), 7, "capture");
}

#[test]
fn a_site_without_an_after_body_says_so() {
    let mut process = fresh_process();
    let site = leaked_site(pinned_eq_matcher, None, 0, 0, &[clause(0x10, 1)]);
    assert!(!record(site, frame_of(&mut process.region, &[], &[], &[])).has_after());
}

/// A park record is the site, the frame and the after-timer's two fields, so
/// the delivery state holds it in place and parking allocates nothing for it.
#[test]
fn a_park_record_is_six_words() {
    assert_eq!(size_of::<ParkRecord>(), 6 * size_of::<usize>());
}

/// A parked frame that opens a chunk of its own, resumed by a clause whose
/// arguments make the outcome too large for that chunk: the outcome is built
/// from the parked frame's words, so the push that makes room for it must not
/// give that chunk back before they are copied.
#[test]
fn an_outcome_too_large_for_the_parked_frames_chunk_is_copied_from_a_live_frame() {
    const RAW: u64 = 0x5eed_5eed_5eed_5eed;
    let mut process = fresh_process();
    let below = frame_of(&mut process.region, &[], &[], &[RAW; 20]);
    let frame = frame_of(&mut process.region, &[AnyValueRef::atom(7)], &[], &[RAW; 50]);
    let at = frame.closure_addr().expect("frame addr") as usize;
    assert_ne!(
        below.closure_addr().expect("frame addr") as usize / REGION_CHUNK_BYTES,
        at / REGION_CHUNK_BYTES,
        "the parked frame opens a chunk of its own"
    );
    assert_eq!(at % REGION_CHUNK_BYTES, HEADER_BYTES, "at that chunk's start");
    let arguments: Vec<Stored> = (0..8).map(int_stored).collect();
    let site = leaked_site(
        pinned_eq_matcher,
        None,
        0,
        pinned_offset(1, 0),
        &[clause(0xbeef, arguments.len() as u32)],
    );

    let outcome = record(site, frame).outcome_closure(&mut process, 0, &arguments);

    let shape = shape_of(outcome);
    assert!(
        shape.size() > REGION_CHUNK_BYTES - HEADER_BYTES,
        "the outcome does not fit the parked frame's chunk"
    );
    assert_eq!(code_of(outcome), 0xbeef);
    assert_eq!(atom_at(outcome, 1), 7, "captured ref");
    for raw in shape.raw_start()..shape.words {
        assert_eq!(word_at(outcome, raw), RAW, "raw word {raw}");
    }
}
