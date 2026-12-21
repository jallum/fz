use super::*;
use crate::any_value::{ContinuationShape, continuation_word_slot};
use crate::heap::arena::range;

/// A frame of `words` slot words, all raw, written at `at`.
unsafe fn write_frame(at: *mut u8, words: usize) -> usize {
    let shape = ContinuationShape {
        words,
        refs: 0,
        pairs: 0,
    };
    unsafe { (at as *mut u64).write(shape.header_word(0)) };
    for word in 0..words {
        unsafe { continuation_word_slot(at, word).write(word as u64) };
    }
    shape.size()
}

/// Push a frame of `words` slot words and write it.
fn push_frame(region: &mut Region, words: usize) -> *mut u8 {
    let size = ContinuationShape {
        words,
        refs: 0,
        pairs: 0,
    }
    .size();
    let at = region.push(size);
    unsafe { write_frame(at, words) };
    at
}

/// The live frames, oldest first. This walks as a major collection does, so it
/// marks every frame walked.
fn frames(region: &Region) -> Vec<*mut u8> {
    let mut newest_chunk_first = Vec::new();
    unsafe { region.walk_frames(Generation::Major, |frame| newest_chunk_first.push(frame)) };
    let mut chunks: Vec<Vec<*mut u8>> = Vec::new();
    for frame in newest_chunk_first {
        let chunk = region.chunk_of(frame as u64);
        match chunks.last_mut() {
            Some(group) if region.chunk_of(group[0] as u64) == chunk => group.push(frame),
            _ => chunks.push(vec![frame]),
        }
    }
    chunks.into_iter().rev().flatten().collect()
}

/// Frames of two slot words: 32 bytes, so a chunk holds this many.
const SMALL_FRAMES_PER_CHUNK: usize = (REGION_CHUNK_BYTES - HEADER_BYTES) / 32;

/// A minor walk of `region`, counting the frames it hands over.
fn minor_walk(region: &Region) -> FrameWalk {
    unsafe { region.walk_frames(Generation::Minor, |_| ()) }
}

/// A major walk of `region`, counting the frames it hands over.
fn major_walk(region: &Region) -> FrameWalk {
    unsafe { region.walk_frames(Generation::Major, |_| ()) }
}

/// Intent: a process that never pends a call takes no memory for frames.
#[test]
fn a_new_region_owns_no_chunk_until_its_first_push() {
    let mut region = Region::new();
    assert_eq!(region.top(), REGION_EMPTY_TOP);
    assert_eq!(region.chunk_count(), 0);
    assert_eq!(region.live_bytes(), 0);
    assert!(frames(&region).is_empty());

    let first = push_frame(&mut region, 2);
    assert_eq!(region.chunk_count(), 1, "the first push takes the first chunk");
    assert_eq!(
        first as usize % REGION_CHUNK_BYTES,
        HEADER_BYTES,
        "the first frame follows its chunk's header"
    );
    assert!(region.contains(first as u64));
}

/// Intent: the room test is one XOR of `top` and the new top, so the sentinel
/// must fail it for every frame size.
#[test]
fn the_empty_top_fails_the_room_test_for_every_frame_size() {
    for size in (16..=8192 * 8 + 16).step_by(16) {
        assert!(!push_fits(REGION_EMPTY_TOP, size), "{size}");
    }
}

#[test]
fn a_frame_fits_while_it_ends_in_its_tops_window_and_not_at_the_next_windows_start() {
    let base = 7 * REGION_CHUNK_BYTES as u64;
    let last = base + REGION_CHUNK_BYTES as u64 - 16;
    assert!(push_fits(base, 32));
    assert!(
        push_fits(last - 32, 32),
        "a frame may end 16 bytes short of the window's end"
    );
    assert!(
        !push_fits(last - 16, 32),
        "a frame that ends on the next window's first byte does not fit"
    );
    assert!(!push_fits(last, 16));
}

/// Intent: a pop that lands in an earlier chunk is one store, and crossing the
/// boundary again reuses the chunk that is already there.
#[test]
fn a_pop_across_a_chunk_boundary_is_one_store_and_the_next_crossing_allocates_nothing() {
    let mut region = Region::new();
    let mut pushed = Vec::new();
    while region.chunk_count() < 2 {
        pushed.push(push_frame(&mut region, 6)); // 64-byte frames
    }
    let crossing = pushed.last().copied().unwrap();
    assert_eq!(
        crossing as usize % REGION_CHUNK_BYTES,
        HEADER_BYTES,
        "the frame that crossed starts the second chunk"
    );

    region.release(pushed[3]);
    assert_eq!(region.top(), pushed[3] as u64, "the pop is the store of top");
    assert_eq!(region.chunk_count(), 2, "the second chunk stays linked");
    assert_eq!(
        frames(&region),
        pushed[..3].to_vec(),
        "only the frames before the released one are live"
    );

    for expected in &pushed[3..] {
        assert_eq!(
            push_frame(&mut region, 6),
            *expected,
            "the same frames fill the same chunks"
        );
    }
    assert_eq!(region.chunk_count(), 2, "crossing again allocated no chunk");
}

/// Intent: a frame larger than a window is placed whole, and what follows it
/// and what is released before it behave as for any frame.
#[test]
fn a_frame_larger_than_a_chunk_has_a_chunk_of_its_own() {
    let mut region = Region::new();
    let small = push_frame(&mut region, 2);
    let largest_words = 8191;
    let big = push_frame(&mut region, largest_words);
    let big_size = ContinuationShape {
        words: largest_words,
        refs: 0,
        pairs: 0,
    }
    .size();
    assert!(big_size > REGION_CHUNK_BYTES);
    assert_eq!(
        big as usize % REGION_CHUNK_BYTES,
        HEADER_BYTES,
        "it starts its own chunk"
    );
    assert_eq!(region.chunk_count(), 2);
    assert!(
        region.contains(big as u64 + big_size as u64 - 1),
        "the chunk holds the whole frame"
    );
    assert_eq!(
        region.top() % 16,
        8,
        "the top of a frame that spans windows stands in the chunk's last word, where the chunk names itself"
    );
    assert!(region.top() >= big as u64 + big_size as u64 && region.contains(region.top()));

    let after = push_frame(&mut region, 2);
    assert!(region.contains(after as u64));
    assert_eq!(frames(&region), vec![small, big, after]);

    region.release(big);
    assert_eq!(frames(&region), vec![small]);
    let again = push_frame(&mut region, largest_words);
    assert_eq!(again, big, "the chunk made for it is kept for the next one");
    assert_eq!(
        region.chunk_count(),
        3,
        "the frame above it took the chunk after it, which is kept as well"
    );
}

/// Intent: a short next chunk is replaced when a frame too big for it comes
/// next, and no frame is lost.
#[test]
fn a_regular_chunk_that_is_too_short_for_a_large_frame_is_replaced() {
    let mut region = Region::new();
    let mut regular = Vec::new();
    while region.chunk_count() < 2 {
        regular.push(push_frame(&mut region, 6));
    }
    let boundary = regular.len() - 1;
    region.release(regular[boundary - 1]);
    let kept = frames(&region).len();
    // Fill the rest of the first chunk with a frame that does not fit, so the
    // next chunk is asked for a large frame.
    let big = push_frame(&mut region, 1000);
    assert_eq!(region.chunk_count(), 2, "the short chunk was replaced, not added to");
    assert_eq!(frames(&region).len(), kept + 1);
    assert!(region.contains(big as u64 + 8016 - 1));
}

#[test]
fn only_the_frames_below_top_are_walked_and_each_chunk_ends_where_its_pushes_moved_on() {
    let mut region = Region::new();
    let mut pushed = Vec::new();
    for _ in 0..200 {
        pushed.push(push_frame(&mut region, 6));
    }
    assert!(region.chunk_count() >= 3);
    assert_eq!(frames(&region), pushed);

    region.release(pushed[150]);
    assert_eq!(frames(&region), pushed[..150].to_vec());
    assert_eq!(
        region.live_bytes(),
        150 * 64,
        "the tail a chunk leaves unused is not live"
    );
}

#[test]
fn trim_keeps_the_chunk_after_the_current_one_and_returns_the_rest() {
    let mut region = Region::new();
    let mut pushed = Vec::new();
    while region.chunk_count() < 6 {
        pushed.push(push_frame(&mut region, 6));
    }
    region.release(pushed[0]);
    region.trim();
    assert_eq!(region.chunk_count(), 2, "the current chunk and the one after it");
    assert_eq!(region.peak_chunks(), 6, "the peak is what it was");
    assert_eq!(region.peak_bytes(), 6 * REGION_CHUNK_BYTES);

    let again = push_frame(&mut region, 6);
    assert_eq!(again, pushed[0]);
    region.free_all();
    assert_eq!(region.chunk_count(), 0);
    assert_eq!(region.top(), REGION_EMPTY_TOP);
}

/// Intent: a debug build refuses to release a frame above `top`; the check is
/// a debug assertion, so a release build has nothing to refuse.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "is not a live frame of this region")]
fn releasing_above_top_is_refused() {
    let mut region = Region::new();
    let low = push_frame(&mut region, 2);
    let high = push_frame(&mut region, 2);
    region.release(low);
    region.release(high);
}

/// Intent: a debug build refuses to release a pointer in no chunk; the check
/// is a debug assertion, so a release build has nothing to refuse.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "is not a live frame of this region")]
fn releasing_a_pointer_that_is_in_no_chunk_is_refused() {
    let mut region = Region::new();
    push_frame(&mut region, 2);
    let stray = Box::new([0u64; 4]);
    region.release(stray.as_ptr() as *mut u8);
}

/// Intent: with poison on, the released frame and everything above it fail
/// loudly if used.
#[test]
fn release_poisoning_fills_the_released_frame_and_everything_above_it() {
    let mut region = Region::new();
    let kept = push_frame(&mut region, 2);
    let released = push_frame(&mut region, 2);
    let above = push_frame(&mut region, 3);
    region.release_poisoning(released);
    let word = |at: *mut u8, index: usize| unsafe { (at as *const u64).add(index).read() };
    for index in 0..4 {
        assert_eq!(word(released, index), DEAD_FRAME_WORD, "released word {index}");
        assert_eq!(word(above, index), DEAD_FRAME_WORD, "dropped word {index}");
    }
    assert_ne!(word(kept, 0), DEAD_FRAME_WORD, "the frame below is untouched");
    assert_eq!(frames(&region), vec![kept]);
}

#[test]
fn release_poisoning_reaches_across_chunks() {
    let mut region = Region::new();
    let mut pushed = Vec::new();
    while region.chunk_count() < 3 {
        pushed.push(push_frame(&mut region, 6));
    }
    let first_of_second = pushed
        .iter()
        .copied()
        .find(|f| (*f as usize % REGION_CHUNK_BYTES) == HEADER_BYTES && *f != pushed[0])
        .unwrap();
    region.release_poisoning(pushed[2]);
    let word = |at: *mut u8| unsafe { (at as *const u64).read() };
    assert_eq!(
        word(first_of_second),
        DEAD_FRAME_WORD,
        "a later chunk's frames are poisoned too"
    );
    assert_ne!(word(pushed[1]), DEAD_FRAME_WORD);
}

/// Intent: a debug build can tell a pointer into any region's chunk from a
/// stray, by the table mark the chunk's span carries.
#[cfg(debug_assertions)]
#[test]
fn a_pointer_into_a_chunk_is_in_some_region_and_a_stray_is_not() {
    let mut region = Region::new();
    let frame = push_frame(&mut region, 2);
    assert!(in_some_region(frame));
    assert!(in_some_region(unsafe {
        frame.add(REGION_CHUNK_BYTES - HEADER_BYTES - 1)
    }));
    let stray = Box::new(0u64);
    assert!(!in_some_region(&*stray as *const u64 as *const u8));
}

/// Intent: the first word of a frame is a frame start, and neither a chunk's
/// header nor the address one past a frame's window, which may be a heap
/// block's first byte, is.
#[cfg(debug_assertions)]
#[test]
fn only_the_first_word_of_a_frame_is_a_frame_start() {
    let mut region = Region::new();
    let frame = push_frame(&mut region, 6);
    let base = frame as usize & !(REGION_CHUNK_BYTES - 1);
    assert!(is_frame_start(frame));
    assert!(!is_frame_start(base as *const u8), "the header is not a frame");
    assert!(
        !is_frame_start((base + REGION_CHUNK_BYTES) as *const u8),
        "one past the chunk is the next window's first byte"
    );
}

/// Intent: a chunk that rests in the pool keeps the mark it was made with, so
/// the table needs no write when a region takes it again.
#[test]
fn a_chunk_a_region_returns_keeps_its_region_mark() {
    let mut region = Region::new();
    let frame = push_frame(&mut region, 2);
    let base = (frame as usize & !(REGION_CHUNK_BYTES - 1)) as *const u8;
    region.free_all();
    assert!(range().in_region_chunk(base));
}

/// Intent: chunks come from the heap's block pool, so a first frame and every
/// chunk after it ask the system allocator for no aligned memory.
#[test]
fn a_first_frame_and_each_further_chunk_ask_the_system_for_no_aligned_memory() {
    let mut region = Region::new();
    let (_, allocations) = crate::alloc_probe::over_aligned_allocations_during(|| push_frame(&mut region, 2));
    assert_eq!(allocations, 0);

    let (_, allocations) = crate::alloc_probe::over_aligned_allocations_during(|| {
        while region.chunk_count() < 3 {
            push_frame(&mut region, 6);
        }
    });
    assert_eq!(allocations, 0, "each further chunk is a block of the pool");
}

/// Intent: once the pool is warm, a region that crosses many chunk boundaries
/// and pops back calls the system allocator not at all.
#[test]
fn a_region_crossing_many_chunks_and_popping_back_makes_no_system_allocation() {
    const CHUNKS: usize = 64;
    let mut warm = Region::new();
    while warm.chunk_count() < CHUNKS {
        push_frame(&mut warm, 6);
    }
    warm.free_all();

    let mut region = Region::new();
    let ((), allocations) = crate::alloc_probe::allocations_during(|| {
        let mut first: *mut u8 = std::ptr::null_mut();
        while region.chunk_count() < CHUNKS {
            let frame = push_frame(&mut region, 6);
            if first.is_null() {
                first = frame;
            }
        }
        region.release(first);
        while region.chunk_count() < CHUNKS {
            push_frame(&mut region, 6);
        }
        region.free_all();
    });
    assert_eq!(allocations, 0);
}

/// Intent: every chunk of a region is a block of the pool: aligned to its
/// window, inside the heap range and a region chunk by the table, and never young.
#[test]
fn every_chunk_of_a_region_is_aligned_in_the_range_and_a_region_chunk_by_the_table() {
    let mut region = Region::new();
    let mut pushed = Vec::new();
    while region.chunk_count() < 80 {
        pushed.push(push_frame(&mut region, 6));
    }
    for frame in pushed {
        let base = frame as usize & !(REGION_CHUNK_BYTES - 1);
        for at in [base, base + REGION_CHUNK_BYTES - 1] {
            assert!(range().in_region_chunk(at as *const u8), "{at:#x} is a region chunk");
            assert!(!range().is_young(at as *const u8), "a chunk never reads young");
        }
    }
}

/// Intent: a frame too large for a window has a chunk of whole windows that is
/// aligned and marked while it is held, and unmarked once the region returns
/// it, because its span goes back to the span list.
#[test]
fn an_oversize_chunk_is_aligned_and_marked_and_its_mark_is_cleared_when_it_is_released() {
    let mut region = Region::new();
    let big = push_frame(&mut region, 8191);
    let base = big as usize - HEADER_BYTES;
    assert_eq!(base % REGION_CHUNK_BYTES, 0);
    let chunk = region.chunk_of(big as u64).expect("the frame's chunk");
    let len = chunk.len();
    assert_eq!(len, 66_048, "the widest frame's chunk is 129 windows");
    for at in [base, base + len / 2, base + len - 1] {
        assert!(range().in_region_chunk(at as *const u8));
    }
    region.free_all();
    for at in [base, base + len / 2, base + len - 1] {
        assert!(!range().in_region_chunk(at as *const u8), "{at:#x} is released");
    }
}

/// Intent: a process keeps only `top` in its shell; the chunk it is in is
/// `top` with its low bits cleared.
#[test]
fn a_region_is_one_word_of_the_process() {
    assert_eq!(std::mem::size_of::<Region>(), 8);
}

/// Intent: the frame of an oversize chunk can be released, retained through
/// and collected from like any other, though `top` after it is not in the
/// window of the chunk's header.
#[test]
fn an_oversize_frame_is_released_retained_and_walked_like_any_frame() {
    let mut region = Region::new();
    let small = push_frame(&mut region, 2);
    let big = push_frame(&mut region, 8191);
    let above = push_frame(&mut region, 2);
    assert_eq!(frames(&region), vec![small, big, above]);

    // SAFETY: `big` is a live frame of the region.
    unsafe { region.retain_through(big) };
    assert_eq!(frames(&region), vec![small, big]);
    assert!(
        region.is_newest(
            big,
            ContinuationShape {
                words: 8191,
                refs: 0,
                pairs: 0
            }
            .size()
        )
    );
    let next = push_frame(&mut region, 2);
    assert_eq!(frames(&region), vec![small, big, next]);

    region.release(big);
    assert_eq!(frames(&region), vec![small]);
    let again = push_frame(&mut region, 8191);
    assert_eq!(again, big);
    region.release(small);
    assert_eq!(region.live_bytes(), 0);
}

/// Intent: a retired region's first chunk serves the next life with no
/// allocation, and the peaks start over.
#[test]
fn a_retired_region_serves_its_next_life_from_its_first_chunk() {
    let mut warm = Region::new();
    push_frame(&mut warm, 2);
    let mut region = Region::new();
    while region.chunk_count() < 4 {
        push_frame(&mut region, 6);
    }
    region.retire();
    assert_eq!(region.chunk_count(), 1);
    assert_eq!(region.peak_chunks(), 1);
    assert_eq!(region.live_bytes(), 0);
    let (_, allocations) = crate::alloc_probe::allocations_during(|| push_frame(&mut region, 2));
    assert_eq!(allocations, 0);
}

/// Intent: the memory figures count the chunks a region holds, so a deep
/// recursion shows its depth in `in_use_bytes` and `peak_in_use_bytes`.
#[test]
fn the_chunks_a_region_holds_are_in_use_bytes_and_its_peak() {
    use crate::heap::pool_footprint;
    let before = pool_footprint();
    let mut region = Region::new();
    let mut pushed = Vec::new();
    while region.chunk_count() < 5 {
        pushed.push(push_frame(&mut region, 6));
    }
    let held = region.held_bytes();
    assert_eq!(held, 5 * REGION_CHUNK_BYTES);
    let during = pool_footprint();
    assert_eq!(during.in_use_bytes, before.in_use_bytes + held);
    assert!(during.peak_in_use_bytes >= before.in_use_bytes + held);

    region.release(pushed[0]);
    region.trim();
    assert_eq!(
        pool_footprint().in_use_bytes,
        before.in_use_bytes + 2 * REGION_CHUNK_BYTES,
        "a trimmed chunk is no longer held"
    );
    region.free_all();
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes);
    assert!(
        after.peak_in_use_bytes >= before.in_use_bytes + held,
        "the peak keeps what it reached"
    );
}

/// Intent: a chunk's header holds what the cold path needs and no more: the
/// two links, the chunk's length, where its frames end and the region's ledger.
/// Every byte of it is a byte a small chunk does not give to frames.
#[test]
fn a_chunk_header_is_forty_eight_bytes() {
    assert_eq!(HEADER_BYTES, 48);
}

/// Intent: a walk marks each frame it hands over, so the next minor walk hands
/// over only the frames pushed since, however many frames lie beneath them.
#[test]
fn a_minor_walk_hands_over_only_the_frames_pushed_since_the_last_walk() {
    let mut region = Region::new();
    for _ in 0..1000 {
        push_frame(&mut region, 2);
    }
    assert_eq!(minor_walk(&region).walked, 1000, "nothing is walked yet");

    let fresh: Vec<_> = (0..5).map(|_| push_frame(&mut region, 2)).collect();
    let mut handed = Vec::new();
    let walk = unsafe { region.walk_frames(Generation::Minor, |frame| handed.push(frame)) };

    assert_eq!(handed, fresh, "exactly the new frames, oldest first");
    assert_eq!(walk.walked, 5);
    assert_eq!(minor_walk(&region).walked, 0, "and they are walked now");
}

/// Intent: the walked frames are the region's oldest, so a minor walk reads
/// the chunks from the newest and stops after the first one that held a walked
/// frame: the frames it reads without walking are one chunk's, not the region's.
#[test]
fn a_minor_walk_stops_after_the_first_chunk_that_held_a_walked_frame() {
    let mut region = Region::new();
    for _ in 0..5 * SMALL_FRAMES_PER_CHUNK {
        push_frame(&mut region, 2);
    }
    assert_eq!(region.chunk_count(), 5, "five chunks, each full");
    assert_eq!(major_walk(&region).walked, 5 * SMALL_FRAMES_PER_CHUNK as u64);

    push_frame(&mut region, 2);
    assert_eq!(region.chunk_count(), 6, "the new frame starts a chunk");

    assert_eq!(
        minor_walk(&region),
        FrameWalk {
            walked: 1,
            passed_over: SMALL_FRAMES_PER_CHUNK as u64
        },
        "the new chunk is walked, the chunk beneath it is read and passed over, and no chunk beyond is read"
    );
}

/// Intent: a major collection moves every object it reaches, so it walks every
/// frame whether or not an earlier walk marked it.
#[test]
fn a_major_walk_hands_over_every_frame_including_the_walked_ones() {
    let mut region = Region::new();
    let all: Vec<_> = (0..40).map(|_| push_frame(&mut region, 2)).collect();
    assert_eq!(minor_walk(&region).walked, 40);

    let mut handed = Vec::new();
    let walk = unsafe { region.walk_frames(Generation::Major, |frame| handed.push(frame)) };

    assert_eq!(
        walk,
        FrameWalk {
            walked: 40,
            passed_over: 0
        }
    );
    handed.sort();
    let mut expected = all;
    expected.sort();
    assert_eq!(handed, expected);
}

/// Intent: a frame pushed where a walked frame was is not walked, however the
/// two differ in size: a push writes the whole header word.
#[test]
fn a_frame_pushed_where_a_walked_frame_was_is_unwalked() {
    let mut region = Region::new();
    let beneath = push_frame(&mut region, 2);
    let walked = push_frame(&mut region, 2);
    assert_eq!(minor_walk(&region).walked, 2);

    region.release(walked);
    let bigger = push_frame(&mut region, 4);
    assert_eq!(bigger, walked, "the push reuses the address");
    let mut handed = Vec::new();
    unsafe { region.walk_frames(Generation::Minor, |frame| handed.push(frame)) };
    assert_eq!(handed, vec![bigger]);

    region.release(bigger);
    let smaller = push_frame(&mut region, 0);
    let after = push_frame(&mut region, 2);
    let mut handed = Vec::new();
    unsafe { region.walk_frames(Generation::Minor, |frame| handed.push(frame)) };
    assert_eq!(
        handed,
        vec![smaller, after],
        "a smaller frame and the one after it are both new"
    );
    assert!(region.contains(beneath as u64), "the frame beneath is still held");
}

/// Intent: the walked mark is invisible to every reader of a frame's layout:
/// size, shape and halt kind read the same before and after a walk.
#[test]
fn a_walked_frame_reads_as_it_did_before() {
    use crate::any_value::{closure_flags, closure_flags_halt_kind};
    let mut region = Region::new();
    let shape = ContinuationShape {
        words: 5,
        refs: 2,
        pairs: 1,
    };
    let frame = region.push(shape.size());
    let header = shape.header_word(3);
    unsafe { (frame as *mut u64).write(header) };
    let read = |frame: *mut u8| unsafe {
        (
            closure_size(frame),
            ContinuationShape::of(frame),
            closure_flags_halt_kind(closure_flags(frame)),
            crate::any_value::closure_is_continuation(frame),
        )
    };
    let before = read(frame);

    assert_eq!(minor_walk(&region).walked, 1);

    assert_eq!(read(frame), before);
    let after = unsafe { (frame as *const u64).read() };
    assert_eq!(after & !WALKED, header, "the mark is the only bit that changed");
    assert_ne!(after & WALKED, 0);
}

/// Intent: a region whose frames all lie in the chunk a process's shell
/// embeds is walked and marked like any other.
#[test]
fn frames_in_an_embedded_chunk_are_walked_once() {
    let layout = std::alloc::Layout::from_size_align(REGION_CHUNK_BYTES, REGION_CHUNK_BYTES).unwrap();
    let base = unsafe { std::alloc::alloc(layout) };
    let mut region = unsafe { Region::on_embedded_chunk(base) };
    for _ in 0..7 {
        push_frame(&mut region, 2);
    }
    assert_eq!(region.chunk_count(), 1);

    assert_eq!(
        minor_walk(&region),
        FrameWalk {
            walked: 7,
            passed_over: 0
        }
    );
    assert_eq!(
        minor_walk(&region),
        FrameWalk {
            walked: 0,
            passed_over: 7
        }
    );

    region.free_all();
    unsafe { std::alloc::dealloc(base, layout) };
}

/// Intent: an oversize frame has a chunk of its own; walking before and after
/// it, with small frames on either side, hands over each frame once.
#[test]
fn an_oversize_frame_is_walked_once_and_the_frames_around_it_when_they_are_new() {
    let mut region = Region::new();
    push_frame(&mut region, 2);
    let big = push_frame(&mut region, 8191);
    push_frame(&mut region, 2);
    assert_eq!(minor_walk(&region).walked, 3);

    let newer = push_frame(&mut region, 2);
    let mut handed = Vec::new();
    unsafe { region.walk_frames(Generation::Minor, |frame| handed.push(frame)) };
    assert_eq!(handed, vec![newer]);

    region.release(big);
    let again = push_frame(&mut region, 8191);
    let mut handed = Vec::new();
    unsafe { region.walk_frames(Generation::Minor, |frame| handed.push(frame)) };
    assert_eq!(
        handed,
        vec![again],
        "the frame pushed over the walked oversize one is new"
    );
}

/// Intent: a frame too large for the embedded first chunk, pushed once every
/// frame has been released back to that chunk's start, is the only live frame.
/// The frames the chunk held before its frames first moved on to a second
/// chunk are dead and are neither walked nor counted.
#[test]
fn a_large_frame_pushed_onto_an_emptied_embedded_chunk_is_the_only_live_frame() {
    let layout = std::alloc::Layout::from_size_align(REGION_CHUNK_BYTES, REGION_CHUNK_BYTES).unwrap();
    let base = unsafe { std::alloc::alloc(layout) };
    let mut region = unsafe { Region::on_embedded_chunk(base) };
    let first = push_frame(&mut region, 2);
    while region.chunk_count() < 2 {
        push_frame(&mut region, 2);
    }
    region.release(first);
    assert_eq!(region.live_bytes(), 0, "every frame is released");

    let large = push_frame(&mut region, 100);
    let size = unsafe { closure_size(large) };
    assert!(
        size > REGION_CHUNK_BYTES - HEADER_BYTES,
        "the frame does not fit the embedded chunk"
    );

    assert_eq!(frames(&region), vec![large], "only the large frame is walked");
    assert_eq!(region.live_bytes(), size, "only the large frame's bytes are live");

    region.free_all();
    unsafe { std::alloc::dealloc(base, layout) };
}

/// Intent: a push never gives back the chunk `top` is in, so a frame released
/// just before a push is still whole when the push returns, even when it opened
/// its chunk and the new frame is too large for that chunk. A receive outcome
/// is copied out of the parked frame it replaces after exactly such a push.
#[test]
fn a_frame_released_at_its_chunks_start_is_whole_after_a_push_too_large_for_that_chunk() {
    let mut region = Region::new();
    push_frame(&mut region, 2);
    let mut opener = push_frame(&mut region, 2);
    while opener as usize % REGION_CHUNK_BYTES != HEADER_BYTES || region.chunk_count() < 2 {
        opener = push_frame(&mut region, 2);
    }
    region.release(opener);

    let large = push_frame(&mut region, 100);

    assert_ne!(large, opener, "the large frame does not fit the released frame's chunk");
    for word in 0..2 {
        assert_eq!(
            unsafe { continuation_word_slot(opener, word).read() },
            word as u64,
            "word {word} of the released frame"
        );
    }
    region.free_all();
}

/// A small deterministic generator, so a sequence of region steps is the same on every run.
struct Steps(u64);

impl Steps {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

/// Intent: whatever pushes, releases, raises and trims a region has been
/// through, `live_bytes` is the sum of its live frames' sizes and a walk hands
/// over exactly those frames. The steps cross chunks in both directions,
/// empty the region back to its embedded chunk's start, and push frames
/// too large for a chunk.
#[test]
fn live_bytes_is_the_sum_of_the_live_frames_through_every_step() {
    check_live_bytes_through_steps(1);
}

/// Intent: a count of the bytes below a chunk, made by one read of
/// `live_bytes`, still holds at a much later read, however many chunks the
/// steps between the two entered, left and came back into.
#[test]
fn live_bytes_read_seldom_is_the_sum_of_the_live_frames() {
    check_live_bytes_through_steps(400);
}

/// Run seeded region steps, comparing the region with a model of its live
/// frames at about one step in `read_one_in`.
fn check_live_bytes_through_steps(read_one_in: usize) {
    let layout = std::alloc::Layout::from_size_align(REGION_CHUNK_BYTES, REGION_CHUNK_BYTES).unwrap();
    let base = unsafe { std::alloc::alloc(layout) };
    let mut region = unsafe { Region::on_embedded_chunk(base) };
    let mut live: Vec<*mut u8> = Vec::new();
    let mut steps = Steps(0x9e37_79b9_7f4a_7c15);
    for _ in 0..20_000 {
        match steps.below(20) {
            0..=10 => live.push(push_frame(&mut region, 2)),
            11 => live.push(push_frame(&mut region, 100)),
            12 if !live.is_empty() => {
                region.release(live[0]);
                live.clear();
            }
            13..=16 if !live.is_empty() => {
                let keep = steps.below(live.len());
                region.release(live[keep]);
                live.truncate(keep);
            }
            17 if !live.is_empty() => {
                let through = steps.below(live.len());
                unsafe { region.retain_through(live[through]) };
                live.truncate(through + 1);
            }
            18 => region.trim(),
            _ => {}
        }
        if read_one_in > 1 && steps.below(read_one_in) != 0 {
            continue;
        }
        let model: usize = live.iter().map(|&frame| unsafe { closure_size(frame) }).sum();
        assert_eq!(region.live_bytes(), model, "live bytes are the live frames' bytes");
        assert_eq!(frames(&region), live, "the walk hands over the live frames");
    }
    region.free_all();
    unsafe { std::alloc::dealloc(base, layout) };
}
