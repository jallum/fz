use super::*;
use crate::heap::arena::{GRANULE, range, young_mark_bytes};

fn start() -> Footprint {
    pool_drain_for_test();
    pool_footprint()
}

#[test]
fn a_block_handed_out_adds_its_capacity_to_the_bytes_in_use() {
    let before = start();
    let p = pool_alloc(SIZE_TABLE[2], Age::Young);
    assert_eq!(pool_footprint().in_use_bytes, before.in_use_bytes + SIZE_TABLE[2]);
    pool_free(p, SIZE_TABLE[2]);
    pool_drain_for_test();
}

#[test]
fn freeing_a_pooled_block_moves_its_bytes_from_in_use_to_idle() {
    let before = start();
    let p = pool_alloc(SIZE_TABLE[2], Age::Young);
    pool_free(p, SIZE_TABLE[2]);
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes);
    assert_eq!(after.idle_bytes, before.idle_bytes + SIZE_TABLE[2]);
    pool_drain_for_test();
}

#[test]
fn taking_a_recycled_block_moves_its_bytes_from_idle_back_to_in_use() {
    let before = start();
    let p = pool_alloc(SIZE_TABLE[2], Age::Young);
    pool_free(p, SIZE_TABLE[2]);
    let p = pool_alloc(SIZE_TABLE[2], Age::Young);
    let held = pool_footprint();
    assert_eq!(held.idle_bytes, before.idle_bytes);
    assert_eq!(held.in_use_bytes, before.in_use_bytes + SIZE_TABLE[2]);
    pool_free(p, SIZE_TABLE[2]);
    pool_drain_for_test();
}

#[test]
fn a_block_above_the_table_counts_while_held_and_leaves_no_idle_bytes_when_freed() {
    let before = start();
    let above_table = round_up_16(SIZE_TABLE[SIZE_TABLE.len() - 1] + 1);
    let big = pool_alloc(above_table, Age::Young);
    assert_eq!(
        pool_footprint().in_use_bytes,
        before.in_use_bytes + above_table,
        "a block off the table is in use like any other"
    );
    pool_free(big, above_table);
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes);
    assert_eq!(after.idle_bytes, before.idle_bytes, "the system allocator took it back");
}

#[test]
fn a_small_block_is_pooled_at_its_exact_size() {
    let before = start();
    let p = pool_alloc(64, Age::Young);
    assert_eq!(pool_footprint().in_use_bytes, before.in_use_bytes + 64);
    pool_free(p, 64);
    let idle = pool_footprint();
    assert_eq!(idle.in_use_bytes, before.in_use_bytes);
    assert_eq!(
        idle.idle_bytes,
        before.idle_bytes + 64,
        "the freed block rests in the pool"
    );
    let again = pool_alloc(64, Age::Young);
    assert_eq!(again, p, "the same size reuses the freed block");
    assert_eq!(pool_footprint().idle_bytes, before.idle_bytes);
    let other = pool_alloc(80, Age::Young);
    assert_ne!(other, p, "a different size is a different class");
    pool_free(again, 64);
    pool_free(other, 80);
    pool_drain_for_test();
}

#[test]
fn every_pooled_capacity_has_its_own_class_and_names_its_capacity_back() {
    let capacities: Vec<usize> = (16..SIZE_TABLE[0]).step_by(16).chain(SIZE_TABLE).collect();
    for (expected, capacity) in capacities.iter().enumerate() {
        let class = pooled_class(*capacity).expect("pooled");
        assert_eq!(class, expected);
        assert_eq!(class_capacity(class), *capacity);
    }
    assert_eq!(
        capacities.len(),
        REGION_CLASS,
        "the class after them is the region chunks', which no capacity names"
    );
    assert_eq!(pooled_class(SIZE_TABLE[0] + 16), None, "between table entries");
}

#[test]
fn the_peak_records_the_highest_in_use_between_two_readings() {
    let before = start();
    let a = pool_alloc(SIZE_TABLE[3], Age::Young);
    let b = pool_alloc(SIZE_TABLE[3], Age::Young);
    pool_free(a, SIZE_TABLE[3]);
    pool_free(b, SIZE_TABLE[3]);
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes);
    assert!(
        after.peak_in_use_bytes >= before.in_use_bytes + 2 * SIZE_TABLE[3],
        "the two blocks were in use together even though neither is now"
    );
    pool_drain_for_test();
}

#[test]
fn a_binary_buffers_bytes_are_in_use_until_it_is_freed() {
    let before = start();
    binary_buffer_allocated(100);
    let held = pool_footprint();
    assert_eq!(held.in_use_bytes, before.in_use_bytes + 100);
    assert!(held.peak_in_use_bytes >= held.in_use_bytes);
    binary_buffer_freed(100);
    assert_eq!(pool_footprint().in_use_bytes, before.in_use_bytes);
}

#[test]
fn a_buffer_freed_on_another_thread_leaves_the_allocating_threads_bytes_in_use() {
    let before = start();
    binary_buffer_allocated(100);
    std::thread::spawn(|| binary_buffer_freed(100)).join().unwrap();
    assert_eq!(
        pool_footprint().in_use_bytes,
        before.in_use_bytes + 100,
        "a free is counted where it happens"
    );
    binary_buffer_freed(100);
}

#[cfg(debug_assertions)]
#[test]
fn a_block_handed_out_reads_as_unwritten_in_debug_builds() {
    start();
    let p = pool_alloc(SIZE_TABLE[2], Age::Young);
    unsafe { p.write_bytes(0, SIZE_TABLE[2]) };
    pool_free(p, SIZE_TABLE[2]);
    let recycled = pool_alloc(SIZE_TABLE[2], Age::Young);
    let bytes = unsafe { std::slice::from_raw_parts(recycled, SIZE_TABLE[2]) };
    assert!(
        bytes.iter().all(|&b| b == UNWRITTEN_BYTE),
        "recycled block keeps old contents"
    );
    pool_free(recycled, SIZE_TABLE[2]);
    let exact = pool_alloc(SIZE_TABLE[0] - 16, Age::Young);
    let bytes = unsafe { std::slice::from_raw_parts(exact, SIZE_TABLE[0] - 16) };
    assert!(
        bytes.iter().all(|&b| b == UNWRITTEN_BYTE),
        "fresh block is not poisoned"
    );
    pool_free(exact, SIZE_TABLE[0] - 16);
    pool_drain_for_test();
}

fn every_granule_is_young(p: *mut u8, capacity: usize) -> bool {
    (0..span_len(capacity))
        .step_by(GRANULE)
        .all(|offset| range().is_young(unsafe { p.add(offset) }))
}

fn no_granule_is_young(p: *mut u8, capacity: usize) -> bool {
    (0..span_len(capacity))
        .step_by(GRANULE)
        .all(|offset| !range().is_young(unsafe { p.add(offset) }))
}

#[test]
fn a_young_block_reads_young_and_an_old_block_never_does() {
    start();
    let capacities = [
        16,
        48,
        1008,
        SIZE_TABLE[2],
        round_up_16(SIZE_TABLE[SIZE_TABLE.len() - 1] + 1),
    ];
    for capacity in capacities {
        let young = pool_alloc(capacity, Age::Young);
        assert!(every_granule_is_young(young, capacity), "a {capacity}-byte young block");
        assert!(
            range().is_young(unsafe { young.add(capacity - 1) }),
            "the block's last byte"
        );
        let marks_before_release = young_mark_bytes();
        pool_free(young, capacity);
        if !is_pooled_capacity(capacity) {
            // A released span is anyone's to take, so its table bytes are read
            // through this thread's own count of the bytes it cleared.
            assert_eq!(
                young_mark_bytes() - marks_before_release,
                span_len(capacity) / GRANULE,
                "a released {capacity}-byte exact block is cleared, for the span list may cut it up"
            );
        }

        let old = pool_alloc(capacity, Age::Old);
        assert!(no_granule_is_young(old, capacity), "a {capacity}-byte old block");
        pool_free(old, capacity);
    }
    pool_drain_for_test();
}

#[test]
fn a_block_reused_after_a_young_blocks_release_reads_not_young_unless_made_young() {
    start();
    let pooled = SIZE_TABLE[1];
    let exact = round_up_16(SIZE_TABLE[SIZE_TABLE.len() - 1] * 3);
    for capacity in [pooled, exact] {
        let young = pool_alloc(capacity, Age::Young);
        pool_free(young, capacity);
        let old = pool_alloc(capacity, Age::Old);
        if is_pooled_capacity(capacity) {
            assert_eq!(old, young, "the {capacity}-byte block was reused");
        }
        assert!(no_granule_is_young(old, capacity), "made old, it is not young");
        pool_free(old, capacity);

        let again = pool_alloc(capacity, Age::Young);
        assert!(every_granule_is_young(again, capacity), "made young, it is young");
        pool_free(again, capacity);
    }
    pool_drain_for_test();
}

#[test]
fn a_pooled_block_reused_at_the_same_age_writes_no_table_bytes() {
    start();
    let capacity = SIZE_TABLE[2];
    let span = span_len(capacity) / GRANULE;

    let first = pool_alloc(capacity, Age::Young);
    pool_free(first, capacity);
    let before = young_mark_bytes();
    let second = pool_alloc(capacity, Age::Young);
    assert_eq!(second, first, "the freed block came back");
    assert_eq!(
        young_mark_bytes(),
        before,
        "young over its own young mark: nothing to write"
    );
    assert!(every_granule_is_young(second, capacity));
    pool_free(second, capacity);

    let before = young_mark_bytes();
    let old = pool_alloc(capacity, Age::Old);
    assert_eq!(old, first);
    assert_eq!(
        young_mark_bytes() - before,
        span,
        "old over a young leftover clears the span once"
    );
    pool_free(old, capacity);
    let before = young_mark_bytes();
    let old = pool_alloc(capacity, Age::Old);
    assert_eq!(young_mark_bytes(), before, "old over old writes nothing");
    pool_free(old, capacity);
    pool_drain_for_test();
}

#[test]
fn a_pooled_span_is_one_mark_through_every_reuse_and_age() {
    start();
    // Every pooled capacity is a span of its own for good: reused at any age,
    // its table bytes stay equal, which a debug build asserts at every make.
    for class in 0..REGION_CLASS {
        let capacity = class_capacity(class);
        if capacity > SIZE_TABLE[14] {
            continue;
        }
        let ages = [Age::Young, Age::Old, Age::Old, Age::Young, Age::Young, Age::Old];
        let mut first = None;
        for age in ages {
            let p = pool_alloc(capacity, age);
            assert_eq!(
                *first.get_or_insert(p),
                p,
                "a freed block of class {class} is the one reused"
            );
            match age {
                Age::Young => assert!(every_granule_is_young(p, capacity)),
                Age::Old => assert!(no_granule_is_young(p, capacity)),
            }
            pool_free(p, capacity);
        }
    }
    pool_drain_for_test();
}

#[test]
fn a_block_off_the_table_lives_in_the_range_like_any_other() {
    start();
    let above_table = round_up_16(SIZE_TABLE[SIZE_TABLE.len() - 1] * 3);
    let big = pool_alloc(above_table, Age::Young);
    assert!(range().contains(big));
    assert!(range().is_young(big));
    pool_free(big, above_table);
}

#[test]
fn a_block_released_with_no_pool_to_take_it_is_found_again_and_takes_the_age_it_is_made() {
    let (p, class_capacity) = std::thread::spawn(|| {
        // A class no other test uses, so no pool draws the block off the spill list first.
        let capacity = SIZE_TABLE[16];
        let p = pool_alloc(capacity, Age::Young);
        pool_free(p, capacity);
        // The thread's pool is torn down with the block resting in it.
        (p as usize, capacity)
    })
    .join()
    .unwrap();
    let p = p as *mut u8;
    start();
    let mut taken = Vec::new();
    loop {
        let q = pool_alloc(class_capacity, Age::Old);
        taken.push(q);
        if q == p || taken.len() > 64 {
            break;
        }
    }
    assert!(
        taken.contains(&p),
        "the exited thread's block is on the spill list, and any pool takes it"
    );
    assert!(
        no_granule_is_young(p, class_capacity),
        "made old over the young mark its last life left, it is not young"
    );
    for q in taken {
        pool_free(q, class_capacity);
    }
    pool_drain_for_test();
}

#[test]
fn every_block_a_thread_exits_with_is_handed_over_whole_and_found_again() {
    // The pools of this test spill to a list of their own, so no other test's
    // pool traffic can add blocks to it or take blocks from it.
    static OWN_SPILL: SpillList = SpillList::new();
    let capacity = 992;
    let class = pooled_class(capacity).unwrap();
    let mut made: Vec<usize> = std::thread::spawn(move || {
        let mut exiting = BlockPool::new(&OWN_SPILL);
        let blocks: Vec<*mut u8> = (0..40).map(|_| exiting.alloc(capacity, Age::Young)).collect();
        for &p in &blocks {
            exiting.free(p, capacity);
        }
        drop(exiting);
        blocks.into_iter().map(|p| p as usize).collect()
    })
    .join()
    .unwrap();
    let mut finder = BlockPool::new(&OWN_SPILL);
    let mut taken: Vec<usize> = (0..made.len())
        .map(|_| finder.alloc(capacity, Age::Old) as usize)
        .collect();
    made.sort_unstable();
    taken.sort_unstable();
    assert_eq!(
        taken, made,
        "the exited thread's whole free list comes back, block for block"
    );
    assert_eq!(OWN_SPILL.take(class), None, "nothing is left on the list");
    for p in taken {
        finder.free(p as *mut u8, capacity);
    }
}

#[test]
fn the_footprint_counts_logical_capacities_through_a_scripted_sequence() {
    let before = start();
    let small = 80;
    let table = SIZE_TABLE[2];
    let exact = round_up_16(SIZE_TABLE[SIZE_TABLE.len() - 1] + 100);
    let outstanding = pool_outstanding_blocks();

    let a = pool_alloc(small, Age::Young);
    let b = pool_alloc(table, Age::Young);
    let c = pool_alloc(exact, Age::Old);
    let held = pool_footprint();
    assert_eq!(held.in_use_bytes, before.in_use_bytes + small + table + exact);
    assert_eq!(held.idle_bytes, before.idle_bytes);
    assert_eq!(
        pool_outstanding_blocks(),
        outstanding + 2,
        "an exact block is not outstanding"
    );

    pool_free(c, exact);
    pool_free(a, small);
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes + table);
    assert_eq!(
        after.idle_bytes,
        before.idle_bytes + small,
        "an exact block leaves no idle bytes"
    );
    assert_eq!(after.peak_in_use_bytes, held.in_use_bytes.max(before.peak_in_use_bytes));
    assert_eq!(pool_outstanding_blocks(), outstanding + 1);

    let a = pool_alloc(small, Age::Young);
    assert_eq!(
        pool_footprint().idle_bytes,
        before.idle_bytes,
        "the small block was recycled"
    );
    pool_free(a, small);
    pool_free(b, table);
    assert_eq!(pool_outstanding_blocks(), outstanding);
    pool_drain_for_test();
}

const CHUNK: usize = crate::region::REGION_CHUNK_BYTES;

#[test]
fn a_region_chunk_handed_out_adds_its_size_to_in_use_and_returning_it_moves_that_size_to_idle() {
    start();
    let p = region_chunk_take(CHUNK);
    let held = pool_footprint();
    region_chunk_give(p, CHUNK);
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, held.in_use_bytes - CHUNK);
    assert_eq!(after.idle_bytes, held.idle_bytes + CHUNK);
    pool_drain_for_test();
}

#[test]
fn taking_a_chunk_raises_in_use_by_its_size_and_the_peak_keeps_what_was_handed_out() {
    let before = start();
    let chunks: Vec<*mut u8> = (0..3 * REGION_BATCH_CHUNKS).map(|_| region_chunk_take(CHUNK)).collect();
    let held = pool_footprint();
    assert_eq!(held.in_use_bytes, before.in_use_bytes + chunks.len() * CHUNK);
    assert!(
        held.peak_in_use_bytes >= held.in_use_bytes,
        "the peak includes the chunks handed out"
    );
    for p in chunks {
        region_chunk_give(p, CHUNK);
    }
    let after = pool_footprint();
    assert_eq!(after.in_use_bytes, before.in_use_bytes);
    assert_eq!(
        after.peak_in_use_bytes,
        held.peak_in_use_bytes.max(before.peak_in_use_bytes)
    );
    assert_eq!(
        after.idle_bytes - before.idle_bytes,
        pool_total_cached_blocks() * CHUNK,
        "every resting chunk is idle bytes"
    );
    pool_drain_for_test();
}

#[test]
fn every_chunk_of_the_pool_is_aligned_in_the_range_and_a_region_chunk_where_a_heap_block_is_not() {
    start();
    let chunks: Vec<*mut u8> = (0..3 * REGION_BATCH_CHUNKS + 1)
        .map(|_| region_chunk_take(CHUNK))
        .collect();
    let block = pool_alloc(1024, Age::Young);
    for &p in &chunks {
        assert!((p as usize).is_multiple_of(CHUNK));
        assert!(range().contains(p));
        assert!(range().in_region_chunk(p) && range().in_region_chunk(unsafe { p.add(CHUNK - 1) }));
        assert!(!range().is_young(p));
    }
    assert!(!range().in_region_chunk(block));
    assert!(range().is_young(block));
    pool_free(block, 1024);
    for p in chunks {
        region_chunk_give(p, CHUNK);
    }
    pool_drain_for_test();
}

#[test]
fn a_returned_chunk_is_the_next_one_handed_out() {
    start();
    let p = region_chunk_take(CHUNK);
    region_chunk_give(p, CHUNK);
    assert_eq!(region_chunk_take(CHUNK), p);
    region_chunk_give(p, CHUNK);
    pool_drain_for_test();
}

#[test]
fn every_chunk_a_thread_exits_with_is_found_again_through_the_spill_list() {
    // The pools of this test spill to a list of their own, so no other test's
    // pool traffic can add chunks to it or take chunks from it. Whole batches
    // are handed out, so no chunk of a batch is left unhanded.
    static OWN_SPILL: SpillList = SpillList::new();
    let mut made: Vec<usize> = std::thread::spawn(|| {
        let mut exiting = BlockPool::new(&OWN_SPILL);
        let chunks: Vec<*mut u8> = (0..2 * REGION_BATCH_CHUNKS)
            .map(|_| exiting.alloc_region_chunk(CHUNK))
            .collect();
        for &p in &chunks {
            exiting.free_region_chunk(p, CHUNK);
        }
        drop(exiting);
        chunks.into_iter().map(|p| p as usize).collect()
    })
    .join()
    .unwrap();
    let mut finder = BlockPool::new(&OWN_SPILL);
    let mut taken: Vec<usize> = (0..made.len())
        .map(|_| finder.alloc_region_chunk(CHUNK) as usize)
        .collect();
    made.sort_unstable();
    taken.sort_unstable();
    assert_eq!(taken, made, "the exited thread's chunks come back, chunk for chunk");
    for p in taken {
        finder.free_region_chunk(p as *mut u8, CHUNK);
    }
}

/// A range of its own for a pool to claim batches from, so a test sees every
/// span the claims skip. It lives for the process, as the real range does.
fn own_range() -> &'static Reservation {
    use std::sync::atomic::AtomicUsize;
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let range = Reservation::reserve(64 << 20, 0x1800_0000_0000 + (n << 34), 0x5800_0000_0000 + (n << 30))
        .expect("a range of the test's own can be reserved");
    Box::leak(Box::new(range))
}

/// Where the pools over a range of the test's own spill: its blocks are not in
/// the global range, so no other pool may find them.
static PRIVATE_SPILL: SpillList = SpillList::new();

/// Claims granules from `range` until its bump is `misalignment` bytes past a
/// window boundary.
fn bump_to(range: &Reservation, misalignment: usize) {
    while range.claimed_bytes() % CHUNK != misalignment {
        range.claim(GRANULE);
    }
}

/// Intent: a batch claimed where the bump is 224 bytes short of a window leaves
/// a 224-byte padding, the span of the 192-byte class, and that padding rests
/// on the class's free list instead of the free spans.
#[test]
fn a_batch_whose_padding_is_a_class_span_rests_it_on_that_classs_free_list() {
    let range = own_range();
    bump_to(range, CHUNK - 224);
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    let class = pooled_class(192).unwrap();
    assert_eq!(span_len(192), 224);
    let idle = pool.idle_bytes;

    let base = pool.claim_chunk_batch_in(range);

    assert_eq!(range.free_span_bytes(), 0, "the padding never reached the free spans");
    assert_eq!(pool.free_lists[class], vec![unsafe { base.sub(224) }]);
    assert_eq!(
        pool.idle_bytes - idle,
        (REGION_BATCH_CHUNKS - 1) * CHUNK + 192,
        "the padding is idle by capacity, as a block freed to the class is"
    );
    assert_eq!(pool.outstanding, 0);
    assert_eq!(pool.block_bytes, 0, "the padding was never handed out");
}

/// Intent: padding of 256 bytes is the span of the 224-byte class (the
/// smallest capacity with that span).
#[test]
fn a_256_byte_padding_rests_in_the_224_byte_class() {
    let range = own_range();
    bump_to(range, CHUNK - 256);
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    let base = pool.claim_chunk_batch_in(range);
    assert_eq!(span_len(224), 256);
    assert_eq!(range.free_span_bytes(), 0);
    assert_eq!(
        pool.free_lists[pooled_class(224).unwrap()],
        vec![unsafe { base.sub(256) }]
    );
}

/// Intent: a batch at an aligned bump skips nothing, so nothing rests anywhere
/// but the region class.
#[test]
fn a_batch_at_an_aligned_bump_rests_no_padding() {
    let range = own_range();
    bump_to(range, 0);
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    pool.claim_chunk_batch_in(range);
    assert_eq!(range.free_span_bytes(), 0);
    let resting: usize = pool.free_lists.iter().map(Vec::len).sum();
    assert_eq!(resting, REGION_BATCH_CHUNKS - 1);
}

/// Intent: padding that is no class's span keeps the old path, the free
/// spans; a window of 512 never skips so many bytes, so the pool is handed one.
#[test]
fn a_padding_that_is_no_class_span_joins_the_free_spans() {
    let range = own_range();
    let len = 2048;
    assert_eq!(padding_class(len), None, "{len} is no class's span");
    let p = range.claim(len);
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    pool.rest_padding(range, p, len);
    assert_eq!(range.free_span_bytes(), len);
    assert_eq!(pool.free_lists.iter().map(Vec::len).sum::<usize>(), 0);
}

/// Intent: padding of no bytes is nothing to rest or list.
#[test]
fn no_padding_rests_nowhere() {
    let range = own_range();
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    pool.rest_padding(range, range.claim(GRANULE), 0);
    assert_eq!(range.free_span_bytes(), 0);
    assert_eq!(pool.idle_bytes, 0);
}

/// Intent: the padding is handed out by the next take of its class at the
/// address the claim skipped, and not by the other classes.
#[test]
fn the_next_take_of_the_padding_class_is_the_padding() {
    let range = own_range();
    bump_to(range, CHUNK - 224);
    let mut pool = BlockPool::new(&PRIVATE_SPILL);
    let base = pool.claim_chunk_batch_in(range);
    let class = pooled_class(192).unwrap();
    assert_eq!(pool.take_idle(class, 192), Some(unsafe { base.sub(224) }));
    assert_eq!(pool.take_idle(class, 192), None);
}

/// Intent: padding rested in the global range's pool is allocated like any
/// block of its class, at either age, and giving every block back leaves the
/// bytes in use where they began.
#[test]
fn a_rested_padding_block_is_allocated_and_freed_like_any_block_of_its_class() {
    const CAPACITY: usize = 192;
    let before = start();
    let outstanding = pool_outstanding_blocks();
    let span = span_len(CAPACITY);
    let fresh = range().claim(span);
    let class = pooled_class(CAPACITY).unwrap();
    BLOCK_POOL.with(|pool| pool.borrow_mut().rest_fresh_block(range(), fresh, class));
    assert_eq!(pool_footprint().idle_bytes, before.idle_bytes + CAPACITY);

    let young = pool_alloc(CAPACITY, Age::Young);
    assert_eq!(young, fresh, "the padding block is the next of its class");
    assert!(every_granule_is_young(young, CAPACITY));
    assert_eq!(pool_footprint().idle_bytes, before.idle_bytes);
    pool_free(young, CAPACITY);
    let old = pool_alloc(CAPACITY, Age::Old);
    assert_eq!(old, fresh);
    assert!(no_granule_is_young(old, CAPACITY));
    assert!(!range().in_region_chunk(old));
    pool_free(old, CAPACITY);

    assert_eq!(pool_footprint().in_use_bytes, before.in_use_bytes);
    assert_eq!(pool_outstanding_blocks(), outstanding);
    pool_drain_for_test();
}

/// A capacity of a trimmed class, and a small one whose allocations drive the
/// epochs without being trimmed themselves.
const TRIMMED: usize = SIZE_TABLE[10];
const DRIVER: usize = SIZE_TABLE[0];

/// Allocations and frees of the driver capacity until `epochs` more epochs
/// have ended, and the bytes handed out meanwhile.
fn pass_epochs(epochs: usize) -> usize {
    let target = pool_footprint().trims + epochs;
    let mut handed_out = 0;
    while pool_footprint().trims < target {
        let p = pool_alloc(DRIVER, Age::Old);
        pool_free(p, DRIVER);
        handed_out += DRIVER;
    }
    handed_out
}

/// Allocations and frees of the driver capacity totalling `bytes`, which are
/// other processes' work while a decode's own blocks rest.
fn churn(bytes: usize) {
    for _ in 0..bytes / DRIVER {
        let p = pool_alloc(DRIVER, Age::Old);
        pool_free(p, DRIVER);
    }
}

fn cold_blocks() -> usize {
    BLOCK_POOL.with(|pool| pool.borrow().cold.iter().sum())
}

/// The whole pages inside the block, which are the ones a trim gives back.
fn inner_pages(p: *mut u8, capacity: usize) -> &'static [u8] {
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let start = (p as usize).next_multiple_of(page);
    let end = (p as usize + capacity) & !(page - 1);
    assert!(end > start, "a trimmed block holds a whole page");
    unsafe { std::slice::from_raw_parts(start as *const u8, end - start) }
}

fn is_zeroed(p: *mut u8, capacity: usize) -> bool {
    inner_pages(p, capacity).iter().all(|&b| b == 0)
}

#[test]
fn an_idle_block_nobody_wanted_for_a_whole_epoch_gives_its_pages_back_and_is_still_handed_out() {
    start();
    const { assert!(TRIMMED >= TRIM_FROM_CAPACITY) };
    let blocks: Vec<*mut u8> = (0..4).map(|_| pool_alloc(TRIMMED, Age::Old)).collect();
    for &p in &blocks {
        unsafe { p.write_bytes(0xAB, TRIMMED) };
    }
    for &p in &blocks {
        pool_free(p, TRIMMED);
    }
    let cold_before = cold_blocks();

    pass_epochs(1);
    assert_eq!(
        cold_blocks(),
        cold_before,
        "an epoch that began with them idle has not yet shown them unwanted"
    );
    pass_epochs(1);
    assert_eq!(
        cold_blocks(),
        cold_before + 4,
        "unwanted for the whole of an epoch, all four are cold"
    );
    for &p in &blocks {
        assert!(
            is_zeroed(p, TRIMMED),
            "a cold block's pages went back and read as zeros"
        );
    }
    assert_eq!(
        pool_footprint().idle_bytes,
        start_idle() + 4 * TRIMMED,
        "cold blocks are still idle blocks of the pool"
    );

    let again = pool_alloc(TRIMMED, Age::Young);
    assert!(blocks.contains(&again), "a cold block is handed out like any other");
    unsafe { again.write_bytes(0xCD, TRIMMED) };
    assert_eq!(cold_blocks(), cold_before + 3, "and is no longer cold");
    pool_free(again, TRIMMED);
    pool_drain_for_test();
}

fn start_idle() -> usize {
    pool_footprint().idle_bytes - BLOCK_POOL.with(|pool| pool.borrow().free_lists[SMALL_CLASSES + 10].len()) * TRIMMED
}

#[test]
fn a_block_wanted_every_epoch_stays_warm_and_only_the_spare_beneath_it_goes_cold() {
    start();
    let blocks: Vec<*mut u8> = (0..2).map(|_| pool_alloc(TRIMMED, Age::Old)).collect();
    for &p in &blocks {
        unsafe { p.write_bytes(0xAB, TRIMMED) };
        pool_free(p, TRIMMED);
    }
    let hot = blocks[1];
    for _ in 0..3 {
        let p = pool_alloc(TRIMMED, Age::Old);
        assert_eq!(p, hot, "the most recently freed block is the one wanted");
        pool_free(p, TRIMMED);
        pass_epochs(1);
    }
    assert!(!is_zeroed(hot, TRIMMED), "the block in use every epoch keeps its pages");
    assert!(is_zeroed(blocks[0], TRIMMED), "the spare beneath it went cold");
    assert_eq!(cold_blocks(), 1);
    pool_drain_for_test();
}

#[test]
fn a_small_idle_block_is_never_trimmed() {
    start();
    let capacity = SIZE_TABLE[2];
    assert!(capacity < TRIM_FROM_CAPACITY);
    let p = pool_alloc(capacity, Age::Old);
    unsafe { p.write_bytes(0xAB, capacity) };
    pool_free(p, capacity);
    pass_epochs(3);
    assert_eq!(cold_blocks(), 0);
    assert!(
        unsafe { std::slice::from_raw_parts(p, capacity) }
            .iter()
            .all(|&b| b == 0xAB)
    );
    pool_drain_for_test();
}

/// A trimmed class whose one block is bigger than an epoch's floor, so that an
/// epoch of the pool's holding is longer than the floor.
const LARGE: usize = SIZE_TABLE[24];

#[test]
fn a_block_retaken_every_epoch_is_never_trimmed() {
    // A decode holds a few KB and takes the same large block each time; other
    // work hands out bytes in the gaps between decodes. The pool's holding is
    // that block, so an epoch is longer than a gap.
    const { assert!(LARGE >= TRIM_FROM_CAPACITY && LARGE > EPOCH_FLOOR) };
    start();
    let _small = pool_alloc(DRIVER, Age::Old);
    let block = pool_alloc(LARGE, Age::Old);
    unsafe { block.write_bytes(0xAB, LARGE) };
    pool_free(block, LARGE);
    let trims_before = pool_footprint().trims;

    for _ in 0..8 {
        let taken = pool_alloc(LARGE, Age::Old);
        assert_eq!(taken, block, "the one block is the one retaken");
        pool_free(taken, LARGE);
        churn(3 * EPOCH_FLOOR);
    }

    let footprint = pool_footprint();
    assert!(footprint.trims > trims_before, "the decodes spanned epochs");
    assert_eq!(cold_blocks(), 0, "a block retaken every epoch is not cold");
    assert_eq!(footprint.pages_given_back, 0);
    assert!(!is_zeroed(block, LARGE), "its pages were never given back");
    pool_drain_for_test();
}

#[test]
fn an_idle_block_is_trimmed_once_it_has_outlasted_an_epoch_of_everything_the_pool_holds() {
    const { assert!(LARGE >= TRIM_FROM_CAPACITY && LARGE > EPOCH_FLOOR) };
    start();
    let block = pool_alloc(LARGE, Age::Old);
    unsafe { block.write_bytes(0xAB, LARGE) };
    pool_free(block, LARGE);
    let holding = pool_footprint().in_use_bytes + pool_footprint().idle_bytes;

    pass_epochs(1);
    assert_eq!(
        cold_blocks(),
        0,
        "an epoch that began with it idle has not shown it unwanted"
    );
    assert_eq!(pool_footprint().pages_given_back, 0);

    let handed_out = pass_epochs(1);
    assert!(
        handed_out >= EPOCH_FACTOR * holding - EPOCH_FACTOR * DRIVER,
        "the epoch lasted {handed_out} bytes, short of {EPOCH_FACTOR} times the {holding} the pool holds"
    );
    assert_eq!(cold_blocks(), 1, "it went the whole epoch unwanted");
    assert!(is_zeroed(block, LARGE), "its pages went back");
    assert!(pool_footprint().pages_given_back > 0);
    pool_drain_for_test();
}

/// Capacities that are multiples of 32, the granule: a table entry, a block the
/// pool does not recycle (it lies between table entries), and a small pooled one. A span exactly as long as
/// its capacity would end where the next span starts.
fn granule_multiple_capacities() -> [usize; 3] {
    [SIZE_TABLE[1], EXACT_CAPACITY, 7 * GRANULE]
}

/// Panics when any block's end is another block's start: the pointer one past
/// a block must not be a pointer into its neighbour, so that "this frame ends
/// at the bump pointer" can only hold inside one block.
fn assert_no_block_ends_where_another_starts(blocks: &[(*mut u8, usize)]) {
    let starts: Vec<usize> = blocks.iter().map(|&(p, _)| p as usize).collect();
    for &(p, capacity) in blocks {
        let end = p as usize + capacity;
        assert!(
            !starts.contains(&end),
            "the {capacity}-byte block at {p:p} ends where another block starts"
        );
    }
}

/// A multiple of 32 that no pool class holds, so its span comes from the span list.
const EXACT_CAPACITY: usize = 100 * GRANULE;

const BLOCKS_PER_CAPACITY: usize = 64;

#[test]
fn freshly_claimed_blocks_never_end_where_another_block_starts() {
    start();
    for capacity in granule_multiple_capacities() {
        let blocks: Vec<_> = (0..BLOCKS_PER_CAPACITY)
            .map(|_| (pool_alloc(capacity, Age::Young), capacity))
            .collect();
        assert_no_block_ends_where_another_starts(&blocks);
        for (p, capacity) in blocks {
            pool_free(p, capacity);
        }
    }
    pool_drain_for_test();
}

#[test]
fn reused_spans_never_end_where_another_block_starts() {
    start();
    for capacity in granule_multiple_capacities() {
        let first: Vec<_> = (0..BLOCKS_PER_CAPACITY)
            .map(|_| (pool_alloc(capacity, Age::Young), capacity))
            .collect();
        for (p, capacity) in first {
            pool_free(p, capacity);
        }
        pool_drain_for_test();
        let again: Vec<_> = (0..BLOCKS_PER_CAPACITY)
            .map(|_| (pool_alloc(capacity, Age::Young), capacity))
            .collect();
        assert_no_block_ends_where_another_starts(&again);
        for (p, capacity) in again {
            pool_free(p, capacity);
        }
    }
    pool_drain_for_test();
}

#[test]
fn a_block_cut_from_a_returned_span_never_ends_where_another_block_starts() {
    start();
    let big = EXACT_CAPACITY * 8;
    let small = EXACT_CAPACITY;
    let spans: Vec<_> = (0..BLOCKS_PER_CAPACITY).map(|_| pool_alloc(big, Age::Young)).collect();
    for p in spans {
        pool_free(p, big);
    }
    let cut: Vec<_> = (0..BLOCKS_PER_CAPACITY * 4)
        .map(|_| (pool_alloc(small, Age::Young), small))
        .collect();
    assert_no_block_ends_where_another_starts(&cut);
    for (p, capacity) in cut {
        pool_free(p, capacity);
    }
    pool_drain_for_test();
}

/// The table entry at least `bytes`.
fn table_entry_at_least(bytes: usize) -> usize {
    *SIZE_TABLE
        .iter()
        .find(|&&c| c >= bytes)
        .expect("a table entry that large")
}

/// A young tip whose own class has no idle block takes the smallest warm idle
/// block of a larger class: its pages are resident already, where fresh space
/// would fault in every page it touches.
#[test]
fn a_page_worthy_young_tip_takes_a_warm_idle_block_of_a_larger_class_before_fresh_space() {
    let before = start();
    let warm = table_entry_at_least(1 << 20);
    let p = pool_alloc(warm, Age::Young);
    pool_free(p, warm);

    let tip = pool_alloc_warm(table_entry_at_least(256 << 10), 0, Age::Young);

    assert_eq!((tip.start, tip.capacity), (p, warm), "the tip is the warm idle block");
    assert_eq!(
        pool_footprint().idle_bytes,
        before.idle_bytes,
        "nothing idle is left behind"
    );
    tip.release();
    pool_drain_for_test();
}

/// With no larger warm block, a young tip takes the largest smaller one before
/// fresh space: the young generation already climbs through as many blocks as
/// its budget needs, so a smaller warm block is room like any other.
#[test]
fn a_page_worthy_young_tip_takes_a_smaller_warm_block_when_no_larger_one_rests_idle() {
    start();
    let warm = table_entry_at_least(256 << 10);
    let p = pool_alloc(warm, Age::Young);
    pool_free(p, warm);

    let tip = pool_alloc_warm(table_entry_at_least(1 << 20), 0, Age::Young);

    assert_eq!((tip.start, tip.capacity), (p, warm));
    tip.release();
    pool_drain_for_test();
}

/// Below `TRIM_FROM_CAPACITY` a block is a page or two: a fresh one costs no
/// more than a warm one of another class, so a small tip is always its own
/// class and takes the path it always took.
#[test]
fn a_small_young_tip_is_its_own_class_however_warm_a_larger_block_rests() {
    start();
    let warm = table_entry_at_least(1 << 20);
    let p = pool_alloc(warm, Age::Young);
    pool_free(p, warm);
    let small = table_entry_at_least(16 << 10);
    assert!(small < TRIM_FROM_CAPACITY);

    let tip = pool_alloc_warm(small, 0, Age::Young);

    assert_eq!(tip.capacity, small);
    assert_ne!(tip.start, p);
    tip.release();
    pool_drain_for_test();
}

/// An old block is held until a major collection: a larger warm block would
/// hold room its data never fills for all that time, so an old block passes
/// it by and takes the largest smaller warm block, climbing through one more
/// block as a to-space already does when the copy outgrows its guess.
#[test]
fn an_old_block_takes_a_smaller_warm_block_and_never_a_larger_one() {
    start();
    let larger = table_entry_at_least(1 << 20);
    let smaller = table_entry_at_least(256 << 10);
    let (l, s) = (pool_alloc(larger, Age::Old), pool_alloc(smaller, Age::Old));
    pool_free(l, larger);
    pool_free(s, smaller);

    let block = pool_alloc_warm(table_entry_at_least(512 << 10), 0, Age::Old);

    assert_eq!((block.start, block.capacity), (s, smaller));
    block.release();
    pool_drain_for_test();
}

/// A smaller warm block stands in for a tip only if it holds what the tip is
/// taken for: one that does not is passed by for fresh space of the asked class.
#[test]
fn a_smaller_warm_block_that_cannot_hold_the_object_is_passed_by() {
    start();
    let warm = table_entry_at_least(256 << 10);
    let p = pool_alloc(warm, Age::Young);
    pool_free(p, warm);
    let asked = table_entry_at_least(1 << 20);

    let tip = pool_alloc_warm(asked, warm + 16, Age::Young);

    assert_eq!(tip.capacity, asked);
    assert_ne!(tip.start, p);
    tip.release();
    pool_drain_for_test();
}
