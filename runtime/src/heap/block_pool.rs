//! Block size table + per-thread block pool.
//!
//! Every block is a span of the process's reserved range (`arena`). A pooled
//! capacity (a table entry, or a multiple of 16 below the first) recycles
//! through the thread's free list; a thread that exits hands its free blocks to
//! a process-wide spill list, which any thread's pool draws on before it claims
//! fresh space. A block off the table is a span of its own: its pages return to
//! the operating system when it is released, and the span is reused.
//!
//! A free list keeps blocks warm (their pages resident) for as long as they are
//! wanted. A block of a trimmed class (`TRIM_FROM_CAPACITY` and up) that no
//! allocation of its class has needed for a whole epoch gives
//! its pages back to the operating system and stays on the list as a cold block:
//! it is handed out again as any other and its pages come back as they are
//! touched. An epoch is as many bytes handed out as `EPOCH_FACTOR` times
//! everything the pool holds, in use and idle (and at least `EPOCH_FLOOR`), so
//! a block is judged against the whole of the pool's working set: a program
//! that holds little and retakes the same large blocks over and over never has
//! them trimmed, and a block nothing retakes goes cold once the pool has
//! handed out several times its holding. The bytes a pool keeps resident for
//! idle blocks are therefore those its recent allocations used, not those of
//! every size the heap once needed. `Footprint` counts the epochs ended and
//! the pages given back.
//!
//! A block that data climbs through as it fills (a young tip, a to-space)
//! prefers resident pages to fresh space (`pool_alloc_warm`): its own class
//! when a block of it rests idle, else the nearest class with a warm idle
//! block that still holds the object it is taken for, else fresh space, whose
//! every page faults on first touch. A young
//! block may take a larger class, since it is given back at the next
//! collection; an old block, held until a major collection, takes only a
//! smaller one. Below the trimmed classes a block is a page or two, fresh
//! costs no more than warm, and the block is always its own class.
//!
//! A region chunk is a pooled block of one more class, whose capacity and span
//! are exactly `REGION_CHUNK_BYTES`, aligned to it, with no slack: a continuation
//! region's compiled room test needs the window of a pointer to be the pointer
//! with its low bits cleared. When the thread's free list and the spill list
//! hold no chunk, `REGION_BATCH_CHUNKS` chunks are claimed side by side at once
//! (`Reservation::claim_aligned`), the first is handed out and the rest rest on
//! the free list. The bytes the claim skips to reach the batch's alignment, when
//! they are the span of a pooled class, rest on that class's free list as an
//! idle block; other lengths join the free spans. The span of a batch is marked as region chunks once, and
//! keeps the mark free or in use. Chunks count in `block_bytes` when they are
//! handed out and in `idle_bytes` when they rest, as every block does, so the
//! rest of a batch is idle at once; they are not counted among the outstanding
//! blocks. The class is never trimmed: a chunk is smaller than a page, so
//! idle chunks keep their pages resident, and a region that was once deep leaves
//! its chunks idle until the thread exits. A frame larger than a window takes a
//! chunk of several windows, an aligned exact span like a block off the table.
//!
//! A pooled block marks the age table (`arena::is_young`) when it is made, and
//! only when the span's mark is not already the one it wants: a released pooled
//! block keeps its bytes, and a span is one capacity at one address for good, so
//! a block reused at the same age writes nothing, and one made old over a young
//! block's leftover mark clears it. A block off the table marks the table when
//! it is made young and clears it when it is released, because its span may be
//! split or joined to another.

use super::arena::{Age, GRANULE, Reservation, range, span_len};
use crate::region::REGION_CHUNK_BYTES;
use std::cell::RefCell;
#[cfg(debug_assertions)]
use std::ptr::write_bytes;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Preset block capacities (bytes). Fibonacci-shape at the low end (§6.3) then
/// geometric tail (~×1.2, ceiling-rounded to 16 alignment). A tip starts at the
/// first entry and climbs the table.
///
/// The 32 entries reach ~7 MiB and are capacities the pool recycles, and so is
/// every multiple of 16 below the first entry (`SMALL_CLASSES` of them). A
/// block needing more than the last entry is allocated at exactly the size
/// asked for (rounded to 16), a span of its own that is given back when it is
/// released.
pub const SIZE_TABLE: [usize; 32] = build_size_table();

const fn build_size_table() -> [usize; 32] {
    let mut t = [0usize; 32];
    let prefix: [usize; 12] = [
        1024, 1536, 2560, 4096, 6656, 10752, 17408, 28160, 45568, 73728, 119296, 192768,
    ];
    let mut i = 0;
    while i < 12 {
        t[i] = prefix[i];
        i += 1;
    }
    while i < 32 {
        // next ≈ ceil(prev * 1.2) then aligned up to 16. Integer-only:
        //   ceil(prev * 6 / 5) = (prev * 6 + 4) / 5.
        let raw = (t[i - 1] * 6).div_ceil(5);
        t[i] = (raw + 15) & !15;
        i += 1;
    }
    t
}

/// `bytes` rounded up to the 16-byte slot every allocation occupies.
pub(super) fn round_up_16(bytes: usize) -> usize {
    (bytes + 15) & !15
}

/// The capacity of the smallest block that holds `bytes`: the smallest table
/// entry that fits when the request is within the table's range, and `bytes`
/// rounded up to 16 otherwise, below the first entry as well as past the last.
/// A block is at least one 16-byte slot.
pub fn pick_block_capacity(bytes: usize) -> usize {
    if bytes < SIZE_TABLE[0] {
        return round_up_16(bytes.max(1));
    }
    SIZE_TABLE
        .iter()
        .copied()
        .find(|&size| size >= bytes)
        .unwrap_or_else(|| round_up_16(bytes))
}

/// The capacity one step above `capacity`: the next table entry, and the last
/// entry once `capacity` has reached it.
pub fn next_block_capacity(capacity: usize) -> usize {
    SIZE_TABLE
        .iter()
        .copied()
        .find(|&size| size > capacity)
        .unwrap_or(SIZE_TABLE[SIZE_TABLE.len() - 1])
}

/// The capacity of a tip or to-space block for `bytes`: `pick_block_capacity`
/// clamped to the last table entry, so a young space past the table is a chain
/// of pooled blocks rather than one exact block.
pub fn pick_tip_capacity(bytes: usize) -> usize {
    pick_block_capacity(bytes).min(SIZE_TABLE[SIZE_TABLE.len() - 1])
}

/// The multiples of 16 below the first table entry: the 16-byte classes that
/// small blocks are pooled in.
const SMALL_CLASSES: usize = SIZE_TABLE[0] / 16 - 1;

/// The free list of region chunks: the class after the table's. Its capacity,
/// `REGION_CHUNK_BYTES`, is also a small class's, so a chunk never goes
/// through `pooled_class`.
const REGION_CLASS: usize = SMALL_CLASSES + SIZE_TABLE.len();

/// One free list per small class, one per table entry, then the region chunks'.
const CLASSES: usize = REGION_CLASS + 1;

/// How many chunks one claim of fresh space makes: the chunks of a batch lie
/// side by side, aligned to their size, and all but the one handed out wait on
/// the free list.
pub(super) const REGION_BATCH_CHUNKS: usize = 8;

/// The pool's free-list index for `capacity`, or `None` for an exact block.
fn pooled_class(capacity: usize) -> Option<usize> {
    if capacity < SIZE_TABLE[0] {
        return (capacity != 0 && capacity.is_multiple_of(16)).then(|| capacity / 16 - 1);
    }
    SIZE_TABLE
        .binary_search(&capacity)
        .ok()
        .map(|entry| SMALL_CLASSES + entry)
}

/// The class whose span is exactly `len` bytes, the smallest capacity of them
/// when two classes share a span, or `None` when no pooled class has that span
/// (including no bytes at all).
fn padding_class(len: usize) -> Option<usize> {
    let capacity = len.checked_sub(GRANULE)?.max(16);
    let class = pooled_class(capacity)?;
    (span_len(capacity) == len).then_some(class)
}

/// Whether a block of `capacity` bytes returns to the pool when released,
/// rather than to the span list.
pub(super) fn is_pooled_capacity(capacity: usize) -> bool {
    pooled_class(capacity).is_some()
}

/// The smallest capacity whose idle blocks are trimmed: below it a block is
/// fewer than a few pages, and returning them costs more than they hold.
const TRIM_FROM_CAPACITY: usize = 64 << 10;

/// The first free list that is trimmed. The lists from it up to the region
/// chunks' are trimmed; a chunk is below a page, so its list never is.
const TRIM_FROM_CLASS: usize = SMALL_CLASSES + trim_entry();

const fn trim_entry() -> usize {
    let mut entry = 0;
    while SIZE_TABLE[entry] < TRIM_FROM_CAPACITY {
        entry += 1;
    }
    entry
}

/// How many times the pool's holding (in use plus idle) an epoch hands out. A shorter epoch trims
/// blocks a program is about to want again and pays to fault their pages back;
/// a longer one holds idle pages resident longer.
const EPOCH_FACTOR: usize = 4;

/// The fewest bytes an epoch lasts, so a small heap does not trim at every
/// allocation.
const EPOCH_FLOOR: usize = 1 << 20;

/// The capacity of the blocks on free list `class`, for a class of the
/// table or below it.
fn class_capacity(class: usize) -> usize {
    match class.checked_sub(SMALL_CLASSES) {
        None => (class + 1) * 16,
        Some(entry) => SIZE_TABLE[entry],
    }
}

/// A block the heap has stopped bumping into: `start` is the block, `top` is
/// where its last allocation ended, and `capacity` is its size in bytes.
/// Abandoned blocks (overflowed mid-quantum) and adopted blocks (grafted from
/// another heap's gift) are both recorded this way, so a block's fill and its
/// capacity are each one subtraction, and the block carries what it needs to
/// release itself.
#[derive(Clone, Copy, Debug)]
pub(super) struct Block {
    pub(super) start: *mut u8,
    pub(super) top: *mut u8,
    pub(super) capacity: usize,
}

impl Block {
    /// No block: the to-space a collection holds before its first copy.
    pub(super) const EMPTY: Self = Self {
        start: std::ptr::null_mut(),
        top: std::ptr::null_mut(),
        capacity: 0,
    };

    pub(super) fn end(&self) -> *mut u8 {
        unsafe { self.start.add(self.capacity) }
    }

    pub(super) fn fill(&self) -> usize {
        unsafe { self.top.offset_from(self.start) as usize }
    }

    /// Hand the block back: to the pool when its capacity is pooled (a table
    /// entry or a multiple of 16 below the first), to the span list
    /// otherwise.
    pub(super) fn release(self) {
        pool_free(self.start, self.capacity);
    }
}

/// Per-thread block pool (§6.6). One free list per pooled capacity. Spawn /
/// grow / gc pull from here; Heap::drop and gc()'s old-block release
/// return blocks here. Keeps a spawn from claiming and
/// returning address space under heavy spawn pressure. The lists are the thread's own; fresh space and the
/// spill list are the process's.
struct BlockPool {
    /// Where this pool's resting blocks go when it is dropped, and where it
    /// looks before it claims fresh space.
    spill: &'static SpillList,
    free_lists: [Vec<*mut u8>; CLASSES],
    /// Per trimmed list, how many blocks at the bottom of the list are cold.
    cold: [usize; CLASSES],
    /// Per trimmed list, the fewest blocks it has held since the epoch began:
    /// those below it have gone the whole epoch unwanted.
    low_water: [usize; CLASSES],
    /// Bytes handed out since the epoch began.
    epoch_bytes: usize,
    /// Blocks handed out by `alloc` and not yet returned through `free`.
    outstanding: usize,
    /// Capacity of the blocks handed out and not returned.
    block_bytes: usize,
    /// Capacity of the blocks resting in the free lists.
    idle_bytes: usize,
    /// The largest in-use total any grow has reached.
    peak_in_use_bytes: usize,
    /// How many epochs have ended.
    trims: usize,
    /// How many operating-system pages the trims have given back.
    pages_given_back: usize,
    /// Bytes of off-heap binary buffers allocated on this thread less those
    /// freed on it. A buffer freed on another thread leaves this thread's net
    /// below zero, so the net is signed; the in-use total carries only its
    /// positive part.
    binary_bytes: isize,
    /// Bytes of the region chunks that live in a process shell's own
    /// allocation, counted as `binary_bytes` is: a chunk freed on another
    /// thread leaves this thread's net below zero. The chunks a region takes
    /// from the pool are in `block_bytes`.
    embedded_chunk_bytes: isize,
}

/// The bytes this thread's runtime holds, by who holds them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    /// Capacity of every block handed out and not returned, pooled and exact
    /// alike, plus the bytes of every off-heap binary buffer not yet freed and
    /// of every chunk of a continuation region.
    pub in_use_bytes: usize,
    /// Capacity of the blocks resting in the pool's free lists.
    pub idle_bytes: usize,
    /// The largest `in_use_bytes` any grow has reached.
    pub peak_in_use_bytes: usize,
    /// How many epochs have ended, each one a trim.
    pub trims: usize,
    /// How many operating-system pages the trims have given back.
    pub pages_given_back: usize,
}

impl BlockPool {
    const fn new(spill: &'static SpillList) -> Self {
        // Const init: an empty Vec per class. `[Vec::new(); N]` doesn't const-init
        // because Vec is not Copy; use a manual array build.
        Self {
            spill,
            free_lists: [const { Vec::new() }; CLASSES],
            cold: [0; CLASSES],
            low_water: [0; CLASSES],
            epoch_bytes: 0,
            outstanding: 0,
            block_bytes: 0,
            idle_bytes: 0,
            peak_in_use_bytes: 0,
            trims: 0,
            pages_given_back: 0,
            binary_bytes: 0,
            embedded_chunk_bytes: 0,
        }
    }

    /// A block of `capacity` bytes of age `age` whose contents are unspecified:
    /// recycled from the free list or the spill list when the capacity is
    /// pooled, otherwise a span of the range. Either way its bytes are in use.
    /// Only pooled blocks count as outstanding.
    fn alloc(&mut self, capacity: usize, age: Age) -> *mut u8 {
        self.block_bytes += capacity;
        self.record_peak();
        let span = span_len(capacity);
        let p = match pooled_class(capacity) {
            None => {
                let p = range().take_span(span);
                range().made_exact(p, span, age);
                p
            }
            Some(idx) => {
                self.outstanding += 1;
                let p = match self.take_idle(idx, capacity) {
                    Some(p) => p,
                    None => self.spill.take(idx).unwrap_or_else(|| range().claim(span)),
                };
                range().made_pooled(p, span, age);
                self.end_epoch_if_over(capacity);
                p
            }
        };
        poisoned(p, capacity)
    }

    /// The capacity a block asked at `capacity`, which must hold `holds`
    /// bytes, is best taken at: its own class when a block of it rests idle,
    /// else the nearest class with a warm idle block, else its own (fresh
    /// space). A young block looks larger first, then smaller; an old block,
    /// held until a major collection, looks only smaller, so it never holds
    /// room its data does not fill. Smaller goes down only to the class that
    /// still holds `holds`.
    fn warm_capacity(&self, capacity: usize, holds: usize, age: Age) -> usize {
        debug_assert!(holds <= capacity, "the block asked for holds what it is taken for");
        match pooled_class(capacity) {
            Some(idx) if self.free_lists[idx].is_empty() => {
                let warm = |j: &usize| self.free_lists[*j].len() > self.cold[*j];
                let holding = |j: &usize| class_capacity(*j) >= holds;
                let larger = || match age {
                    Age::Young => (idx + 1..REGION_CLASS).find(warm),
                    Age::Old => None,
                };
                larger()
                    .or_else(|| (TRIM_FROM_CLASS..idx).rev().take_while(holding).find(warm))
                    .map_or(capacity, class_capacity)
            }
            _ => capacity,
        }
    }

    /// The block most recently freed to list `idx`, if any.
    fn take_idle(&mut self, idx: usize, capacity: usize) -> Option<*mut u8> {
        let list = &mut self.free_lists[idx];
        let p = list.pop()?;
        self.idle_bytes -= capacity;
        if (TRIM_FROM_CLASS..REGION_CLASS).contains(&idx) {
            self.low_water[idx] = self.low_water[idx].min(list.len());
            self.cold[idx] = self.cold[idx].min(list.len());
        }
        Some(p)
    }

    /// Count `capacity` bytes toward the epoch, and when the pool has handed
    /// out `EPOCH_FACTOR` times the bytes it holds, in use and idle, trim.
    fn end_epoch_if_over(&mut self, capacity: usize) {
        self.epoch_bytes += capacity;
        let holding = self.in_use_bytes() + self.idle_bytes;
        if self.epoch_bytes >= (holding * EPOCH_FACTOR).max(EPOCH_FLOOR) {
            self.trim();
        }
    }

    /// Give back the pages of every block that went unwanted for the whole
    /// epoch, and begin the next one.
    fn trim(&mut self) {
        self.epoch_bytes = 0;
        self.trims += 1;
        for idx in TRIM_FROM_CLASS..REGION_CLASS {
            let capacity = class_capacity(idx);
            let span = span_len(capacity);
            while self.cold[idx] < self.low_water[idx] {
                self.pages_given_back += range().drop_pages(self.free_lists[idx][self.cold[idx]], span);
                self.cold[idx] += 1;
            }
            self.low_water[idx] = self.free_lists[idx].len();
        }
    }

    fn in_use_bytes(&self) -> usize {
        self.block_bytes + self.binary_bytes.max(0) as usize + self.embedded_chunk_bytes.max(0) as usize
    }

    fn record_peak(&mut self) {
        let in_use = self.in_use_bytes();
        self.peak_in_use_bytes = self.peak_in_use_bytes.max(in_use);
    }

    fn free(&mut self, p: *mut u8, capacity: usize) {
        self.block_bytes -= capacity;
        let Some(idx) = pooled_class(capacity) else {
            give_back(p, capacity);
            return;
        };
        self.outstanding -= 1;
        self.idle_bytes += capacity;
        // The list keeps every block released to it; the epoch trim returns the
        // pages of the idle large ones.
        self.free_lists[idx].push(p);
    }

    /// A chunk of `len` bytes for a continuation region, aligned to
    /// `REGION_CHUNK_BYTES` and marked as a region chunk in the age table, whose
    /// contents are unspecified. A one-window chunk is recycled from the free
    /// list or the spill list, and a fresh batch is claimed when both are empty;
    /// a longer one, which holds a frame larger than a window, is an exact span
    /// of its own. Either way its bytes are in use. Chunks are not outstanding
    /// blocks.
    fn alloc_region_chunk(&mut self, len: usize) -> *mut u8 {
        self.block_bytes += len;
        self.record_peak();
        let p = if len == REGION_CHUNK_BYTES {
            self.take_chunk()
        } else {
            let p = range().take_span_aligned(len, REGION_CHUNK_BYTES);
            range().marked_region(p, len);
            p
        };
        poisoned(p, len)
    }

    fn take_chunk(&mut self) -> *mut u8 {
        match self.take_idle(REGION_CLASS, REGION_CHUNK_BYTES) {
            Some(p) => p,
            None => self
                .spill
                .take(REGION_CLASS)
                .unwrap_or_else(|| self.claim_chunk_batch()),
        }
    }

    /// Claim `REGION_BATCH_CHUNKS` chunks side by side, marked once for good,
    /// and answer the first. The rest rest on the free list, the next lowest
    /// address on top. A batch starts and ends on a window boundary, which is a
    /// granule boundary, so no granule holds a chunk and part of a heap block.
    fn claim_chunk_batch(&mut self) -> *mut u8 {
        self.claim_chunk_batch_in(range())
    }

    fn claim_chunk_batch_in(&mut self, range: &Reservation) -> *mut u8 {
        let bytes = REGION_BATCH_CHUNKS * REGION_CHUNK_BYTES;
        let (base, skipped) = range.claim_aligned_skipping(bytes, REGION_CHUNK_BYTES);
        debug_assert!(
            (base as usize).is_multiple_of(REGION_CHUNK_BYTES) && bytes.is_multiple_of(GRANULE),
            "a batch is whole windows and whole granules"
        );
        range.marked_region(base, bytes);
        self.free_lists[REGION_CLASS].extend(
            (1..REGION_BATCH_CHUNKS)
                .rev()
                // SAFETY: each chunk lies inside the batch just claimed.
                .map(|chunk| unsafe { base.add(chunk * REGION_CHUNK_BYTES) }),
        );
        self.idle_bytes += (REGION_BATCH_CHUNKS - 1) * REGION_CHUNK_BYTES;
        // SAFETY: the skipped bytes lie just before the batch, in the range.
        self.rest_padding(range, unsafe { base.sub(skipped) }, skipped);
        base
    }

    /// Dispose of the `len` fresh bytes starting at `p` that a claim skipped. When `len` is
    /// exactly the span of a pooled class they rest on that class's free list
    /// as a block that class has freed, with no lock; any other length joins
    /// the free spans. No bytes is nothing to dispose of.
    fn rest_padding(&mut self, range: &Reservation, p: *mut u8, len: usize) {
        match padding_class(len) {
            Some(idx) => self.rest_fresh_block(range, p, idx),
            None => range.give_skipped(p, len),
        }
    }

    /// Rest the fresh span at `p`, the span of class `idx`, as an idle block of
    /// that class. Its table bytes read zero, as a block never made does; it
    /// was never handed out, so only the idle bytes change.
    fn rest_fresh_block(&mut self, range: &Reservation, p: *mut u8, idx: usize) {
        let capacity = class_capacity(idx);
        range.debug_assert_fresh(p, span_len(capacity));
        self.free_lists[idx].push(p);
        self.idle_bytes += capacity;
    }

    /// Take back a chunk of `len` bytes: a one-window chunk rests on the free
    /// list with its mark, and a longer one's span returns to the span list
    /// with its mark cleared.
    fn free_region_chunk(&mut self, p: *mut u8, len: usize) {
        self.block_bytes -= len;
        if len != REGION_CHUNK_BYTES {
            give_back_region_chunk(p, len);
            return;
        }
        self.idle_bytes += len;
        self.free_lists[REGION_CLASS].push(p);
    }

    /// Hand every resting block to the spill list: each free list's storage
    /// moves whole, so no pointer is copied and no capacity stays behind.
    fn spill_all(&mut self) {
        self.spill.receive(&mut self.free_lists);
        self.cold = [0; CLASSES];
        self.low_water = [0; CLASSES];
        self.idle_bytes = 0;
    }
}

/// The pooled blocks of exited threads, by class: per class, the free lists
/// the threads exited with (and blocks released after) in the order they came.
/// The process has one, `SPILL`; a pool is handed the list it spills to.
struct SpillList {
    classes: Mutex<[Vec<Vec<*mut u8>>; CLASSES]>,
    /// How many blocks the list holds, so a pool with nothing spilled to take
    /// never locks.
    blocks: AtomicUsize,
}

// The blocks are spans of the process's range, owned by no thread.
unsafe impl Sync for SpillList {}

static SPILL: SpillList = SpillList::new();

impl SpillList {
    const fn new() -> Self {
        Self {
            classes: Mutex::new([const { Vec::new() }; CLASSES]),
            blocks: AtomicUsize::new(0),
        }
    }

    /// Takes every non-empty list in `free_lists`, whole.
    fn receive(&self, free_lists: &mut [Vec<*mut u8>; CLASSES]) {
        let mut classes = self.classes.lock().unwrap();
        for (idx, list) in free_lists.iter_mut().enumerate() {
            if list.is_empty() {
                continue;
            }
            self.blocks.fetch_add(list.len(), Ordering::Relaxed);
            classes[idx].push(std::mem::take(list));
        }
    }

    fn take(&self, class: usize) -> Option<*mut u8> {
        if self.blocks.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let lists = &mut self.classes.lock().unwrap()[class];
        let list = lists.last_mut()?;
        let p = list.pop();
        if list.is_empty() {
            lists.pop();
        }
        self.blocks.fetch_sub(1, Ordering::Relaxed);
        p
    }

    fn add(&self, class: usize, p: *mut u8) {
        let lists = &mut self.classes.lock().unwrap()[class];
        match lists.last_mut() {
            Some(list) => list.push(p),
            None => lists.push(vec![p]),
        }
        self.blocks.fetch_add(1, Ordering::Relaxed);
    }
}

/// A block released with no pool to take it: a pooled one goes to the spill
/// list with its mark as it is, any other one's span to the span list with its
/// mark cleared.
fn give_back(p: *mut u8, capacity: usize) {
    match pooled_class(capacity) {
        Some(class) => SPILL.add(class, p),
        None => {
            let span = span_len(capacity);
            range().released_exact(p, span);
            range().give_span(p, span);
        }
    }
}

/// A region chunk released with no pool to take it: a one-window chunk goes to
/// the spill list with its mark as it is, a longer one's span to the span list
/// with its mark cleared.
fn give_back_region_chunk(p: *mut u8, len: usize) {
    if len == REGION_CHUNK_BYTES {
        SPILL.add(REGION_CLASS, p);
    } else {
        range().released_exact(p, len);
        range().give_span(p, len);
    }
}

/// The byte a handed-out block is filled with in debug builds, so a read of
/// memory the heap has not written sees an implausible value, not a lucky zero.
#[cfg(debug_assertions)]
pub(crate) const UNWRITTEN_BYTE: u8 = 0xA5;

/// `p`, a block the heap has not yet written: filled with `UNWRITTEN_BYTE` in
/// debug builds, untouched in release builds.
#[cfg(debug_assertions)]
pub(crate) fn poisoned(p: *mut u8, capacity: usize) -> *mut u8 {
    unsafe { write_bytes(p, UNWRITTEN_BYTE, capacity) };
    p
}

#[cfg(not(debug_assertions))]
pub(crate) fn poisoned(p: *mut u8, _capacity: usize) -> *mut u8 {
    p
}

impl Drop for BlockPool {
    fn drop(&mut self) {
        // At thread exit (or test teardown), the cached blocks go to the spill list.
        self.spill_all();
    }
}

thread_local! {
    static BLOCK_POOL: RefCell<BlockPool> = const { RefCell::new(BlockPool::new(&SPILL)) };
}

/// A block of `capacity` bytes that is `age` from the moment it exists.
pub(super) fn pool_alloc(capacity: usize, age: Age) -> *mut u8 {
    BLOCK_POOL.with(|p| p.borrow_mut().alloc(capacity, age))
}

/// An empty block asked at `capacity` that holds at least `holds` bytes, the
/// object it is taken for, for data that climbs through blocks as it fills (a
/// young tip, a to-space), taken at `BlockPool::warm_capacity`: resident pages
/// before fresh ones, whose every page faults on first touch. Below the
/// trimmed classes, exactly `pool_alloc` of its own class.
pub(super) fn pool_alloc_warm(capacity: usize, holds: usize, age: Age) -> Block {
    let capacity = if capacity < TRIM_FROM_CAPACITY {
        capacity
    } else {
        BLOCK_POOL.with(|p| p.borrow().warm_capacity(capacity, holds, age))
    };
    let start = pool_alloc(capacity, age);
    Block {
        start,
        top: start,
        capacity,
    }
}

/// Returns a block to the pool. If the TLS pool has
/// already been dropped (thread teardown ordering), the block goes straight to
/// the spill list or span list: it leaks nothing, just bypasses the cache.
pub(super) fn pool_free(p: *mut u8, capacity: usize) {
    let result = BLOCK_POOL.try_with(|pool| pool.borrow_mut().free(p, capacity));
    if result.is_err() {
        give_back(p, capacity);
    }
}

/// Test-only: hands every cached block in the per-thread pool to the spill
/// list. Used to assert pool occupancy in acceptance tests; not called from
/// the runtime hot path.
#[cfg(test)]
pub fn pool_drain_for_test() {
    BLOCK_POOL.with(|pool| {
        pool.borrow_mut().spill_all();
    });
}

/// Pooled blocks this thread's pool has handed out and not had returned. Zero
/// once every heap and gift segment the thread created has been dropped. Exact
/// blocks, above the table, are spans of their own and are not counted.
pub fn pool_outstanding_blocks() -> usize {
    BLOCK_POOL.with(|pool| pool.borrow().outstanding)
}

/// Total cached blocks across all pooled capacities.
pub fn pool_total_cached_blocks() -> usize {
    BLOCK_POOL.with(|pool| pool.borrow().free_lists.iter().map(|l| l.len()).sum())
}

/// The bytes this thread's runtime holds right now, and the most it has held.
pub fn pool_footprint() -> Footprint {
    BLOCK_POOL.with(|pool| {
        let pool = pool.borrow();
        Footprint {
            in_use_bytes: pool.in_use_bytes(),
            idle_bytes: pool.idle_bytes,
            peak_in_use_bytes: pool.peak_in_use_bytes,
            trims: pool.trims,
            pages_given_back: pool.pages_given_back,
        }
    })
}

/// An off-heap binary block of `bytes` bytes (header, bytes and trailing NUL)
/// came into existence: its bytes are in use until `binary_buffer_freed`.
pub(crate) fn binary_buffer_allocated(bytes: usize) {
    BLOCK_POOL.with(|pool| {
        let mut pool = pool.borrow_mut();
        pool.binary_bytes += bytes as isize;
        pool.record_peak();
    });
}

/// An off-heap binary block of `bytes` bytes was freed, on any thread. A
/// thread whose pool is already torn down has nothing left to count.
pub(crate) fn binary_buffer_freed(bytes: usize) {
    let _ = BLOCK_POOL.try_with(|pool| pool.borrow_mut().binary_bytes -= bytes as isize);
}

/// A chunk of `len` bytes for a continuation region, `len` a whole number of
/// windows: aligned to `REGION_CHUNK_BYTES` and a region chunk in the age
/// table, in use until `region_chunk_give`.
pub(crate) fn region_chunk_take(len: usize) -> *mut u8 {
    BLOCK_POOL.with(|pool| pool.borrow_mut().alloc_region_chunk(len))
}

/// Return a chunk `region_chunk_take` made. A region lives and dies with its
/// process on one scheduler thread (a process is not `Send`), so the chunk
/// returns to the pool that handed it out, as a heap block does, and the
/// unsigned counters never go below zero. As `pool_free`, a thread whose pool
/// is already torn down hands it to the spill list or the span list. In debug
/// builds the chunk is filled with `UNWRITTEN_BYTE` first, so a frame read
/// after its chunk was given back sees an implausible value, not its old words.
pub(crate) fn region_chunk_give(p: *mut u8, len: usize) {
    let p = poisoned(p, len);
    let result = BLOCK_POOL.try_with(|pool| pool.borrow_mut().free_region_chunk(p, len));
    if result.is_err() {
        give_back_region_chunk(p, len);
    }
}

/// A region chunk of `bytes` bytes in a process shell's own allocation came into
/// existence: its bytes are in use until `embedded_chunk_freed`.
pub(crate) fn embedded_chunk_allocated(bytes: usize) {
    BLOCK_POOL.with(|pool| {
        let mut pool = pool.borrow_mut();
        pool.embedded_chunk_bytes += bytes as isize;
        pool.record_peak();
    });
}

/// An embedded chunk of `bytes` bytes was freed, on any thread.
pub(crate) fn embedded_chunk_freed(bytes: usize) {
    let _ = BLOCK_POOL.try_with(|pool| pool.borrow_mut().embedded_chunk_bytes -= bytes as isize);
}

#[cfg(test)]
#[path = "block_pool_test.rs"]
mod block_pool_test;
