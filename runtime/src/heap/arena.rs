//! The reserved range every heap block lives in, and the age table beside it.
//!
//! One range of address space is reserved for the whole process, `PROT_NONE`,
//! and committed read-write in chunks as the bump reaches them. A heap block
//! is a span of it: a granule-aligned run of whole granules. A table holds one
//! byte per granule, and a granule reads young when its byte is `YOUNG`: its
//! block an allocation is filling or has filled since the last collection,
//! or a gift's block that no collection has seen. Every other granule (an old
//! block's, an unused one's) reads zero, or `OLD` in a debug build. Whether an
//! object is young is therefore a shift and a byte load from its address, and
//! one bit test of the byte.
//!
//! The range grows instead of capping. The first chunk is reserved at a high
//! address (`RANGE_HINT`) with nothing mapped above it, and when the bump
//! reaches the end the next chunk is reserved at exactly the end address, so
//! the range stays one run and `(addr - base)` stays the whole test. The table
//! grows the same way, from its own hint. A chunk that lands anywhere else is a
//! panic naming the reserved size and the bytes claimed; there is no fallback.
//!
//! The byte holds a second mark, `REGION`, on bit 1: the granule is in a chunk
//! of a continuation region. A region chunk is `REGION_CHUNK_BYTES` long and
//! aligned to its size, so a span of chunks is claimed with `claim_aligned`,
//! which gives the bytes it skips to the free spans, or leaves them to the
//! caller (`claim_aligned_skipping`), which the pool uses to rest them as an idle block. Nothing but a chunk
//! shares a granule with a chunk: a span of chunks starts and ends on a window
//! boundary, which is a granule boundary, and has no slack after it, so the
//! address one past a chunk's last byte may be the first byte of a heap block.
//! A chunk never reads young (bit 0 stays clear), so a minor collection and the
//! writers that update an object in place treat it as not theirs; a major
//! collection asks `Reservation::region_at`, the same shift, load and bit test
//! as `young_at`, where a word may name a frame. A batch of one-window chunks
//! is a pooled span marked once for good, free or in use; a longer chunk is an
//! exact span, marked when it is made and cleared when it is released.
//!
//! No heap block's end is another block's start: every span runs 16 to 32 bytes
//! past its block's capacity (`span_len`), and the next span begins after that
//! slack. The address one past a block's last byte therefore never lies in
//! another block, and "this frame ends at the bump pointer", which frame
//! release tests to pop the newest frame, can only hold inside one block.
//!
//! Blocks never share a granule, so a table byte has one owner at a time: the
//! thread whose heap holds the block. A span is typed for good by how it is
//! first claimed. A pooled span (a table capacity, or a multiple of 16 below
//! the first) is claimed for one capacity and only ever holds a block of that
//! capacity, at that address: it is never split, merged or resized, so all its
//! table bytes are always equal. A block takes its mark when it is made by
//! reading the byte under its first granule, and writes the span only when that
//! byte is not already the mark it wants; a released pooled block leaves its
//! bytes as they are. An exact or huge span comes from the span list, which
//! splits and rejoins, so it keeps the stricter discipline: a young exact block
//! writes its mark when it is made and clears it when it is released, and a
//! free span's table bytes are all zero.
//!
//! Nothing reads the age of a free block: `Reservation::young_at`, `FromSpace::moves`
//! and `assert_classified` are asked only about addresses of live objects (a
//! live frame, a pointer a live object holds, an object just written), and a
//! block is released only once nothing live points into it. A free pooled block
//! therefore reads as it was last made, which a debug build's `in_block` cannot
//! tell from a live block.
//!
//! A debug build also records `OLD` under an old block, on bit 2, so that a
//! check can tell a block from the absence of one (`in_block`); that byte is
//! never read as youth, because youth is bit 0 and `OLD` leaves it clear. In a
//! release build `OLD` is zero.
//!
//! The table answers "kept" for every writer. A collection copies what it keeps
//! into old blocks, and a minor collection never looks inside an old object, so
//! a write that makes an old object point at a young one would go unseen. A
//! writer that updates an object in place therefore asks the table first and
//! copies an old object instead (`Reservation::young_at`; compiled code reads
//! the same byte through `Reservation::age_bias`).
//!
//! Off-heap binaries, resources, static literals and the first chunk of each
//! process (which lies in its shell's allocation) are the system allocator's
//! and lie outside the range.

use std::collections::BTreeMap;
use std::ptr::write_bytes;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

/// The table's granule is `1 << GRANULE_SHIFT` bytes: 32.
pub(super) const GRANULE_SHIFT: u32 = 5;

/// Bytes of address space one table byte describes.
pub(super) const GRANULE: usize = 1 << GRANULE_SHIFT;

/// The span a block of `bytes` capacity occupies: whole granules, with 16 to
/// 32 bytes of slack past the capacity. The slack holds no object, so a
/// block's end is never the start of the span after it.
pub(super) const fn span_len(bytes: usize) -> usize {
    (bytes + GRANULE) & !(GRANULE - 1)
}

/// How old a block is when it is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Age {
    /// Allocation fills the block, or it is a gift's block that no collection
    /// has seen.
    Young,
    /// A collection made the block.
    Old,
}

/// The table byte under a young block's granules. Youth is bit 0 of the byte,
/// so asking it is one bit test.
const YOUNG: u8 = 1;

/// The table byte under a region chunk's granules. Bit 1 says the granule is
/// in a chunk of a continuation region; bit 0 is clear, so a chunk never reads
/// young.
const REGION: u8 = 2;

/// The table byte under an old block's granules, in a debug build. Its bit 0
/// is clear: an old block never reads young.
#[cfg(debug_assertions)]
const OLD: u8 = 4;

/// The size of a chunk the process asks for first, and the least it settles
/// for when the system refuses. The kernel's work to set up and tear down a
/// mapping grows with its size, about 7,000 instructions per GiB on macOS
/// whether or not a page is ever touched, so the first chunk is the heap a
/// small process may hold, not more; the range grows by chunks of the size the
/// first one got.
const CHUNK_MAX: usize = 16 << 30;
const CHUNK_MIN: usize = 4 << 30;

/// Where the first chunk of the range and of the table are asked for: high in
/// the address space, where the system maps nothing for a long way above (the
/// system's own allocations sit far below or far above). The range may grow to
/// `TABLE_HINT - RANGE_HINT` bytes before it meets the table.
const RANGE_HINT: usize = 0x2000_0000_0000;
const TABLE_HINT: usize = 0x3000_0000_0000;

/// The unit in which the range and its table become read-write. A multiple of
/// the page size times the granule for every page size and granule the runtime
/// supports.
const COMMIT_CHUNK: usize = 64 << 20;

/// One reserved range, its age table, and the bump and span list that hand out
/// spans of it.
pub(crate) struct Reservation {
    base: usize,
    /// The table's first byte, which describes the range's first granule. The
    /// table is reserved and grows with the range: `reserved >> GRANULE_SHIFT`
    /// bytes of it are mapped.
    table: *mut AtomicU8,
    /// `table - (base >> GRANULE_SHIFT)`, wrapping: the address that, plus an
    /// object's address shifted right by `GRANULE_SHIFT`, is the object's
    /// table byte. The range's base and the table's start never move, so it is
    /// constant for the process, and a reader finds a granule's byte with one
    /// shift and one load.
    biased: usize,
    /// The bytes added each time the range grows.
    chunk: usize,
    /// Bytes of the range, from `base`, that are reserved. Only grows.
    reserved: AtomicUsize,
    grow_lock: Mutex<()>,
    page: usize,
    /// Bytes of the range handed out by the bump, from `base`.
    claimed: AtomicUsize,
    /// Bytes of the range, from `base`, that are read-write.
    committed: AtomicUsize,
    commit_lock: Mutex<()>,
    spans: Mutex<FreeSpans>,
}

// SAFETY: the pointers name mappings owned for the reservation's life. A table
// byte is written only by the thread that owns the block over its granule, and
// is read and written as an atomic.
unsafe impl Send for Reservation {}
unsafe impl Sync for Reservation {}

static RANGE: OnceLock<Reservation> = OnceLock::new();

/// Compiled code tags a heap address with OR alone, so no address in the range
/// may have a bit in the literal bit or above it: the range ends at or below
/// the end of a ref word's address field.
#[cfg(debug_assertions)]
fn assert_range_ends_below_the_literal_bit(end: usize) {
    let limit = crate::any_value::ref_word::ADDRESS_MASK + 1;
    assert!(
        (end as u64) <= limit,
        "heap range ends at {end:#x}, past {limit:#x}: compiled code tags a fresh address with OR alone, \
         so every heap address must lie within the address field of a ref word"
    );
}

/// A destination holds its cell's address under a selector, so every address
/// it can name lies below the selector.
#[cfg(debug_assertions)]
fn assert_range_ends_below_the_destination_selector(end: usize) {
    let limit = super::destination::FieldDestination::ADDRESS_MASK + 1;
    assert!(
        (end as u64) <= limit,
        "heap range ends at {end:#x}, past {limit:#x}: a destination names a heap cell by an address \
         below its selector, so every heap address must lie below it"
    );
}

/// What every range the heap holds must satisfy.
#[cfg(debug_assertions)]
fn assert_range_ends_within_the_words_that_name_it(end: usize) {
    assert_range_ends_below_the_literal_bit(end);
    assert_range_ends_below_the_destination_selector(end);
}

/// The process's range, reserved on first use.
pub(crate) fn range() -> &'static Reservation {
    RANGE.get_or_init(Reservation::reserve_largest)
}

impl Reservation {
    /// The largest first chunk the system grants, halving from `CHUNK_MAX` to
    /// `CHUNK_MIN`; a refusal of the least is fatal.
    fn reserve_largest() -> Reservation {
        let mut chunk = CHUNK_MAX;
        loop {
            match Reservation::reserve(chunk, RANGE_HINT, TABLE_HINT) {
                Ok(reservation) => return reservation,
                Err(_) if chunk > CHUNK_MIN => chunk /= 2,
                Err(error) => {
                    panic!("heap range: the system refused to reserve {chunk} bytes of address space: {error}")
                }
            }
        }
    }

    /// Reserve a first chunk of `chunk` bytes (a multiple of `COMMIT_CHUNK`)
    /// of address space, and the table for it, both inaccessible until
    /// committed, asking for them at the hints. Where the system puts them
    /// when a hint is taken is its choice; growing is what insists on an
    /// address.
    pub(super) fn reserve(chunk: usize, range_hint: usize, table_hint: usize) -> Result<Reservation, std::io::Error> {
        assert!(chunk.is_multiple_of(COMMIT_CHUNK), "a chunk is whole commit chunks");
        let base = map_inaccessible(range_hint, chunk, false)?;
        #[cfg(debug_assertions)]
        assert_range_ends_within_the_words_that_name_it(base + chunk);
        let table = match map_inaccessible(table_hint, chunk >> GRANULE_SHIFT, false) {
            Ok(table) => table,
            Err(error) => {
                unsafe { libc::munmap(base as *mut libc::c_void, chunk) };
                return Err(error);
            }
        };
        Ok(Reservation {
            base,
            table: table as *mut AtomicU8,
            biased: table.wrapping_sub(base >> GRANULE_SHIFT),
            chunk,
            reserved: AtomicUsize::new(chunk),
            grow_lock: Mutex::new(()),
            page: unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize,
            claimed: AtomicUsize::new(0),
            committed: AtomicUsize::new(0),
            commit_lock: Mutex::new(()),
            spans: Mutex::new(FreeSpans::new()),
        })
    }

    #[cfg(test)]
    /// The bytes the bump has handed out.
    pub(super) fn claimed_bytes(&self) -> usize {
        self.claimed.load(Ordering::Relaxed)
    }

    #[cfg(test)]
    /// The bytes of freed spans waiting for reuse.
    pub(super) fn free_span_bytes(&self) -> usize {
        self.spans.lock().unwrap().total()
    }

    /// Whether `p` lies in the range.
    #[inline]
    pub(super) fn contains(&self, p: *const u8) -> bool {
        (p as usize).wrapping_sub(self.base) < self.reserved.load(Ordering::Relaxed)
    }

    /// Whether `p` lies in a young block, for a test: `young_at` from this
    /// range's bias, with `p` checked to lie in the range.
    #[cfg(test)]
    pub(crate) fn is_young(&self, p: *const u8) -> bool {
        assert!(self.contains(p), "{p:p} is outside the heap range");
        Self::young_at(self.biased, p)
    }

    /// Whether `p` lies in a young block, given the range's `age_bias`: one
    /// shift, one byte load and one bit test. The one question the collector,
    /// the writers that update an object in place and the debug asserts ask of
    /// age, from the bias their heap holds, so it reaches no global; compiled
    /// code emits the same three steps. `p` must lie in the range: a heap
    /// object, never a literal (whose address word carries the literal bit)
    /// and never the system allocator's, or the load reads past the table.
    /// The caller's literal bit is the bounds check.
    #[inline(always)]
    pub(crate) fn young_at(age_bias: usize, p: *const u8) -> bool {
        let byte = unsafe { &*(age_bias.wrapping_add(p as usize >> GRANULE_SHIFT) as *const AtomicU8) };
        byte.load(Ordering::Relaxed) & YOUNG != 0
    }

    /// The biased table address a heap hands to compiled code: its byte at
    /// `(address >> GRANULE_SHIFT) + age_bias` has bit 0 set when the address
    /// is young.
    pub(crate) fn age_bias(&self) -> usize {
        self.biased
    }

    /// Whether `p` lies in a chunk of a continuation region, given the range's
    /// `age_bias`: one shift, one byte load and one bit test, as `young_at`.
    /// `p` must lie in the range, as `young_at` requires.
    #[inline(always)]
    pub(crate) fn region_at(age_bias: usize, p: *const u8) -> bool {
        let byte = unsafe { &*(age_bias.wrapping_add(p as usize >> GRANULE_SHIFT) as *const AtomicU8) };
        byte.load(Ordering::Relaxed) & REGION != 0
    }

    /// Whether `p` lies in the range and in a region chunk.
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn in_region_chunk(&self, p: *const u8) -> bool {
        self.contains(p) && Self::region_at(self.biased, p)
    }

    /// Whether `p` lies in a block, young or old: for a debug check that the
    /// literal bit and the address agree. A region chunk is not a block.
    #[cfg(debug_assertions)]
    pub(super) fn in_block(&self, p: *const u8) -> bool {
        self.contains(p) && self.table_byte(p) & (YOUNG | OLD) != 0
    }

    #[inline]
    fn table_byte(&self, p: *const u8) -> u8 {
        debug_assert!(self.contains(p), "{p:p} is outside the heap range");
        unsafe { (*(self.biased.wrapping_add(p as usize >> GRANULE_SHIFT) as *const AtomicU8)).load(Ordering::Relaxed) }
    }

    /// The table byte a block of age `age` reads: `YOUNG` for a young block,
    /// and for an old one zero, or `OLD` in a debug build.
    fn mark(age: Age) -> u8 {
        match age {
            Age::Young => YOUNG,
            #[cfg(debug_assertions)]
            Age::Old => OLD,
            #[cfg(not(debug_assertions))]
            Age::Old => 0,
        }
    }

    /// Record that the pooled span at `p` is a block of age `age`, made just
    /// now. The span is whole granules owned by the caller, so no other thread
    /// reads or writes these table bytes, and they are all equal (a pooled
    /// span is one capacity for good), so the byte under the first granule
    /// says what all of them say: the span is written only when that is not
    /// the wanted mark. A block whose last life had the same age writes
    /// nothing.
    pub(super) fn made_pooled(&self, p: *mut u8, span: usize, age: Age) {
        self.debug_assert_one_mark(p, span);
        let wanted = Self::mark(age);
        if self.table_byte(p) != wanted {
            self.write(p, span, wanted);
        }
    }

    /// Record that the exact or huge span at `p` is a block of age `age`, made
    /// just now. Its table bytes are all zero (see `released_exact`), so only a
    /// young block, or a debug build's record of an old one, writes.
    pub(super) fn made_exact(&self, p: *mut u8, span: usize, age: Age) {
        self.debug_assert_one_mark(p, span);
        debug_assert_eq!(self.table_byte(p), 0, "a span from the span list is unmarked");
        let wanted = Self::mark(age);
        if wanted != 0 {
            self.write(p, span, wanted);
        }
    }

    /// Record that the block over the exact or huge span at `p` is released.
    /// The span goes back to the span list, which may split it or join it to a
    /// neighbour, so its table bytes are cleared (a young block's, and in a
    /// debug build an old block's record): the first granule says whether
    /// there is anything to clear.
    pub(super) fn released_exact(&self, p: *mut u8, span: usize) {
        if self.table_byte(p) != 0 {
            self.write(p, span, 0);
        }
    }

    /// Record that the span at `p` is memory of region chunks: its table bytes
    /// are `REGION` from now until a released exact span clears them. They read
    /// zero before, which holds for a fresh claim and for a span from the span
    /// list. A pooled batch keeps the mark for good, free or in use: a pooled
    /// span is one class at one address for its life, and nothing reads the age
    /// of a free chunk.
    pub(super) fn marked_region(&self, p: *mut u8, span: usize) {
        debug_assert_eq!(self.table_byte(p), 0, "a span of chunks starts unmarked");
        self.debug_assert_one_mark(p, span);
        self.write(p, span, REGION);
    }

    /// Debug: every table byte under the span is the same as the first. This
    /// is what lets one byte decide for the whole of a pooled span, and what
    /// leaves the first granule's byte enough for an exact span.
    fn debug_assert_one_mark(&self, p: *mut u8, span: usize) {
        #[cfg(debug_assertions)]
        {
            debug_assert!(self.contains(p) && span.is_multiple_of(GRANULE));
            let first = (p as usize - self.base) >> GRANULE_SHIFT;
            let bytes =
                unsafe { std::slice::from_raw_parts(self.table.add(first) as *const u8, span >> GRANULE_SHIFT) };
            debug_assert!(
                bytes.iter().all(|&byte| byte == bytes[0]),
                "the table under the {span}-byte span at {p:p} is not one mark"
            );
        }
        #[cfg(not(debug_assertions))]
        let _ = (p, span);
    }

    fn write(&self, p: *mut u8, span: usize, byte: u8) {
        debug_assert!(self.contains(p) && span.is_multiple_of(GRANULE));
        debug_assert!((p as usize - self.base).is_multiple_of(GRANULE));
        #[cfg(test)]
        if byte == YOUNG || self.table_byte(p) == YOUNG {
            YOUNG_MARK_BYTES.with(|bytes| bytes.set(bytes.get() + (span >> GRANULE_SHIFT)));
        }
        let first = (p as usize - self.base) >> GRANULE_SHIFT;
        unsafe { write_bytes(self.table.add(first) as *mut u8, byte, span >> GRANULE_SHIFT) };
    }

    /// A fresh span of `span` bytes from the bump, growing the range when the
    /// bump reaches its end. It reads not young.
    pub(super) fn claim(&self, span: usize) -> *mut u8 {
        debug_assert!(span != 0 && span.is_multiple_of(GRANULE));
        let offset = loop {
            let reserved = self.reserved.load(Ordering::Acquire);
            let claimed = self
                .claimed
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |claimed| {
                    claimed.checked_add(span).filter(|&end| end <= reserved)
                });
            match claimed {
                Ok(offset) => break offset,
                Err(claimed) => self.grow(claimed.saturating_add(span)),
            }
        };
        self.commit_to(offset + span);
        (self.base + offset) as *mut u8
    }

    /// A fresh span of `span` bytes from the bump whose address is a multiple of
    /// `align`. The bytes skipped to reach the alignment join the free spans, so
    /// that a later exact block can use them.
    pub(super) fn claim_aligned(&self, span: usize, align: usize) -> *mut u8 {
        let (p, skipped) = self.claim_aligned_skipping(span, align);
        // SAFETY: the skipped bytes lie just before the span at `p`, in the range.
        self.give_skipped(unsafe { p.sub(skipped) }, skipped);
        p
    }

    /// `claim_aligned` that leaves the bytes it skipped to the caller: the
    /// span at `p`, and how many bytes just before it the bump passed over.
    /// Those bytes are fresh, unmarked and unshared. The span and its start are
    /// whole granules (`align` is a multiple of the granule), so no granule
    /// holds the end of one claim and the start of the next.
    pub(super) fn claim_aligned_skipping(&self, span: usize, align: usize) -> (*mut u8, usize) {
        debug_assert!(span != 0 && span.is_multiple_of(GRANULE));
        debug_assert!(align.is_power_of_two() && align.is_multiple_of(GRANULE));
        let start_of = |claimed: usize| (self.base + claimed).next_multiple_of(align) - self.base;
        let (claimed, offset) = loop {
            let reserved = self.reserved.load(Ordering::Acquire);
            let claimed = self
                .claimed
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |claimed| {
                    start_of(claimed).checked_add(span).filter(|&end| end <= reserved)
                });
            match claimed {
                Ok(claimed) => break (claimed, start_of(claimed)),
                Err(claimed) => self.grow(start_of(claimed).saturating_add(span)),
            }
        };
        self.commit_to(offset + span);
        ((self.base + offset) as *mut u8, offset - claimed)
    }

    /// Add the `len` bytes a claim skipped, which start at `start`, to the
    /// free spans.
    pub(super) fn give_skipped(&self, start: *mut u8, len: usize) {
        if len > 0 {
            self.spans.lock().unwrap().give(start as usize, len);
        }
    }

    /// Debug: the span at `p` is whole granules from the range's base and
    /// nothing has marked it, which is how the bump leaves it. A pooled span
    /// made from it reads as a block never made.
    pub(super) fn debug_assert_fresh(&self, p: *mut u8, span: usize) {
        debug_assert!(
            (p as usize - self.base).is_multiple_of(GRANULE),
            "{p:p} is not on a granule of the range"
        );
        self.debug_assert_one_mark(p, span);
        debug_assert_eq!(self.table_byte(p), 0, "a span from the bump is unmarked");
    }

    /// Reserve chunks, each at exactly the end of the last, until the range
    /// reaches `end` bytes from the base; the table grows with it. Another
    /// thread may have grown it already.
    fn grow(&self, end: usize) {
        let _guard = self.grow_lock.lock().unwrap();
        loop {
            let reserved = self.reserved.load(Ordering::Acquire);
            if reserved >= end {
                return;
            }
            let claimed = self.claimed.load(Ordering::Relaxed);
            self.reserve_next(self.base + reserved, self.chunk, "range", reserved, claimed);
            self.reserve_next(
                self.table as usize + (reserved >> GRANULE_SHIFT),
                self.chunk >> GRANULE_SHIFT,
                "table",
                reserved,
                claimed,
            );
            #[cfg(debug_assertions)]
            assert_range_ends_within_the_words_that_name_it(self.base + reserved + self.chunk);
            self.reserved.store(reserved + self.chunk, Ordering::Release);
        }
    }

    /// Reserve `bytes` at exactly `at`, or panic: the range is one run, and
    /// there is nowhere else to put the rest of it.
    fn reserve_next(&self, at: usize, bytes: usize, what: &str, reserved: usize, claimed: usize) {
        if let Err(error) = map_inaccessible(at, bytes, true) {
            panic!(
                "heap range cannot grow: {reserved} bytes reserved, {claimed} claimed;                  the next {bytes} bytes of the {what} belong at {at:#x}: {error}"
            );
        }
    }

    /// A span of `span` bytes for a block the pool does not recycle: a freed
    /// span when one is big enough, a fresh one otherwise.
    pub(super) fn take_span(&self, span: usize) -> *mut u8 {
        let reused = self.spans.lock().unwrap().take(span);
        match reused {
            Some(addr) => addr as *mut u8,
            None => self.claim(span),
        }
    }

    /// `take_span` for a span whose address is a multiple of `align`.
    pub(super) fn take_span_aligned(&self, span: usize, align: usize) -> *mut u8 {
        let reused = self.spans.lock().unwrap().take_aligned(span, align);
        match reused {
            Some(addr) => addr as *mut u8,
            None => self.claim_aligned(span, align),
        }
    }

    /// Take back a span of `span` bytes at `p`: its pages return to the
    /// operating system and the span joins the free spans.
    pub(super) fn give_span(&self, p: *mut u8, span: usize) {
        self.drop_pages(p, span);
        self.spans.lock().unwrap().give(p as usize, span);
    }

    /// Return the pages of the span at `p` to the operating system, and say how
    /// many there were. They read as zeros, and become resident again as they
    /// are touched.
    pub(super) fn drop_pages(&self, p: *mut u8, span: usize) -> usize {
        let Some((start, bytes)) = inner_pages(p as usize, span, self.page) else {
            return 0;
        };
        discard_pages(start, bytes);
        bytes / self.page
    }

    /// Make the range readable and writable up to `end` bytes from the base,
    /// and the table with it.
    fn commit_to(&self, end: usize) {
        if self.committed.load(Ordering::Acquire) >= end {
            return;
        }
        let _guard = self.commit_lock.lock().unwrap();
        let from = self.committed.load(Ordering::Acquire);
        if from >= end {
            return;
        }
        let to = end.next_multiple_of(COMMIT_CHUNK);
        make_accessible(self.base + from, to - from);
        make_accessible(
            self.table as usize + (from >> GRANULE_SHIFT),
            (to - from) >> GRANULE_SHIFT,
        );
        self.committed.store(to, Ordering::Release);
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        unsafe {
            let reserved = self.reserved.load(Ordering::Relaxed);
            libc::munmap(self.base as *mut libc::c_void, reserved);
            libc::munmap(self.table as *mut libc::c_void, reserved >> GRANULE_SHIFT);
        }
    }
}

#[cfg(test)]
thread_local! {
    /// How many table bytes this thread has written or cleared to make a block
    /// young or to take its youth away.
    static YOUNG_MARK_BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The table bytes this thread has written or cleared for youth.
#[cfg(test)]
pub(super) fn young_mark_bytes() -> usize {
    YOUNG_MARK_BYTES.with(|bytes| bytes.get())
}

/// `bytes` of address space mapped with no access and no swap reserved, at
/// `hint` when it is free. With `exact` the mapping must be at `hint`: Linux
/// is told not to replace what is there, and any other system's answer is
/// checked, and unmapped when it is elsewhere.
fn map_inaccessible(hint: usize, bytes: usize, exact: bool) -> Result<usize, std::io::Error> {
    #[cfg(target_os = "linux")]
    let placement = if exact { libc::MAP_FIXED_NOREPLACE } else { 0 };
    #[cfg(not(target_os = "linux"))]
    let placement = 0;
    let p = unsafe {
        libc::mmap(
            hint as *mut libc::c_void,
            bytes,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | placement,
            -1,
            0,
        )
    };
    if p == libc::MAP_FAILED {
        return Err(std::io::Error::last_os_error());
    }
    if exact && p as usize != hint {
        unsafe { libc::munmap(p, bytes) };
        return Err(std::io::Error::other(format!(
            "the system mapped it at {p:p}, not there"
        )));
    }
    Ok(p as usize)
}

fn make_accessible(addr: usize, bytes: usize) {
    let result = unsafe { libc::mprotect(addr as *mut libc::c_void, bytes, libc::PROT_READ | libc::PROT_WRITE) };
    assert_eq!(
        result,
        0,
        "heap range: the system refused to commit {bytes} bytes: {}",
        std::io::Error::last_os_error()
    );
}

/// The whole pages inside `[addr, addr + len)`.
fn inner_pages(addr: usize, len: usize, page: usize) -> Option<(usize, usize)> {
    let start = addr.next_multiple_of(page);
    let end = (addr + len) & !(page - 1);
    (end > start).then(|| (start, end - start))
}

/// Give `bytes` of whole pages at `addr` back to the operating system so that
/// the process no longer holds them, and the next touch reads zeros.
///
/// Linux drops them with `MADV_DONTNEED`. macOS has no madvise that does: its
/// `MADV_FREE_REUSABLE` takes the pages out of the physical footprint but
/// leaves them in the resident size, and `MADV_FREE_REUSE` puts the whole span
/// back in the footprint again whether or not it is touched. So the pages are
/// replaced with fresh anonymous ones by mapping over them, which keeps the
/// range's one run unbroken.
#[cfg(any(target_os = "macos", target_os = "ios"))]
fn discard_pages(addr: usize, bytes: usize) {
    let p = unsafe {
        libc::mmap(
            addr as *mut libc::c_void,
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED,
            -1,
            0,
        )
    };
    assert!(
        p != libc::MAP_FAILED,
        "heap range: replacing {bytes} bytes at {addr:#x} failed: {}",
        std::io::Error::last_os_error()
    );
}

#[cfg(not(any(target_os = "macos", target_os = "ios")))]
fn discard_pages(addr: usize, bytes: usize) {
    let result = unsafe { libc::madvise(addr as *mut libc::c_void, bytes, libc::MADV_DONTNEED) };
    assert_eq!(
        result,
        0,
        "heap range: madvise failed: {}",
        std::io::Error::last_os_error()
    );
}

/// The freed spans of blocks the pool does not recycle, by address, so that a
/// span freed beside another rejoins it.
struct FreeSpans {
    by_addr: BTreeMap<usize, usize>,
}

impl FreeSpans {
    const fn new() -> Self {
        Self {
            by_addr: BTreeMap::new(),
        }
    }

    #[cfg(test)]
    fn total(&self) -> usize {
        self.by_addr.values().sum()
    }

    /// The start of `span` bytes cut from the smallest free span that holds
    /// them, lowest address first among equals; the rest stays free.
    fn take(&mut self, span: usize) -> Option<usize> {
        let (&addr, &len) = self
            .by_addr
            .iter()
            .filter(|&(_, &len)| len >= span)
            .min_by_key(|&(&addr, &len)| (len, addr))?;
        self.by_addr.remove(&addr);
        if len > span {
            self.by_addr.insert(addr + span, len - span);
        }
        Some(addr)
    }

    /// The start of `span` bytes cut from the smallest free span that holds an
    /// `align`-aligned run of them, lowest address first among equals; the
    /// bytes before the run and after it stay free.
    fn take_aligned(&mut self, span: usize, align: usize) -> Option<usize> {
        let aligned = |addr: usize| addr.next_multiple_of(align);
        let (&addr, &len) = self
            .by_addr
            .iter()
            .filter(|&(&addr, &len)| aligned(addr) + span <= addr + len)
            .min_by_key(|&(&addr, &len)| (len, addr))?;
        let start = aligned(addr);
        self.by_addr.remove(&addr);
        if start > addr {
            self.by_addr.insert(addr, start - addr);
        }
        let end = start + span;
        if addr + len > end {
            self.by_addr.insert(end, addr + len - end);
        }
        Some(start)
    }

    /// Add the span `[addr, addr + len)`, joined to the free spans on either
    /// side of it.
    fn give(&mut self, addr: usize, len: usize) {
        let mut start = addr;
        let mut end = addr + len;
        if let Some((&before, &before_len)) = self.by_addr.range(..addr).next_back()
            && before + before_len == addr
        {
            self.by_addr.remove(&before);
            start = before;
        }
        if let Some(after_len) = self.by_addr.remove(&end) {
            end += after_len;
        }
        self.by_addr.insert(start, end - start);
    }
}

#[cfg(test)]
#[path = "arena_test.rs"]
mod arena_test;
