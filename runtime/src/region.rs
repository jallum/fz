//! The continuation region: where a process keeps the frames of its pending calls.
//!
//! A frame holds what a call's caller still needs, and a frame is resumed at
//! most once, last in and first out: when frame `F` resumes, every frame made
//! after `F` is dead. The region is the stack that fact makes. Releasing `F` is
//! one store of `top = F`, with no test of what lies above it.
//!
//! The region is a list of chunks, each `REGION_CHUNK_BYTES` and aligned to
//! that size, so the window a pointer lies in is the pointer with its low bits
//! cleared. A push fits when the frame's last byte lies in the same window as
//! `top`: compiled code reads no chunk header and no end word, only `top`
//! itself, so a pop that lands in an earlier chunk is the same one store. A
//! push that does not fit calls [`Region::push_slow`], which moves to the next
//! chunk. Chunks stay linked once made, so crossing back and forth takes a
//! chunk once.
//!
//! The bookkeeping of the list is in the chunks: each starts with a
//! `Header` that links it to its neighbours, and the frames follow it. The
//! process holds only `top`: the chunk `top` is in is `top` with its low bits
//! cleared.
//!
//! A frame ends at least 16 bytes short of its window's end, so `top` never
//! stands on the next window's first byte. A frame that is larger than a window
//! takes a chunk of its own, a whole number of windows long, and its end is in
//! a window that does not start the chunk. The chunk leaves `top` in its own
//! last 8 bytes instead, an address 8 modulo 16 that no frame's end has, and
//! writes its address there (`Chunk::top_after_first_frame`); every push after
//! that finds `top` past its window and takes the slow path.
//!
//! A process's first chunk is memory of the allocation its shell came in
//! ([`Region::on_embedded_chunk`]): its header says `embedded`, so no release
//! gives it back, and the first frame of a process, and of every later life of
//! its shell, costs no allocation. The `top` of a region built without one is
//! [`REGION_EMPTY_TOP`], which no frame fits after, and its first push takes a
//! chunk from the heap's block pool.
//!
//! Every other chunk is a block of the heap's block pool, in the heap's one
//! reserved range, so a region that crosses a chunk boundary never calls the
//! system allocator. A one-window chunk is a pooled block of its own class,
//! which sits at an address that is a multiple of its size; a chunk of several
//! windows, for a frame larger than one, is an aligned exact span. The age table
//! marks the span of every such chunk as a region chunk ([`REGION_CHUNK_BYTES`]
//! windows, never young), which is how a major collection tells a frame
//! pointer from a heap object. The chunks return to the pool when a shell is
//! dropped ([`Region::free_all`]), all but the first when a life ends
//! ([`Region::retire`]) and, past the one chunk after the current one, when
//! the process parks, is collected or exits ([`Region::trim`]). A chunk that
//! rests in the pool keeps
//! its pages.
//!
//! The collector never moves a frame. It walks the live frames as roots
//! ([`Region::walk_frames`]) and forwards their slots in place. A collection
//! moves every young object it reaches into an old block, so a frame it has
//! walked holds nothing a later minor collection moves, and the frame says so:
//! a frame is born unwalked, and the walk marks it (`WALKED`). The frames of a
//! region are a stack, so the walked frames are its oldest: a minor collection
//! walks the chunks from the newest and stops after the first chunk that held a
//! walked frame. A frame is written only while it is being pushed, so nothing
//! else can leave a walked frame holding a young reference.

use crate::any_value::closure_size;
use crate::heap::Generation;
use std::cell::Cell;

/// The log of a chunk's size. Compiled code and the runtime share this one
/// constant: the window test of a push is a shift by it.
pub const REGION_CHUNK_SHIFT: u32 = 9;
/// The size and alignment of a chunk, and of each window of a larger one.
pub const REGION_CHUNK_BYTES: usize = 1 << REGION_CHUNK_SHIFT;

/// The `top` of a region that owns no chunk. A push of any size ends at an
/// address that wrapped past it, in another window, so the first push always
/// takes the slow path.
pub const REGION_EMPTY_TOP: u64 = u64::MAX - 15;

/// The residue modulo 16 of the `top` of a region whose newest frame spans
/// windows. Frame ends are multiples of 16.
const OVERSIZE_TOP_RESIDUE: u64 = 8;

/// What a poisoned frame holds in every word: no ref, kind or code address.
pub const DEAD_FRAME_WORD: u64 = 0xDEAD_0000_0000_0008;

/// Bit 1 of a frame's header word: a collection has walked the frame and
/// forwarded its slots. The low nibble of a heap object's header is the
/// forwarding marker, and a frame is never forwarded, so the nibble is free
/// here. Every reader of a frame's layout shifts the nibble away
/// (`closure_flags`, `closure_arity`) or reads the header's high half
/// (`closure_denotation`), so no reader sees the mark. A push writes the
/// whole header word, so a frame is never born walked.
const WALKED: u64 = 0b10;

/// What one walk of a region did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameWalk {
    /// The frames handed to the visitor.
    pub walked: u64,
    /// The frames the walk read and skipped because an earlier walk had
    /// already walked them.
    pub passed_over: u64,
}

impl FrameWalk {
    pub(crate) fn plus(self, other: Self) -> Self {
        Self {
            walked: self.walked + other.walked,
            passed_over: self.passed_over + other.passed_over,
        }
    }
}

/// The frames of `[at, end)`, which hold whole frames, in the order they were pushed.
struct Frames {
    at: u64,
    end: u64,
}

impl Frames {
    /// # Safety
    ///
    /// `[at, end)` holds whole frames, each initialized.
    unsafe fn between(at: u64, end: u64) -> Self {
        Self { at, end }
    }
}

impl Iterator for Frames {
    type Item = *mut u8;

    fn next(&mut self) -> Option<*mut u8> {
        if self.at >= self.end {
            debug_assert_eq!(
                self.at, self.end,
                "the live frames of a chunk end where the chunk's extent does"
            );
            return None;
        }
        let frame = self.at as *mut u8;
        // SAFETY: `between`'s contract: the extent holds whole frames, each sized by its header.
        self.at += unsafe { closure_size(frame) } as u64;
        Some(frame)
    }
}

/// # Safety
///
/// `frame` is an initialized frame of a region.
unsafe fn is_walked(frame: *const u8) -> bool {
    // SAFETY: the caller's.
    unsafe { (frame as *const u64).read() & WALKED != 0 }
}

/// # Safety
///
/// `frame` is an initialized frame of a region.
unsafe fn mark_walked(frame: *mut u8) {
    // SAFETY: the caller's.
    unsafe { (frame as *mut u64).write((frame as *const u64).read() | WALKED) };
}

/// Whether a push of `size` bytes from `top` ends in `top`'s window, as the
/// compiled push tests it.
#[inline(always)]
pub fn push_fits(top: u64, size: usize) -> bool {
    (top ^ top.wrapping_add(size as u64)) >> REGION_CHUNK_SHIFT == 0
}

/// The size of the chunk a frame of `size` bytes is placed in: whole windows
/// that hold the header, the frame and 16 bytes to spare, so that `top` stays
/// inside the chunk.
fn chunk_bytes_for(size: usize) -> usize {
    (HEADER_BYTES + size + 16).next_multiple_of(REGION_CHUNK_BYTES)
}

/// The count and sizes of a region's chunks and the most it has held, kept in
/// the header of the newest chunk. Sizes are in windows, `REGION_CHUNK_BYTES` each.
#[derive(Clone, Copy, Default)]
struct Ledger {
    chunks: u32,
    windows: u32,
    peak_chunks: u32,
    peak_windows: u32,
}

impl Ledger {
    fn grown(self, windows: u32) -> Self {
        let chunks = self.chunks + 1;
        let held = self.windows + windows;
        Self {
            chunks,
            windows: held,
            peak_chunks: self.peak_chunks.max(chunks),
            peak_windows: self.peak_windows.max(held),
        }
    }

    fn resized(self, from: u32, to: u32) -> Self {
        let held = self.windows - from + to;
        Self {
            windows: held,
            peak_windows: self.peak_windows.max(held),
            ..self
        }
    }

    fn shrunk(self, windows: u32) -> Self {
        Self {
            chunks: self.chunks - 1,
            windows: self.windows - windows,
            ..self
        }
    }
}

/// What a chunk starts with. The frames follow it.
#[repr(C, align(16))]
struct Header {
    older: *mut Header,
    newer: *mut Header,
    /// The chunk's length in windows.
    windows: u32,
    /// Where the frames of this chunk end once a push has moved on from it, as
    /// a byte offset from the chunk's start. Meaningless for the chunk `top` is in.
    used_end: u32,
    /// The bytes of the live frames in every older chunk, in 16-byte units, or
    /// [`BELOW_UNCOUNTED`] when `top` has come into this chunk since they were
    /// last counted. Older chunks change only while `top` is in one of them, and
    /// `top` comes back up into this chunk only by a push, which clears the
    /// count: so a count holds while it stands. It is a cache of what the
    /// chunks hold, so `Region::live_bytes` records it through a shared borrow.
    below: Cell<u32>,
    /// The region's ledger; only the newest chunk's is read.
    ledger: Ledger,
    /// Whether the chunk is memory of the process shell's own allocation, which
    /// the region never gives back.
    embedded: bool,
}

/// A chunk's `below` before [`Region::live_bytes`] counts it.
const BELOW_UNCOUNTED: u32 = u32::MAX;

pub(crate) const HEADER_BYTES: usize = std::mem::size_of::<Header>();
const _: () = assert!(HEADER_BYTES.is_multiple_of(16), "frames start 16-byte aligned");
const _: () = assert!(HEADER_BYTES < REGION_CHUNK_BYTES / 4, "a chunk is mostly frames");

/// A chunk of the region that holds it. The region frees a chunk only when it
/// forgets it, so a `Chunk` it has in hand is live.
#[derive(Clone, Copy, PartialEq)]
struct Chunk(*mut Header);

impl Chunk {
    /// A chunk of `len` bytes, a whole number of windows, from the heap's block
    /// pool.
    fn make(len: usize) -> Self {
        let base = crate::heap::region_chunk_take(len) as *mut Header;
        // SAFETY: the pool's chunk holds at least a header.
        unsafe {
            base.write(Header {
                older: std::ptr::null_mut(),
                newer: std::ptr::null_mut(),
                windows: (len >> REGION_CHUNK_SHIFT) as u32,
                used_end: HEADER_BYTES as u32,
                below: Cell::new(BELOW_UNCOUNTED),
                ledger: Ledger::default(),
                embedded: false,
            })
        };
        Self(base)
    }

    /// A chunk made of `REGION_CHUNK_BYTES` of memory somebody else owns.
    ///
    /// # Safety
    ///
    /// `base` is aligned to `REGION_CHUNK_BYTES`, owns that many bytes, and
    /// outlives every use of the chunk.
    unsafe fn embed(base: *mut u8) -> Self {
        let chunk = Self(base as *mut Header);
        crate::heap::embedded_chunk_allocated(REGION_CHUNK_BYTES);
        // SAFETY: the caller owns the bytes of a header at `base`.
        unsafe {
            chunk.0.write(Header {
                older: std::ptr::null_mut(),
                newer: std::ptr::null_mut(),
                windows: 1,
                used_end: HEADER_BYTES as u32,
                below: Cell::new(BELOW_UNCOUNTED),
                ledger: Ledger::default().grown(1),
                embedded: true,
            })
        };
        chunk
    }

    fn is_embedded(&self) -> bool {
        self.header().embedded
    }

    fn free(self) {
        if self.is_embedded() {
            crate::heap::embedded_chunk_freed(REGION_CHUNK_BYTES);
        } else {
            crate::heap::region_chunk_give(self.0 as *mut u8, self.len());
        }
    }

    fn header(&self) -> &Header {
        // SAFETY: a `Chunk` in hand is live, per the type's contract.
        unsafe { &*self.0 }
    }

    fn header_mut(&mut self) -> &mut Header {
        // SAFETY: as `header`; the region is one thread's and holds no other borrow of a header.
        unsafe { &mut *self.0 }
    }

    fn link(address: *mut Header) -> Option<Self> {
        (!address.is_null()).then_some(Self(address))
    }

    fn len(&self) -> usize {
        (self.header().windows as usize) << REGION_CHUNK_SHIFT
    }

    fn windows(&self) -> u32 {
        self.header().windows
    }

    /// Where the frames of this chunk end, once a push has moved on from it.
    fn used_end(&self) -> u64 {
        self.0 as u64 + u64::from(self.header().used_end)
    }

    /// The bytes of the frames this chunk held when a push moved on from it.
    fn used_bytes(&self) -> u64 {
        self.used_end() - self.frames_start()
    }

    fn set_used_end(&mut self, end: u64) {
        let offset = end - self.0 as u64;
        self.header_mut().used_end = u32::try_from(offset).expect("a chunk is shorter than 4 GiB");
    }

    fn older(&self) -> Option<Self> {
        Self::link(self.header().older)
    }

    fn newer(&self) -> Option<Self> {
        Self::link(self.header().newer)
    }

    /// Where this chunk's first frame goes.
    fn frames_start(&self) -> u64 {
        self.0 as u64 + HEADER_BYTES as u64
    }

    /// Where `top` stands after the first frame of `size` bytes is pushed into
    /// this chunk. A frame that fills the window it starts in leaves `top` at
    /// its end. A frame that spans windows leaves it in the chunk's last 8
    /// bytes, where the chunk names itself, because the window of its end is
    /// not the window of the header; the residue of that address, 8 modulo 16,
    /// is one no frame's end has, and the next push finds it past its window.
    fn top_after_first_frame(self, size: usize) -> u64 {
        if chunk_bytes_for(size) <= REGION_CHUNK_BYTES {
            return self.frames_start() + size as u64;
        }
        let top = self.0 as u64 + self.len() as u64 - 8;
        debug_assert_eq!(top % 16, OVERSIZE_TOP_RESIDUE);
        // SAFETY: the chunk's last word is spare: the chunk holds the header, the frame and 16 bytes more.
        unsafe { (top as *mut u64).write(self.0 as u64) };
        top
    }

    fn contains(&self, address: u64) -> bool {
        address.wrapping_sub(self.0 as u64) < self.len() as u64
    }

    fn newest(self) -> Self {
        let mut chunk = self;
        while let Some(newer) = chunk.newer() {
            chunk = newer;
        }
        chunk
    }

    fn oldest(self) -> Self {
        let mut chunk = self;
        while let Some(older) = chunk.older() {
            chunk = older;
        }
        chunk
    }

    /// Put `newer` after this chunk.
    fn follow_with(mut self, mut newer: Self) {
        self.header_mut().newer = newer.0;
        newer.header_mut().older = self.0;
    }
}

/// A process's continuation region. `top` is first so compiled code reaches it
/// at one offset from the process.
#[repr(C)]
pub struct Region {
    pub(crate) top: u64,
}

impl Default for Region {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Region {
    fn drop(&mut self) {
        self.free_all();
    }
}

impl Region {
    /// A region that owns no chunk.
    pub const fn new() -> Self {
        Self { top: REGION_EMPTY_TOP }
    }

    /// A region on a chunk the shell it belongs to holds: `top` stands at the
    /// start of the chunk's frames, so the first frame of a process is the
    /// fast path. The region never frees the chunk, and keeps it through
    /// [`Region::retire`].
    ///
    /// # Safety
    ///
    /// `base` is aligned to `REGION_CHUNK_BYTES` and owns that many bytes,
    /// which outlive the region.
    pub unsafe fn on_embedded_chunk(base: *mut u8) -> Self {
        // SAFETY: the caller's.
        let chunk = unsafe { Chunk::embed(base) };
        Self {
            top: chunk.frames_start(),
        }
    }

    /// Where the next frame goes: the end of the newest live frame.
    pub fn top(&self) -> u64 {
        self.top
    }

    /// The chunk `top` lies in, which the region was last pushed into or
    /// popped back to: the chunk's window is `top` with its low bits cleared,
    /// and a chunk made for one oversize frame names itself in the 8 bytes
    /// where its `top` stands (see [`Chunk::top_after_first_frame`]).
    fn top_chunk(&self) -> Option<Chunk> {
        if self.top == REGION_EMPTY_TOP {
            return None;
        }
        let base = if self.top % 16 == OVERSIZE_TOP_RESIDUE {
            // SAFETY: a `top` of this residue is the end of an oversize chunk, whose last word names the chunk.
            unsafe { (self.top as *const u64).read() }
        } else {
            self.top & !(REGION_CHUNK_BYTES as u64 - 1)
        };
        Chunk::link(base as *mut Header)
    }

    fn ledger(&self) -> Ledger {
        self.top_chunk()
            .map_or_else(Ledger::default, |chunk| chunk.newest().header().ledger)
    }

    /// The chunks this region holds now.
    pub fn chunk_count(&self) -> usize {
        self.ledger().chunks as usize
    }

    /// The most chunks this region has held at once.
    pub fn peak_chunks(&self) -> usize {
        self.ledger().peak_chunks as usize
    }

    /// The most bytes of chunks this region has held at once.
    pub fn peak_bytes(&self) -> usize {
        (self.ledger().peak_windows as usize) << REGION_CHUNK_SHIFT
    }

    /// The bytes of the chunks this region holds now.
    pub fn held_bytes(&self) -> usize {
        (self.ledger().windows as usize) << REGION_CHUNK_SHIFT
    }

    /// The bytes of the frames that are live now.
    pub fn live_bytes(&self) -> usize {
        self.top_chunk().map_or(0, |chunk| {
            (Self::count_below(chunk) * 16 + self.live_end(chunk) - chunk.frames_start()) as usize
        })
    }

    /// The live bytes of the chunks older than `top_chunk`, in 16-byte units.
    /// The count starts from the newest older chunk whose count stands (the
    /// oldest chunk has nothing below it) and is recorded in each chunk on the
    /// way back up, so the next count starts no lower than `top_chunk`'s.
    fn count_below(top_chunk: Chunk) -> u64 {
        let mut chunk = top_chunk;
        while chunk.header().below.get() == BELOW_UNCOUNTED {
            match chunk.older() {
                Some(older) => chunk = older,
                None => chunk.header().below.set(0),
            }
        }
        while chunk != top_chunk {
            let below = u64::from(chunk.header().below.get()) + chunk.used_bytes() / 16;
            chunk = chunk.newer().expect("the chunks run on to the one `top` is in");
            chunk.header().below.set(
                u32::try_from(below)
                    .ok()
                    .filter(|&below| below != BELOW_UNCOUNTED)
                    .expect("a region's frames are fewer than 64 GiB"),
            );
        }
        u64::from(top_chunk.header().below.get())
    }

    /// The chunk that holds `address`, searching from the one `top` is in.
    fn chunk_of(&self, address: u64) -> Option<Chunk> {
        let start = self.top_chunk()?;
        let mut older = Some(start);
        while let Some(chunk) = older {
            if chunk.contains(address) {
                return Some(chunk);
            }
            older = chunk.older();
        }
        let mut newer = start.newer();
        while let Some(chunk) = newer {
            if chunk.contains(address) {
                return Some(chunk);
            }
            newer = chunk.newer();
        }
        None
    }

    /// Whether `address` lies in a chunk of this region.
    pub fn contains(&self, address: u64) -> bool {
        self.chunk_of(address).is_some()
    }

    /// Make room for a frame of `size` bytes (a multiple of 16) and answer
    /// where it starts, leaving `top` at its end. Compiled code does this
    /// inline while the frame fits `top`'s window and calls `push_slow` when
    /// it does not.
    #[inline]
    pub fn push(&mut self, size: usize) -> *mut u8 {
        debug_assert!(size.is_multiple_of(16) && size >= 16, "a frame is whole 16-byte units");
        if push_fits(self.top, size) {
            let address = self.top;
            self.top += size as u64;
            address as *mut u8
        } else {
            self.push_slow(size)
        }
    }

    /// The push that does not fit `top`'s window: the frame goes at the start
    /// of the chunk `chunk_for_frame` answers.
    pub fn push_slow(&mut self, size: usize) -> *mut u8 {
        let chunk = self.chunk_for_frame(chunk_bytes_for(size));
        chunk.header().below.set(BELOW_UNCOUNTED);
        self.top = chunk.top_after_first_frame(size);
        chunk.frames_start() as *mut u8
    }

    /// The chunk a frame needing a chunk of `len` bytes starts: the chunk `top`
    /// is in when nothing in it is live and the frame fits it, and otherwise
    /// the next chunk, which is made when this is the first push or the frames
    /// have reached the newest chunk, or when the next chunk is too short.
    ///
    /// The chunk `top` is in is never given back here, so a frame released just
    /// before a push stays readable until the push returns: a receive outcome
    /// is built from the parked frame it replaces. Its recorded end becomes
    /// where its live frames end now.
    fn chunk_for_frame(&self, len: usize) -> Chunk {
        let Some(mut at) = self.top_chunk() else {
            return Self::append(None, len);
        };
        at.set_used_end(self.live_end(at));
        if self.top == at.frames_start() && at.len() >= len {
            return at;
        }
        match at.newer() {
            Some(next) if next.len() >= len => next,
            Some(next) => Self::replace(next, len),
            None => Self::append(Some(at), len),
        }
    }

    /// A new chunk after `behind`, which is the newest chunk (or none).
    fn append(behind: Option<Chunk>, len: usize) -> Chunk {
        let mut chunk = Chunk::make(len);
        let ledger = behind.map_or_else(Ledger::default, |behind| {
            debug_assert!(behind.newer().is_none(), "chunks are added after the newest");
            behind.follow_with(chunk);
            behind.header().ledger
        });
        chunk.header_mut().ledger = ledger.grown(chunk.windows());
        chunk
    }

    /// A chunk of `len` bytes in `old`'s place in the list.
    fn replace(old: Chunk, len: usize) -> Chunk {
        let chunk = Chunk::make(len);
        let newest = old.newest();
        let ledger = newest.header().ledger.resized(old.windows(), chunk.windows());
        if let Some(older) = old.older() {
            older.follow_with(chunk);
        }
        if let Some(newer) = old.newer() {
            chunk.follow_with(newer);
        }
        old.free();
        let mut newest = if newest == old { chunk } else { newest };
        newest.header_mut().ledger = ledger;
        chunk
    }

    /// Give back `frame` and every frame made after it: the one store of a
    /// resume. A frame that is not one this region holds, or that lies above
    /// `top`, was never pushed and cannot be resumed.
    #[inline(always)]
    pub fn release(&mut self, frame: *mut u8) {
        debug_assert!(
            self.holds_live(frame as u64),
            "{frame:p} is not a live frame of this region"
        );
        self.top = frame as u64;
    }

    /// Drop every frame made after `frame`, which stays live: a raise delivered
    /// to a handler whose outer continuation is `frame` abandons the frames
    /// between them.
    ///
    /// # Safety
    ///
    /// `frame` is a live frame of this region.
    pub unsafe fn retain_through(&mut self, frame: *mut u8) {
        debug_assert!(
            self.holds_live(frame as u64),
            "{frame:p} is not a live frame of this region"
        );
        let chunk = self.chunk_of(frame as u64).expect("a live frame has a chunk");
        let size = unsafe { closure_size(frame) };
        self.top = if frame as u64 == chunk.frames_start() {
            chunk.top_after_first_frame(size)
        } else {
            frame as u64 + size as u64
        };
    }

    /// `release`, after filling the dropped range with [`DEAD_FRAME_WORD`], so
    /// that any later use of a dropped frame fails loudly.
    pub fn release_poisoning(&mut self, frame: *mut u8) {
        assert!(
            self.holds_live(frame as u64),
            "{frame:p} is not a live frame of this region"
        );
        let first = self.chunk_of(frame as u64).expect("a live frame has a chunk");
        let mut in_first_chunk = true;
        self.for_each_extent_from(first, |base, end| {
            let from = if std::mem::take(&mut in_first_chunk) {
                frame as u64
            } else {
                base
            };
            for word in (from..end).step_by(8) {
                // SAFETY: the extent lies in a chunk this region holds.
                unsafe { (word as *mut u64).write(DEAD_FRAME_WORD) };
            }
        });
        self.top = frame as u64;
    }

    /// Whether `address` is at or below `top` and inside the region.
    fn holds_live(&self, address: u64) -> bool {
        if self.top == REGION_EMPTY_TOP {
            return false;
        }
        let Some(top_chunk) = self.chunk_of(self.top) else {
            return false;
        };
        let mut older = Some(top_chunk);
        while let Some(chunk) = older {
            if chunk.contains(address) {
                return chunk != top_chunk || address <= self.top;
            }
            older = chunk.older();
        }
        false
    }

    /// The extents of the chunks from `first` to the one `top` is in.
    fn for_each_extent_from(&self, first: Chunk, mut each: impl FnMut(u64, u64)) {
        if self.top == REGION_EMPTY_TOP {
            return;
        }
        let top_chunk = self.top_chunk().expect("the top of a region lies in one of its chunks");
        let mut chunk = first;
        loop {
            let end = if chunk == top_chunk {
                self.live_end(chunk)
            } else {
                chunk.used_end()
            };
            each(chunk.frames_start(), end);
            if chunk == top_chunk {
                return;
            }
            chunk = chunk.newer().expect("the chunks run on to the one `top` is in");
        }
    }

    /// Hand `each` the frames a collection of `generation` must forward, and
    /// mark each walked. A major collection moves everything it reaches, so it
    /// walks every frame. A minor collection moves only young objects, which
    /// no walked frame holds, so it skips the walked frames: it walks the
    /// chunks from the newest, and since the walked frames are the oldest, it
    /// stops after the first chunk in which it passed one over.
    ///
    /// # Safety
    ///
    /// Every word of the live extent is a frame, and each frame is initialized.
    pub unsafe fn walk_frames(&self, generation: Generation, mut each: impl FnMut(*mut u8)) -> FrameWalk {
        let skip_walked = generation == Generation::Minor;
        let mut total = FrameWalk::default();
        let top_chunk = self.top_chunk();
        let mut chunk = top_chunk;
        while let Some(current) = chunk {
            let end = if Some(current) == top_chunk {
                self.live_end(current)
            } else {
                current.used_end()
            };
            // SAFETY: the caller's: the extent of a chunk with live frames holds whole frames.
            let walk = unsafe { walk_extent(current.frames_start(), end, skip_walked, &mut each) };
            total = total.plus(walk);
            chunk = current.older();
            if skip_walked && walk.passed_over > 0 {
                // SAFETY: the caller's.
                unsafe { assert_every_frame_walked(chunk) };
                break;
            }
        }
        total
    }

    /// Where the live frames of `chunk`, the one `top` is in, end.
    fn live_end(&self, chunk: Chunk) -> u64 {
        if self.top % 16 == OVERSIZE_TOP_RESIDUE {
            // SAFETY: an oversize chunk's only frame starts it.
            chunk.frames_start() + unsafe { closure_size(chunk.frames_start() as *const u8) } as u64
        } else {
            self.top
        }
    }

    /// Whether a frame has just been pushed at `address`.
    pub fn is_newest(&self, address: *const u8, size: usize) -> bool {
        self.top_chunk()
            .is_some_and(|chunk| address as u64 + size as u64 == self.live_end(chunk))
    }

    /// Free the chunks after `keep`, which stays the newest.
    fn drop_after(mut keep: Chunk) {
        let mut ledger = keep.newest().header().ledger;
        let mut next = keep.newer();
        keep.header_mut().newer = std::ptr::null_mut();
        while let Some(chunk) = next {
            next = chunk.newer();
            ledger = ledger.shrunk(chunk.windows());
            chunk.free();
        }
        keep.header_mut().ledger = ledger;
    }

    /// Return the chunks past the one after the one `top` is in: the next
    /// chunk is kept so that a push across a boundary does not allocate.
    ///
    /// The scheduler trims when a process parks, when it is collected, and
    /// when it exits, never on a plain yield. So a parked process holds the
    /// chunks of its live frames and one more, and a process that runs on holds
    /// at most the deepest its frames have reached since it last parked or was
    /// collected. A process that went deep once and then only yields, with no
    /// park and no collection, keeps those chunks until it parks, collects or
    /// exits.
    pub fn trim(&mut self) {
        if self.top == REGION_EMPTY_TOP {
            self.free_all();
            return;
        }
        let at = self.top_chunk().expect("the top of a region lies in one of its chunks");
        Self::drop_after(at.newer().unwrap_or(at));
    }

    /// Return every chunk: the life this region served has ended.
    pub fn free_all(&mut self) {
        let mut next = self.top_chunk().map(Chunk::oldest);
        while let Some(chunk) = next {
            next = chunk.newer();
            chunk.free();
        }
        self.top = REGION_EMPTY_TOP;
    }

    /// End a life: the region is empty again and keeps its first chunk for the
    /// next life of the process shell, as a heap keeps a block: `top` stands at
    /// the start of its frames. The peaks start over.
    pub fn retire(&mut self) {
        let Some(mut first) = self.top_chunk().map(Chunk::oldest) else {
            return;
        };
        Self::drop_after(first);
        first.header_mut().ledger = Ledger::default().grown(first.windows());
        first.set_used_end(first.frames_start());
        self.top = first.frames_start();
    }
}

/// Hand `each` the frames of `[base, end)`, oldest first, that a walk wants,
/// and mark each walked. A walk that `skip_walked` passes over the walked
/// frames, which must be the oldest of the extent.
///
/// # Safety
///
/// `[base, end)` holds whole frames, each initialized.
unsafe fn walk_extent(base: u64, end: u64, skip_walked: bool, each: &mut impl FnMut(*mut u8)) -> FrameWalk {
    let mut walk = FrameWalk::default();
    let mut unwalked_below = false;
    // SAFETY: the caller's.
    for frame in unsafe { Frames::between(base, end) } {
        // SAFETY: the extent's frames are initialized.
        let walked = unsafe { is_walked(frame) };
        debug_assert!(
            !(walked && unwalked_below),
            "{frame:p} is walked above a frame that is not: the walked frames are a region's oldest"
        );
        unwalked_below |= !walked;
        if walked && skip_walked {
            walk.passed_over += 1;
        } else {
            each(frame);
            // SAFETY: as above; the collection has forwarded every slot of the frame.
            unsafe { mark_walked(frame) };
            walk.walked += 1;
        }
    }
    walk
}

/// Debug: every frame of `chunk`, the one older than a chunk that held walked
/// frames, is walked too, as the stop rule of a minor walk assumes.
///
/// # Safety
///
/// As [`Region::walk_frames`].
unsafe fn assert_every_frame_walked(chunk: Option<Chunk>) {
    let Some(chunk) = chunk.filter(|_| cfg!(debug_assertions)) else {
        return;
    };
    // SAFETY: the caller's.
    for frame in unsafe { Frames::between(chunk.frames_start(), chunk.used_end()) } {
        // SAFETY: the extent's frames are initialized.
        assert!(
            unsafe { is_walked(frame) },
            "{frame:p} is not walked, in a chunk older than one a minor walk stopped in"
        );
    }
}

/// The compiled push's slow path: room for a frame of `size` bytes in the
/// next chunk.
extern "C" fn region_room(process: *mut crate::process::Process, size: usize) -> *mut u8 {
    // SAFETY: the process is the one running compiled code.
    unsafe { &mut *process }.region.push_slow(size)
}

crate::cold_entry! {
    /// Where a frame of `size` bytes (a multiple of 16) goes when it does not
    /// fit `top`'s window: the start of the next chunk, with `top` left at the
    /// frame's end. A cold entry, so every register comes back as it was.
    pub fn fz_region_room(process: *mut crate::process::Process, size: usize) -> *mut u8 => region_room
}

/// The compiled release of a build that poisons dead frames.
///
/// # Safety
///
/// `process` is the process running compiled code and `frame` is a live frame of its region.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fz_region_release_poisoning(process: *mut crate::process::Process, frame: *mut u8) {
    // SAFETY: the process is the one running compiled code.
    unsafe { &mut *process }.region.release_poisoning(frame);
}

/// What a debug build knows of the chunks that are not in the heap range: the
/// spans of a slab's embedded chunks are in a fixed table, so that a process
/// spawned on a shell the table made adds no allocation of its own to a debug
/// build's count.
#[cfg(debug_assertions)]
mod debug_registry {
    use std::sync::Mutex;

    /// The most slabs a table can have: a process table holds fewer than 2^20
    /// shells, in slabs of at least eight.
    const MAX_SPANS: usize = 1 << 17;

    static SPANS: Mutex<([(usize, usize); MAX_SPANS], usize)> = Mutex::new(([(0, 0); MAX_SPANS], 0));

    pub(super) fn add_span(base: usize, len: usize) {
        let mut spans = SPANS.lock().unwrap_or_else(|e| e.into_inner());
        let at = spans.1;
        assert!(at < MAX_SPANS, "more slab spans than a process table can make");
        spans.0[at] = (base, len);
        spans.1 += 1;
    }

    pub(super) fn remove_span(base: usize) {
        let mut spans = SPANS.lock().unwrap_or_else(|e| e.into_inner());
        let len = spans.1;
        if let Some(at) = spans.0[..len].iter().position(|&(start, _)| start == base) {
            spans.0[at] = spans.0[len - 1];
            spans.1 -= 1;
        }
    }

    pub(super) fn holds(address: usize) -> bool {
        let spans = SPANS.lock().unwrap_or_else(|e| e.into_inner());
        spans.0[..spans.1]
            .iter()
            .any(|&(base, len)| address.wrapping_sub(base) < len)
    }
}

#[cfg(not(debug_assertions))]
mod debug_registry {
    pub(super) fn add_span(_: usize, _: usize) {}
    pub(super) fn remove_span(_: usize) {}
}

/// Tell a debug build that the `len` bytes at `base` hold the embedded chunks
/// of a slab of shells, so that the collector's classifier finds a pointer
/// into one of them.
pub fn debug_register_embedded_chunks(base: *mut u8, len: usize) {
    debug_registry::add_span(base as usize, len);
}

/// Forget the span [`debug_register_embedded_chunks`] told of.
pub fn debug_forget_embedded_chunks(base: *mut u8) {
    debug_registry::remove_span(base as usize);
}

/// Whether `p` can be the first word of a frame: past the header of its
/// window and a continuation's header. The address one past a frame's end is
/// not: it is a frame's first word only by being the next one's, and a chunk's
/// last frame ends short of the window's end, so a chunk's end, which may be a
/// heap block's start, is never named.
#[cfg(debug_assertions)]
pub(crate) fn is_frame_start(p: *const u8) -> bool {
    (p as usize & (REGION_CHUNK_BYTES - 1)) >= HEADER_BYTES
        // SAFETY: a pointer in a region chunk is readable at its first word.
        && unsafe { crate::any_value::closure_is_continuation(p) }
}

/// Whether `p` lies in a chunk of some region: one the age table marks as a
/// region chunk, or one in a slab's embedded span. A debug build's classifier
/// asks it of an untagged pointer.
#[cfg(debug_assertions)]
pub fn in_some_region(p: *const u8) -> bool {
    crate::heap::arena::range().in_region_chunk(p) || debug_registry::holds(p as usize)
}

#[cfg(test)]
#[path = "region_test.rs"]
mod region_test;
