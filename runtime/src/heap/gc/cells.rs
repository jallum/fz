//! The cell region of a collection's to-space: list cells are copied into
//! blocks of their own and scanned by address, in copy order, so no cell is
//! ever listed on the worklist.

use super::super::arena::Age;
use super::super::block_pool::{Block, SIZE_TABLE, next_block_capacity, pick_tip_capacity, pool_alloc};

/// Where a collection copies cells, and how far its scan has read them.
pub(super) struct CellSpace {
    /// The blocks copied into, in copy order. The last is the one being
    /// filled, and its recorded top is behind `cursor` until `finish`.
    blocks: Vec<Block>,
    cursor: *mut u8,
    end: *mut u8,
    /// The next cell to scan, in `blocks[scan_block]`.
    scan: *mut u8,
    scan_block: usize,
    /// The capacity of the first block the collection takes, a guess at what
    /// it copies beyond the room it resumes in; the capacity of each later
    /// block climbs from the smallest.
    first_capacity: usize,
    next_capacity: usize,
}

impl CellSpace {
    /// A cell space that resumes in `room`, the room left in the region's
    /// last old block, when there is one. The first block it takes is sized to
    /// `guess`, less the room.
    pub(super) fn new(blocks: Vec<Block>, guess: usize, room: Option<Block>) -> Self {
        debug_assert!(
            blocks.is_empty(),
            "the previous collection's cell blocks were handed on"
        );
        let rest = guess.saturating_sub(room.map_or(0, |room| room.capacity));
        let mut space = Self {
            blocks,
            cursor: std::ptr::null_mut(),
            end: std::ptr::null_mut(),
            scan: std::ptr::null_mut(),
            scan_block: 0,
            first_capacity: pick_tip_capacity(rest.max(SIZE_TABLE[0])),
            next_capacity: SIZE_TABLE[0],
        };
        if let Some(room) = room {
            space.resume_in(room);
        }
        space
    }

    /// Copy and scan from the start of `room`; the first block taken after it
    /// has the first capacity.
    fn resume_in(&mut self, room: Block) {
        self.blocks.push(room);
        self.cursor = room.start;
        self.end = room.end();
        self.scan = room.start;
        self.next_capacity = self.first_capacity;
    }

    /// Room for one cell.
    #[inline(always)]
    pub(super) fn bump(&mut self) -> *mut u8 {
        let p = self.cursor;
        if p.wrapping_add(16) > self.end {
            return self.bump_new_block();
        }
        self.cursor = unsafe { p.add(16) };
        p
    }

    /// The fill cursor and the end of its block.
    #[inline(always)]
    pub(super) fn window(&self) -> (*mut u8, *mut u8) {
        (self.cursor, self.end)
    }

    #[inline(always)]
    pub(super) fn set_cursor(&mut self, cursor: *mut u8) {
        self.cursor = cursor;
    }

    #[cold]
    #[inline(never)]
    pub(super) fn bump_new_block(&mut self) -> *mut u8 {
        let capacity = if let Some(last) = self.blocks.last_mut() {
            last.top = self.cursor;
            let c = self.next_capacity;
            self.next_capacity = next_block_capacity(c);
            c
        } else {
            self.first_capacity
        };
        let start = pool_alloc(capacity, Age::Old);
        self.blocks.push(Block {
            start,
            top: start,
            capacity,
        });
        if self.scan.is_null() {
            self.scan = start;
        }
        self.cursor = unsafe { start.add(16) };
        self.end = unsafe { start.add(capacity) };
        start
    }

    /// The run of copied cells the scan has not read in its current block,
    /// `[scan, limit)`, moving to the next block when this one is read; none
    /// once the scan has caught up with the copy.
    #[inline(always)]
    pub(super) fn unscanned_run(&mut self) -> Option<(*mut u8, *mut u8)> {
        loop {
            let last = self.blocks.len().checked_sub(1)?;
            let limit = if self.scan_block == last {
                self.cursor
            } else {
                self.blocks[self.scan_block].top
            };
            if self.scan != limit {
                return Some((self.scan, limit));
            }
            if self.scan_block == last {
                return None;
            }
            self.scan_block += 1;
            self.scan = self.blocks[self.scan_block].start;
        }
    }

    /// Record that the scan has read every cell below `scan`.
    #[inline(always)]
    pub(super) fn set_scan(&mut self, scan: *mut u8) {
        self.scan = scan;
    }

    /// Whether `p` lies in a block this collection copies cells into.
    pub(super) fn holds(&self, p: *mut u8) -> bool {
        self.blocks.iter().any(|b| p >= b.start && p < b.end())
    }

    /// The blocks the collection filled, with their final tops, and the cells
    /// they hold.
    pub(super) fn finish(mut self) -> (Vec<Block>, u64) {
        if let Some(last) = self.blocks.last_mut() {
            last.top = self.cursor;
        }
        let cells = self.blocks.iter().map(|b| b.fill() as u64 / 16).sum();
        (self.blocks, cells)
    }
}
