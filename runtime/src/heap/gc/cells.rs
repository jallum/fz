//! The cell region of a collection's to-space: list cells are copied into
//! blocks of their own and scanned by address, in copy order, so no cell is
//! ever listed on the worklist.

use super::super::block_pool::{Block, SIZE_TABLE, pick_tip_capacity};

/// Where a collection copies cells, and how far its scan has read them.
pub(super) struct CellSpace {
    /// The blocks copied into, in copy order. The last is the one being
    /// filled, and its recorded top is behind `cursor` until `finish`.
    pub(super) blocks: Vec<Block>,
    pub(super) cursor: *mut u8,
    pub(super) end: *mut u8,
    /// The next cell to scan, in `blocks[scan_block]`.
    pub(super) scan: *mut u8,
    pub(super) scan_block: usize,
    /// The capacity of the first block the collection takes, a guess at what
    /// it copies beyond the room it resumes in; the capacity of each later
    /// block climbs from the smallest.
    pub(super) first_capacity: usize,
    pub(super) next_capacity: usize,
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
