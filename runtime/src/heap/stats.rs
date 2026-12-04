//! GC telemetry — facts captured from one Cheney pass.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AllocStat {
    pub allocs: u64,
    pub bytes: u64,
}

impl AllocStat {
    pub fn add(&mut self, other: AllocStat) {
        self.allocs += other.allocs;
        self.bytes += other.bytes;
    }

    pub fn record(&mut self, bytes: u64) {
        self.record_run(1, bytes);
    }

    /// `count` placements of `bytes` each.
    pub fn record_run(&mut self, count: u64, bytes: u64) {
        self.allocs += count;
        self.bytes += count * bytes;
    }
}

/// A program's allocation figures: the sum of what its allocation sites have
/// placed, in total and by kind.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapAllocStats {
    pub total: AllocStat,
    pub list_cons: AllocStat,
    pub struct_: AllocStat,
    pub closure: AllocStat,
    /// Continuation frames the compiler builds to resume a call's caller;
    /// `closure` counts only the closures a program makes.
    pub continuation: AllocStat,
    pub map: AllocStat,
    pub bitstring: AllocStat,
    /// Binary views: the objects binary values above the inline threshold
    /// point at.
    pub binview: AllocStat,
    /// BinRefs: the one object per buffer per heap that holds its reference.
    pub binref: AllocStat,
    pub resource: AllocStat,
    pub other: AllocStat,
    /// Off-heap binary buffers allocated by the program.
    /// Deliberately NOT part of `total`: these bytes do not live on the
    /// process heap, do not move under Cheney and are not what `bytes`
    /// measures. They are counted because they are otherwise invisible --
    /// a binary view costs the same whether its bytes were freshly copied
    /// or shared with another view, so the stub counters cannot tell
    /// copying from sharing.
    pub shared_bin: AllocStat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum HeapAllocKind {
    ListCons,
    Struct,
    Closure,
    Continuation,
    Map,
    Bitstring,
    BinView,
    BinRef,
    Resource,
    Other,
    /// An off-heap binary buffer: its bytes are not on any heap.
    SharedBin,
}

impl HeapAllocKind {
    const ALL: [Self; 11] = [
        Self::ListCons,
        Self::Struct,
        Self::Closure,
        Self::Continuation,
        Self::Map,
        Self::Bitstring,
        Self::BinView,
        Self::BinRef,
        Self::Resource,
        Self::Other,
        Self::SharedBin,
    ];

    /// The kind as `System.alloc_stats()` names it.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ListCons => "list_cons",
            Self::Struct => "struct",
            Self::Closure => "closure",
            Self::Continuation => "continuation",
            Self::Map => "map",
            Self::Bitstring => "bitstring",
            Self::BinView => "binview",
            Self::BinRef => "binref",
            Self::Resource => "resource",
            Self::Other => "other",
            Self::SharedBin => "shared_bin",
        }
    }

    /// The kind whose discriminant is `byte`.
    pub fn from_u8(byte: u8) -> Result<Self, String> {
        Self::ALL
            .into_iter()
            .find(|kind| *kind as u8 == byte)
            .ok_or_else(|| format!("no allocation kind {byte}"))
    }
}

impl HeapAllocStats {
    /// Add what the sites of `kind` placed. Off-heap buffers are not heap
    /// bytes, so they stay out of `total`; see `shared_bin`.
    pub fn add(&mut self, kind: HeapAllocKind, placed: AllocStat) {
        if kind != HeapAllocKind::SharedBin {
            self.total.add(placed);
        }
        let stat = match kind {
            HeapAllocKind::ListCons => &mut self.list_cons,
            HeapAllocKind::Struct => &mut self.struct_,
            HeapAllocKind::Closure => &mut self.closure,
            HeapAllocKind::Continuation => &mut self.continuation,
            HeapAllocKind::Map => &mut self.map,
            HeapAllocKind::Bitstring => &mut self.bitstring,
            HeapAllocKind::BinView => &mut self.binview,
            HeapAllocKind::BinRef => &mut self.binref,
            HeapAllocKind::Resource => &mut self.resource,
            HeapAllocKind::Other => &mut self.other,
            HeapAllocKind::SharedBin => &mut self.shared_bin,
        };
        stat.add(placed);
    }
}

/// Which blocks a collection took as from-space: the young blocks alone
/// (minor), or every block the heap owned (major).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Generation {
    #[default]
    Minor,
    Major,
}

impl Generation {
    pub fn as_str(self) -> &'static str {
        match self {
            Generation::Minor => "minor",
            Generation::Major => "major",
        }
    }
}

/// What made a binary view, and the BinRef it was made with if it entered a new
/// buffer: each place that allocates one names itself, so a collection can say
/// which of them its young views and BinRefs came from and which of the BinRefs
/// survived.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum StubSite {
    /// An append wrote into the spare room of the buffer its left side views,
    /// and the view is a longer window of that same buffer. It makes no BinRef.
    AppendedInPlace,
    /// A window onto part of a buffer larger than the inline threshold: a
    /// field or a tail taken out of a binary, copying nothing. It makes no
    /// BinRef.
    WindowOfBuffer,
    /// An append overflowed its buffer and the result went into a new one with
    /// room to grow.
    GrownBuffer,
    /// A binary above the inline threshold written into a new buffer sized to
    /// it: a built or copied binary, a `:binary.copy`, a literal.
    FilledBuffer,
    /// A message copy gave the receiving heap its own BinRef and view of a
    /// buffer the sender's heap also holds.
    MessageCopy,
    /// A program literal baked into the module, viewed in place.
    StaticLiteral,
}

impl StubSite {
    pub const ALL: [StubSite; 6] = [
        StubSite::AppendedInPlace,
        StubSite::WindowOfBuffer,
        StubSite::GrownBuffer,
        StubSite::FilledBuffer,
        StubSite::MessageCopy,
        StubSite::StaticLiteral,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            StubSite::AppendedInPlace => "appended_in_place",
            StubSite::WindowOfBuffer => "window_of_buffer",
            StubSite::GrownBuffer => "grown_buffer",
            StubSite::FilledBuffer => "filled_buffer",
            StubSite::MessageCopy => "message_copy",
            StubSite::StaticLiteral => "static_literal",
        }
    }

    /// Whether a view made here is shared from birth. A window does not own
    /// the room after its buffer's bytes; a literal is never written; a
    /// message copy's buffer is frozen and also held by the sender. A view of a
    /// new buffer, or of one an append just lengthened, is that buffer's only
    /// view that reaches its end.
    pub(crate) fn born_shared(self) -> bool {
        match self {
            StubSite::WindowOfBuffer | StubSite::MessageCopy | StubSite::StaticLiteral => true,
            StubSite::AppendedInPlace | StubSite::GrownBuffer | StubSite::FilledBuffer => false,
        }
    }

    pub(crate) fn code(self) -> u8 {
        self as u8
    }

    /// The site a stub stored as `code`.
    pub(crate) fn from_code(code: u8) -> StubSite {
        *Self::ALL
            .get(code as usize)
            .unwrap_or_else(|| panic!("stub site code {code} names no site"))
    }
}

/// A count of binary views or BinRefs for each site.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StubCounts([u64; StubSite::ALL.len()]);

impl StubCounts {
    pub fn record(&mut self, site: StubSite) {
        self.0[site as usize] += 1;
    }

    pub fn get(&self, site: StubSite) -> u64 {
        self.0[site as usize]
    }

    /// The counts as a JSON object, every site present, in declaration order.
    pub fn write_json(&self, out: &mut String) {
        use std::fmt::Write;
        out.push('{');
        for (index, site) in StubSite::ALL.into_iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            write!(out, "\"{}\":{}", site.as_str(), self.get(site)).unwrap();
        }
        out.push('}');
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GcStats {
    pub generation: Generation,
    /// Objects the collection copied: the survivors of its from-space.
    pub copied_objects: u64,
    /// Objects of `copied_objects` the scan visited, to forward what they
    /// hold: cells, structs, closures and map nodes. A leaf holds no edge, a
    /// view's one edge is forwarded as the view is copied, and a struct or map
    /// node that holds only immediates has nothing to forward.
    pub scanned_objects: u64,
    /// List cells of `scanned_objects`: the scan reads them from the cell
    /// region by address, so the worklist held `scanned_objects -
    /// copied_cells` objects.
    pub copied_cells: u64,
    /// Bytes the collection copied.
    pub copied_bytes: u64,
    /// Objects the heap holds once the collection finishes: what earlier
    /// collections kept and what this one copied.
    pub live_objects: u64,
    /// Bytes the heap holds once the collection finishes: what earlier
    /// collections kept and what this one copied.
    pub live_bytes: u64,
    /// Frames of continuation regions the collection walked as roots and
    /// forwarded the slots of. A major collection walks every live frame; a
    /// minor collection walks the frames no earlier collection walked.
    pub root_frames: u64,
    /// Frames a minor collection read and skipped because an earlier
    /// collection had walked them: the walked frames of the newest chunk
    /// that held any.
    pub root_frames_passed_over: u64,
    /// Chain links the collection followed: each BinRef or resource stub it
    /// examined in the sweep. A binary view is on no chain and is never visited.
    pub stub_visits: u64,
    /// Binary views made since the heap's previous collection, by the site that
    /// made each: one per binary value above the inline threshold, including the
    /// view made together with a fresh buffer's BinRef.
    pub stubs_made: StubCounts,
    /// BinRefs made since the heap's previous collection, by the site that made
    /// each: one per buffer that entered the heap. Windows and in-place appends
    /// make none.
    pub binrefs_made: StubCounts,
    /// BinRefs this collection kept, by the site that made each: the survivors
    /// of the BinRefs it examined, which are the young ones for a minor
    /// collection and every one for a major collection. A BinRef survives when
    /// any view reached by the collection names it.
    pub stubs_survived: StubCounts,
    /// Bytes the heap allocated since its previous collection, by fill: what
    /// `should_gc` compared with `young_budget` when this collection was due.
    pub young_bytes: u64,
    /// The young bytes at which this collection was due.
    pub young_budget: u64,
    /// The bytes of `young_bytes` that receives brought in: blocks of messages
    /// grafted since the previous collection.
    pub received_bytes: u64,
    /// Capacity of the shared binary buffers the heap made since its previous
    /// collection: what `should_gc` compared with `binary_budget`.
    pub young_binary_bytes: u64,
    /// The young binary bytes at which this collection was due.
    pub binary_budget: u64,
    /// Capacity of the to-space block the collection started with: the guess
    /// at how many bytes it would copy.
    pub to_space_guess_bytes: u64,
    /// Old blocks the heap holds once the collection finishes: every block
    /// that holds data a collection kept or a gift brought. The fresh tip is
    /// empty and is not counted.
    pub blocks_after: u64,
    /// Destinations whose fields were still open when this collection met
    /// them: the length of the list the next minor collection reads first.
    pub open_holes: u64,
}
