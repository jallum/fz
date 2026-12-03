//! The value-layout readers kept inline.
//!
//! The functions here read a value out of its layout: the two words of a
//! stored pair, a list cell's link, a closure's capture kinds, a continuation's
//! edges, an object's size, a map slot. Each is `#[inline(always)]`, so it
//! compiles into the walker or container operation that calls it and leaves no
//! symbol of its own.
//!
//! This is the boundary of the value layout. The machine boundary of the heap's
//! map operations is `heap/map_boundary.rs`, a different layer: it holds how a
//! map is written, this holds how a value is read.
//!
//! What each machine function holds is read from a release build's
//! disassembly.

use super::*;

impl AnyValue {
    #[inline(always)]
    pub fn decode_parts(raw: u64, kind_tag: u8) -> Option<Self> {
        let kind = ValueKind::new(kind_tag)?;
        Some(match kind {
            ValueKind::NULL => Self::Null,
            ValueKind::INT => Self::Int(raw as i64),
            kind if kind.is_opaque_word() => Self::Opaque(kind, raw),
            ValueKind::FLOAT => Self::float(f64::from_bits(raw)),
            ValueKind::ATOM => Self::Atom(raw as u32),
            ValueKind::LIST if raw == 0 => Self::EmptyList,
            kind if kind.is_heap() => Self::heap_ptr(raw as *mut u8, kind),
            _ => refuse_kind_without_value(kind),
        })
    }

    /// The payload word of a value: a scalar's bits, or a heap object's
    /// address with its literal bit. Containers store this word.
    /// Inlined into every container store, so a scalar entry pays no call.
    #[inline(always)]
    pub fn raw(self) -> u64 {
        match self {
            Self::Null | Self::EmptyList => 0,
            Self::Int(value) => value as u64,
            Self::Opaque(_, word) => word,
            Self::Float(bits) => bits,
            Self::Atom(atom_id) => atom_id as u64,
            Self::HeapRef(value) => value.storage_raw().expect("heap ref raw"),
        }
    }
}

impl Stored {
    #[inline(always)]
    pub fn of_parts(word: u64, kind: ValueKind) -> Self {
        Self {
            word,
            kind: u64::from(kind.tag()),
        }
    }

    #[inline(always)]
    pub fn of(value: AnyValue) -> Self {
        Self {
            word: value.raw(),
            kind: u64::from(value.kind().tag()),
        }
    }

    /// The value the two words spell. A kind that names no kind is a broken
    /// caller, refused with `context` in the panic. The decode stays inline,
    /// so it folds into the entry that called it; only the panic is out of
    /// line.
    #[inline(always)]
    pub fn value(self, context: &str) -> AnyValue {
        match u8::try_from(self.kind)
            .ok()
            .and_then(|kind| AnyValue::decode_parts(self.word, kind))
        {
            Some(value) => value,
            None => self.spells_no_value(context),
        }
    }
}

/// Hand `each` every ref word and every stored pair of the continuation at
/// `addr`. Raw words are not visited.
///
/// # Safety
///
/// `addr` must point to an initialized continuation whose pairs hold valid kinds.
#[inline(always)]
pub unsafe fn continuation_for_each_edge(addr: *const u8, mut each: impl FnMut(ContinuationEdge)) {
    let shape = unsafe { ContinuationShape::of(addr) };
    for word in 0..shape.refs {
        each(ContinuationEdge::Ref(unsafe { continuation_word_slot(addr, word) }));
    }
    for pair in 0..shape.pairs {
        let at = shape.refs + 2 * pair;
        let kind = unsafe { ptr::read(continuation_word_slot(addr, at + 1)) };
        let kind = ValueKind::new(kind as u8).expect("continuation pair kind");
        each(ContinuationEdge::Pair(
            unsafe { continuation_word_slot(addr, at) },
            kind,
        ));
    }
}

/// Whether any capture of the closure at `addr` may hold a heap value, read
/// eight kind bytes at a time. `false` is exact: every capture is inline. `true`
/// means look at each capture, since padding bytes are not promised to be zero.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline(always)]
pub unsafe fn closure_may_hold_heap(addr: *const u8) -> bool {
    // A heap tag is 1..=8; with 7 added, only a heap tag sets bit 3 and leaves bit 4 clear.
    const ADD_7: u64 = 0x0707_0707_0707_0707;
    const BIT_3: u64 = 0x0808_0808_0808_0808;
    let count = unsafe { closure_captured_count(addr) };
    let kinds = unsafe { addr.add(CLOSURE_CAPTURES_OFFSET as usize + count * 8) };
    (0..count.div_ceil(8)).any(|chunk| {
        let word = unsafe { ptr::read_unaligned(kinds.add(chunk * 8) as *const u64) };
        let sum = word.wrapping_add(ADD_7);
        sum & !(sum >> 1) & BIT_3 != 0
    })
}

/// The size of the heap object of `kind` at `addr`. Fixed-size kinds answer
/// with a constant; only a map, struct, closure or bitstring reads its header.
///
/// # Safety
///
/// `addr` must point to an initialized object of `kind`, and `kind` must be a
/// heap kind.
#[inline(always)]
pub unsafe fn object_size_of_kind(
    kind: ValueKind,
    addr: *const u8,
    mut struct_payload_size: impl FnMut(u32) -> usize,
) -> usize {
    unsafe {
        match kind {
            ValueKind::LIST => size_of_list(addr),
            ValueKind::MAP => size_of_map(addr),
            ValueKind::STRUCT => size_of_struct(addr, &mut struct_payload_size),
            ValueKind::CLOSURE => size_of_closure(addr),
            ValueKind::BITSTRING => size_of_bitstring(addr),
            ValueKind::BINVIEW => size_of_binview(addr),
            ValueKind::BINREF => size_of_binref(addr),
            ValueKind::RESOURCE => size_of_resource(addr),
            _ => unreachable!("object_size_of_kind requires a heap kind"),
        }
    }
}

/// The key in slot `index` of a map's key and kind arrays, decoded without
/// touching the value half of the entry.
///
/// # Safety
///
/// `keys` and `kinds` must be the key and tag arrays of an initialized strict
/// Map object (`map_keys_ptr`, `map_tag_ptr`), and `index` must be in bounds.
#[inline(always)]
pub unsafe fn map_key_in_arrays(keys: *const u64, kinds: *const u8, index: usize) -> AnyValue {
    let (raw, tag) = unsafe { (ptr::read(keys.add(index)), ptr::read(kinds.add(index))) };
    AnyValue::decode_parts(raw, map_key_kind(tag).tag()).expect("map key value")
}

/// Entry `slot` of the node at `addr`, as values.
///
/// # Safety
///
/// As `map_slot_raw_kinds`.
#[inline(always)]
pub unsafe fn map_slot(addr: *const u8, slot: usize) -> (AnyValue, AnyValue) {
    let (key, key_kind, value, value_kind) = unsafe { map_slot_raw_kinds(addr, slot) };
    (
        AnyValue::decode_parts(key, key_kind.tag()).expect("map key value"),
        AnyValue::decode_parts(value, value_kind.tag()).expect("map entry value"),
    )
}

impl ListLink {
    /// What follows this cell.
    #[inline(always)]
    pub fn tail(self) -> ListTail {
        let addr = self.tail_cell_addr();
        match (self.0 & LIST_LINK_TERMINATOR_MASK != 0, addr) {
            (false, _) => ListTail::Proper(addr),
            (true, 0) => ListTail::Hole,
            (true, _) => ListTail::Terminator(addr),
        }
    }

    /// The address of the next 16-byte cell, whether it is the next cell of
    /// the list or its terminator cell; 0 for `[]` and for a hole. The
    /// collector, a deep copy and the sharing walk follow this edge, since
    /// each treats both kinds of cell alike.
    #[inline(always)]
    pub fn tail_cell_addr(self) -> u64 {
        self.0 & LIST_LINK_ADDR_MASK
    }
}

impl ListCons {
    #[inline(always)]
    pub fn tail(&self) -> ListTail {
        self.link().tail()
    }

    /// Point this cell, whose link is `link`, at the tail cell `tail_addr`,
    /// keeping the link's metadata. The collector's spine copy holds the link
    /// it read, so it is not read again.
    #[inline(always)]
    pub(crate) fn relink_for_gc(&mut self, link: ListLink, tail_addr: u64) {
        self.link = link.with_tail_addr(tail_addr).raw();
    }
}
