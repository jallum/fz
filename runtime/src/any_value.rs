//! Strict heap object metadata.
//!
//! Program values are opaque `AnyValueRef` words at runtime boundaries.
//! Containers may store payload words plus object-local kind bytes, but this
//! module does not expose a reusable `{value, kind}` carrier.

use std::mem;
use std::ptr;

/// Width of a kind field: the high bits of a ref word, a list link, and each
/// half of a map entry's kind byte.
pub const TAG_BITS: u64 = 4;
const KIND_FIELD_MASK: u64 = (1 << TAG_BITS) - 1;
/// Zero-init memory and typed-List end-of-list sentinel.
pub const TAG_NULL: u64 = 0x0;
/// Heap cons cell.
pub const TAG_LIST: u64 = 0x1;
/// Heap flat map; one tag byte per key/value entry.
pub const TAG_MAP: u64 = 0x2;
/// Heap tuple/struct; schema-driven typed fields.
pub const TAG_STRUCT: u64 = 0x3;
/// Heap closure; denotation header and self-describing typed capture slots.
pub const TAG_CLOSURE: u64 = 0x4;
/// Heap inline bitstring; bit length prefix plus padded bytes.
pub const TAG_BITSTRING: u64 = 0x5;
/// Heap binary view: a window onto a shared buffer, through its heap's BinRef.
pub const TAG_BINVIEW: u64 = 0x6;
/// Heap resource stub; resource pointer plus off-heap next link.
pub const TAG_RESOURCE: u64 = 0x7;
/// Heap BinRef: the one object per shared buffer per heap that holds the
/// buffer's reference and sits on the sweep chain. No language value is a
/// BinRef; only a binary view points at one.
pub const TAG_BINREF: u64 = 0x8;
/// Side-band immediate tag for raw process-id slots.
pub const TAG_KIND_PID: u64 = 0x9;
/// Side-band immediate tag for raw reference-counter slots.
pub const TAG_KIND_REF: u64 = 0xA;
/// Kind of a slot that names a field still to be filled: the cell's address
/// and which of its fields (`FieldDestination`). It lives only in kind-byte
/// slots, never in a ref word.
pub const TAG_KIND_DESTINATION: u64 = 0xB;
/// The one value of the 4-bit kind field no kind owns. No value or slot
/// carries this tag; a decode that meets it refuses it. A field's kind is read
/// without a validity test, so every nibble is a `ValueKind` and this one is
/// refused where a value is built from it.
pub const TAG_UNASSIGNED: u64 = 0xC;
/// Side-band immediate tag for raw i64 slots.
pub const TAG_KIND_INT: u64 = 0xD;
/// Side-band immediate tag for raw f64::to_bits slots.
pub const TAG_KIND_FLOAT: u64 = 0xE;
/// Side-band immediate tag for raw atom-id slots.
pub const TAG_KIND_ATOM: u64 = 0xF;
// TAG_SPECIAL (0b011) is not a user value. nil/true/false are regular atoms
// with reserved compile-time IDs; see
// NIL_ATOM_ID etc. below. Matchers use one reserved bit pattern internally as
// a non-value sentinel.
pub const MATCHER_MAP_MISS_BITS: u64 = 0b011;

/// Reserved atom IDs. `AtomTable::new()` pre-interns
/// "nil"/"true"/"false" in this order at module construction time,
/// so every module has these well-known IDs available. The `*_BITS`
/// constants below are raw atom payloads; side-band `ValueKind::ATOM`
/// carries the kind when needed.
pub const NIL_ATOM_ID: u32 = 0;
pub const TRUE_ATOM_ID: u32 = 1;
pub const FALSE_ATOM_ID: u32 = 2;

/// Reserved atom raw payloads.
pub const NIL_BITS: u64 = NIL_ATOM_ID as u64;
pub const TRUE_BITS: u64 = TRUE_ATOM_ID as u64;
pub const FALSE_BITS: u64 = FALSE_ATOM_ID as u64;

/// Object-storage empty-list sentinel. This is not the public
/// `AnyValueRef` representation of `[]`; public refs use a null-address
/// List tag. Address 0x8 sits inside page 0, which the OS reserves as
/// unmapped, so the sentinel can't collide with a real heap pointer.
/// Distinct from `NIL_BITS`: `[]` and `nil` are different values.
pub const EMPTY_LIST_BITS: u64 = 0x8;
pub(crate) const EMPTY_LIST: u64 = EMPTY_LIST_BITS;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ValueKind(u8);

/// The boxed scalar kinds as one set: bit `k` is set when kind `k` is an
/// integer, a float or a reference. Generated code tests a kind against this
/// same word, so the two agree by construction.
pub const BOXED_SCALAR_KINDS: u16 = 1 << TAG_KIND_INT | 1 << TAG_KIND_FLOAT | 1 << TAG_KIND_REF;

impl ValueKind {
    pub const NULL: Self = Self(TAG_NULL as u8);
    pub const LIST: Self = Self(TAG_LIST as u8);
    pub const MAP: Self = Self(TAG_MAP as u8);
    pub const STRUCT: Self = Self(TAG_STRUCT as u8);
    pub const CLOSURE: Self = Self(TAG_CLOSURE as u8);
    pub const BITSTRING: Self = Self(TAG_BITSTRING as u8);
    pub const BINVIEW: Self = Self(TAG_BINVIEW as u8);
    pub const RESOURCE: Self = Self(TAG_RESOURCE as u8);
    pub const BINREF: Self = Self(TAG_BINREF as u8);
    pub const PID: Self = Self(TAG_KIND_PID as u8);
    pub const REF: Self = Self(TAG_KIND_REF as u8);
    pub const DESTINATION: Self = Self(TAG_KIND_DESTINATION as u8);
    pub const INT: Self = Self(TAG_KIND_INT as u8);
    pub const FLOAT: Self = Self(TAG_KIND_FLOAT as u8);
    pub const ATOM: Self = Self(TAG_KIND_ATOM as u8);

    /// The kind a tag byte names. Every value of a kind field is a `ValueKind`,
    /// so a field read this way needs no validity test; `TAG_UNASSIGNED` is
    /// refused by the decode that would build a value from it.
    pub const fn new(tag: u8) -> Option<Self> {
        if tag < 1 << TAG_BITS { Some(Self(tag)) } else { None }
    }

    pub const fn tag(self) -> u8 {
        self.0
    }

    /// Whether `tag` names a heap kind.
    #[inline(always)]
    pub const fn tag_is_heap(tag: u8) -> bool {
        Self(tag).is_heap()
    }

    pub const fn is_heap(self) -> bool {
        self.0.wrapping_sub(TAG_LIST as u8) <= (TAG_BINREF - TAG_LIST) as u8
    }

    /// Whether a slot of this kind can hold something a collection forwards:
    /// the heap kinds and the destination, which sit in one run with the pid
    /// and reference kinds between them. The integer, float and atom kinds a
    /// slot usually holds are outside it, so one range test rules them out.
    pub const fn may_need_forwarding(self) -> bool {
        self.0.wrapping_sub(TAG_LIST as u8) <= (TAG_KIND_DESTINATION - TAG_LIST) as u8
    }

    /// The kind of a slot holding a `FieldDestination`: not an object, so
    /// `is_heap` is false, but a collection forwards the cell it names.
    pub const fn is_destination(self) -> bool {
        self.0 == TAG_KIND_DESTINATION as u8
    }

    pub const fn is_scalar(self) -> bool {
        matches!(self, Self::INT | Self::FLOAT | Self::ATOM | Self::PID | Self::REF)
    }

    /// A kind whose ref word carries the value itself in its address field:
    /// an atom's id or a pid. No object holds it.
    pub const fn is_immediate(self) -> bool {
        matches!(self, Self::ATOM | Self::PID)
    }

    /// A scalar whose ref word points at a heap box holding its payload word:
    /// an integer, a float or a reference.
    pub const fn is_boxed_scalar(self) -> bool {
        BOXED_SCALAR_KINDS >> self.0 & 1 != 0
    }

    /// A kind whose ref is its payload word under its kind bits, made without
    /// the heap: nil, the heap kinds a value takes, a pid and an atom. The
    /// boxed scalars need a box; the destination, the unassigned kind and a
    /// buffer holder name no value.
    pub const fn packs_into_ref(self) -> bool {
        matches!(
            self,
            Self::NULL
                | Self::LIST
                | Self::MAP
                | Self::STRUCT
                | Self::CLOSURE
                | Self::BITSTRING
                | Self::BINVIEW
                | Self::RESOURCE
                | Self::PID
                | Self::ATOM
        )
    }

    /// A pid or a reference: one opaque word a value carries as a payload.
    pub const fn is_opaque_word(self) -> bool {
        matches!(self, Self::PID | Self::REF)
    }

    /// The kinds a binary is held in. A binary is one language value with
    /// two representations -- inline below `SHARED_BIN_THRESHOLD_BYTES`,
    /// a shared-buffer view above it -- and every question of the form
    /// "is this a binary" is a question about both. Asking about
    /// `BITSTRING` alone made every binary over 64 bytes answer NO.
    pub const BINARY_REPRS: [Self; 2] = [Self::BITSTRING, Self::BINVIEW];

    pub const fn is_binary_repr(self) -> bool {
        matches!(self, Self::BITSTRING | Self::BINVIEW)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnyValueRefError {
    UnknownTag(u8),
    ExpectedTag {
        expected: ValueKind,
        found: ValueKind,
    },
    ExpectedScalarTag(ValueKind),
    ExpectedHeapObjectTag(ValueKind),
    NullAddress(ValueKind),
    /// An atom or pid ref carries its value; no slot holds it.
    ImmediateHasNoSlot(ValueKind),
    /// A pid is a 32-bit id; this word is wider.
    PidOutOfRange(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaggedRefArch {
    Arm64Tbi,
    X86_64Canonical57,
}

impl TaggedRefArch {
    pub const fn current() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self::Arm64Tbi
        }
        #[cfg(target_arch = "x86_64")]
        {
            Self::X86_64Canonical57
        }
    }
}

/// A ref word is `address | kind << tag_shift | literal bit`. The kind field is
/// `TAG_BITS` wide.
///
/// The literal bit sits where the hardware does not ignore it, so a word that
/// still carries it faults when it is dereferenced. arm64's Top Byte Ignore
/// hides bits 63..56, the kind, so the bit is just below the kind (bit 55) and
/// the address mask is the 55 bits under it. x86_64 faults on non-canonical
/// addresses, so the bit is above the kind (bit 62). A step that skips the
/// address mask therefore fails on a developer's machine as it does on CI.
///
/// The literal bit lives in the ADDRESS: a payload word that stores an object's
/// address (a struct field, closure capture, map key or value, list head) has
/// the same bit at the same position, so moving an address between a ref word
/// and a payload keeps it. An object a program ships as read-only data (a
/// struct, tuple, map or bitstring literal, a static closure, a halt
/// continuation) is referenced only through addresses that carry the bit, and
/// so is the payload of a literal struct's integer, float or reference field.
/// Nothing else sets it: `[]` is the list kind with a null address and never
/// carries the bit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AnyValueRefPacking {
    tag_shift: u8,
    literal_shift: u8,
    address_mask: u64,
}

impl AnyValueRefPacking {
    pub const fn for_arch(arch: TaggedRefArch) -> Self {
        match arch {
            TaggedRefArch::Arm64Tbi => Self::new(56, 55),
            TaggedRefArch::X86_64Canonical57 => Self::new(57, 62),
        }
    }

    pub const fn current() -> Self {
        Self::for_arch(TaggedRefArch::current())
    }

    const fn new(tag_shift: u8, literal_shift: u8) -> Self {
        let address_bits = if tag_shift < literal_shift {
            tag_shift
        } else {
            literal_shift
        };
        Self {
            tag_shift,
            literal_shift,
            address_mask: (1u64 << address_bits) - 1,
        }
    }

    pub const fn tag_shift(self) -> u8 {
        self.tag_shift
    }

    /// The bits that name an object: its raw address only.
    pub const fn address_mask(self) -> u64 {
        self.address_mask
    }

    /// The one bit that says the address names read-only program data.
    pub const fn literal_bit(self) -> u64 {
        1 << self.literal_shift
    }

    /// The bits an address word keeps: the raw address and the literal bit.
    pub const fn payload_mask(self) -> u64 {
        self.address_mask | self.literal_bit()
    }

    /// `word` as the raw address it names, with the literal bit and kind dropped.
    /// Dereferencing and identity comparison use this.
    pub const fn raw_address(self, word: u64) -> usize {
        (word & self.address_mask) as usize
    }

    /// Whether `word` names read-only program data.
    pub const fn is_literal(self, word: u64) -> bool {
        word & self.literal_bit() != 0
    }

    fn pack(self, tag: ValueKind, address: usize) -> AnyValueRef {
        AnyValueRef {
            word: ((tag.tag() as u64) << self.tag_shift) | ((address as u64) & self.payload_mask()),
        }
    }

    /// Whether the literal bit sits above the kind field, so reading the kind
    /// must drop it. Below the kind, the shift that brings the kind down
    /// already discards it.
    pub const fn literal_bit_above_kind(self) -> bool {
        self.literal_shift > self.tag_shift
    }

    /// The kind field of `word`, in the low bits.
    pub const fn kind_field(self, word: u64) -> u64 {
        let word = if self.literal_bit_above_kind() {
            word & !self.literal_bit()
        } else {
            word
        };
        word >> self.tag_shift
    }

    pub fn tag(self, value: AnyValueRef) -> Result<ValueKind, AnyValueRefError> {
        let field = self.kind_field(value.word) as u8;
        ValueKind::new(field).ok_or(AnyValueRefError::UnknownTag(field))
    }

    fn address(self, value: AnyValueRef) -> usize {
        self.raw_address(value.word)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct AnyValueRef {
    word: u64,
}

impl AnyValueRef {
    pub fn from_raw_word(word: u64) -> Result<Self, AnyValueRefError> {
        let value = Self { word };
        AnyValueRefPacking::current().tag(value)?;
        Ok(value)
    }

    pub const fn raw_word(self) -> u64 {
        self.word
    }

    pub fn null() -> Self {
        AnyValueRefPacking::current().pack(ValueKind::NULL, 0)
    }

    pub fn empty_list() -> Self {
        AnyValueRefPacking::current().pack(ValueKind::LIST, 0)
    }

    /// An atom is its own ref: the id sits in the address field and names no
    /// object.
    pub fn atom(atom_id: u32) -> Self {
        AnyValueRefPacking::current().pack(ValueKind::ATOM, atom_id as usize)
    }

    /// A pid is its own ref: the id sits in the address field and names no
    /// object.
    pub fn pid(word: u64) -> Result<Self, AnyValueRefError> {
        let id = u32::try_from(word).map_err(|_| AnyValueRefError::PidOutOfRange(word))?;
        Ok(AnyValueRefPacking::current().pack(ValueKind::PID, id as usize))
    }

    /// A ref to the integer, float or reference payload word at `slot`.
    pub fn from_scalar_slot(tag: ValueKind, slot: *const u64) -> Result<Self, AnyValueRefError> {
        if tag.is_immediate() {
            return Err(AnyValueRefError::ImmediateHasNoSlot(tag));
        }
        if !tag.is_boxed_scalar() {
            return Err(AnyValueRefError::ExpectedScalarTag(tag));
        }
        if slot.is_null() {
            return Err(AnyValueRefError::NullAddress(tag));
        }
        Ok(AnyValueRefPacking::current().pack(tag, slot as usize))
    }

    pub fn from_heap_object(tag: ValueKind, addr: *const u8) -> Result<Self, AnyValueRefError> {
        if !tag.is_heap() {
            return Err(AnyValueRefError::ExpectedHeapObjectTag(tag));
        }
        if addr.is_null() && tag != ValueKind::LIST {
            return Err(AnyValueRefError::NullAddress(tag));
        }
        Ok(AnyValueRefPacking::current().pack(tag, addr as usize))
    }

    pub fn tag(self) -> ValueKind {
        AnyValueRefPacking::current()
            .tag(self)
            .expect("AnyValueRef contains a valid tag")
    }

    /// The address this ref names, with kind and literal bit dropped.
    pub fn addr(self) -> *mut u8 {
        AnyValueRefPacking::current().address(self) as *mut u8
    }

    /// Whether this ref names read-only program data. A literal is never
    /// copied by the collector or deep copy.
    pub fn is_literal(self) -> bool {
        AnyValueRefPacking::current().is_literal(self.word)
    }

    /// This ref, marked as naming read-only program data.
    pub fn literal(self) -> Self {
        Self {
            word: self.word | AnyValueRefPacking::current().literal_bit(),
        }
    }

    pub fn storage_raw(self) -> Result<u64, AnyValueRefError> {
        if self.is_empty_list() {
            return Ok(0);
        }
        Ok(match self.tag() {
            ValueKind::NULL => 0,
            ValueKind::INT => self.load_int()? as u64,
            ValueKind::FLOAT => self.load_float()?.to_bits(),
            ValueKind::ATOM => self.load_atom()?,
            tag if tag.is_opaque_word() => self.load_opaque_word(tag)?,
            tag if tag.is_heap() => self.word & AnyValueRefPacking::current().payload_mask(),
            tag => refuse_kind_without_value(tag),
        })
    }

    pub fn heap_object_word(self) -> Result<u64, AnyValueRefError> {
        let tag = self.tag();
        if !tag.is_heap() {
            return Err(AnyValueRefError::ExpectedHeapObjectTag(tag));
        }
        Ok(self.word)
    }

    pub fn is_heap_root(self) -> bool {
        self.tag().is_heap() && !self.is_empty_list()
    }

    pub fn is_empty_list(self) -> bool {
        self.tag() == ValueKind::LIST && self.addr().is_null()
    }

    pub fn load_int(self) -> Result<i64, AnyValueRefError> {
        self.expect_tag(ValueKind::INT)?;
        Ok(unsafe { ptr::read(self.addr() as *const i64) })
    }

    pub fn load_opaque_word(self, kind: ValueKind) -> Result<u64, AnyValueRefError> {
        self.expect_tag(kind)?;
        if kind == ValueKind::PID {
            return Ok(self.addr() as u64);
        }
        Ok(unsafe { ptr::read(self.addr() as *const u64) })
    }

    pub fn load_float(self) -> Result<f64, AnyValueRefError> {
        self.expect_tag(ValueKind::FLOAT)?;
        Ok(f64::from_bits(unsafe { ptr::read(self.addr() as *const u64) }))
    }

    pub fn load_atom(self) -> Result<u64, AnyValueRefError> {
        self.expect_tag(ValueKind::ATOM)?;
        Ok(self.addr() as u64)
    }

    pub fn heap_addr(self, expected: ValueKind) -> Result<*mut u8, AnyValueRefError> {
        if !expected.is_heap() {
            return Err(AnyValueRefError::ExpectedHeapObjectTag(expected));
        }
        self.expect_tag(expected)?;
        Ok(self.addr())
    }

    pub fn list_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::LIST)
    }

    pub fn map_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::MAP)
    }

    pub fn struct_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::STRUCT)
    }

    pub fn closure_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::CLOSURE)
    }

    pub fn bitstring_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::BITSTRING)
    }

    pub fn binview_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::BINVIEW)
    }

    pub fn resource_addr(self) -> Result<*mut u8, AnyValueRefError> {
        self.heap_addr(ValueKind::RESOURCE)
    }

    fn expect_tag(self, expected: ValueKind) -> Result<(), AnyValueRefError> {
        let found = self.tag();
        if found == expected {
            Ok(())
        } else {
            Err(AnyValueRefError::ExpectedTag { expected, found })
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnyValue {
    Null,
    EmptyList,
    Int(i64),
    /// A pid or a reference: its kind and its word.
    Opaque(ValueKind, u64),
    Float(u64),
    Atom(u32),
    HeapRef(AnyValueRef),
}

/// A kind with no value form was read as a value: a destination, which names
/// a slot, or the unassigned tag, which a corrupt word carries. It is out of
/// line, and diverges, so the decode it ends stays small enough to inline.
/// Every other kind has a value form.
#[cold]
#[inline(never)]
fn refuse_kind_without_value(kind: ValueKind) -> ! {
    match kind {
        ValueKind::DESTINATION => panic!("a destination is not a value"),
        _ if kind.tag() as u64 == TAG_UNASSIGNED => panic!("tag 0xC names no kind: a corrupt word"),
        _ => unreachable!("a kind with a value form was refused"),
    }
}

impl AnyValue {
    pub const fn null() -> Self {
        Self::Null
    }

    pub const fn empty_list() -> Self {
        Self::EmptyList
    }

    pub const fn int(value: i64) -> Self {
        Self::Int(value)
    }

    pub const fn float(value: f64) -> Self {
        assert!(value.is_finite(), "nonfinite float is not a language value");
        Self::Float(value.to_bits())
    }

    pub const fn atom(atom_id: u32) -> Self {
        Self::Atom(atom_id)
    }

    pub const fn nil_atom() -> Self {
        Self::Atom(NIL_ATOM_ID)
    }

    pub const fn bool_atom(value: bool) -> Self {
        if value {
            Self::Atom(TRUE_ATOM_ID)
        } else {
            Self::Atom(FALSE_ATOM_ID)
        }
    }

    pub fn heap_ptr(addr: *mut u8, kind: ValueKind) -> Self {
        if !kind.is_heap() {
            panic!("heap_ptr requires a heap ValueKind");
        }
        Self::HeapRef(AnyValueRef::from_heap_object(kind, addr).expect("heap value ref"))
    }

    pub fn from_ref(value: AnyValueRef) -> Result<Self, AnyValueRefError> {
        if value.is_empty_list() {
            return Ok(Self::EmptyList);
        }
        Ok(match value.tag() {
            ValueKind::NULL => Self::Null,
            ValueKind::INT => Self::Int(value.load_int()?),
            tag if tag.is_opaque_word() => Self::Opaque(tag, value.load_opaque_word(tag)?),
            ValueKind::FLOAT => Self::float(value.load_float()?),
            ValueKind::ATOM => Self::Atom(value.load_atom()? as u32),
            tag if tag.is_heap() => Self::HeapRef(value),
            tag => refuse_kind_without_value(tag),
        })
    }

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

    pub fn decode_tagged_heap_bits(bits: u64) -> Option<Self> {
        let kind = heap_kind_from_tagged(bits)?;
        let addr = (bits & AnyValueRefPacking::current().payload_mask()) as *mut u8;
        if kind == ValueKind::LIST && addr.is_null() {
            return Some(Self::EmptyList);
        }
        Some(Self::heap_ptr(addr, kind))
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

    pub fn kind(self) -> ValueKind {
        match self {
            Self::Null => ValueKind::NULL,
            Self::EmptyList => ValueKind::LIST,
            Self::Int(_) => ValueKind::INT,
            Self::Opaque(kind, _) => kind,
            Self::Float(_) => ValueKind::FLOAT,
            Self::Atom(_) => ValueKind::ATOM,
            Self::HeapRef(value) => value.tag(),
        }
    }

    pub fn heap_addr(self) -> Option<*mut u8> {
        match self {
            Self::HeapRef(value) => Some(value.addr()),
            _ => None,
        }
    }

    pub fn heap_object_word(self) -> Option<u64> {
        match self {
            Self::EmptyList => Some(AnyValueRef::empty_list().raw_word()),
            Self::HeapRef(value) => value.heap_object_word().ok(),
            _ => None,
        }
    }

    pub fn ref_word(self) -> AnyValueRef {
        match self {
            Self::Null => AnyValueRef::null(),
            Self::EmptyList => AnyValueRef::empty_list(),
            Self::HeapRef(value) => value,
            Self::Atom(atom_id) => AnyValueRef::atom(atom_id),
            Self::Opaque(ValueKind::PID, word) => AnyValueRef::pid(word).expect("a pid fits its ref"),
            Self::Int(_) | Self::Float(_) | Self::Opaque(..) => {
                panic!("int, float or reference AnyValue needs object-local storage before it can become a ref")
            }
        }
    }
}

/// A value as a container keeps it: the word it stores (`AnyValue::raw`) and
/// its kind tag, zero-extended to a full word. It is how a value of any kind
/// crosses into the runtime without a box, as two integer words. Being
/// `repr(C)` and two words wide, it also comes back from a call in two
/// registers. An entry takes the two words as separate `u64` parameters
/// rather than a `Stored`: a struct argument that finds one register free goes
/// wholly on the stack, while two words go one in the register and one on the
/// stack, so only separate words match the generated call on every target.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stored {
    pub word: u64,
    pub kind: u64,
}

impl Stored {
    /// The empty list: the list kind with no cell.
    pub const EMPTY_LIST: Self = Self {
        word: 0,
        kind: ValueKind::LIST.tag() as u64,
    };

    /// The kind this pair is stored under. A kind byte that names no kind is
    /// a broken caller.
    pub fn value_kind(self) -> ValueKind {
        u8::try_from(self.kind)
            .ok()
            .and_then(ValueKind::new)
            .unwrap_or_else(|| self.spells_no_value("Stored::value_kind"))
    }

    /// Whether this is `[]`: the list kind with no cell.
    pub fn is_empty_list(self) -> bool {
        self == Self::EMPTY_LIST
    }

    /// Whether this is an integer or an atom key, a map's one-word keys: the
    /// word alone, beside the kind, says which key it is.
    #[inline(always)]
    pub fn is_word_key(self) -> bool {
        self.kind == u64::from(ValueKind::INT.tag()) || self.kind == u64::from(ValueKind::ATOM.tag())
    }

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

    /// The pair a ref spells.
    pub fn of_ref(value: AnyValueRef) -> Self {
        Self::of(AnyValue::from_ref(value).expect("a ref spells a value"))
    }

    /// The ref a heap value or the empty list spells.
    pub fn heap_ref(self) -> AnyValueRef {
        match self.value("Stored::heap_ref") {
            AnyValue::HeapRef(value) => value,
            AnyValue::EmptyList => AnyValueRef::empty_list(),
            other => panic!("{other:?} is not a heap value"),
        }
    }

    #[cold]
    #[inline(never)]
    fn spells_no_value(self, context: &str) -> ! {
        panic!(
            "{context}: kind {} with word {:#x} spells no value",
            self.kind, self.word
        )
    }
}

// Bitstring storage dispatchers live in `crate::bits`.
// `any_value.rs` does not own bitstring layout; render uses the binview
// helpers like every other read site.

// Closure `flags` packing. Low 13 bits hold captured_count; high 3 bits hold
// halt_kind (0=ValueRef, 1=RawInt, 2=RawF64, 3=RawAtom, 4=Stored). 13 bits =
// 8K captures, far above any realistic program.
pub const CLOSURE_FLAGS_CAPTURED_MASK: u16 = 0x1FFF;
pub const CLOSURE_FLAGS_HALT_KIND_SHIFT: u16 = 13;

/// A closure with more captures than the header's `captured_count` field holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureCaptureOverflow {
    pub count: usize,
}

impl std::fmt::Display for ClosureCaptureOverflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "closure captured count {} exceeds the {} the header holds",
            self.count, CLOSURE_FLAGS_CAPTURED_MASK
        )
    }
}

/// The header's `captured_count` field for a closure of `count` captures.
/// The one conversion from a capture count to the field: every builder of a
/// closure header goes through it, so a header never holds a count it was not
/// given.
#[inline]
pub fn closure_captured_field(count: usize) -> Result<u16, ClosureCaptureOverflow> {
    u16::try_from(count)
        .ok()
        .filter(|field| *field <= CLOSURE_FLAGS_CAPTURED_MASK)
        .ok_or(ClosureCaptureOverflow { count })
}

#[inline]
pub fn closure_flags_pack(captured_count: u16, halt_kind: u16) -> u16 {
    assert!(
        captured_count <= CLOSURE_FLAGS_CAPTURED_MASK,
        "{}",
        ClosureCaptureOverflow {
            count: captured_count as usize
        }
    );
    assert!(halt_kind <= 0b111, "closure halt_kind {} out of range", halt_kind);
    captured_count | (halt_kind << CLOSURE_FLAGS_HALT_KIND_SHIFT)
}

#[inline]
pub fn closure_flags_captured(flags: u16) -> u16 {
    flags & CLOSURE_FLAGS_CAPTURED_MASK
}

#[inline]
pub fn closure_flags_halt_kind(flags: u16) -> u16 {
    flags >> CLOSURE_FLAGS_HALT_KIND_SHIFT
}

/// Bit position of `flags` in the closure header's layout half.
pub const CLOSURE_LAYOUT_FLAGS_SHIFT: u32 = 4;
/// Offset of a closure's code pointer.
pub const CLOSURE_CODE_OFFSET: i32 = 8;
/// Offset of a closure's first capture slot. A lambda's capture kind bytes
/// follow its last slot, one byte per capture; a continuation has none.
pub const CLOSURE_CAPTURES_OFFSET: i32 = 16;
/// Bit position of `arity` in the closure header's layout half.
const CLOSURE_LAYOUT_ARITY_SHIFT: u32 = 20;
/// `arity` is the closure's user-visible parameter count.
pub const CLOSURE_ARITY_LIMIT: u32 = 1 << 12;

/// A closure's first word. The word's low 32 bits are the layout half: four
/// clear bits, then `flags` (captured_count + halt_kind: how the collector
/// sizes and traces the environment), then `arity`, the user-visible
/// parameter count that `Inspect` reports for a fun. Arity is fixed by the
/// source, so it stays stable under every capture-elision and inlining
/// decision the environment half records. The high 32 bits are the source
/// denotation. A live closure's low nibble is clear; only a forwarding
/// marker sets it.
#[inline]
pub fn closure_header_word(denotation: ClosureDenotationId, captured_count: u16, halt_kind: u16, arity: u16) -> u64 {
    assert_ne!(
        denotation,
        ClosureDenotationId::INTERNAL,
        "a continuation's header is `ContinuationShape::header_word`"
    );
    assert!(
        (arity as u32) < CLOSURE_ARITY_LIMIT,
        "closure arity {arity} exceeds the {CLOSURE_ARITY_LIMIT} the header holds"
    );
    let layout = ((closure_flags_pack(captured_count, halt_kind) as u32) << CLOSURE_LAYOUT_FLAGS_SHIFT)
        | ((arity as u32) << CLOSURE_LAYOUT_ARITY_SHIFT);
    ((denotation.as_u32() as u64) << 32) | layout as u64
}

/// # Safety
///
/// `addr` must point to writable storage for a closure's first word.
#[inline]
pub unsafe fn closure_header_write(addr: *mut u8, header: u64) {
    unsafe { ptr::write(addr as *mut u64, header) };
}

/// The size of a lambda of `captured_count` captures: its header, code
/// address, one word per capture, then one kind byte per capture, padded to 16.
#[inline]
pub const fn lambda_size_for_count(captured_count: usize) -> usize {
    let raw_bytes = (captured_count + 1) * 8;
    let kind_bytes = (captured_count + 7) & !7;
    (8 + raw_bytes + kind_bytes + 15) & !15
}

/// Bits of a continuation header's arity field that count one slot class.
pub const CONTINUATION_COUNT_BITS: u32 = 6;
/// The most refs, and the most stored pairs, a continuation can count.
pub const CONTINUATION_COUNT_MAX: usize = (1 << CONTINUATION_COUNT_BITS) - 1;

/// A continuation frame's size: its header, code address and `words` slot
/// words, padded to 16. It carries no kind bytes, so the header alone sizes it.
#[inline]
pub const fn continuation_size_for_words(words: usize) -> usize {
    (CLOSURE_CAPTURES_OFFSET as usize + words * 8 + 15) & !15
}

/// How a continuation frame holds its slot words, counted in its header.
///
/// The first `refs` words are ref words, each a whole `AnyValueRef`. The next
/// `2 * pairs` words are stored pairs: a value's word, then its kind as a full
/// word. Every word after those is raw and names nothing the collector moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContinuationShape {
    pub words: usize,
    pub refs: usize,
    pub pairs: usize,
}

impl ContinuationShape {
    /// The word index where the raw slots begin.
    #[inline]
    pub fn raw_start(self) -> usize {
        self.refs + 2 * self.pairs
    }

    /// Whether the header can count this shape.
    pub fn fits(self) -> bool {
        self.words <= CLOSURE_FLAGS_CAPTURED_MASK as usize
            && self.refs <= CONTINUATION_COUNT_MAX
            && self.pairs <= CONTINUATION_COUNT_MAX
            && self.raw_start() <= self.words
    }

    #[inline]
    pub fn size(self) -> usize {
        continuation_size_for_words(self.words)
    }

    /// The first word of a continuation: the internal denotation, the slot
    /// word count, the halt kind, and the ref and pair counts in the arity
    /// field. A shape the header cannot count is a builder's defect.
    pub fn header_word(self, halt_kind: u16) -> u64 {
        assert!(self.fits(), "a continuation of {self:?} exceeds what its header counts");
        let counts = self.refs | (self.pairs << CONTINUATION_COUNT_BITS);
        let layout = ((closure_flags_pack(self.words as u16, halt_kind) as u32) << CLOSURE_LAYOUT_FLAGS_SHIFT)
            | ((counts as u32) << CLOSURE_LAYOUT_ARITY_SHIFT);
        ((ClosureDenotationId::INTERNAL.as_u32() as u64) << 32) | layout as u64
    }

    /// The shape a continuation's header records.
    ///
    /// # Safety
    ///
    /// `addr` must point to the start of an initialized strict Closure object
    /// whose denotation is internal.
    #[inline]
    pub unsafe fn of(addr: *const u8) -> Self {
        debug_assert!(unsafe { closure_is_continuation(addr) });
        let counts = unsafe { closure_arity(addr) } as usize;
        Self {
            words: unsafe { closure_captured_count(addr) },
            refs: counts & CONTINUATION_COUNT_MAX,
            pairs: counts >> CONTINUATION_COUNT_BITS,
        }
    }
}

/// Whether the closure at `addr` is a continuation frame, laid out by
/// `ContinuationShape`, rather than a lambda with kind bytes.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_is_continuation(addr: *const u8) -> bool {
    let denotation = unsafe { closure_denotation(addr) };
    denotation == ClosureDenotationId::INTERNAL
}

/// The size of the closure at `addr`, a lambda or a continuation.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_size(addr: *const u8) -> usize {
    if unsafe { closure_is_continuation(addr) } {
        continuation_size_for_words(unsafe { closure_captured_count(addr) })
    } else {
        lambda_size_for_count(unsafe { closure_captured_count(addr) })
    }
}

/// The address of slot word `word` of the continuation at `addr`.
///
/// # Safety
///
/// `addr` must point to a continuation with at least `word + 1` slot words.
#[inline]
pub unsafe fn continuation_word_slot(addr: *const u8, word: usize) -> *mut u64 {
    unsafe { addr.add(CLOSURE_CAPTURES_OFFSET as usize + word * 8) as *mut u64 }
}

/// A word of a continuation the collector follows.
#[derive(Clone, Copy, Debug)]
pub enum ContinuationEdge {
    /// A ref word: forwarded as a root is.
    Ref(*mut u64),
    /// A stored pair's word, with the kind its kind word names.
    Pair(*mut u64, ValueKind),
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

#[inline]
pub fn closure_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::CLOSURE)
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_denotation(addr: *const u8) -> ClosureDenotationId {
    ClosureDenotationId(unsafe { ptr::read(addr.add(4) as *const u32) })
}

/// A World-global source function identity. The execution code word is independent.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct ClosureDenotationId(u32);

impl ClosureDenotationId {
    pub const INTERNAL: Self = Self(u32::MAX);

    pub fn user(index: u32) -> Self {
        assert_ne!(index, u32::MAX, "user function identity space exhausted");
        Self(index)
    }

    pub fn as_u32(self) -> u32 {
        self.0
    }

    pub fn from_runtime_word(word: u32) -> Self {
        Self(word)
    }

    pub fn user_index(self) -> u32 {
        assert_ne!(self, Self::INTERNAL, "internal continuation is not a user closure");
        self.0
    }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_flags(addr: *const u8) -> u16 {
    let layout = unsafe { ptr::read(addr as *const u32) };
    (layout >> CLOSURE_LAYOUT_FLAGS_SHIFT) as u16
}

/// The closure's user-visible parameter count. See `closure_header_word`.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_arity(addr: *const u8) -> u16 {
    let layout = unsafe { ptr::read(addr as *const u32) };
    (layout >> CLOSURE_LAYOUT_ARITY_SHIFT) as u16
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_captured_count(addr: *const u8) -> usize {
    closure_flags_captured(unsafe { closure_flags(addr) }) as usize
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_halt_kind(addr: *const u8) -> u16 {
    closure_flags_halt_kind(unsafe { closure_flags(addr) })
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object.
#[inline]
pub unsafe fn closure_fn_ptr(addr: *const u8) -> u64 {
    unsafe { ptr::read(addr.add(CLOSURE_CODE_OFFSET as usize) as *const u64) }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object and
/// `idx` must be in-bounds for its captured-count prefix.
#[inline]
pub unsafe fn closure_capture_raw_slot(addr: *const u8, idx: usize) -> *mut u64 {
    unsafe { addr.add(CLOSURE_CAPTURES_OFFSET as usize + idx * 8) as *mut u64 }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object and
/// `idx` must be in-bounds for its captured-count prefix.
#[inline]
pub unsafe fn closure_capture_kind_slot(addr: *const u8, idx: usize) -> *mut u8 {
    debug_assert!(
        !unsafe { closure_is_continuation(addr) },
        "a continuation frame has no kind bytes"
    );
    let count = unsafe { closure_captured_count(addr) };
    unsafe { addr.add(CLOSURE_CAPTURES_OFFSET as usize + count * 8 + idx) as *mut u8 }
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

/// The raw word and kind tag of capture `idx`, read without decoding it.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object and
/// `idx` must be in-bounds for its captured-count prefix.
#[inline(always)]
pub unsafe fn closure_capture_word_tag(addr: *const u8, idx: usize) -> (u64, u8) {
    unsafe {
        (
            ptr::read(closure_capture_raw_slot(addr, idx)),
            ptr::read(closure_capture_kind_slot(addr, idx)),
        )
    }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object and
/// `idx` must be in-bounds for its captured-count prefix.
#[inline]
pub unsafe fn closure_capture_raw_kind(addr: *const u8, idx: usize) -> (u64, ValueKind) {
    let kind_tag = unsafe { ptr::read(closure_capture_kind_slot(addr, idx)) };
    let raw = unsafe { ptr::read(closure_capture_raw_slot(addr, idx)) };
    let kind = ValueKind::new(kind_tag).expect("closure capture kind");
    (raw, kind)
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Closure object and
/// `idx` must be in-bounds for its captured-count prefix.
/// The caller must exclusively own this unpublished closure. `(raw, kind)` must
/// describe a published immutable finite acyclic term with no path to `addr`.
#[inline]
pub unsafe fn closure_capture_set_raw_kind(addr: *const u8, idx: usize, raw: u64, kind: ValueKind) {
    unsafe {
        ptr::write(closure_capture_raw_slot(addr, idx), raw);
        ptr::write(closure_capture_kind_slot(addr, idx), kind.tag());
    }
}

/// # Safety
///
/// `addr` must point to an initialized strict Closure object and `idx` must
/// be in bounds.
#[inline]
pub unsafe fn closure_capture_value(addr: *const u8, idx: usize) -> AnyValue {
    let (raw, kind) = unsafe { closure_capture_raw_kind(addr, idx) };
    AnyValue::decode_parts(raw, kind.tag()).expect("closure capture value")
}

/// # Safety
///
/// `addr` must point to an initialized strict Closure object and `idx` must
/// be in bounds.
/// The caller must exclusively own this unpublished closure. `value` must be a
/// published immutable finite acyclic term with no path to `addr`.
#[inline]
pub unsafe fn closure_capture_set(addr: *const u8, idx: usize, value: AnyValue) {
    unsafe { closure_capture_set_raw_kind(addr, idx, value.raw(), value.kind()) };
}

/// The kind a heap object word carries, or `None` for any other word.
///
/// A heap object word is an `AnyValueRef` word: the kind rides in the tag
/// field above the address, so every low bit of the address stays clear.
#[inline]
pub fn heap_kind_from_tagged(bits: u64) -> Option<ValueKind> {
    let kind = AnyValueRefPacking::current().tag(AnyValueRef { word: bits }).ok()?;
    kind.is_heap().then_some(kind)
}

/// The address a heap object word carries.
#[inline]
pub fn heap_word_addr(bits: u64) -> *mut u8 {
    AnyValueRefPacking::current().raw_address(bits) as *mut u8
}

#[inline]
pub fn heap_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    heap_kind_from_tagged(bits).map(|_| heap_word_addr(bits))
}

#[inline]
pub(crate) fn heap_object_word(addr: *const u8, kind: ValueKind) -> u64 {
    assert!(kind.is_heap(), "object-local heap words require a heap kind");
    debug_assert!((addr as usize).is_multiple_of(16), "heap objects are 16-byte aligned");
    AnyValueRefPacking::current().pack(kind, addr as usize).raw_word()
}

#[inline]
fn addr_of_kind(bits: u64, kind: ValueKind) -> Option<*mut u8> {
    (heap_kind_from_tagged(bits) == Some(kind)).then(|| heap_word_addr(bits))
}

pub fn object_size(heap_word: u64) -> usize {
    object_size_with_struct_payload(heap_word, |_| panic!("Struct size requires the owning SchemaRegistry"))
}

pub fn object_size_with_struct_payload(heap_word: u64, struct_payload_size: impl FnMut(u32) -> usize) -> usize {
    let kind = heap_kind_from_tagged(heap_word).expect("object_size requires a heap object word");
    let addr = heap_word_addr(heap_word) as *const u8;
    unsafe { object_size_of_kind(kind, addr, struct_payload_size) }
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

unsafe fn size_of_list(_addr: *const u8) -> usize {
    16
}

unsafe fn size_of_map(addr: *const u8) -> usize {
    unsafe { map_object_size(addr) }
}

unsafe fn size_of_struct(addr: *const u8, struct_payload_size: &mut impl FnMut(u32) -> usize) -> usize {
    let schema_id = unsafe { struct_schema_id(addr) };
    struct_size_for_payload(struct_payload_size(schema_id))
}

unsafe fn size_of_closure(addr: *const u8) -> usize {
    unsafe { closure_size(addr) }
}

unsafe fn size_of_bitstring(_addr: *const u8) -> usize {
    bitstring_size_for_bit_len(unsafe { bitstring_bit_len(_addr) })
}

unsafe fn size_of_binview(_addr: *const u8) -> usize {
    crate::bits::BINVIEW_BYTES
}

unsafe fn size_of_binref(_addr: *const u8) -> usize {
    crate::bits::BINREF_BYTES
}

unsafe fn size_of_resource(_addr: *const u8) -> usize {
    crate::resource::RESOURCE_STUB_SIZE
}

/// List cons cell: head (8) + link/head-kind (8) = 16 bytes.
///
/// `head` is raw payload. `link` stores an architecture-local tail address plus
/// a high metadata field: 4 bits of head kind followed by one alias flag bit,
/// and the terminator flag in bit 63.
/// Low pointer-alignment bits stay clear so future layout checks can keep using
/// normal aligned-address invariants.
///
/// A list that ends in a value that is not a list sets the terminator flag in
/// its last cell's link. The link's address is then a terminator cell: an
/// ordinary cell whose head holds that value as a payload word and a kind, and
/// whose tail is `[]`.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct ListCons {
    pub head: u64,
    link: u64,
}

const _: () = {
    assert!(mem::size_of::<ListCons>() == 16);
    assert!(mem::align_of::<ListCons>() == 8);
};

/// Where a list cell keeps its head's payload word.
pub const LIST_CONS_HEAD_OFFSET: usize = mem::offset_of!(ListCons, head);

/// Where a list cell keeps its link word, which holds the cell's alias bit.
pub const LIST_CONS_LINK_OFFSET: usize = mem::offset_of!(ListCons, link);

const LIST_LINK_KIND_SHIFT: u8 = AnyValueRefPacking::current().tag_shift();
const LIST_LINK_ALIAS_SHIFT: u8 = LIST_LINK_KIND_SHIFT + TAG_BITS as u8;
const LIST_LINK_KIND_MASK: u64 = KIND_FIELD_MASK << LIST_LINK_KIND_SHIFT;
pub const LIST_LINK_ALIAS_MASK: u64 = 1u64 << LIST_LINK_ALIAS_SHIFT;
const LIST_LINK_ADDR_MASK: u64 = AnyValueRefPacking::current().address_mask();
const _: () = assert!(
    AnyValueRefPacking::current().literal_bit() != LIST_LINK_ALIAS_MASK,
    "the literal bit and the alias bit are distinct"
);
/// Set in a link whose tail ends in a value that is not a list. The link's
/// address is then the terminator cell, and a flag with no address is a hole.
pub const LIST_LINK_TERMINATOR_MASK: u64 = 1u64 << 63;
const _: () = assert!(
    (LIST_LINK_TERMINATOR_MASK
        & (LIST_LINK_ADDR_MASK
            | LIST_LINK_KIND_MASK
            | LIST_LINK_ALIAS_MASK
            | AnyValueRefPacking::current().literal_bit()))
        == 0,
    "the terminator flag shares no bit with the address, kind, alias or literal bit"
);
const LIST_LINK_METADATA_MASK: u64 = LIST_LINK_KIND_MASK | LIST_LINK_ALIAS_MASK | LIST_LINK_TERMINATOR_MASK;

/// What a link says follows its cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListTail {
    /// The next cell, or `[]` when the address is 0.
    Proper(u64),
    /// The terminator cell: a 16-byte cell whose head is the value the list
    /// ends in and whose tail is `[]`.
    Terminator(u64),
    /// A terminator whose cell has not been placed yet. Only the code that
    /// fills a destination writes one, and every other reader refuses it.
    Hole,
}

impl ListTail {
    /// The tail as a term: `[]`, the rest of the list, or the value the list
    /// ends in. A hole is not a term, and is refused.
    ///
    /// # Safety
    /// A terminator or proper address must be a published list cell.
    pub unsafe fn value(self) -> AnyValue {
        match self {
            Self::Proper(0) => AnyValue::EmptyList,
            Self::Proper(addr) => AnyValue::heap_ptr(addr as *mut u8, ValueKind::LIST),
            Self::Terminator(addr) => unsafe { &*(addr as *const ListCons) }.head_value(),
            Self::Hole => panic!("a list tail that is a hole is not a value"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ListLink(u64);

impl ListLink {
    pub fn new(tail_bits: u64, head_kind: ValueKind) -> Self {
        Self::to_addr(list_tail_addr_from_bits(tail_bits), head_kind)
    }

    /// The link to the cell at `tail_addr`, or to the empty list when it is 0.
    /// A proper tail only: a list that ends in another value links through
    /// [`ListLink::to_terminator`].
    pub fn to_addr(tail_addr: u64, head_kind: ValueKind) -> Self {
        debug_assert_eq!(
            tail_addr & !LIST_LINK_ADDR_MASK,
            0,
            "a tail address carries no metadata"
        );
        Self(tail_addr | ((head_kind.tag() as u64) << LIST_LINK_KIND_SHIFT))
    }

    /// The link to the terminator cell at `cell_addr`.
    pub fn to_terminator(cell_addr: u64, head_kind: ValueKind) -> Self {
        debug_assert_ne!(cell_addr, 0, "a terminator cell has an address; a hole is `hole`");
        Self(Self::to_addr(cell_addr, head_kind).0 | LIST_LINK_TERMINATOR_MASK)
    }

    /// The link to a terminator that has no cell yet.
    pub fn hole(head_kind: ValueKind) -> Self {
        Self(Self::to_addr(0, head_kind).0 | LIST_LINK_TERMINATOR_MASK)
    }

    pub fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    pub fn raw(self) -> u64 {
        self.0
    }

    /// The kind tag of the head, read without checking it names a kind.
    #[inline(always)]
    pub fn head_tag(self) -> u8 {
        ((self.0 & LIST_LINK_KIND_MASK) >> LIST_LINK_KIND_SHIFT) as u8
    }

    pub fn head_kind(self) -> ValueKind {
        let tag = ((self.0 & LIST_LINK_KIND_MASK) >> LIST_LINK_KIND_SHIFT) as u8;
        ValueKind::new(tag).expect("list head kind tag")
    }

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

    pub fn aliased(self) -> bool {
        self.0 & LIST_LINK_ALIAS_MASK != 0
    }

    fn mark_aliased(&mut self) {
        self.0 |= LIST_LINK_ALIAS_MASK;
    }

    /// This link with its tail at `tail_addr`, zero for the empty list. The
    /// flag a terminator link carries stays, so a relocated terminator link
    /// still names its terminator cell.
    pub fn with_tail_addr(self, tail_addr: u64) -> Self {
        debug_assert_eq!(
            tail_addr & !LIST_LINK_ADDR_MASK,
            0,
            "a tail address carries no metadata"
        );
        Self((self.0 & LIST_LINK_METADATA_MASK) | tail_addr)
    }

    /// This link ending the way `other` does: behind the terminator flag when
    /// `other` is, so a copy of a cell keeps what its original's tail was.
    #[inline(always)]
    pub fn with_terminator_of(self, other: Self) -> Self {
        Self(self.0 | (other.0 & LIST_LINK_TERMINATOR_MASK))
    }

    pub fn with_head_kind(self, head_kind: ValueKind) -> Self {
        let metadata = self.0 & !LIST_LINK_KIND_MASK;
        Self(metadata | ((head_kind.tag() as u64) << LIST_LINK_KIND_SHIFT))
    }
}

impl ListCons {
    pub fn new(head_raw: u64, head_kind: ValueKind, tail_bits: u64) -> Self {
        Self::linked(head_raw, ListLink::new(tail_bits, head_kind))
    }

    /// A cell holding `head_raw` behind `link`, which carries the head's kind
    /// and the tail.
    pub fn with_link(head_raw: u64, link: ListLink) -> Self {
        Self::linked(head_raw, link)
    }

    /// A cell whose tail is the cell at `tail_addr`, or the empty list when it
    /// is 0.
    pub fn to_addr(head_raw: u64, head_kind: ValueKind, tail_addr: u64) -> Self {
        Self::linked(head_raw, ListLink::to_addr(tail_addr, head_kind))
    }

    fn linked(head_raw: u64, link: ListLink) -> Self {
        Self {
            head: head_raw,
            link: link.raw(),
        }
    }

    pub fn head_kind(&self) -> ValueKind {
        self.link().head_kind()
    }

    #[inline(always)]
    pub fn head_tag(&self) -> u8 {
        self.link().head_tag()
    }

    #[inline(always)]
    pub fn tail(&self) -> ListTail {
        self.link().tail()
    }

    pub fn tail_cell_addr(&self) -> u64 {
        self.link().tail_cell_addr()
    }

    pub fn head_raw_kind(&self) -> (u64, ValueKind) {
        (self.head, self.head_kind())
    }

    pub fn head_value(&self) -> AnyValue {
        AnyValue::decode_parts(self.head, self.head_kind().tag()).expect("list head value")
    }

    pub fn aliased(&self) -> bool {
        self.link().aliased()
    }

    /// Record that a second holder may exist, so the cell is never rewritten.
    /// A send, a gift, a capture or a share marks a cell; a collection never
    /// does.
    pub(crate) fn mark_aliased(&mut self) {
        let mut link = self.link();
        link.mark_aliased();
        self.link = link.raw();
    }

    /// Atomically protect a closed spine, stopping at an already protected tail.
    ///
    /// # Safety
    /// `addr` must be null or the start of a valid finite list spine exclusively
    /// owned by the current process while publication runs.
    pub(crate) unsafe fn share_spine(mut addr: *mut u8) -> usize {
        let mut marked = 0;
        while !addr.is_null() {
            let cons = unsafe { &mut *(addr as *mut Self) };
            if cons.aliased() {
                break;
            }
            cons.mark_aliased();
            marked += 1;
            addr = cons.tail_cell_addr() as *mut u8;
        }
        marked
    }

    /// Relocate the same logical tail in a collector-owned graph.
    pub(crate) fn relocate_tail_for_gc(&mut self, tail_addr: u64) {
        self.link = self.link().with_tail_addr(tail_addr).raw();
    }

    /// Point this cell, whose link is `link`, at the tail cell `tail_addr`,
    /// keeping the link's metadata. The collector's spine copy holds the link
    /// it read, so it is not read again.
    #[inline(always)]
    pub(crate) fn relink_for_gc(&mut self, link: ListLink, tail_addr: u64) {
        self.link = link.with_tail_addr(tail_addr).raw();
    }

    /// Close this cell's open tail with `link`. The cell's shared mark
    /// stays: closing a tail is not a rewrite and never makes a cell reusable.
    pub fn close_tail(&mut self, link: ListLink) {
        assert_eq!(self.tail(), ListTail::Hole, "only an open tail is closed");
        self.link = link.raw() | (self.link & LIST_LINK_ALIAS_MASK);
    }

    /// Replace this cell's head and link. The caller has established that no
    /// second holder shares the cell and that it is young: an old cell would
    /// come to point at a younger value that no minor collection looks for.
    /// The new link carries no alias bit and none of the old link's flags.
    pub fn rewrite(&mut self, head_raw: u64, link: ListLink) {
        debug_assert!(!self.aliased(), "a shared cell is never rewritten");
        self.head = head_raw;
        self.link = link.raw();
    }

    #[inline(always)]
    pub fn link(&self) -> ListLink {
        ListLink::from_raw(self.link)
    }
}

#[inline]
pub fn list_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::LIST)
}

#[inline]
pub fn list_tail_addr_from_bits(bits: u64) -> u64 {
    if bits == EMPTY_LIST {
        0
    } else if let Some(addr) = addr_of_kind(bits, ValueKind::LIST) {
        addr as u64
    } else {
        panic!("list tail must be [] or a list pointer, got {bits:#x}")
    }
}

#[inline]
pub fn map_tag_bytes_len(count: usize) -> usize {
    count.div_ceil(8) * 8
}

#[inline]
pub fn map_size_for_count(count: usize) -> usize {
    (8 + map_tag_bytes_len(count) + count * 16 + 15) & !15
}

#[inline]
pub fn map_keys_offset(count: usize) -> usize {
    8 + map_tag_bytes_len(count)
}

#[inline]
pub fn map_values_offset(count: usize) -> usize {
    map_keys_offset(count) + count * 8
}

#[inline]
pub fn map_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::MAP)
}

/// Where a struct's payload starts: its field slots, then their kind bytes,
/// follow the one header word.
pub const STRUCT_PAYLOAD_OFFSET: usize = 8;

#[inline]
pub const fn struct_size_for_payload(payload_size: usize) -> usize {
    (STRUCT_PAYLOAD_OFFSET + payload_size + 15) & !15
}

/// Where a struct or tuple of `fields` values keeps them: after the header
/// word, one 8-byte slot per field, then one kind byte per field, padded to a
/// whole word. The runtime, the collector and compiled code all place a field
/// by this one answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotLayout {
    fields: usize,
}

impl SlotLayout {
    pub const fn of(fields: usize) -> Self {
        Self { fields }
    }

    pub const fn fields(self) -> usize {
        self.fields
    }

    /// The bytes after the header: the slots and their kind bytes.
    pub const fn payload_size(self) -> usize {
        self.fields * 8 + ((self.fields + 7) & !7)
    }

    /// The whole object, as the heap places it.
    pub const fn size(self) -> usize {
        struct_size_for_payload(self.payload_size())
    }

    /// Where field `index` keeps its raw word, from the start of the object,
    /// however many fields there are.
    pub const fn slot_offset(index: usize) -> usize {
        STRUCT_PAYLOAD_OFFSET + index * 8
    }

    /// Where field `index` keeps its kind byte, from the start of the object.
    pub const fn kind_offset(self, index: usize) -> usize {
        STRUCT_PAYLOAD_OFFSET + self.fields * 8 + index
    }
}

#[inline]
pub fn struct_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::STRUCT)
}

/// Whether a struct's schema is a named struct, an Elixir `%Mod{}` record, as
/// opposed to a tuple or an internal layout. Only a named struct is a map.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructName {
    Named,
    Anonymous,
}

/// A struct's first word: the schema id in the high 32 bits, below it the
/// object's size in words and the entry count of the struct read as a map (for
/// a tuple, its arity), and below those the named bit, the shared bit and the
/// forwarding nibble. A live struct's low nibble is clear; only a forwarding
/// marker sets it.
///
/// The named bit repeats a fact of the schema, so that "is this struct a map"
/// is one test of the word a type test already loads. The count and the size
/// are facts of the schema too, written once here at birth and copied verbatim,
/// so that `map_size`, a tuple's arity and a copy read them from the word they
/// already hold. A count or size that does not fit its field holds
/// `STRUCT_HEADER_ASK_SCHEMA`. The constructor takes all of them, so a writer
/// cannot place a schema id without deciding each.
///
/// `fields` is the number of fields of the struct, and `size` the bytes the
/// object is allocated, as `struct_size_for_payload` gives them. The count
/// field holds a named struct's map keys and an anonymous struct's fields. A
/// tuple and an `Internal` schema are both anonymous, so the header cannot tell
/// them apart; an `Internal` schema must never be a runtime value that a tuple
/// row can read.
#[inline]
pub const fn struct_header_word(schema_id: u32, name: StructName, fields: usize, size: usize) -> u64 {
    let (named, key_count) = match name {
        StructName::Named => (STRUCT_HEADER_NAMED_MASK, struct_map_key_count(fields)),
        StructName::Anonymous => (0, fields),
    };
    ((schema_id as u64) << STRUCT_HEADER_SCHEMA_SHIFT)
        | (struct_header_field(size / 8) << STRUCT_HEADER_SIZE_SHIFT)
        | (struct_header_field(key_count) << STRUCT_HEADER_KEY_COUNT_SHIFT)
        | named
}

/// How many keys a named struct of `field_count` fields reads as a map: one
/// for each field and the `__struct__` key.
pub const fn struct_map_key_count(field_count: usize) -> usize {
    field_count + 1
}

/// Where a struct's first word keeps its schema id.
pub const STRUCT_HEADER_SCHEMA_SHIFT: i64 = 32;

/// The bits of each of the two counts a struct's first word keeps.
pub const STRUCT_HEADER_FIELD_BITS: u32 = 13;

/// Where a struct's first word keeps the entry count of the struct read as a
/// map, the answer of `map_size`: a named struct's fields and `__struct__`.
pub const STRUCT_HEADER_KEY_COUNT_SHIFT: u32 = 6;

/// Where a struct's first word keeps the object's allocated size in 8-byte
/// words, header included.
pub const STRUCT_HEADER_SIZE_SHIFT: u32 = STRUCT_HEADER_KEY_COUNT_SHIFT + STRUCT_HEADER_FIELD_BITS;

/// What either count holds when the header cannot say: the value does not fit
/// the field. The schema answers instead.
pub const STRUCT_HEADER_ASK_SCHEMA: u64 = (1 << STRUCT_HEADER_FIELD_BITS) - 1;

const _: () = assert!(STRUCT_HEADER_SIZE_SHIFT + STRUCT_HEADER_FIELD_BITS == STRUCT_HEADER_SCHEMA_SHIFT as u32);

/// `value` as a header field, or `STRUCT_HEADER_ASK_SCHEMA` when it does not
/// fit below it.
const fn struct_header_field(value: usize) -> u64 {
    if value < STRUCT_HEADER_ASK_SCHEMA as usize {
        value as u64
    } else {
        STRUCT_HEADER_ASK_SCHEMA
    }
}

/// `field` of a struct's first word, `None` when it asks the schema.
const fn struct_header_value(header: u64, shift: u32) -> Option<usize> {
    let field = (header >> shift) & STRUCT_HEADER_ASK_SCHEMA;
    if field == STRUCT_HEADER_ASK_SCHEMA {
        None
    } else {
        Some(field as usize)
    }
}

/// The count a struct's first word holds, the entries of a named struct read as
/// a map or the arity of a tuple, or `None` when the schema answers.
#[inline]
pub const fn struct_map_keys_of_header(header: u64) -> Option<usize> {
    struct_header_value(header, STRUCT_HEADER_KEY_COUNT_SHIFT)
}

/// The allocated size in 8-byte words of the object whose first word is
/// `header`: header included and rounded to a whole 16-byte slot, as
/// `struct_size_for_payload` places it. `None` when the schema answers.
#[inline]
pub const fn struct_words_of_header(header: u64) -> Option<usize> {
    struct_header_value(header, STRUCT_HEADER_SIZE_SHIFT)
}

/// The bit of a struct's first word that says a second holder may exist, so
/// the struct is never written again. It means what a list cell's alias bit
/// means, sits above the forwarding nibble, and below the named bit.
pub const STRUCT_HEADER_SHARED_MASK: u64 = 1 << 4;

/// The bit of a struct's first word that says its schema is a named struct.
/// It is set at birth and never changes, so a copy keeps it.
pub const STRUCT_HEADER_NAMED_MASK: u64 = 1 << 5;

/// The first word of a struct that is shared from birth: one in read-only
/// program data, which must never be written.
#[inline]
pub const fn shared_struct_header_word(schema_id: u32, name: StructName, fields: usize, size: usize) -> u64 {
    struct_header_word(schema_id, name, fields, size) | STRUCT_HEADER_SHARED_MASK
}

/// Whether the struct at `addr` belongs to a named struct schema.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object.
#[inline]
pub unsafe fn struct_is_named(addr: *const u8) -> bool {
    let header = unsafe { ptr::read(addr as *const u64) };
    header & STRUCT_HEADER_NAMED_MASK != 0
}

/// Whether the struct at `addr` may have a second holder.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object.
#[inline]
pub unsafe fn struct_is_shared(addr: *const u8) -> bool {
    let header = unsafe { ptr::read(addr as *const u64) };
    header & STRUCT_HEADER_SHARED_MASK != 0
}

/// Mark the struct at `addr` shared, writing only when it is not already: a
/// shared struct may be read-only program data. Answers whether this
/// call marked it.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object.
#[inline]
pub unsafe fn share_struct(addr: *mut u8) -> bool {
    if unsafe { struct_is_shared(addr) } {
        return false;
    }
    let header = unsafe { ptr::read(addr as *const u64) };
    unsafe { ptr::write(addr as *mut u64, header | STRUCT_HEADER_SHARED_MASK) };
    true
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object.
#[inline]
pub unsafe fn struct_schema_id(addr: *const u8) -> u32 {
    unsafe { ptr::read(addr.add(4) as *const u32) }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object.
#[inline]
pub unsafe fn struct_field_raw_slot(addr: *const u8, field_offset: u32) -> *mut u64 {
    unsafe { addr.add(STRUCT_PAYLOAD_OFFSET + field_offset as usize) as *mut u64 }
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict Struct object and
/// `kind_offset` must be the schema-derived offset of that field's kind byte.
#[inline]
pub unsafe fn struct_field_kind_slot(addr: *const u8, kind_offset: u32) -> *mut u8 {
    unsafe { addr.add(STRUCT_PAYLOAD_OFFSET + kind_offset as usize) as *mut u8 }
}

#[inline]
pub const fn bitstring_size_for_bit_len(bit_len: u64) -> usize {
    let bytes_len = (bit_len as usize).div_ceil(8);
    (8 + bytes_len + 1 + 15) & !15
}

/// The bytes of a read-only inline bitstring holding `bytes` as `bit_len`
/// bits: the header word, shared from birth because program data is never
/// written, then the payload, the NUL after it, and zeros up to the object's
/// size.
pub fn bitstring_object_image(bytes: &[u8], bit_len: u64) -> Vec<u8> {
    assert_eq!(
        bytes.len(),
        (bit_len as usize).div_ceil(8),
        "a bitstring holds exactly the bytes its bit length covers"
    );
    let mut image = (bitstring_header_word(bit_len) | BINARY_SHARED_MASK)
        .to_le_bytes()
        .to_vec();
    image.extend_from_slice(bytes);
    image.resize(bitstring_size_for_bit_len(bit_len), 0);
    image
}

#[inline]
pub fn bitstring_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::BITSTRING)
}

/// How far a bit length sits above the low bits of an inline bitstring's
/// header word.
pub const BITSTRING_BIT_LEN_SHIFT: u32 = 4;

/// Where an inline bitstring's bytes start, in bytes from the object.
pub const BITSTRING_BYTES_OFFSET: usize = 8;

/// The bit of a binary's first word that says a second holder may exist. It
/// is the bit a list cell's link uses for the same answer, above the kind
/// field of a tagged pointer, so it means one thing in both binary layouts: a
/// small bitstring's length header and a view's pointer to its BinRef. Clear,
/// the binary has one holder, and that holder owns the room after its last
/// byte. Set once and never cleared.
pub const BINARY_SHARED_MASK: u64 = LIST_LINK_ALIAS_MASK;

/// The bits of a small bitstring's first word that hold its length, below the
/// shared mark. The low nibble is clear in a live object.
pub const BITSTRING_HEADER_LEN_MASK: u64 = BINARY_SHARED_MASK - 1;

/// The most bits a binary's header can count.
pub const BINARY_MAX_BIT_LEN: u64 = BITSTRING_HEADER_LEN_MASK >> BITSTRING_BIT_LEN_SHIFT;

/// A binary's first word for a new, unshared object, in either form: the bit
/// length above four clear bits. A live binary's low nibble is clear; only a
/// forwarding marker sets it.
///
/// Every length fits by construction: an inline bitstring is under the inline
/// threshold, and a view is a window of a buffer whose allocation checked that
/// its bytes fit (`shared_bin_alloc_with`).
#[inline]
pub fn bitstring_header_word(bit_len: u64) -> u64 {
    debug_assert!(bit_len <= BINARY_MAX_BIT_LEN, "bitstring bit length overflow");
    bit_len << BITSTRING_BIT_LEN_SHIFT
}

/// Whether the inline bitstring at `addr` may have a second holder.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict inline Bitstring.
#[inline]
pub unsafe fn bitstring_is_shared(addr: *const u8) -> bool {
    let header = unsafe { ptr::read(addr as *const u64) };
    header & BINARY_SHARED_MASK != 0
}

/// Mark the inline bitstring at `addr` shared, writing only when it is not
/// already: a shared bitstring may be read-only program data. Answers whether
/// this call marked it.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict inline Bitstring.
pub unsafe fn share_bitstring(addr: *mut u8) -> bool {
    if unsafe { bitstring_is_shared(addr) } {
        return false;
    }
    let header = unsafe { ptr::read(addr as *const u64) };
    unsafe { ptr::write(addr as *mut u64, header | BINARY_SHARED_MASK) };
    true
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict inline Bitstring.
#[inline]
pub unsafe fn bitstring_bit_len(addr: *const u8) -> u64 {
    let header = unsafe { ptr::read(addr as *const u64) };
    (header & BITSTRING_HEADER_LEN_MASK) >> BITSTRING_BIT_LEN_SHIFT
}

/// # Safety
///
/// `addr` must point to the start of an initialized strict inline Bitstring.
#[inline]
pub unsafe fn bitstring_bytes_ptr(addr: *const u8) -> *const u8 {
    unsafe { addr.add(BITSTRING_BYTES_OFFSET) }
}

#[inline]
pub fn binview_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::BINVIEW)
}

#[inline]
pub fn resource_addr_from_tagged(bits: u64) -> Option<*mut u8> {
    addr_of_kind(bits, ValueKind::RESOURCE)
}

mod map_node;
pub use self::map_node::*;

pub const MAP_HEADER_FIELD_SHIFT: u32 = 4;
const MAP_DESTINATION_FIELD_BITS: u32 = 28;
const MAP_DESTINATION_FILLED_SHIFT: u32 = MAP_HEADER_FIELD_SHIFT + MAP_DESTINATION_FIELD_BITS;
const MAP_DESTINATION_FIELD_MASK: u64 = (1 << MAP_DESTINATION_FIELD_BITS) - 1;

/// The header bit of a map destination that is still being filled.
pub const MAP_DESTINATION_FLAG: u64 = 1 << 63;
/// Marks a destination that updates existing keys only (`%{map | k: v}`), as
/// opposed to one that builds a map from the keys it is given.
const MAP_UPDATE_FLAG: u64 = 1 << 62;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapDestinationKind {
    Build,
    Update,
}

impl MapDestinationKind {
    fn flags(self) -> u64 {
        match self {
            Self::Build => 0,
            Self::Update => MAP_UPDATE_FLAG,
        }
    }

    fn of_header(header: u64) -> Self {
        if header & MAP_UPDATE_FLAG == 0 {
            Self::Build
        } else {
            Self::Update
        }
    }
}

/// A published flat map's first word: the entry count above four clear bits.
/// A live map's low nibble is clear; only a forwarding marker sets it. Bits 62
/// and 63 stay clear: they name a trie node and a destination.
#[inline]
pub fn map_header_word(count: usize) -> u64 {
    assert!(
        (count as u64) < 1 << (62 - MAP_HEADER_FIELD_SHIFT),
        "map entry count overflow"
    );
    (count as u64) << MAP_HEADER_FIELD_SHIFT
}

/// An unpublished map destination's first word: the destination flag, its
/// kind, the capacity above four clear bits, and the number of entries filled
/// so far.
#[inline]
pub fn map_destination_header_word(capacity: usize, filled: usize, kind: MapDestinationKind) -> u64 {
    assert!(
        (capacity as u64) <= MAP_DESTINATION_FIELD_MASK && filled <= capacity,
        "map destination capacity"
    );
    MAP_DESTINATION_FLAG
        | kind.flags()
        | ((filled as u64) << MAP_DESTINATION_FILLED_SHIFT)
        | ((capacity as u64) << MAP_HEADER_FIELD_SHIFT)
}

/// `(capacity, filled, kind)` of an unpublished map destination.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object.
pub unsafe fn map_destination_state(addr: *const u8) -> (usize, usize, MapDestinationKind) {
    let header = unsafe { ptr::read(addr as *const u64) };
    assert_ne!(header & MAP_DESTINATION_FLAG, 0, "map is already published");
    (
        ((header >> MAP_HEADER_FIELD_SHIFT) & MAP_DESTINATION_FIELD_MASK) as usize,
        ((header >> MAP_DESTINATION_FILLED_SHIFT) & MAP_DESTINATION_FIELD_MASK) as usize,
        MapDestinationKind::of_header(header),
    )
}

/// The entries in the map: in a flat map, its slots; in a trie node, the
/// entries at and beneath it; in a destination, its capacity.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object.
#[inline]
pub unsafe fn map_count(addr: *const u8) -> usize {
    let header = unsafe { ptr::read(addr as *const u64) };
    if header & MAP_DESTINATION_FLAG != 0 {
        unsafe { map_destination_state(addr) }.0
    } else if map_header_is_trie_word(header) {
        map_trie_total(header)
    } else {
        (header >> MAP_HEADER_FIELD_SHIFT) as usize
    }
}

#[inline]
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object.
pub unsafe fn map_tag_ptr(addr: *const u8) -> *mut u8 {
    unsafe { addr.add(8) as *mut u8 }
}

#[inline]
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object with
/// exactly `count` entries.
pub unsafe fn map_keys_ptr(addr: *const u8, count: usize) -> *mut u64 {
    unsafe { addr.add(map_keys_offset(count)) as *mut u64 }
}

#[inline]
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object with
/// exactly `count` entries.
pub unsafe fn map_values_ptr(addr: *const u8, count: usize) -> *mut u64 {
    unsafe { addr.add(map_values_offset(count)) as *mut u64 }
}

#[inline]
pub fn map_pack_tag(key: ValueKind, value: ValueKind) -> u8 {
    (key.tag() << 4) | value.tag()
}

/// The key's kind tag in a map entry's tag byte.
#[inline(always)]
pub const fn map_key_tag(tag_byte: u8) -> u8 {
    tag_byte >> 4
}

/// The value's kind tag in a map entry's tag byte.
#[inline(always)]
pub const fn map_value_tag(tag_byte: u8) -> u8 {
    tag_byte & KIND_FIELD_MASK as u8
}

#[inline]
pub fn map_key_kind(tag_byte: u8) -> ValueKind {
    ValueKind::new(map_key_tag(tag_byte)).expect("map key kind tag")
}

#[inline]
pub fn map_value_kind(tag_byte: u8) -> ValueKind {
    ValueKind::new(map_value_tag(tag_byte)).expect("map value kind tag")
}

/// Entry `index` of the map at `addr`, in node order: key order in a flat map,
/// trie order in a trie. This is the one way to read "entry i of a map".
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object, and
/// `index` must be in bounds for that map's entry count.
#[inline]
pub unsafe fn map_entry(addr: *const u8, index: usize) -> (AnyValue, AnyValue) {
    let (node, slot) = unsafe { map_locate(addr, index) };
    unsafe { map_slot(node, slot) }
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

/// The key of entry `index`; a flat map's is decoded without its value.
///
/// # Safety
///
/// `addr` must point to the start of an initialized strict Map object, and
/// `index` must be in bounds for that map's entry count.
pub unsafe fn map_key(addr: *const u8, index: usize) -> AnyValue {
    if unsafe { map_header_is_trie(addr) } {
        return unsafe { map_entry(addr, index) }.0;
    }
    let count = unsafe { map_count(addr) };
    assert!(index < count, "map entry index out of bounds");
    unsafe { map_key_in_arrays(map_keys_ptr(addr, count), map_tag_ptr(addr), index) }
}

#[cfg(test)]
#[path = "any_value_test.rs"]
mod any_value_test;

/// Debug rendering of AnyValues. Any execution path (JIT, future
/// interp/AOT) can use the same rendering — values are uniformly tagged, regardless of
/// what produced them. The single runtime dependency is the heap's schema
/// registry + atom-name table on a `Process`, threaded in explicitly (a
/// nullable `*mut Process`) so two schedulers can render concurrently
/// without an ambient thread-local.
pub mod debug {
    use crate::module_name::ModuleName;

    use super::{
        AnyValue, AnyValueRef, EMPTY_LIST, FALSE_ATOM_ID, ListCons, ListTail, NIL_ATOM_ID, TRUE_ATOM_ID, ValueKind,
        closure_addr_from_tagged, closure_arity, closure_denotation, list_addr_from_tagged, map_addr_from_tagged,
        map_entries, struct_addr_from_tagged, struct_schema_id,
    };
    use crate::bits::{Bin, is_bitstring_like};
    use crate::heap::{FieldKind, SchemaIdentity};
    use crate::module_name::{alias_spelling, is_alias_namespace_atom};
    use crate::process::Process;
    use crate::term::{NumericMode, TermComparator};
    use std::slice;
    use std::str;

    /// How many more elements a rendering may print. A container spends one
    /// per element before it renders that element, and whatever the element
    /// renders inside spends from the same budget, so one `Limit` threads
    /// through the nesting the way `Inspect.Algebra.container_doc_with_opts`
    /// threads `Inspect.Opts.limit`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Limit {
        Count(u64),
        Infinity,
    }

    impl Limit {
        /// The count or `:infinity` an already checked option holds.
        fn of_option(proc: *mut Process, value: AnyValue) -> Self {
            match value {
                AnyValue::Int(count) if count >= 0 => Self::Count(count as u64),
                AnyValue::Atom(id) if atom_name(proc, id).as_deref() == Some("infinity") => Self::Infinity,
                other => panic!("inspect: a checked limit is a non-negative integer or :infinity, got {other:?}"),
            }
        }

        fn is_spent(self) -> bool {
            self == Self::Count(0)
        }

        fn less(self, spent: u64) -> Self {
            match self {
                Self::Count(count) => Self::Count(count.saturating_sub(spent)),
                Self::Infinity => Self::Infinity,
            }
        }
    }

    /// The `Inspect.Opts` a rendering reads: `limit:` is a budget that
    /// elements spend as they print, `printable_limit:` is how many characters
    /// of a string or charlist print, a size that is not spent, and
    /// `custom_options: [sort_maps: true]` sorts every map's pairs.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct InspectOptions {
        pub elements: Limit,
        pub printable: Limit,
        pub sort_maps: bool,
    }

    impl InspectOptions {
        /// `%Inspect.Opts{}`'s `limit`, `printable_limit` and `custom_options: []`.
        pub const DEFAULT: Self = Self {
            elements: Limit::Count(100),
            printable: Limit::Count(4096),
            sort_maps: false,
        };

        /// The options of a keyword list `Kernel.inspect/2` has already
        /// checked: the last of a key wins, and an absent key keeps its
        /// default.
        pub fn from_options(proc: *mut Process, options: AnyValue) -> Self {
            let mut parsed = Self::DEFAULT;
            for (key, value) in keyword_pairs(proc, options) {
                let AnyValue::Atom(id) = key else { continue };
                match atom_name(proc, id).as_deref() {
                    Some("limit") => parsed.elements = Limit::of_option(proc, value),
                    Some("printable_limit") => parsed.printable = Limit::of_option(proc, value),
                    Some("custom_options") => parsed.sort_maps = Self::sorts_maps(proc, value),
                    _ => {}
                }
            }
            parsed
        }

        /// `Keyword.get(custom_options, :sort_maps)` is truthy: the first
        /// `:sort_maps` entry that is neither `nil` nor `false`.
        fn sorts_maps(proc: *mut Process, custom_options: AnyValue) -> bool {
            let is_sort_maps = |key: &AnyValue| matches!(key, AnyValue::Atom(id) if atom_name(proc, *id).as_deref() == Some("sort_maps"));
            keyword_pairs(proc, custom_options)
                .into_iter()
                .find(|(key, _)| is_sort_maps(key))
                .is_some_and(
                    |(_, value)| !matches!(value, AnyValue::Atom(id) if id == NIL_ATOM_ID || id == FALSE_ATOM_ID),
                )
        }
    }

    /// The `{key, value}` pairs of a keyword list, in order.
    fn keyword_pairs(proc: *mut Process, list: AnyValue) -> Vec<(AnyValue, AnyValue)> {
        let Some(bits) = list.heap_object_word() else {
            return Vec::new();
        };
        list_walk(bits)
            .cells
            .into_iter()
            .filter_map(|cell| pair(proc, cell.head_value()))
            .collect()
    }

    /// An atom's name, when `proc` has one for it.
    fn atom_name(proc: *mut Process, id: u32) -> Option<String> {
        match id {
            NIL_ATOM_ID => return Some("nil".to_string()),
            TRUE_ATOM_ID => return Some("true".to_string()),
            FALSE_ATOM_ID => return Some("false".to_string()),
            _ => {}
        }
        if proc.is_null() {
            return None;
        }
        unsafe { &*proc }
            .node
            .atom_name(id)
            .filter(|name| !name.is_empty())
            .map(|name| name.to_string())
    }

    /// The operators and special forms Elixir writes without quotes:
    /// `Macro.classify_atom/1`'s unquoted operators and non-callable forms.
    /// `::`, `^^^`, `~~~`, `<|>`, `=>`, `//` and `?` are not among them.
    const UNQUOTED_ATOMS: &[&str] = &[
        "@", ".", "+", "-", "!", "^", "not", "&&", "&&&", "||", "|||", "and", "or", "in", "<>", "++", "--", "+++",
        "---", "..", "..//", "<<<", ">>>", "<<~", "~>>", "<~", "~>", "<~>", "*", "/", "=", "==", "!=", "=~", "===",
        "!==", "<", ">", "<=", ">=", "|>", "|", "&", "when", "**", "->", "<-", "\\\\", "...", "%{}", "{}", "<<>>", "%",
    ];

    enum AtomClass<'a> {
        Alias(&'a str),
        Unquoted,
        Quoted,
    }

    /// `Macro.classify_atom/1` for a named atom. An identifier starts with a
    /// letter or `_`, continues with letters, digits, `_` or `@`, and may end
    /// in one `?` or `!`.
    fn classify_atom(name: &str) -> AtomClass<'_> {
        if UNQUOTED_ATOMS.contains(&name) {
            return AtomClass::Unquoted;
        }
        match alias_spelling(name) {
            // `Elixir.Elixir.Foo` is spelled in full: `Elixir.Foo` would name
            // another atom.
            Some(_) if name.starts_with("Elixir.Elixir") => AtomClass::Alias(name),
            Some(path) => AtomClass::Alias(path),
            None if is_identifier(name) => AtomClass::Unquoted,
            None => AtomClass::Quoted,
        }
    }

    fn is_identifier(name: &str) -> bool {
        let body = name.strip_suffix(['?', '!']).unwrap_or(name);
        let mut chars = body.chars();
        chars.next().is_some_and(|first| first == '_' || first.is_alphabetic())
            && chars.all(|c| c == '_' || c == '@' || c.is_alphanumeric())
    }

    /// An atom as source writes it: `Macro.inspect_atom(:literal, atom)`.
    fn atom_literal(name: &str) -> String {
        if matches!(name, "nil" | "true" | "false") {
            return name.to_string();
        }
        match classify_atom(name) {
            AtomClass::Alias(text) => text.to_string(),
            AtomClass::Unquoted => format!(":{name}"),
            AtomClass::Quoted => format!(":\"{}\"", escape_for_display(name)),
        }
    }

    /// A fun by its source function's identity and its arity: the spelling of
    /// a fun that no capture names, and of any fun rendered without a process.
    pub fn closure_identity(denotation: super::ClosureDenotationId, arity: u16) -> String {
        format!("#fn<{}/{arity}>", denotation.user_index())
    }

    /// An atom as the name after a remote call's dot writes it:
    /// `Macro.inspect_atom(:remote_call, atom)`. A name that starts with an
    /// uppercase letter is quoted, since a bare `Foo` would read as a module.
    fn remote_call_name(name: &str) -> String {
        let reads_as_module = name.chars().next().is_some_and(char::is_uppercase);
        match classify_atom(name) {
            AtomClass::Unquoted if !reads_as_module => name.to_string(),
            _ => format!("\"{}\"", escape_for_display(name)),
        }
    }

    /// An atom as a keyword key writes it: `Macro.inspect_atom(:key, atom)`.
    fn atom_key(name: &str) -> String {
        match classify_atom(name) {
            AtomClass::Unquoted => format!("{name}:"),
            AtomClass::Alias(_) => format!("\"{name}\":"),
            AtomClass::Quoted => format!("\"{}\":", escape_for_display(name)),
        }
    }

    /// `inspect/1` with Elixir's default options.
    pub fn render_value(proc: *mut Process, value: AnyValue) -> String {
        render_with_options(proc, value, InspectOptions::DEFAULT)
    }

    /// `inspect/2` with `limit:`, `printable_limit:` and `custom_options:`.
    pub fn render_with_options(proc: *mut Process, value: AnyValue, options: InspectOptions) -> String {
        Renderer {
            proc,
            limit: options.elements,
            printable: options.printable,
            sort_maps: options.sort_maps,
        }
        .value(value)
    }

    /// The process is the heap's schema registry and the atom table; `limit`
    /// is what is left to spend, `printable` is how much of a string or
    /// charlist prints, and `sort_maps` orders a map's pairs by term order.
    struct Renderer {
        proc: *mut Process,
        limit: Limit,
        printable: Limit,
        sort_maps: bool,
    }

    impl Renderer {
        fn value(&mut self, value: AnyValue) -> String {
            match value.kind() {
                ValueKind::INT => (value.raw() as i64).to_string(),
                kind if kind.is_opaque_word() => render_opaque_word(kind, value.raw()),
                ValueKind::FLOAT => render_float(f64::from_bits(value.raw())),
                ValueKind::ATOM => self.atom(value.raw() as u32),
                ValueKind::LIST if value.raw() == 0 => "[]".to_string(),
                kind if kind.is_heap() => self.bits(value.heap_object_word().expect("heap object")),
                ValueKind::NULL => "null".to_string(),
                _ => format!("#value<{:#x}:{}>", value.raw(), value.kind().tag()),
            }
        }

        /// An atom id as Elixir's `inspect` writes it, or `:atom_N` when the
        /// process has no name for it. `proc` is nullable: the panic path and
        /// unit tests render without one.
        fn atom(&self, id: u32) -> String {
            match atom_name(self.proc, id) {
                Some(name) => atom_literal(&name),
                None => format!(":atom_{id}"),
            }
        }

        /// A fun as Elixir's `inspect` writes it: a named function in a module
        /// is the capture that names it, `&Mod.fun/arity`. Any other fun has
        /// no spelling in source, so it is `#fn<denotation/arity>`: the source
        /// function's identity followed by the arity, independent of code and
        /// capture storage.
        fn closure(&self, bits: u64) -> String {
            let p = closure_addr_from_tagged(bits).unwrap();
            let denotation = unsafe { closure_denotation(p) };
            let arity = unsafe { closure_arity(p) };
            let named = (!self.proc.is_null())
                .then(|| unsafe { &*self.proc }.node.closure_module_and_name(denotation))
                .flatten();
            match named {
                Some((module, name)) => format!("&{}.{}/{arity}", atom_literal(&module), remote_call_name(&name)),
                None => closure_identity(denotation, arity),
            }
        }

        /// A list the renderer walks: a non-null address that is not a
        /// literal. No program ships a list as read-only data, so the literal
        /// bit is clear on every one.
        fn is_proc_heap_list(&self, bits: u64) -> bool {
            list_addr_from_tagged(bits).is_some_and(|p| {
                !p.is_null() && !self.proc.is_null() && !super::AnyValueRefPacking::current().is_literal(bits)
            })
        }

        /// A map the renderer walks: a non-null address, on the heap or in
        /// read-only program data.
        fn is_walkable_map(&self, bits: u64) -> bool {
            map_addr_from_tagged(bits).is_some_and(|p| !p.is_null() && !self.proc.is_null())
        }

        fn bits(&mut self, bits: u64) -> String {
            if self.is_proc_heap_list(bits) {
                return self.list(bits);
            }
            if self.is_walkable_map(bits) {
                return self.map(bits);
            }
            if closure_addr_from_tagged(bits).is_some() {
                return self.closure(bits);
            }
            if struct_addr_from_tagged(bits).is_some() {
                return self.struct_value(bits);
            }
            if is_bitstring_like(bits) {
                return self.bitstring(bits);
            }
            // An empty list reaches here two ways: as the `EMPTY_LIST` sentinel,
            // and as a LIST-tagged word whose address is null, which is what a
            // nested `[]` is stored as.
            if bits == EMPTY_LIST || list_addr_from_tagged(bits).is_some_and(|p| p.is_null()) {
                "[]".into()
            } else {
                format!("#ptr<{:#x}>", bits)
            }
        }

        /// One element of a container: it costs one, and what it renders inside
        /// spends from what is left.
        fn element(&mut self, render: impl FnOnce(&mut Self) -> String) -> String {
            self.limit = self.limit.less(1);
            render(self)
        }

        /// `open`, the elements joined by commas, `close`. Once the budget is
        /// spent, `...` stands for whatever elements are left; an empty
        /// container has none and never shows it.
        fn container<T>(
            &mut self,
            open: &str,
            close: &str,
            items: impl IntoIterator<Item = T>,
            mut render: impl FnMut(&mut Self, T) -> String,
        ) -> String {
            let mut parts: Vec<String> = Vec::new();
            for item in items {
                if self.limit.is_spent() {
                    parts.push("...".to_string());
                    break;
                }
                parts.push(self.element(|renderer| render(renderer, item)));
            }
            format!("{open}{}{close}", parts.join(", "))
        }

        /// A heap Struct, by its schema's identity: a named struct as
        /// `%Name{field: value}` in schema order (a range as its literal), a tuple as
        /// `{a, b}`. Non-value fields are elided.
        fn struct_value(&mut self, bits: u64) -> String {
            let p = struct_addr_from_tagged(bits).expect("struct bits");
            let schema_id = unsafe { struct_schema_id(p) };
            let heap = &unsafe { &*self.proc }.heap;
            let (identity, fields): (SchemaIdentity, Vec<(Option<String>, u32)>) = {
                let reg = heap.schemas_registry();
                let registry = reg.borrow();
                let schema = registry.get(schema_id);
                let fields = schema
                    .fields
                    .iter()
                    .filter(|f| matches!(f.kind, FieldKind::AnyValue))
                    .map(|f| (f.name.clone(), f.offset))
                    .collect();
                (schema.identity.clone(), fields)
            };
            match identity {
                SchemaIdentity::Named(module) => {
                    let fields = fields
                        .into_iter()
                        .map(|(name, offset)| {
                            let name = name.expect("a named struct's fields are named");
                            (name, heap.read_field_slot(p, offset))
                        })
                        .collect();
                    self.named_struct(&module, fields)
                }
                SchemaIdentity::Tuple(_) | SchemaIdentity::Internal(_) => {
                    self.container("{", "}", fields, |renderer, (_, offset)| {
                        renderer.value(heap.read_field_slot(p, offset))
                    })
                }
            }
        }

        /// `%Name{field: value}`, the fields in the struct's declared order; a
        /// range prints as its literal.
        /// The `__exception__` field that marks an exception is not printed.
        fn named_struct(&mut self, module: &ModuleName, fields: Vec<(String, AnyValue)>) -> String {
            if crate::heap::Schema::is_range_module(module)
                && let [(_, first), (_, last), (_, step)] = fields[..]
            {
                return self.range(first, last, step);
            }
            let open = format!("%{}{{", atom_literal(&module.atom_name()));
            let entries = fields
                .into_iter()
                .filter(|(name, _)| name != "__exception__")
                .map(|(name, value)| (atom_key(&name), value))
                .collect();
            self.keyword_container(&open, "}", entries)
        }

        /// A range as its literal: `first..last`, and `//step` for a step
        /// other than 1.
        fn range(&mut self, first: AnyValue, last: AnyValue, step: AnyValue) -> String {
            let bounds = format!("{}..{}", self.value(first), self.value(last));
            match step {
                AnyValue::Int(1) => bounds,
                step => format!("{bounds}//{}", self.value(step)),
            }
        }

        /// A keyword key spelled as it prints (`a:`, `"foo bar":`), when `key`
        /// can head a keyword entry: an atom that is not an alias
        /// (`Inspect.List.keyword?/1`). This is the one place that decides
        /// keyword style, for lists of pairs and for maps alike.
        fn keyword_key(&self, key: AnyValue) -> Option<String> {
            let AnyValue::Atom(id) = key else {
                return None;
            };
            match atom_name(self.proc, id) {
                Some(name) if is_alias_namespace_atom(&name) => None,
                Some(name) => Some(atom_key(&name)),
                None => Some(format!("atom_{id}:")),
            }
        }

        /// `open`, `key: value` entries, `close`.
        fn keyword_container(&mut self, open: &str, close: &str, entries: Vec<(String, AnyValue)>) -> String {
            self.container(open, close, entries, |renderer, (key, value)| {
                format!("{key} {}", renderer.value(value))
            })
        }

        /// A heap Map as `%{k => v}`, or `%{k: v}` when every key can head a
        /// keyword entry, in the map's own order: key order for a flat
        /// map, trie order for a trie. A map whose keys spell a
        /// declared struct prints as that struct.
        fn map(&mut self, bits: u64) -> String {
            let p = map_addr_from_tagged(bits).unwrap();
            let map_ref = AnyValueRef::from_heap_object(ValueKind::MAP, p).expect("map ref");
            if let Some((module, fields)) = unsafe { &*self.proc }.heap.entries_spelling_a_struct(map_ref) {
                return self.named_struct(&module, fields);
            }
            let mut entries = unsafe { map_entries(p) };
            if self.sort_maps {
                self.sort_by_term_order(&mut entries);
            }
            let keywords: Option<Vec<(String, AnyValue)>> = entries
                .iter()
                .map(|(key, value)| Some((self.keyword_key(*key)?, *value)))
                .collect();
            match keywords {
                Some(keywords) if !keywords.is_empty() => self.keyword_container("%{", "}", keywords),
                _ => self.container("%{", "}", entries, |renderer, (key, value)| {
                    let key = renderer.value(key);
                    format!("{key} => {}", renderer.value(value))
                }),
            }
        }

        /// `:lists.sort/1` of `{key, value}` pairs: tuples compare by key and
        /// then by value, with `1` and `1.0` equal, and equal pairs keep
        /// their order.
        fn sort_by_term_order(&self, entries: &mut [(AnyValue, AnyValue)]) {
            let process = unsafe { &*self.proc };
            let registry = process.heap.schemas_registry();
            let schemas = registry.borrow();
            let comparator = TermComparator::new(&process.node, &schemas);
            let widening = |a, b| comparator.compare(a, b, NumericMode::Widening);
            entries.sort_by(|(ak, av), (bk, bv)| widening(*ak, *bk).then_with(|| widening(*av, *bv)));
        }

        fn bitstring(&mut self, bits: u64) -> String {
            let source = unsafe { Bin::of_binary(bits) };
            let bit_len = source.bit_len() as usize;
            let bytes = unsafe { slice::from_raw_parts(source.ptr(), bit_len.div_ceil(8)) };
            let full_bytes = bit_len / 8;
            let trailing_bits = bit_len % 8;

            // Byte-aligned and printable within `printable_limit:` characters
            // (`String.printable?/2`) renders as a quoted string, ending
            // `<> ...` when more text follows. The decision is purely
            // payload-driven (not the type system's brand axis), so every
            // execution path agrees without sharing type info at runtime.
            if trailing_bits == 0 && is_printable_within(&bytes[..full_bytes], self.printable) {
                let (escaped, truncated) = escape_within(&bytes[..full_bytes], self.printable);
                return format!("\"{escaped}\"{}", if truncated { " <> ..." } else { "" });
            }

            // Anything else is `<<…>>`: one element per byte, then the
            // trailing bits as `n::size(k)`.
            let mut elements: Vec<String> = bytes[..full_bytes].iter().map(|b| b.to_string()).collect();
            if trailing_bits > 0 {
                elements.push(format!(
                    "{}::size({})",
                    bytes[full_bytes] >> (8 - trailing_bits),
                    trailing_bits
                ));
            }
            self.container("<<", ">>", elements, |_, element| element)
        }

        /// A list: a charlist as `~c"…"`, a keyword list as `[a: 1]`, any
        /// other as `[1, 2]`. A list that ends in a value that is not a list
        /// prints as `[1, 2 | 3]` and is never a charlist or a keyword list.
        fn list(&mut self, bits: u64) -> String {
            let ListWalk { cells, terminator } = list_walk(bits);
            if let Some(terminator) = terminator {
                return self.improper_list(&cells, terminator);
            }
            if let Some(charlist) = self.charlist(&cells) {
                return charlist;
            }
            let keywords: Option<Vec<(String, AnyValue)>> = cells
                .iter()
                .map(|cell| {
                    let (key, value) = pair(self.proc, cell.head_value())?;
                    Some((self.keyword_key(key)?, value))
                })
                .collect();
            match keywords {
                Some(keywords) => self.keyword_container("[", "]", keywords),
                None => self.container("[", "]", cells, |renderer, cell| renderer.cons_head(cell)),
            }
        }

        /// `Inspect.List`'s charlist clause: a non-empty list whose first
        /// `printable_limit:` elements are ASCII printable
        /// (`List.ascii_printable?/2`) prints as `~c"..."`, ending
        /// `++ ...` when more text follows. The whole list has to be
        /// chardata, as `IO.chardata_to_string/1` requires; any other list
        /// prints as its elements.
        fn charlist(&self, cells: &[&ListCons]) -> Option<String> {
            let checked = match self.printable {
                Limit::Count(count) => cells.len().min(usize::try_from(count).unwrap_or(usize::MAX)),
                Limit::Infinity => cells.len(),
            };
            if cells.is_empty() || !cells[..checked].iter().all(|cell| is_ascii_printable_code(cell)) {
                return None;
            }
            let text = cells
                .iter()
                .map(|cell| {
                    (cell.head_kind() == ValueKind::INT)
                        .then(|| char::from_u32(cell.head as u32))
                        .flatten()
                })
                .collect::<Option<String>>()?;
            let (escaped, truncated) = escape_within(text.as_bytes(), self.printable);
            Some(format!("~c\"{escaped}\"{}", if truncated { " ++ ..." } else { "" }))
        }

        /// `Inspect.Algebra.container_each`'s improper clause: the budget is
        /// checked before anything, and the last element and the terminator
        /// form one item, `left | right`, which costs what one element costs.
        fn improper_list(&mut self, cells: &[&ListCons], terminator: &ListCons) -> String {
            let last = cells.len() - 1;
            let items = cells
                .iter()
                .enumerate()
                .map(|(index, cell)| (*cell, (index == last).then_some(terminator)));
            self.container("[", "]", items, |renderer, (cell, terminator)| {
                let head = renderer.cons_head(cell);
                match terminator {
                    Some(terminator) => format!("{head} | {}", renderer.cons_head(terminator)),
                    None => head,
                }
            })
        }

        fn cons_head(&mut self, cons: &ListCons) -> String {
            match cons.head_kind() {
                ValueKind::INT => (cons.head as i64).to_string(),
                kind if kind.is_opaque_word() => render_opaque_word(kind, cons.head),
                // `render_float`, not Rust's `to_string`: a whole float has to
                // keep its `.0` wherever it appears, or `JSON.encode` would
                // encode `[1.0]` as `[1]`.
                ValueKind::FLOAT => render_float(f64::from_bits(cons.head)),
                ValueKind::ATOM => self.atom(cons.head as u32),
                kind if kind.is_heap() => self.bits(super::heap_object_word(cons.head as *const u8, kind)),
                _ => format!("#slot<{:#x}:{}>", cons.head, cons.head_kind().tag()),
            }
        }
    }

    /// The two fields of a two-tuple.
    fn pair(proc: *mut Process, value: AnyValue) -> Option<(AnyValue, AnyValue)> {
        let p = struct_addr_from_tagged(value.heap_object_word()?)?;
        let heap = &unsafe { &*proc }.heap;
        let schema_id = unsafe { struct_schema_id(p) };
        let offsets: Vec<u32> = {
            let reg = heap.schemas_registry();
            let registry = reg.borrow();
            let schema = registry.get(schema_id);
            if schema.identity != crate::heap::SchemaIdentity::Tuple(2) {
                return None;
            }
            schema
                .fields
                .iter()
                .filter(|f| matches!(f.kind, FieldKind::AnyValue))
                .map(|f| f.offset)
                .collect()
        };
        let [key_offset, value_offset] = offsets.as_slice() else {
            return None;
        };
        Some((
            heap.read_field_slot(p, *key_offset),
            heap.read_field_slot(p, *value_offset),
        ))
    }

    /// The cells of a list in order, and the terminator cell when the last
    /// cell's tail is not a list.
    struct ListWalk<'a> {
        cells: Vec<&'a ListCons>,
        terminator: Option<&'a ListCons>,
    }

    fn list_walk<'a>(bits: u64) -> ListWalk<'a> {
        let mut walk = ListWalk {
            cells: Vec::new(),
            terminator: None,
        };
        let mut next = list_addr_from_tagged(bits).filter(|cell| !cell.is_null());
        while let Some(cell) = next {
            let cons = unsafe { &*(cell as *const ListCons) };
            walk.cells.push(cons);
            next = match cons.tail() {
                ListTail::Proper(0) => None,
                ListTail::Proper(addr) => Some(addr as *mut u8),
                ListTail::Terminator(addr) => {
                    walk.terminator = Some(unsafe { &*(addr as *const ListCons) });
                    None
                }
                ListTail::Hole => panic!("a list whose tail is a hole is not a value to render"),
            };
        }
        walk
    }

    /// A pid or a reference, rendered the way Elixir's `inspect/1` renders one:
    /// `#PID<0.N.S>` and `#Reference<0.A.B.C>`. A pid's word is split into the
    /// slot and the generation of the process table (`crate::proc_table`), which
    /// are the number and the serial Erlang prints; a reference's counter fills
    /// the last two of its three words.
    pub fn render_opaque_word(kind: ValueKind, word: u64) -> String {
        match kind {
            ValueKind::PID => format!(
                "#PID<0.{}.{}>",
                crate::proc_table::pid_slot(word as u32),
                crate::proc_table::pid_generation(word as u32)
            ),
            ValueKind::REF => format!("#Reference<0.0.{}.{}>", word >> 32, word & 0xffff_ffff),
            _ => panic!("a value of kind {kind:?} is not a pid or a reference"),
        }
    }

    /// A float, rendered the way Elixir's `inspect/1` renders it -- which is
    /// what `dbg` must match, because that is what the oracle twins print.
    ///
    /// `Inspect.Float` (elixir/lib/elixir/lib/inspect.ex:543) is
    /// `Float.to_string/1` with exactly one case layered on top:
    ///
    /// ```elixir
    /// if abs >= 1.0 and abs < 1.0e16 and trunc(float) == float do
    ///   [Integer.to_string(trunc(float)), ?., ?0]
    /// else
    ///   Float.to_charlist(float)
    /// end
    /// ```
    ///
    /// So a WHOLE float in `[1.0, 1.0e16)` is written out in full with a
    /// trailing `.0`, and everything else takes the shortest form. That is why
    /// `1.0e15` inspects as `1000000000000000.0` while `1.0e16` inspects as
    /// `1.0e16`, and why `0.00012` inspects as `1.2e-4` though `0.001` does
    /// not: below 1.0 the special case never applies.
    pub fn render_float(x: f64) -> String {
        let magnitude = x.abs();
        if (1.0..1.0e16).contains(&magnitude) && x.trunc() == x {
            // In range the truncation is exact and fits an i64 (1.0e16 is far
            // below i64::MAX), so this is the integer part written in full.
            return format!("{}.0", x.trunc() as i64);
        }
        float_to_string(x)
    }

    /// A float, rendered the way Elixir's `Float.to_string/1` renders it.
    ///
    /// `Float.to_string/1` is `:erlang.float_to_binary(f, [:short])`
    /// (elixir/lib/elixir/lib/float.ex:654): the shortest digit string that
    /// round-trips, then a choice of notation.
    ///
    /// The digits come from `ryu`, which is the algorithm OTP itself uses.
    /// Rust's own `Display` gives shortest-round-trip digits too, but breaks a
    /// tie the other way -- `2181495296738027.25` is exactly between two
    /// 17-digit strings, and Rust rounds up to `.3` where Erlang rounds
    /// half-to-even to `.2`. That is two values in every five thousand, which
    /// is precisely often enough to make an oracle flaky and rare enough to
    /// look like something else.
    ///
    /// The NOTATION is not ryu's own: it keeps `1.0e-5` positional as
    /// `0.00001`, where Elixir does not. Above `1.0e16` Elixir always goes
    /// scientific; below it, whichever form is shorter wins, a tie going to
    /// positional. That is why `1.0e14` is `1.0e14` while
    /// `123456789012345.0`, of the same magnitude, stays positional: there the
    /// digits are worth more than the exponent saves. No exponent threshold
    /// produces both, which is the trap this comment exists to keep someone
    /// out of.
    ///
    /// Verified against real Elixir on 4799 values, including 4000 random bit
    /// patterns and a dense sweep of the `1.0e16` boundary.
    pub fn float_to_string(x: f64) -> String {
        if !x.is_finite() {
            // Erlang has no infinities or NaN -- `1.0 / 0.0` raises there -- so
            // there is no parity to hold. Rust's rendering stands.
            return format!("{}", x);
        }
        let (negative, digits, exponent) = shortest_digits(x);
        let sign = if negative { "-" } else { "" };
        let scientific = format!("{sign}{}", scientific_form(&digits, exponent));
        if x.abs() >= 1.0e16 {
            return scientific;
        }
        let positional = format!("{sign}{}", positional_form(&digits, exponent));
        if scientific.len() < positional.len() {
            scientific
        } else {
            positional
        }
    }

    /// The shortest round-tripping decimal for `x`, as a sign, a digit string
    /// with no leading or trailing zeros, and the power of ten that the FIRST
    /// digit carries. `12.5` is `(false, "125", 1)`.
    fn shortest_digits(x: f64) -> (bool, String, i32) {
        let mut buffer = ryu::Buffer::new();
        let rendered = buffer.format_finite(x);
        let (negative, rendered) = match rendered.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, rendered),
        };
        let (mantissa, exponent) = match rendered.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => (mantissa, exponent.parse::<i32>().unwrap_or(0)),
            None => (rendered, 0),
        };
        let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let all: String = format!("{whole}{fraction}");
        let Some(first_significant) = all.find(|c| c != '0') else {
            return (negative, "0".to_string(), 0);
        };
        let exponent = exponent + (whole.len() as i32 - 1) - first_significant as i32;
        let digits = all[first_significant..].trim_end_matches('0');
        let digits = if digits.is_empty() { "0" } else { digits };
        (negative, digits.to_string(), exponent)
    }

    /// `d.ddde<exp>`, with the fractional digit Elixir always shows.
    fn scientific_form(digits: &str, exponent: i32) -> String {
        let (lead, rest) = digits.split_at(1);
        let rest = if rest.is_empty() { "0" } else { rest };
        format!("{lead}.{rest}e{exponent}")
    }

    /// `ddd.ddd`, padding with zeros on whichever side the exponent asks for.
    fn positional_form(digits: &str, exponent: i32) -> String {
        if exponent < 0 {
            let leading_zeros = "0".repeat((-exponent - 1) as usize);
            return format!("0.{leading_zeros}{digits}");
        }
        let integer_len = exponent as usize + 1;
        if digits.len() <= integer_len {
            let trailing_zeros = "0".repeat(integer_len - digits.len());
            return format!("{digits}{trailing_zeros}.0");
        }
        let (whole, fraction) = digits.split_at(integer_len);
        format!("{whole}.{fraction}")
    }

    /// Elixir's `String.printable?/1` on a string: every codepoint is a
    /// printable one. Printable are the ASCII graphic range with DEL, the
    /// controls `\a` through `\r` and `\e`, and every codepoint from U+00A0
    /// except the noncharacters U+FFFE and U+FFFF.
    pub fn is_printable_utf8(s: &str) -> bool {
        s.chars().all(is_printable_char)
    }

    fn is_printable_char(c: char) -> bool {
        matches!(c as u32, 0x20..=0x7F | 0x07..=0x0D | 0x1B)
            || (c as u32 >= 0xA0 && !matches!(c as u32, 0xFFFE | 0xFFFF))
    }

    /// An element of `List.ascii_printable?/2`: bell through carriage return,
    /// escape, or printable ASCII.
    fn is_ascii_printable_code(cell: &ListCons) -> bool {
        cell.head_kind() == ValueKind::INT && matches!(cell.head as i64, 7..=13 | 27 | 32..=126)
    }

    /// The first codepoint of `bytes` and its length, or `None` when `bytes`
    /// does not start with a well-formed one.
    fn next_codepoint(bytes: &[u8]) -> Option<(char, usize)> {
        let head = &bytes[..bytes.len().min(4)];
        let valid = match str::from_utf8(head) {
            Ok(text) => text,
            Err(error) => str::from_utf8(&head[..error.valid_up_to()]).ok()?,
        };
        let c = valid.chars().next()?;
        Some((c, c.len_utf8()))
    }

    /// `String.printable?(bytes, limit)`: the first `limit` codepoints are
    /// all printable.
    fn is_printable_within(bytes: &[u8], limit: Limit) -> bool {
        let (mut rest, mut limit) = (bytes, limit);
        while !limit.is_spent() && !rest.is_empty() {
            match next_codepoint(rest) {
                Some((c, len)) if is_printable_char(c) => {
                    rest = &rest[len..];
                    limit = limit.less(1);
                }
                _ => return false,
            }
        }
        true
    }

    /// Elixir's string escaper (`Code.Identifier.escape/2` with `"` as the
    /// quote), shared by strings, quoted atoms and charlists.
    fn escape_for_display(s: &str) -> String {
        escape_within(s.as_bytes(), Limit::Infinity).0
    }

    /// `Code.Identifier.escape(bytes, ?", limit)`: the escaped text of the
    /// first `limit` steps, and whether bytes remain. A step is one
    /// codepoint, one byte that is not part of one, or the two characters
    /// `#{`.
    fn escape_within(bytes: &[u8], limit: Limit) -> (String, bool) {
        let mut out = String::with_capacity(bytes.len());
        let (mut rest, mut limit) = (bytes, limit);
        while !rest.is_empty() {
            if limit.is_spent() {
                return (out, true);
            }
            rest = match rest {
                [b'"', tail @ ..] => {
                    out.push_str("\\\"");
                    tail
                }
                // `#{` is escaped so the rendering cannot read back as
                // interpolation, and only `#` immediately before `{`.
                [b'#', b'{', tail @ ..] => {
                    out.push_str("\\#{");
                    tail
                }
                _ => match next_codepoint(rest) {
                    Some((c, len)) => {
                        push_escaped(&mut out, c);
                        &rest[len..]
                    }
                    None => {
                        out.push_str(&format!("\\x{:02X}", rest[0]));
                        &rest[1..]
                    }
                },
            };
            limit = limit.less(1);
        }
        (out, false)
    }

    fn push_escaped(out: &mut String, c: char) {
        let named = match c {
            '\x07' => "\\a",
            '\x08' => "\\b",
            '\x7f' => "\\d",
            '\x1b' => "\\e",
            '\x0c' => "\\f",
            '\n' => "\\n",
            '\r' => "\\r",
            '\t' => "\\t",
            '\x0b' => "\\v",
            '\\' => "\\\\",
            '\0' => "\\0",
            _ => "",
        };
        let code = c as u32;
        if !named.is_empty() {
            out.push_str(named);
        } else if is_invisible(code) {
            out.push_str(&format!("\\u{code:04X}"));
        } else if matches!(code, 0x20..=0x7E | 0xA0..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x10FFFF) {
            out.push(c);
        } else if code < 0x100 {
            out.push_str(&format!("\\x{code:02X}"));
        } else if code < 0x10000 {
            out.push_str(&format!("\\x{{{code:04X}}}"));
        } else {
            out.push_str(&format!("\\x{{{code:06X}}}"));
        }
    }

    /// Characters that print as nothing or as a lookalike: Elixir writes them
    /// as `\uXXXX` so the text shows what is there.
    fn is_invisible(code: u32) -> bool {
        matches!(
            code,
            0xFEFF
                | 0x2061..=0x2064
                | 0x061C
                | 0x200E
                | 0x200F
                | 0x202A..=0x202E
                | 0x2066..=0x2069
                | 0xFFF9..=0xFFFC
                | 0x200C
                | 0x200D
                | 0x034F
                | 0x00A0
                | 0x200B
                | 0x2060
                | 0x2028
                | 0x2029
                | 0x2000..=0x200A
                | 0x205F
        )
    }

    #[cfg(test)]
    #[path = "any_value_debug_test.rs"]
    mod r2_tests;
}
