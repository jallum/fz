//! fz-IR: canonical CPS form for fz programs.
//!
//! Pure data + builder + pretty-printer. No translation, no execution here
//! (those are .11.4 and .11.5). Codegen consumes this in .11.7+.
//!
//! Shape:
//!   Module { fns, schemas } — holds all fns and the schema table.
//!   FnIr { blocks } — basic-block CFG. Each block has a list of let-bindings
//!     plus a terminator. Terminators are the CPS-shaped control: Goto, If,
//!     Call (with explicit continuation), TailCall (forwards our continuation),
//!     Return (invoke our frame's continuation), Halt (process result).
//!   Cont { fn_id, captured } — first-class continuation: an IR fn id plus a
//!     list of locals to splice in when invoked. Frames materialize these as
//!     special-purpose structs at codegen time.
//!
//! Multi-clause dispatch is NOT a runtime table — it lowers to a chain of
//! If-else continuations in this IR.

use crate::ast::{BitType, Endian};
use crate::fast_hash::{HashMap, HashSet};
use crate::modules::identity::{Mfa, ModuleName};
use crate::runtime_type_predicate::RuntimeTypePredicate;
use crate::source::Span;
use fz_runtime::heap::Schema;
use fz_runtime::process::AtomName;
use std::collections::BTreeMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::OnceLock;

/// fz-kgk — intrinsic identity for a callsite (call-shape terminator,
/// `Prim::MakeClosure`, or `Prim::Extern` stmt).
///
/// Carries the source `Span` for diagnostics. Identity is **pointer
/// equality on the inner `Rc`**: two `CallsiteIdent` values are equal iff
/// their `Rc`s alias the same allocation.
///
/// ## Identity discipline
///
/// - `from_source(span)` — lower-time construction. One per source
///   call expression.
/// - `clone()` — preserves identity. Cloning a `Term` shares the
///   ident; "same callsite, different position." Used by fuse / dce
///   / fold / per-spec body cloning.
/// - `synthetic()` — test-only. `FnBuilder` mints these so tests don't
///   thread spans manually.
///
/// ## Hashing
///
/// Hash uses the `Rc`'s pointer address. Stable within a single
/// process; not reproducible across runs. Golden dumps must render
/// by span and context, not by raw pointer.
#[derive(Clone, Debug)]
pub struct CallsiteIdent(Rc<CallsiteIdentInner>);

#[derive(Debug)]
pub struct CallsiteIdentInner {
    pub span: Span,
}

impl PartialEq for CallsiteIdent {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for CallsiteIdent {}
impl Hash for CallsiteIdent {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (Rc::as_ptr(&self.0) as usize).hash(h);
    }
}

impl CallsiteIdent {
    pub fn from_source(span: Span) -> Self {
        Self(Rc::new(CallsiteIdentInner { span }))
    }

    #[cfg(test)]
    pub fn synthetic() -> Self {
        Self(Rc::new(CallsiteIdentInner { span: Span::DUMMY }))
    }

    pub fn span(&self) -> Span {
        self.0.span
    }
}

/// The size a construction field writes: a literal, or an integer the program
/// computed. A construction never sizes a field by a pinned binary.
#[derive(Debug, Clone, PartialEq)]
pub enum FieldSizeIr {
    Literal(u32),
    Var(Var),
}

impl FieldSizeIr {
    pub fn var(&self) -> Option<Var> {
        match self {
            FieldSizeIr::Literal(_) => None,
            FieldSizeIr::Var(var) => Some(*var),
        }
    }
}

/// The size a pattern field reads.
#[derive(Debug, Clone, PartialEq)]
pub enum BitSizeIr {
    Literal(u32),
    Var(Var),
    /// As long as the binary the var holds.
    ByteSizeOf(Var),
}

impl BitSizeIr {
    pub fn var(&self) -> Option<Var> {
        match self {
            BitSizeIr::Literal(_) => None,
            BitSizeIr::Var(var) | BitSizeIr::ByteSizeOf(var) => Some(*var),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BitFieldIr {
    pub value: Var,
    /// The bytes of the field when its source is a binary literal; `value`
    /// holds the same binary.
    pub literal: Option<Vec<u8>>,
    pub ty: BitType,
    pub size: Option<FieldSizeIr>,
    pub endian: Endian,
    pub signed: bool,
    pub unit: Option<u32>,
}

/// One field of a bitstring pattern, as a match reads it.
#[derive(Debug, Clone, PartialEq)]
pub struct BitMatchField {
    pub ty: BitType,
    pub size: Option<BitSizeIr>,
    pub endian: Endian,
    pub signed: bool,
    pub unit: Option<u32>,
    /// The last field of the pattern: an unsized `binary` or `bits` reads to the
    /// end of the binary.
    pub is_last: bool,
}

impl BitMatchField {
    /// The bits the field spans when that is known without running the
    /// program: the size is a literal, or absent where the type has a default.
    /// `None` for a size read at run time, for the rest of a binary and for a
    /// utf field.
    pub fn static_bits(&self) -> Option<u64> {
        let unit = u64::from(self.unit.unwrap_or(self.ty.default_unit()));
        let size = |default: u64| match &self.size {
            None => Some(default),
            Some(BitSizeIr::Literal(n)) => Some(u64::from(*n)),
            Some(_) => None,
        };
        match self.ty {
            BitType::Integer => Some(size(8)? * unit),
            BitType::Float => Some(size(64)? * unit),
            BitType::Binary | BitType::Bits => Some(u64::from(self.literal_size()?) * unit),
            BitType::Utf8 | BitType::Utf16 | BitType::Utf32 => None,
        }
    }

    /// The bits the field spans past a whole byte, when the pattern says
    /// (`crate::ast::bit_remainder`). An unsized `bits` is the rest and says
    /// nothing.
    pub fn remainder(&self) -> Option<u64> {
        use crate::ast::BitSizeKnowledge;
        let size = match &self.size {
            None => BitSizeKnowledge::Absent,
            Some(BitSizeIr::Literal(n)) => BitSizeKnowledge::Literal(*n),
            Some(BitSizeIr::Var(_)) => BitSizeKnowledge::Runtime,
            Some(BitSizeIr::ByteSizeOf(_)) => BitSizeKnowledge::ByteSizeOf,
        };
        crate::ast::bit_remainder(self.ty, size, self.unit, false)
    }

    /// The width in bytes of an unsigned big-endian integer field whose extent
    /// is a whole number of bytes from one to seven: the fields a load reads.
    pub fn whole_byte_integer_width(&self) -> Option<u8> {
        let plain = self.ty == BitType::Integer && !self.signed && self.endian == Endian::Big;
        let bits = self.static_bits().filter(|_| plain)?;
        (bits % 8 == 0 && (8..=56).contains(&bits)).then_some((bits / 8) as u8)
    }

    /// Where and how wide the float this field is when it is read by a load from
    /// the binary's address: a `float` of a literal 32 or 64 bits that starts a
    /// whole number of bytes from the first bit. Any other float, and every
    /// other decoded field, is read by the runtime (`BitType::is_decoded`).
    pub fn inline_float(&self, start: FieldStart) -> Option<(u32, u8)> {
        let bits = self.static_bits().filter(|_| self.ty == BitType::Float)?;
        match (start.load()?, bits) {
            (FieldLoad::FromFirstByte(byte_offset), 32 | 64) => Some((byte_offset, bits as u8)),
            _ => None,
        }
    }

    /// Whether the runtime answers if the field fits and where it ends: its
    /// bytes decide, and no load reads them.
    pub fn asks_runtime(&self, start: FieldStart) -> bool {
        self.needs_integer_range_check() || (self.ty.is_decoded() && self.inline_float(start).is_none())
    }

    /// Whether the width and signedness alone leave the field's range open.
    pub(crate) fn needs_integer_range_check(&self) -> bool {
        self.ty == BitType::Integer
            && self
                .static_bits()
                .is_none_or(|width| fz_runtime::bitstr::integer_needs_range_check(width, self.signed))
    }

    fn literal_size(&self) -> Option<u32> {
        match self.size {
            Some(BitSizeIr::Literal(n)) => Some(n),
            _ => None,
        }
    }

    fn size_var(&self) -> Option<Var> {
        self.size.as_ref().and_then(BitSizeIr::var)
    }
}

/// What the program text says of where a bitstring field starts.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum FieldStart {
    /// This many bits from the first bit of the binary.
    Fixed(u64),
    /// Past the position of a cursor, by this many bits when the text says.
    PastCursor(Option<u64>),
    /// Somewhere only the running program knows.
    Unknown,
}

/// Where a whole-byte integer field is loaded from, when its start is known to
/// be on a byte boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldLoad {
    /// This many bytes from the binary's first byte.
    FromFirstByte(u32),
    /// At the byte the position names.
    AtPosition,
}

impl FieldStart {
    /// The start of the field after one that spans `extent` bits, when the
    /// text says how many.
    pub fn advanced_by(self, extent: Option<u64>) -> Self {
        match (self, extent) {
            (Self::Fixed(at), Some(extent)) => Self::Fixed(at + extent),
            (Self::PastCursor(Some(offset)), Some(extent)) => Self::PastCursor(Some(offset + extent)),
            (Self::PastCursor(_), _) => Self::PastCursor(None),
            (Self::Fixed(_) | Self::Unknown, _) => Self::Unknown,
        }
    }

    /// How a whole-byte integer field that starts here is loaded from the
    /// binary's address, when the text puts its start on a byte boundary.
    pub fn load(self) -> Option<FieldLoad> {
        match self {
            Self::Fixed(at) if at % 8 == 0 => Some(FieldLoad::FromFirstByte((at / 8) as u32)),
            Self::PastCursor(Some(offset)) if offset % 8 == 0 => Some(FieldLoad::AtPosition),
            Self::Fixed(_) | Self::PastCursor(_) | Self::Unknown => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnId(pub u32);

use crate::types::ClosureTarget;
impl From<FnId> for ClosureTarget {
    fn from(value: FnId) -> Self {
        Self(value.0)
    }
}

impl From<ClosureTarget> for FnId {
    fn from(value: ClosureTarget) -> Self {
        Self(value.0)
    }
}

/// Per-callsite specialization identifier. fz-ul4.29.2.
///
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockId(pub u32);

/// fz-9pr.1 — disambiguates *which kind of emit* a given block produces.
///
/// A single block can be the source of multiple callsite emits (e.g., a
/// `Term::Call` block produces both a `Direct` callee target and a
/// `Cont` target). The slot value names which one. Mirrors the
/// `EmitSlot` used by ir_planner's discovery walker — by hosting it in
/// fz_ir we make `CallsiteId` independent of planner internals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EmitSlot {
    /// `Term::Call` / `Term::TailCall` callee.
    Direct,
}

/// fz-kgk — the identity of one callsite in the module.
///
/// `(caller, ident, slot)` uniquely names a place that can produce a
/// callee target. `ident` is the intrinsic identity carried on the
/// `Term` (or callsite-bearing `Prim`); see [`CallsiteIdent`] for the
/// fork-vs-inherit rules.
///
/// Previously keyed by `(caller, block, slot)` where slot's MakeClosure
/// variant carried a `stmt_idx`. The positional keys broke under
/// post-planner passes that renumber blocks (per-spec fuse, dce_module's
/// internal fuse). The ident is intrinsic to the IR object and
/// survives all positional moves.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CallsiteId {
    pub caller: FnId,
    pub ident: CallsiteIdent,
    pub slot: EmitSlot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalCallEdge {
    pub callsite: CallsiteId,
    pub target: Mfa,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DirectCallTarget {
    Local(FnId),
    ProviderBoundary(Mfa),
}

impl DirectCallTarget {
    pub fn local_fn_id(&self) -> Option<FnId> {
        match self {
            Self::Local(fn_id) => Some(*fn_id),
            Self::ProviderBoundary(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProtocolCallTarget {
    pub protocol: ModuleName,
    pub callback: String,
    pub arity: usize,
}

impl CallsiteId {
    pub fn new(caller: FnId, ident: &CallsiteIdent, slot: EmitSlot) -> Self {
        Self {
            caller,
            ident: ident.clone(),
            slot,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Var(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OwnershipMode {
    Transfer,
    Share,
}

/// The actual operand of an edge that may split a usable reference.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OwnershipUse<T> {
    pub value: T,
    pub mode: OwnershipMode,
}

impl<T> OwnershipUse<T> {
    pub fn share(value: T) -> Self {
        Self {
            value,
            mode: OwnershipMode::Share,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExternId(pub u32);

/// Per-call-site key for concrete extern argument marshal decisions.
/// `stmt_idx` indexes the `Stmt::Let` in `(fn_id, block_id)`;
/// `arg_idx` indexes the `Prim::Extern` argument list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExternMarshalSite {
    pub block: BlockId,
    pub stmt_idx: usize,
    pub arg_idx: usize,
}

/// C ABI wire type for FZ `extern "C" def` declarations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternTy {
    I64,
    /// A pid or a reference: one word in an integer-bank register, held as
    /// a value of its own kind.
    Opaque(fz_runtime::any_value::ValueKind),
    /// C `int`: a 32-bit value in an integer-bank register. A C function
    /// returning one leaves the upper half of the return register alone, so
    /// the answer is only the low 32 bits, read as signed.
    I32,
    F64,
    /// C wire boolean: one `u64` word, with zero false and nonzero true.
    /// Source arguments are emitted as 0 or 1; this is neither Rust/C `bool`
    /// nor an fz atom id.
    Bool,
    Any,   // opaque u64 fz value
    Unit,  // maps to 0 on return
    Never, // diverges
    /// fz-0cv — pass `*const u8` to the bytes of a binary; length is the
    /// caller's responsibility (typically a separate `integer` arg, libc
    /// `write(fd, buf, len)` style). No NUL guarantee.
    Binary,
    /// fz-0cv — pass `*const u8` to the bytes of a binary with a
    /// guaranteed trailing NUL (libc `open(path, flags)` style). Relies
    /// on the +1-NUL invariant from [[fz-wu9]].
    CString,
    /// A binary taken from some bit position: the callee receives two words,
    /// the binary's reference word and the bit position its view starts at. The
    /// caller hands over a cursor (source and position) or a whole binary
    /// (position 0), so the callee never needs the view built.
    BinaryCursor,
    /// A value of any kind in two words: the word a container stores for it
    /// (a scalar's bits, or an object's address with its literal bit) and its
    /// kind. The callee rebuilds the value from the pair, so a scalar crosses
    /// without a box.
    StoredValue,
}

impl ExternTy {
    /// Whether a parameter of this type takes a value of any kind whole, so a
    /// composite value crosses it as one reference rather than in lanes.
    pub fn takes_a_whole_value(self) -> bool {
        matches!(self, ExternTy::Any | ExternTy::StoredValue)
    }

    /// The argument classes one parameter is passed as: a `binary_cursor` is
    /// a reference word followed by a bit position, and every other type is
    /// itself. A `stored_value` is one argument that occupies two words of the
    /// C signature.
    pub fn wire(self) -> impl Iterator<Item = ExternTy> {
        let (first, second) = match self {
            ExternTy::BinaryCursor => (ExternTy::Any, Some(ExternTy::I64)),
            other => (other, None),
        };
        std::iter::once(first).chain(second)
    }

    /// The C-signature classes a parameter list occupies.
    pub fn wire_classes(params: &[ExternTy]) -> Vec<ExternTy> {
        params.iter().flat_map(|ty| ty.wire()).collect()
    }
}

/// The physical result supplied by one foreign call.
///
/// Arguments and results are scalar in the v1 contract. A C function that can
/// fail declares it with `raises:`, which makes its result `Checked`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternReturn {
    Scalar(ExternTy),
    /// A value, or the failure of the operation that computes it, declared
    /// with `raises:`. The physical return is the pair `{value, failed}`; the
    /// semantic result is the value. A body raises `LastResort`; a guard fails
    /// its clause.
    Checked(ExternTy, crate::dispatch_matrix::pattern::LastResort),
}

impl ExternReturn {
    pub fn scalar(ty: ExternTy) -> Self {
        Self::Scalar(ty)
    }

    pub fn scalar_ty(&self) -> Option<ExternTy> {
        match self {
            Self::Scalar(ty) => Some(*ty),
            Self::Checked(..) => None,
        }
    }

    /// The two physical return registers, when the return is a pair.
    pub fn pair_fields(&self) -> Option<[ExternTy; 2]> {
        match self {
            Self::Checked(ty, _) => Some([*ty, ExternTy::Bool]),
            Self::Scalar(_) => None,
        }
    }
}

impl PartialEq<ExternTy> for ExternReturn {
    fn eq(&self, other: &ExternTy) -> bool {
        matches!(self, Self::Scalar(ty) if ty == other)
    }
}

impl PartialEq<ExternReturn> for ExternTy {
    fn eq(&self, other: &ExternReturn) -> bool {
        other == self
    }
}

/// Per-call-site marshal decision for an extern argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternMarshal {
    /// Fixed argument governed by `ExternDecl.params`.
    Fixed(ExternTy),
    /// Variadic argument whose concrete class needs post-typer resolution.
    Auto,
}

/// One argument to `Prim::Extern`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternArg {
    pub var: Var,
    pub marshal: ExternMarshal,
}

impl ExternArg {
    pub fn fixed(var: Var, ty: ExternTy) -> Self {
        Self {
            var,
            marshal: ExternMarshal::Fixed(ty),
        }
    }

    pub fn auto(var: Var) -> Self {
        Self {
            var,
            marshal: ExternMarshal::Auto,
        }
    }
}

/// The calling convention an `extern` declaration names.
///
/// `C` is a plain C symbol: it is called with exactly the declared arguments,
/// and a `binary` parameter arrives as a `*const u8` into the bytes.
///
/// `Fz` is an fz runtime helper: it receives the current `*mut Process` as an
/// implicit first argument -- everything that allocates on the process heap
/// needs one -- and a `binary` parameter arrives as the tagged value ref the
/// runtime itself works in.
///
/// The convention is DECLARED, so adding an allocating primitive is a
/// declaration plus a Rust function. It used to be keyed by symbol name, which
/// meant one hand-written rung in native codegen and another in the
/// interpreter for every such primitive, and no way for either to know it had
/// missed one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExternAbi {
    C,
    Fz,
}

impl ExternAbi {
    /// Every convention that exists. `parse` and the diagnostic that lists the
    /// alternatives both read this, so a new convention is one entry.
    pub const ALL: &'static [Self] = &[Self::C, Self::Fz];

    /// The name as written in the declaration. Anything else is a diagnostic
    /// there, never a silent fall back to C.
    pub fn parse(abi: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|candidate| candidate.as_str() == abi)
    }

    pub fn takes_process(self) -> bool {
        matches!(self, Self::Fz)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::C => "C",
            Self::Fz => "fz",
        }
    }
}

impl std::fmt::Display for ExternAbi {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One resolved `extern` declaration stored in `Module.externs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternDecl {
    pub id: ExternId,
    /// The C symbol the declaration resolves to.
    pub symbol: String,
    pub params: Vec<ExternTy>,
    pub variadic: bool,
    pub ret: ExternReturn,
    pub abi: ExternAbi,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Const {
    Int(i64),
    Float(f64),
    Atom(u32),
    Nil,
    True,
    False,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    /// The `==` OPERATOR, which compares numbers by value: `1 == 1.0` is true,
    /// and so are `[1] == [1.0]` and `%{a: 1} == %{a: 1.0}`.
    Eq,
    Neq,
    /// STRUCTURAL IDENTITY -- the `===` operator, and the question every kind of
    /// MATCHING asks. `1` and `1.0` are different values, so
    /// `case 1.0 do 1 -> ... end` must not match.
    ///
    /// Separate from `Eq` because they are two questions, not one question with
    /// a flag. They used to share `Eq`, with a `widen_numerics` boolean that
    /// each lowering call site set from what it happened to know about its
    /// caller -- so a guard, which reached the matching lowering, answered
    /// `same?(1, 1.0)` as `:different` where Elixir says `:equal` (fz-5xp.24).
    Identical,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

/// One field a struct update replaces: the slot the field has in the struct
/// layout, the key it has in the entries layout, and the new value.
#[derive(Debug, Clone, PartialEq)]
pub struct SlotStore<V> {
    pub slot: u32,
    pub key: V,
    pub value: V,
}

/// The physical form of one body-frame slot: one boxed word, a raw scalar, or
/// a stored word with the kind it is read as.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FrameLane {
    Ref,
    Int,
    Float,
    Atom,
    Stored,
    /// A destination word, always of kind `DESTINATION`.
    Destination,
}

/// Which field of an open constructor a destination names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenSlot {
    /// The tail of a list cell.
    ListTail,
    /// Field `index` of a tuple or struct of `fields` fields.
    Field { fields: usize, index: usize },
}

#[derive(Debug, Clone, PartialEq)]
pub enum Prim {
    Const(Const),
    BinOp(BinOp, Var, Var),
    UnOp(UnOp, Var),
    /// Publish an ownership-splitting edge; scalar lanes are unchanged.
    Share(Var),
    /// The value of a variable, as a variable of the type a passed test proved
    /// it has. It is the same value and costs nothing; what reads it knows what
    /// the test learned, and a proven scalar's kind is never asked again.
    Proven(Var),
    Extern(CallsiteIdent, ExternId, Vec<ExternArg>),
    /// Call the machine function `FnId` on the argument lanes and answer the
    /// lanes it returns, one variable each. The callee returns to this block
    /// the way a C function does, taking no continuation; if it raised, this
    /// function returns in turn without reaching the next statement.
    MachineCall(FnId, Vec<Var>),
    ListHead(Var),
    ListTail(Var),
    IsEmptyList(Var),
    IsListCons(Var),
    /// Build a tuple (struct with the canonical tuple-of-arity-N schema).
    MakeTuple(Vec<Var>),
    /// Build a named struct using a source `defstruct` schema.
    MakeStruct {
        module: fz_runtime::module_name::ModuleName,
        fields: Vec<(String, Var)>,
    },
    /// A list cell holding the head with its tail open, rebuilt from the cell
    /// of the retention's source when the list's head is its own.
    OpenListCell(Var, Option<ListRetention<Var>>),
    /// A tuple (no module) or struct whose `None` fields are open.
    OpenStruct {
        module: Option<fz_runtime::module_name::ModuleName>,
        fields: Vec<Option<Var>>,
    },
    /// The destination of the open field `slot` of the constructor.
    OpenSlot {
        object: Var,
        slot: OpenSlot,
    },
    /// Write the value into the open field the destination names.
    Fill {
        dest: Var,
        value: Var,
        slot: OpenSlot,
    },
    /// Project the i-th element of a tuple.
    TupleField(Var, u32),
    /// Project a named field from a schema-backed struct.
    StructField(Var, String),
    /// The value an atom key names in a map the types say names no module,
    /// found by an inline scan of its entries; nil when the key is absent.
    MapField(Var, String),
    /// Project a field of a map the types say is a `module` struct. In the
    /// struct layout it is `slot`; in any other layout it is found as `field`.
    StructSlot {
        base: Var,
        module: fz_runtime::module_name::ModuleName,
        slot: u32,
        field: String,
    },
    /// Whether a map the types say is a `module` struct holds `field`. In the
    /// struct layout every field is held; in any other layout it is looked up.
    StructKeyHeld {
        base: Var,
        module: fz_runtime::module_name::ModuleName,
        field: String,
    },
    /// Project the module atom a struct belongs to (`p.__struct__`).
    StructModule(Var),
    /// Build a list [v1, v2, ... | optional_tail]; tail defaults to Nil.
    MakeList(Vec<Var>, Option<Var>, Option<ListRetention<Var>>),
    /// Build a thin function reference: callable code identity with no
    /// environment payload.
    MakeFnRef(CallsiteIdent, FnId),
    /// Allocate a closure: callable code identity plus the captured
    /// environment locals.
    MakeClosure(CallsiteIdent, FnId, Vec<Var>),
    /// A map literal: each `(key, value)` of `entries` becomes an entry of one
    /// published map. `in_key_order` says the entries are already in the
    /// runtime's key order with no key repeated, so nothing is sorted;
    /// otherwise the runtime sorts them and keeps the last of a repeated key.
    MakeMap {
        entries: Vec<(Var, Var)>,
        in_key_order: bool,
    },
    /// The map `%{base | k: v}` stores into: a copy of `base`, or `base`
    /// itself when a store into it copies. An update's map is threaded: each
    /// store takes one and answers the one the next store takes, so nothing
    /// else can hold it, and the last store's answer is the update's result.
    MapUpdateCopy(Var),
    /// Replace one key's value in an update's map and answer the map to
    /// continue with. A key the base lacks answers the miss, and so does
    /// every store after it.
    MapUpdateStore {
        map: Var,
        key: Var,
        value: Var,
    },
    /// `map` with `key` holding `value`, added when `map` lacks it: one step
    /// of `%{base |+ k: v}`. It answers a new map and cannot miss.
    MapPut {
        map: Var,
        key: Var,
        value: Var,
    },
    /// `base`, which the types say is a `module` struct of `arity` fields,
    /// with each of `stores` replacing a field. In the struct layout each
    /// value is stored in its slot, of `base` itself when `rewrite` permits
    /// and nothing else holds it, otherwise of a copy; in the entries layout
    /// each value is put under its key.
    StructWith {
        base: Var,
        module: ModuleName,
        arity: u32,
        stores: Vec<SlotStore<Var>>,
        rewrite: RewritePermission,
    },
    /// `m[k]` — bracket access. Returns nil if key absent.
    MapGet(Var, Var),
    /// Matcher-only map lookup. Returns a private miss sentinel if absent so
    /// present `nil` remains distinguishable from absence.
    MatcherMapGet(Var, Var),
    /// True when a `MatcherMapGet` or `MapUpdateStore` result is the private
    /// miss sentinel: the key is absent, or an update named a key its base
    /// lacks.
    IsMapMiss(Var),
    /// Build a bitstring from a sequence of fields.
    MakeBitstring(Vec<BitFieldIr>),
    /// fz-cty.8 — byte-payload bitstring with materialised bytes and bit
    /// length. Codegen interns the payload as a module-private data symbol and
    /// emits a single allocation call.
    ConstBitstring(Vec<u8>, u64),
    /// The bit length of a binary or bitstring: what a match's position is
    /// compared against. A value that is not a binary answers -1, which no
    /// position is at or before, so one read of the value's kind both tests it
    /// and resolves its length, and a bounds compare against it fails.
    BitstringBitLen(Var),
    /// The bit length of a value the lowering has proven a binary: one read of
    /// its header, with no test of its kind.
    BinaryBitLen(Var),
    /// The address of the first byte of a binary's bits, a raw integer.
    ///
    /// Native code only. The address names bytes the process's heap may move,
    /// and the heap moves only when the process ends a quantum, which compiled
    /// code does at a call or a back edge. So the address is good for the
    /// straight-line run of prims that follows it, and a reader of it must not
    /// be reached through a call or a back edge.
    BitstringBase(Var),
    /// True when `field`, starting at bit `pos`, lies within the `bit_len` bits
    /// of the binary it is matched against. A `binary` or `bits` field without a
    /// size is the rest and fits only as the last field; an integer is at most
    /// 64 bits wide. The compare is signed, so the -1 that `BitstringBitLen`
    /// answers for a value that is not a binary fits no sized field; a bare
    /// `bits` rest asks nothing of the length.
    BitFieldFits {
        pos: Var,
        bit_len: Var,
        field: BitMatchField,
    },
    /// The position just after `field`, which starts at bit `pos`: `pos + size *
    /// unit`. Only a field whose width is known without reading the binary has
    /// one: the last field reads to the end, and a `utf8` field has a `BitFieldEnd`.
    BitFieldNext {
        pos: Var,
        field: BitMatchField,
    },
    /// The position just after `field`, which starts at bit `pos` of `source`,
    /// or -1 when the binary does not hold it. The runtime reads the bytes, for
    /// a field whose width they decide: a `utf8` field.
    BitFieldEnd {
        source: Var,
        pos: Var,
        field: BitMatchField,
    },
    /// The value of `field` at bit `pos` of `source`: an integer for an
    /// integer or `utf8` field, a binary for a `binary` or `bits` field. The field is
    /// known to fit (`BitFieldFits` held, or an earlier dispatch proved the
    /// whole pattern), so a read has no miss to report.
    BitReadField {
        source: Var,
        pos: Var,
        field: BitMatchField,
    },
    /// The unsigned big-endian integer of `bytes` bytes that starts
    /// `byte_offset` bytes past `base`, a `BitstringBase`. The field is known to
    /// fit.
    BitReadByteInt {
        base: Var,
        byte_offset: u32,
        bytes: u8,
    },
    /// The unsigned big-endian integer of `bytes` bytes that starts at bit
    /// `pos` past `base`, a `BitstringBase`. The position is known only when the
    /// program runs and need not fall on a byte boundary. The field is known to
    /// fit.
    BitReadByteIntAt {
        base: Var,
        pos: Var,
        bytes: u8,
    },
    /// The float of `bits` (32 or 64) bits, in the byte order `endian`, that
    /// starts `byte_offset` bytes past `base`, a `BitstringBase`, as a raw f64.
    /// The field is known to fit; whether it is finite is `FloatIsFinite`'s
    /// question.
    BitReadFloat {
        base: Var,
        byte_offset: u32,
        bits: u8,
        endian: Endian,
    },
    /// True when a float is neither NaN nor infinite.
    FloatIsFinite(Var),
    /// The `try` body completed: pop the process's innermost handler.
    PopHandler,
    /// Runtime-membership check over the first-class runtime-observable
    /// predicate layer. Semantic dispatch/refinement stays in `Ty`; direct
    /// runtime tests and cached receive dispatch lower through this explicit
    /// predicate seam because the runtime sees tags/shapes, not full semantic
    /// types.
    RuntimeTypeTest(Var, Box<RuntimeTypePredicate>),
    /// Whether the value is an integer and one of these.
    IntegerIn(Var, crate::dispatch_matrix::IntegerSet),
    /// Read one captured value back out of a closure object.
    ///
    /// Captures retain lexical source order. The slot's runtime kind describes
    /// its storage; callers project the complete value to their required ABI.
    ClosureCapture {
        closure: Var,
        index: u32,
    },
    /// The body frame the running continuation resumes in: the record that
    /// holds every value of its body that lives across a call.
    Frame,
    /// Read the value in `slot` of `frame`.
    FrameLoad {
        frame: Var,
        slot: u32,
        lane: FrameLane,
    },
    /// Write `value` into the empty `slot` of `frame`. The result is the frame
    /// to use from here on: a value only the collector can keep alive moves
    /// the frame onto the heap first.
    FrameStore {
        frame: Var,
        slot: u32,
        lane: FrameLane,
        value: Var,
    },
    /// The value in `slot` of `frame` is dead: a heap value there is
    /// released. The result is `frame`.
    FrameClear {
        frame: Var,
        slot: u32,
    },
}

impl Prim {
    /// Calls `used` with every `Var` this prim reads. The single exhaustive
    /// source of truth for prim operand vars — backward slices (dispatch-mask
    /// analysis) and liveness (`ir_dce`) both rely on it, so the compiler-
    /// enforced exhaustive match guarantees no operand is ever silently missed.
    pub fn for_each_used_var(&self, used: &mut impl FnMut(Var)) {
        match self {
            Prim::Const(_) | Prim::MakeFnRef(_, _) | Prim::PopHandler => {}
            Prim::ConstBitstring(_, _) => {}
            Prim::BinOp(_, a, b) => {
                used(*a);
                used(*b);
            }
            Prim::Share(a)
            | Prim::Proven(a)
            | Prim::UnOp(_, a)
            | Prim::ListHead(a)
            | Prim::ListTail(a)
            | Prim::IsEmptyList(a)
            | Prim::IsListCons(a) => {
                used(*a);
            }
            Prim::Extern(_, _, args) => {
                for arg in args {
                    used(arg.var);
                }
            }
            Prim::MachineCall(_, args) | Prim::MakeTuple(args) => {
                for v in args {
                    used(*v);
                }
            }
            Prim::MakeStruct { fields, .. } => {
                for (_, v) in fields {
                    used(*v);
                }
            }
            Prim::OpenListCell(head, retention) => {
                used(*head);
                if let Some(retention) = retention {
                    used(retention.source);
                }
            }
            Prim::OpenStruct { fields, .. } => {
                for v in fields.iter().flatten() {
                    used(*v);
                }
            }
            Prim::OpenSlot { object, .. } => {
                used(*object);
            }
            Prim::Fill { dest, value, .. } => {
                used(*dest);
                used(*value);
            }
            Prim::TupleField(a, _)
            | Prim::StructField(a, _)
            | Prim::MapField(a, _)
            | Prim::StructSlot { base: a, .. }
            | Prim::StructKeyHeld { base: a, .. }
            | Prim::StructModule(a) => {
                used(*a);
            }
            Prim::MakeList(els, tail, retention) => {
                for v in els {
                    used(*v);
                }
                if let Some(t) = tail {
                    used(*t);
                }
                if let Some(retention) = retention {
                    used(retention.source);
                }
            }
            Prim::MakeClosure(_, _, caps) => {
                for v in caps {
                    used(*v);
                }
            }
            Prim::MakeMap { entries, .. } => {
                for (key, value) in entries {
                    used(*key);
                    used(*value);
                }
            }
            Prim::MapUpdateCopy(base) => {
                used(*base);
            }
            Prim::MapUpdateStore { map, key, value } | Prim::MapPut { map, key, value } => {
                used(*map);
                used(*key);
                used(*value);
            }
            Prim::StructWith { base, stores, .. } => {
                used(*base);
                for store in stores {
                    used(store.key);
                    used(store.value);
                }
            }
            Prim::MapGet(a, b) | Prim::MatcherMapGet(a, b) => {
                used(*a);
                used(*b);
            }
            Prim::IsMapMiss(v) => {
                used(*v);
            }
            Prim::MakeBitstring(fields) => {
                for f in fields {
                    used(f.value);
                    f.size
                        .as_ref()
                        .and_then(FieldSizeIr::var)
                        .into_iter()
                        .for_each(&mut *used);
                }
            }
            Prim::BitstringBitLen(a) | Prim::BinaryBitLen(a) => {
                used(*a);
            }
            Prim::BitstringBase(a) => {
                used(*a);
            }
            Prim::BitReadByteInt { base, .. } | Prim::BitReadFloat { base, .. } => {
                used(*base);
            }
            Prim::FloatIsFinite(v) => {
                used(*v);
            }
            Prim::BitReadByteIntAt { base, pos, .. } => {
                used(*base);
                used(*pos);
            }
            Prim::BitFieldFits { pos, bit_len, field } => {
                used(*pos);
                used(*bit_len);
                field.size_var().into_iter().for_each(&mut *used);
            }
            Prim::BitFieldNext { pos, field } => {
                used(*pos);
                field.size_var().into_iter().for_each(&mut *used);
            }
            Prim::BitFieldEnd { source, pos, field } | Prim::BitReadField { source, pos, field } => {
                used(*source);
                used(*pos);
                field.size_var().into_iter().for_each(&mut *used);
            }
            Prim::RuntimeTypeTest(v, _) | Prim::IntegerIn(v, _) => {
                used(*v);
            }
            Prim::ClosureCapture { closure, .. } => {
                used(*closure);
            }
            Prim::Frame => {}
            Prim::FrameLoad { frame, .. } | Prim::FrameClear { frame, .. } => {
                used(*frame);
            }
            Prim::FrameStore { frame, value, .. } => {
                used(*frame);
                used(*value);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Let(Var, Prim),
    /// Bind every physical result produced by one multi-result primitive.
    /// The first user is a fixed C scalar-pair return; keeping both vars on
    /// the statement makes it impossible to route the call through a scalar
    /// `LowerOut` and silently discard one ABI field.
    LetMany(Vec<Var>, Prim),
}

impl Stmt {
    pub fn prim(&self) -> &Prim {
        match self {
            Self::Let(_, prim) | Self::LetMany(_, prim) => prim,
        }
    }

    pub fn prim_mut(&mut self) -> &mut Prim {
        match self {
            Self::Let(_, prim) | Self::LetMany(_, prim) => prim,
        }
    }
}

/// First-class continuation: an IR fn to invoke with the given captured vars
/// (plus the value(s) being returned to it, supplied by the caller at runtime).
///
/// A continuation is resumed at most once, and its frame is dead after the
/// resume reads it. Three things make that so: collections run only at quantum
/// end, never between a resume's reads and its release; a runnable process and
/// a park record take their continuation out of their own storage when they
/// resume it; and a try handler captures the outer continuation and is popped
/// before that continuation resumes. Native code releases the frame at entry with one
/// store of its address into the process's region top, which drops it and every
/// frame made after it (`release_resumed_frame`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cont {
    pub fn_id: FnId,
    pub captured: Vec<Var>,
}

/// fz-fyq.2 — which branch of a `Term::If` is provably never taken.
///
/// Published per `(FnId, BlockId)` by frontends that prove a conditional arm dead.
/// Cross-spec consensus: a branch is `Dead` only if every live spec of the
/// enclosing fn agreed the scrutinee narrows to `none` on that side. A
/// branch dead under some specs and live under others is source-reachable
/// and must not appear here (e.g. `sum`'s `[]` arm — dead in the narrow
/// fz-fyq.1 — origin of a `Term::If`, set at lowering time.
///
/// Distinguishes user-authored conditionals (`if`/`case`/`with`/guards in
/// the source) from `If` terminators ir_lower generates as scaffolding for
/// pattern dispatch. Consumers branch on this:
///
/// - The unreachable-arm diagnostic (`collect_diagnostics`) fires only on
///   `User` — a synthesized check the planner proves dead is not noise the
///   programmer caused.
/// - Planned-body materialization may fold any-origin dead branches once the
///   planner publishes the branch as dead for that specialization.
///
/// On the term itself, not in a side-table: transformations that clone,
/// remove, or renumber blocks must carry branch origin with the branch, so
/// survival is structural instead of depending on stale `(FnId, BlockId)`
/// metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BranchOrigin {
    /// Hand-written conditional in source: `if`, `case`, `with`, fn guards.
    User,
    /// Generated by multi-clause fn-clause selection.
    ClauseDispatch,
}

/// What a call through a value has to test at run time before it enters the
/// value's code. The compiler decides it once, from the type of the callee and
/// the count of arguments, and every stage that cares reads that answer: what
/// the activation can raise, whether the `ErlangError` struct is registered,
/// and the tests the call emits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CalleeCheck {
    /// Every value the callee can be is a closure of exactly the call's
    /// arity: nothing is tested and the call cannot fail.
    Proven,
    /// The callee is a function, but the type does not say it has the call's
    /// arity: its arity is tested.
    Arity,
    /// The callee may be any value: its kind and then its arity are tested.
    KindAndArity,
}

impl CalleeCheck {
    /// Whether the call can raise a bad call at run time.
    pub fn can_fail(self) -> bool {
        self != Self::Proven
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Goto(BlockId, Vec<Var>),
    If {
        cond: Var,
        then_b: BlockId,
        else_b: BlockId,
        origin: BranchOrigin,
    },
    /// Branches on whether `subject` has `property` -- a map or a named struct
    /// has a `MapSize` -- and hands that property to `then_b`, whose one
    /// parameter receives it. A subject without it goes to `else_b`. The test
    /// and the read are one load of the subject's header.
    IfProperty {
        subject: Var,
        property: crate::dispatch_matrix::ProjectedProperty,
        then_b: BlockId,
        else_b: BlockId,
    },
    Call {
        ident: CallsiteIdent,
        callee: DirectCallTarget,
        args: Vec<Var>,
        continuation: Cont,
    },
    TailCall {
        ident: CallsiteIdent,
        callee: DirectCallTarget,
        args: Vec<Var>,
        /// True when the callee is in the same SCC as the caller — i.e., this
        /// call is on a loop back-edge. Set by ir_lower via the SCC map from
        /// ir_planner. Self-recursion is the degenerate SCC-of-one case; mutual
        /// recursion (f→g→f) is covered automatically. Back-edge sites get
        /// the yield-check inline check in JIT/AOT codegen and in the interp.
        is_back_edge: bool,
    },
    /// Invoke a closure value (Var holding a Value::IrClosure).
    ///
    /// Logical call arguments stay in `args` order. The closure environment is
    /// carried separately by the closure value itself and is loaded from `self`
    /// by the callee's entry harness; captures are not prepended to the
    /// user-visible argument list.
    ///
    /// The call is opaque by construction: it dispatches through the
    /// closure's published callable boundary. Calls whose callee grounds to
    /// an exact target are lowered as `Call`/`TailCall` direct edges by the
    /// producer that makes that decision -- they never reach this form.
    CallClosure {
        ident: CallsiteIdent,
        closure: Var,
        args: Vec<Var>,
        continuation: Cont,
        check: CalleeCheck,
    },
    TailCallClosure {
        ident: CallsiteIdent,
        closure: Var,
        args: Vec<Var>,
        check: CalleeCheck,
    },
    Return(Var),
    /// Native/codegen-facing return whose payload is already split into the
    /// transport lanes required by the current function's return seam.
    ReturnLanes(Vec<Var>),
    /// The process raises `value` as an error. `reason` is the Erlang reason
    /// the failure declares, which a `catch` binds in place of `value`; a
    /// raise without one has `value` for its reason. The process ends.
    Raise {
        value: Var,
        reason: Option<Var>,
    },
    /// The process continues the raise a handler was delivered: `kind` is the
    /// atom the handler received for its kind, `value` the raised value and
    /// `reason` the reason it received. The process ends here, as at `Raise`.
    Reraise {
        kind: Var,
        value: Var,
        reason: Var,
    },
    /// The process raises what a call `receiver.function(..)` of `arity`
    /// arguments raises when it finds nothing to call. `modules_without` is
    /// the list of atoms naming a module that lacks the function. The process
    /// ends here, as at `Raise`.
    RaiseUndefined {
        receiver: Var,
        function: Var,
        arity: usize,
        modules_without: Var,
    },
    /// Control analysis proved no execution reaches. Reaching it anyway is a
    /// compiler fault, and the code traps.
    Unreachable,
    /// fz-yxs — selective `receive do … after … end`. The cached dispatch
    /// plan is the executable route. Winning edges supply semantic and physical
    /// parameters by identity, followed by shared `captures`.
    ///
    /// `pinned` carries the outer-scope vars referenced via `^name`
    /// inside any clause's pattern;
    /// `captures` carries the outer-scope vars threaded into every
    /// body/guard/after fn so they can keep evaluating in scope.
    /// Enter a `try`: install `handler` as the process's innermost handler
    /// and continue in `body`. The handler is a continuation fn whose
    /// closure environment is `[outer_cont, kind, value, name, captures...]`;
    /// a raise materialises it with the three bound values and queues it as
    /// the process's runnable closure, so the raise reaches it through the
    /// trampoline after the native frames unwind.
    Try {
        handler: FnId,
        captures: Vec<Var>,
        body: BlockId,
        /// Whether the handler is the program's bottom handler: the process
        /// that runs it publishes the pushed record for any process with no
        /// handler of its own.
        bottom: bool,
    },
    ReceiveMatched {
        ident: CallsiteIdent,
        /// The function that decides which clause a message takes. The
        /// runtime enters it for each message it tries; it ends in
        /// `ReceiveAnswer` on every path and never parks.
        matcher: FnId,
        clauses: Vec<ReceiveClause>,
        after: Option<ReceiveAfter>,
        /// The values the patterns pin, indexed by the owning plan's
        /// PinnedValueId. The matcher takes them as its parameters after the
        /// message.
        pinned: Vec<Var>,
        captures: Vec<Var>,
    },
    /// What a receive's matcher or projector answers the runtime with.
    ///
    /// A matcher answers for the message it was shown: `clause` is zero when
    /// no clause takes the message, and otherwise one more than the index of
    /// the clause that does, with the roots that clause's arguments are read
    /// from as `values`. A projector answers its own clause, with that
    /// clause's arguments as `values`.
    ReceiveAnswer {
        clause: u32,
        values: Vec<Var>,
    },
}

/// fz-yxs — one arm of a `Term::ReceiveMatched`.
#[derive(Debug, Clone, PartialEq)]
pub struct ReceiveClause {
    /// Intrinsic identity for this clause outcome site. Planner discovery,
    /// reachability, and codegen use this instead of reconstructing a fresh
    /// ident from `span`.
    pub ident: CallsiteIdent,
    /// The number of arguments the body takes ahead of the captures.
    pub arguments: u32,
    /// The number of roots the matcher answers this clause with.
    pub roots: u32,
    /// The function that reads the arguments out of the roots, once the
    /// message is the receiver's. `None` when the arguments are the roots,
    /// one for one.
    pub projector: Option<FnId>,
    /// Clause body fn. Params = outcome arguments ++ captures. The body reaches the
    /// enclosing receive join via explicit continuation handoff.
    pub body: FnId,
    /// Span of the whole `pattern when guard -> body` clause.
    pub span: Span,
}

/// fz-yxs — optional `after timeout -> body` tail clause.
#[derive(Debug, Clone, PartialEq)]
pub struct ReceiveAfter {
    /// Intrinsic identity for this after-outcome site.
    pub ident: CallsiteIdent,
    /// Timeout value, computed into a Var before the ReceiveMatched
    /// term. Interpreted at runtime as milliseconds, or the atom
    /// `:infinity` for "no timer".
    pub timeout: Var,
    /// After body fn. Params = captures only (no message). The body reaches
    /// the enclosing receive join via explicit continuation handoff.
    pub body: FnId,
    /// Span of the `after … -> …` clause.
    pub span: Span,
}

/// Default optimizer boundary for selective-receive outcome closures.
///
/// A receive matcher may classify, extract, and materialize the winning
impl Term {
    /// Construct a `Term::If` with `BranchOrigin::User`. Convenient for the
    /// many non-lowering construction sites (tests, reducer/fold rewrites,
    /// user-source If lowering) where the origin is obviously `User`.
    /// Lowering paths that synthesize Ifs build the struct variant directly
    /// with the appropriate origin.
    #[cfg(test)]
    pub fn if_user(cond: Var, then_b: BlockId, else_b: BlockId) -> Self {
        Term::If {
            cond,
            then_b,
            else_b,
            origin: BranchOrigin::User,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub id: BlockId,
    pub params: Vec<Var>,
    pub stmts: Vec<Stmt>,
    pub terminator: Term,
}

/// fz-f88.5 — origin of an FnIr, set at lowering time.
///
/// Lets downstream consumers (dump filtering, reachability accounting)
/// answer "where did this fn come from?" without re-deriving from the
/// `prelude_fn_id_cutoff` boundary or string-matching the `name`
/// (`fn_clause_N`, `k_N`, `lambda_N`, etc.).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FnCategory {
    /// Parsed from user source.
    User,
    /// `runtime.fz` builtins lowered alongside user code.
    Prelude,
    /// CPS continuation: `k_N`.
    CpsCont,
    /// Control-flow continuation: `if_then` / `if_else` /
    /// `case_clause_N` / `cond_arm_N` / `with_else_N`.
    ControlFlowCont,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FnIr {
    pub id: FnId,
    pub name: String,
    /// Blocks in creation order. A block's id is its position here:
    /// `FnBuilder::block` mints ids from `blocks.len()` and nothing removes or
    /// reorders blocks afterwards, so `FnIr::block` indexes.
    pub blocks: Vec<Block>,
    pub entry: BlockId,
    /// fz-f88.5 — origin tag set at lowering. Default `User` so
    /// hand-built `FnBuilder` callers (tests) don't have to thread it.
    pub category: FnCategory,
    /// Source module path whose lexical scope owns this lowered fn.
    pub owner_module: String,
    /// Entry parameter positions that are arity-bearing holes (`_`).
    /// The slot exists physically, but semantic specialization must not
    /// inspect its type.
    pub ignored_entry_params: Vec<bool>,
    /// Entry parameters that transport physical capabilities, not source
    /// values. They are ignored by semantic specialization by construction.
    pub physical_entry_params: Vec<Var>,
}

impl FnIr {
    pub fn semantic_entry_params(&self) -> Vec<Var> {
        self.block(self.entry)
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let ignored = self.ignored_entry_params.get(i).copied().unwrap_or(false);
                (!ignored && !self.is_physical_entry_param(*param)).then_some(*param)
            })
            .collect()
    }

    pub fn is_physical_entry_param(&self, param: Var) -> bool {
        self.physical_entry_params.contains(&param)
    }

    pub fn dedup_physical_entry_params(&mut self) {
        let mut entry_seen = HashSet::default();
        self.physical_entry_params.retain(|param| entry_seen.insert(*param));
    }

    pub fn block(&self, id: BlockId) -> &Block {
        let block = self.blocks.get(id.0 as usize).expect("unknown block");
        debug_assert_eq!(block.id, id, "a block's id is its position");
        block
    }

    pub fn block_mut(&mut self, id: BlockId) -> &mut Block {
        let block = self.blocks.get_mut(id.0 as usize).expect("unknown block");
        debug_assert_eq!(block.id, id, "a block's id is its position");
        block
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ListRetention<V> {
    pub source: V,
    pub permission: RewritePermission,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RewritePermission {
    RetainOnly,
    Rewrite,
}

/// Side-tables that map IR positions back to source spans. Populated by
/// `ir_lower` as it goes; consumed by `ir_planner` / diagnostics renderers
/// to point at the right source byte range for a given Var or Stmt.
///
/// The IR types themselves stay narrow (`Prim`, `Stmt`, `Term` carry no
/// span fields). Spans live here so codegen-internal IR transformations
/// don't have to thread spans through every constructor.
#[derive(Debug, Default, Clone)]
pub struct SourceInfo {
    /// Span per `(FnId, BlockId, stmt_idx)` for `Stmt::Let`. Sparse —
    /// absent entries mean DUMMY. Populated by `ir_lower` per emitted
    /// stmt; codegen-internal transformations may leave their stmts
    /// unspanned, which is fine.
    ///
    pub stmt_spans: HashMap<(FnId, BlockId), Vec<Span>>,
    /// Span per `(FnId, BlockId)` for the block's terminator. Same
    /// sparsity contract as `stmt_spans`.
    pub term_span: HashMap<(FnId, BlockId), Span>,
    /// Span of the source fn declaration. Indexed by `FnId.0`. Synthetic
    /// continuations created by CPS-splitting an expression use the
    /// originating Call's span (the user-visible position of the work
    /// the continuation is doing).
    pub fn_span: Vec<Span>,
}

impl SourceInfo {
    pub fn fn_span_of(&self, f: FnId) -> Span {
        self.fn_span.get(f.0 as usize).copied().unwrap_or(Span::DUMMY)
    }
}

/// The atoms of one module: each name at its id, and the id of each name.
/// Built once from the names in id order and read-only after. The name-to-id
/// map is derived from the names the first time a name is asked for, so a
/// table that is only read by id costs no more than its list, and the two
/// directions cannot disagree.
#[derive(Debug, Default, Clone)]
pub struct ModuleAtoms {
    names: Vec<AtomName>,
    ids: OnceLock<HashMap<AtomName, u32>>,
}

impl PartialEq for ModuleAtoms {
    fn eq(&self, other: &Self) -> bool {
        self.names == other.names
    }
}

impl ModuleAtoms {
    pub fn from_names(names: impl IntoIterator<Item = AtomName>) -> Self {
        Self {
            names: names.into_iter().collect(),
            ids: OnceLock::new(),
        }
    }

    /// The id of the atom spelled `name`, if the table has it. A name listed
    /// twice would have two ids, so the first ask of a table that lists one
    /// says so.
    pub fn id_of(&self, name: &str) -> Option<u32> {
        let ids = self.ids.get_or_init(|| {
            let mut ids = HashMap::default();
            for (id, name) in self.names.iter().enumerate() {
                let earlier = ids.insert(name.clone(), id as u32);
                assert!(earlier.is_none(), "the atom table lists :{name} twice");
            }
            ids
        });
        ids.get(name).copied()
    }

    /// The spelling of atom `id`, if the table has it.
    pub fn name(&self, id: u32) -> Option<&AtomName> {
        self.names.get(id as usize)
    }

    /// The names in id order.
    pub fn names(&self) -> &[AtomName] {
        &self.names
    }
}

#[derive(Debug, Default, Clone)]
pub struct Module {
    /// Logical module path for this IR module. Root/top-level code uses "".
    pub module_path: String,
    pub fns: Vec<FnIr>,
    pub schemas: Vec<Schema>,
    pub source: SourceInfo,
    /// The atoms `Const::Atom(id)` names. Every runtime path (JIT, interp,
    /// AOT) hands its names to its Process so `any_value::debug::render` can
    /// print `:ok` instead of `:atom_1`.
    pub atoms: ModuleAtoms,
    /// O(1) index from FnId to position in `fns`. Kept in sync by
    /// `ModuleBuilder::add_fn`; never mutated after `build()`.
    pub fn_idx: HashMap<FnId, usize>,
    /// All FZ `extern "C" def` declarations. Stable: ExternId is a counter, not a vec index.
    pub externs: Vec<ExternDecl>,
    /// O(1) index from ExternId to position in `externs`. Mirrors fn_idx.
    pub extern_idx: HashMap<ExternId, usize>,
    pub protocol_call_targets: HashMap<FnId, ProtocolCallTarget>,
    pub struct_schemas: BTreeMap<fz_runtime::module_name::ModuleName, Vec<String>>,
}

impl Module {
    pub fn extern_by_id(&self, eid: ExternId) -> &ExternDecl {
        &self.externs[*self.extern_idx.get(&eid).expect("unknown extern id")]
    }

    pub fn fn_by_id(&self, id: FnId) -> &FnIr {
        &self.fns[*self.fn_idx.get(&id).expect("unknown fn id")]
    }

    pub fn external_call_edges(&self) -> Vec<ExternalCallEdge> {
        let mut out = Vec::new();
        for function in &self.fns {
            for block in &function.blocks {
                match &block.terminator {
                    Term::Call {
                        ident,
                        callee: DirectCallTarget::ProviderBoundary(target),
                        ..
                    }
                    | Term::TailCall {
                        ident,
                        callee: DirectCallTarget::ProviderBoundary(target),
                        ..
                    } => out.push(ExternalCallEdge {
                        callsite: CallsiteId::new(function.id, ident, EmitSlot::Direct),
                        target: target.clone(),
                    }),
                    _ => {}
                }
            }
        }
        out
    }
}

// ---------- builder ----------

/// Builder for one FnIr. `next_var` mints fresh vars; a block's id is its
/// position in `blocks`, so `block()` mints ids by appending and every lookup is
/// an index. The entry block is the first block created via `block()`. Set the
/// terminator on each block before calling `build()`.
pub struct FnBuilder {
    id: FnId,
    name: String,
    next_var: u32,
    blocks: Vec<Block>,
    entry: Option<BlockId>,
    category: FnCategory,
    owner_module: String,
    ignored_params: HashSet<Var>,
    physical_entry_params: Vec<Var>,
}

impl FnBuilder {
    pub fn new(id: FnId, name: impl Into<String>) -> Self {
        Self {
            id,
            name: name.into(),
            next_var: 0,
            blocks: Vec::new(),
            entry: None,
            category: FnCategory::User,
            owner_module: String::new(),
            ignored_params: HashSet::default(),
            physical_entry_params: Vec::new(),
        }
    }

    /// fz-f88.5 — set the origin category. Default is `User`.
    pub fn with_category(mut self, category: FnCategory) -> Self {
        self.category = category;
        self
    }

    pub fn fresh_var(&mut self) -> Var {
        let v = Var(self.next_var);
        self.next_var += 1;
        v
    }

    pub fn mark_param_ignored(&mut self, v: Var) {
        self.ignored_params.insert(v);
    }

    pub fn record_physical_entry_param(&mut self, param: Var) {
        if !self.physical_entry_params.contains(&param) {
            self.physical_entry_params.push(param);
        }
    }

    /// Create a new block with the given parameters; first call's block becomes
    /// the entry block. Returns the new block's id.
    pub fn block(&mut self, params: Vec<Var>) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(Block {
            id,
            params,
            stmts: Vec::new(),
            terminator: Term::Unreachable,
        });
        if self.entry.is_none() {
            self.entry = Some(id);
        }
        id
    }

    fn block_mut(&mut self, id: BlockId) -> &mut Block {
        let block = self.blocks.get_mut(id.0 as usize).expect("unknown block");
        debug_assert_eq!(block.id, id, "a builder block's id is its position");
        block
    }

    /// Append `let v = prim` to the given block; returns the bound var.
    pub fn let_(&mut self, block: BlockId, prim: Prim) -> Var {
        let v = self.fresh_var();
        self.block_mut(block).stmts.push(Stmt::Let(v, prim));
        v
    }

    pub fn let_many(&mut self, block: BlockId, arity: usize, prim: Prim) -> Vec<Var> {
        let vars = (0..arity).map(|_| self.fresh_var()).collect::<Vec<_>>();
        self.block_mut(block).stmts.push(Stmt::LetMany(vars.clone(), prim));
        vars
    }

    pub fn set_terminator(&mut self, block: BlockId, term: Term) {
        self.block_mut(block).terminator = term;
    }

    pub fn build(self) -> FnIr {
        let entry = self.entry.expect("FnBuilder built with no blocks");
        let ignored_entry_params = self.blocks[entry.0 as usize]
            .params
            .iter()
            .map(|p| self.ignored_params.contains(p))
            .collect();
        let mut f = FnIr {
            id: self.id,
            name: self.name,
            blocks: self.blocks,
            entry,
            category: self.category,
            owner_module: self.owner_module,
            ignored_entry_params,
            physical_entry_params: self.physical_entry_params,
        };
        f.dedup_physical_entry_params();
        f
    }
}

pub struct ModuleBuilder {
    module_path: String,
    next_fn: u32,
    fns: Vec<FnIr>,
    fn_idx: HashMap<FnId, usize>,
    schemas: Vec<Schema>,
    pub protocol_call_targets: HashMap<FnId, ProtocolCallTarget>,
}

impl ModuleBuilder {
    pub fn new() -> Self {
        Self {
            module_path: String::new(),
            next_fn: 0,
            fns: Vec::new(),
            fn_idx: HashMap::default(),
            schemas: Vec::new(),
            protocol_call_targets: HashMap::default(),
        }
    }

    pub fn fresh_fn_id(&mut self) -> FnId {
        let id = FnId(self.next_fn);
        self.next_fn += 1;
        id
    }

    pub fn add_fn(&mut self, fn_ir: FnIr) {
        self.fn_idx.insert(fn_ir.id, self.fns.len());
        self.fns.push(fn_ir);
    }

    #[cfg(test)]
    pub fn add_schema(&mut self, schema: Schema) -> u32 {
        let id = self.schemas.len() as u32;
        self.schemas.push(schema);
        id
    }

    pub fn build(self) -> Module {
        Module {
            module_path: self.module_path,
            fns: self.fns,
            fn_idx: self.fn_idx,
            schemas: self.schemas,
            source: SourceInfo::default(),
            atoms: ModuleAtoms::default(),
            externs: Vec::new(),
            extern_idx: HashMap::default(),
            protocol_call_targets: self.protocol_call_targets,
            struct_schemas: Default::default(),
        }
    }
}

impl Default for ModuleBuilder {
    fn default() -> Self {
        Self::new()
    }
}

// ---------- pretty-printer ----------

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

impl fmt::Display for FnId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fn{}", self.0)
    }
}

impl fmt::Display for Const {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Const::Int(n) => write!(f, "{}", n),
            Const::Float(x) => write!(f, "{}f", x),
            Const::Atom(id) => write!(f, ":atom_{}", id),
            Const::Nil => write!(f, "nil"),
            Const::True => write!(f, "true"),
            Const::False => write!(f, "false"),
        }
    }
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            BinOp::Eq => "==",
            BinOp::Neq => "!=",
            BinOp::Identical => "===",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "and",
            BinOp::Or => "or",
        };
        f.write_str(s)
    }
}

impl fmt::Display for UnOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            UnOp::Neg => "-",
            UnOp::Not => "not",
        };
        f.write_str(s)
    }
}

fn fmt_var_list(vars: &[Var]) -> String {
    vars.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", ")
}

fn fmt_extern_arg_list(args: &[ExternArg]) -> String {
    args.iter()
        .map(|arg| match arg.marshal {
            ExternMarshal::Fixed(_) => arg.var.to_string(),
            ExternMarshal::Auto => format!("{}::auto", arg.var),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

impl fmt::Display for Prim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Prim::Const(c) => write!(f, "const({})", c),
            Prim::BinOp(op, a, b) => write!(f, "{} {} {}", a, op, b),
            Prim::UnOp(op, a) => write!(f, "{} {}", op, a),
            Prim::Share(value) => write!(f, "share({value})"),
            Prim::Proven(value) => write!(f, "proven({value})"),
            Prim::Extern(_, e, args) => {
                write!(f, "extern#{}([{}])", e.0, fmt_extern_arg_list(args))
            }
            Prim::MachineCall(callee, args) => write!(f, "machine_call({}, [{}])", callee, fmt_var_list(args)),
            Prim::ListHead(l) => write!(f, "head({})", l),
            Prim::ListTail(l) => write!(f, "tail({})", l),
            Prim::IsEmptyList(l) => write!(f, "is_nil({})", l),
            Prim::IsListCons(l) => write!(f, "is_list_cons({})", l),
            Prim::MakeTuple(args) => write!(f, "tuple([{}])", fmt_var_list(args)),
            Prim::MakeStruct { module, fields } => {
                let fields = fields
                    .iter()
                    .map(|(name, var)| format!("{}: {}", name, var))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "struct({}, [{}])", module, fields)
            }
            Prim::OpenListCell(head, None) => write!(f, "open_list_cell({})", head),
            Prim::OpenListCell(head, Some(retention)) => write!(
                f,
                "open_list_cell({}, retain={} {:?})",
                head, retention.source, retention.permission
            ),
            Prim::OpenStruct { module, fields } => {
                let fields = fields
                    .iter()
                    .map(|field| field.map_or_else(|| "open".to_string(), |var| var.to_string()))
                    .collect::<Vec<_>>()
                    .join(", ");
                match module {
                    Some(module) => write!(f, "open_struct({}, [{}])", module, fields),
                    None => write!(f, "open_tuple([{}])", fields),
                }
            }
            Prim::OpenSlot { object, slot } => write!(f, "open_slot({}, {:?})", object, slot),
            Prim::Fill { dest, value, slot } => write!(f, "fill({}, {}, {:?})", dest, value, slot),
            Prim::TupleField(v, i) => write!(f, "tuple_field({}, {})", v, i),
            Prim::StructField(v, name) => write!(f, "struct_field({}, {})", v, name),
            Prim::MapField(v, name) => write!(f, "map_field({}, {})", v, name),
            Prim::StructSlot { base, slot, field, .. } => write!(f, "struct_slot({}, {}, {})", base, slot, field),
            Prim::StructKeyHeld { base, field, .. } => write!(f, "struct_key_held({}, {})", base, field),
            Prim::StructModule(v) => write!(f, "struct_module({})", v),
            Prim::MakeList(els, tail, retention) => {
                match tail {
                    Some(t) => write!(f, "list([{}] | {})", fmt_var_list(els), t)?,
                    None => write!(f, "list([{}])", fmt_var_list(els))?,
                }
                if let Some(retention) = retention {
                    write!(f, " retain {} {:?}", retention.source, retention.permission)?;
                }
                Ok(())
            }
            Prim::MakeFnRef(_ident, fid) => write!(f, "fn_ref({})", fid),
            Prim::MakeClosure(_ident, fid, captured) => {
                write!(f, "closure({}, captured=[{}])", fid, fmt_var_list(captured))
            }
            Prim::MakeMap { entries, in_key_order } => {
                write!(f, "make_map(")?;
                for (index, (key, value)) in entries.iter().enumerate() {
                    if index > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{} => {}", key, value)?;
                }
                write!(f, "{})", if *in_key_order { "; in key order" } else { "" })
            }
            Prim::MapUpdateCopy(base) => write!(f, "map_update_copy({})", base),
            Prim::MapUpdateStore { map, key, value } => {
                write!(f, "map_update_store({}, key={}, value={})", map, key, value)
            }
            Prim::MapPut { map, key, value } => write!(f, "map_put({}, key={}, value={})", map, key, value),
            Prim::StructWith { base, stores, .. } => {
                write!(f, "struct_with({}", base)?;
                for store in stores {
                    write!(f, ", {}={}", store.slot, store.value)?;
                }
                write!(f, ")")
            }
            Prim::MapGet(m, k) => write!(f, "map_get({}, {})", m, k),
            Prim::MatcherMapGet(m, k) => write!(f, "matcher_map_get({}, {})", m, k),
            Prim::IsMapMiss(v) => write!(f, "is_map_miss({})", v),
            Prim::MakeBitstring(fields) => {
                write!(f, "bitstring([{}])", fields.len())
            }
            Prim::ConstBitstring(bytes, bit_len) => {
                write!(f, "const_bitstring(byte_len={}, bit_len={})", bytes.len(), bit_len)
            }
            Prim::BitstringBitLen(v) => write!(f, "bitstring_bit_len({})", v),
            Prim::BinaryBitLen(v) => write!(f, "binary_bit_len({})", v),
            Prim::BitstringBase(v) => write!(f, "bitstring_base({})", v),
            Prim::BitReadByteInt {
                base,
                byte_offset,
                bytes,
            } => write!(f, "bit_read_byte_int({}, {}, {})", base, byte_offset, bytes),
            Prim::BitReadByteIntAt { base, pos, bytes } => {
                write!(f, "bit_read_byte_int_at({}, {}, {})", base, pos, bytes)
            }
            Prim::BitReadFloat {
                base,
                byte_offset,
                bits,
                ..
            } => write!(f, "bit_read_float({}, {}, {})", base, byte_offset, bits),
            Prim::FloatIsFinite(v) => write!(f, "float_is_finite({})", v),
            Prim::BitFieldFits { pos, bit_len, .. } => write!(f, "bit_field_fits({}, {})", pos, bit_len),
            Prim::BitFieldNext { pos, .. } => write!(f, "bit_field_next({})", pos),
            Prim::BitFieldEnd { source, pos, .. } => write!(f, "bit_field_end({}, {})", source, pos),
            Prim::BitReadField { source, pos, .. } => write!(f, "bit_read_field({}, {})", source, pos),
            Prim::PopHandler => write!(f, "pop_handler"),
            Prim::RuntimeTypeTest(v, d) => {
                write!(f, "runtime_type_test({}, {})", v, d)
            }
            Prim::IntegerIn(v, values) => write!(f, "integer_in({}, {:?})", v, values.values()),
            Prim::ClosureCapture { closure, index } => write!(f, "closure_capture({closure}, {index})"),
            Prim::Frame => write!(f, "frame"),
            Prim::FrameLoad { frame, slot, lane } => write!(f, "frame_load({frame}, {slot}, {lane:?})"),
            Prim::FrameStore {
                frame,
                slot,
                lane,
                value,
            } => write!(f, "frame_store({frame}, {slot}, {lane:?}, {value})"),
            Prim::FrameClear { frame, slot } => write!(f, "frame_clear({frame}, {slot})"),
        }
    }
}

impl fmt::Display for Cont {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "cont({}, captured=[{}])", self.fn_id, fmt_var_list(&self.captured))
    }
}

impl fmt::Display for DirectCallTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(fn_id) => write!(f, "{}", fn_id),
            Self::ProviderBoundary(target) => write!(f, "{}", target),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Goto(b, args) => write!(f, "goto {}({})", b, fmt_var_list(args)),
            Term::If {
                cond, then_b, else_b, ..
            } => write!(f, "if {} then {} else {}", cond, then_b, else_b),
            Term::IfProperty {
                subject,
                property,
                then_b,
                else_b,
            } => write!(f, "if_property {subject} {property:?} then {then_b} else {else_b}"),
            Term::Call {
                callee,
                args,
                continuation,
                ..
            } => write!(f, "call {}([{}]) -> {}", callee, fmt_var_list(args), continuation),
            Term::TailCall { callee, args, .. } => {
                write!(f, "tail_call {}([{}])", callee, fmt_var_list(args))
            }
            Term::CallClosure {
                closure,
                args,
                continuation,
                ..
            } => write!(
                f,
                "call_closure {}([{}]) -> {}",
                closure,
                fmt_var_list(args),
                continuation
            ),
            Term::TailCallClosure { closure, args, .. } => {
                write!(f, "tail_call_closure {}([{}])", closure, fmt_var_list(args))
            }
            Term::Return(v) => write!(f, "return {}", v),
            Term::ReturnLanes(lanes) => write!(f, "return_lanes [{}]", fmt_var_list(lanes)),
            Term::Raise { value, reason: None } => write!(f, "raise {value}"),
            Term::Raise {
                value,
                reason: Some(reason),
            } => write!(f, "raise {value} for {reason}"),
            Term::Reraise { kind, value, reason } => write!(f, "reraise {kind} {value} {reason}"),
            Term::RaiseUndefined {
                receiver,
                function,
                arity,
                modules_without,
            } => write!(
                f,
                "raise_undefined {receiver}.{function}/{arity} without {modules_without}"
            ),
            Term::Unreachable => write!(f, "unreachable"),
            Term::Try {
                handler,
                captures,
                body,
                bottom,
            } => write!(
                f,
                "try{} handler=fn{} caps=[{}] body={}",
                if *bottom { " bottom" } else { "" },
                handler.0,
                fmt_var_list(captures),
                body
            ),
            Term::ReceiveAnswer { clause, values } => {
                write!(f, "receive_answer {} values=[{}]", clause, fmt_var_list(values))
            }
            Term::ReceiveMatched {
                matcher,
                clauses,
                after,
                pinned,
                captures,
                ..
            } => {
                let pin_strs: Vec<String> = pinned
                    .iter()
                    .enumerate()
                    .map(|(i, v)| format!("p{}={}", i, v))
                    .collect();
                write!(
                    f,
                    "receive_matched matcher=fn{} [{} clauses] pinned=[{}] caps=[{}]",
                    matcher.0,
                    clauses.len(),
                    pin_strs.join(", "),
                    fmt_var_list(captures),
                )?;
                if let Some(a) = after {
                    write!(f, " after({} -> fn{})", a.timeout, a.body.0)?;
                }
                Ok(())
            }
        }
    }
}

impl fmt::Display for Block {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "  {}({}):", self.id, fmt_var_list(&self.params))?;
        for s in &self.stmts {
            match s {
                Stmt::Let(v, p) => writeln!(f, "    let {} = {}", v, p)?,
                Stmt::LetMany(vars, p) => writeln!(f, "    let [{}] = {}", fmt_var_list(vars), p)?,
            }
        }
        writeln!(f, "    {}", self.terminator)
    }
}

impl fmt::Display for FnIr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{} {} (entry={}) {{", self.id, self.name, self.entry)?;
        if !self.physical_entry_params.is_empty() {
            let mut params = self.physical_entry_params.clone();
            params.sort_by_key(|param| param.0);
            writeln!(f, "  semantic_params=[{}]", fmt_var_list(&self.semantic_entry_params()))?;
            for param in params {
                writeln!(f, "  physical_param {}", param)?;
            }
        }
        for b in &self.blocks {
            write!(f, "{}", b)?;
        }
        writeln!(f, "}}")
    }
}

impl fmt::Display for Module {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "module (schemas={}) {{", self.schemas.len())?;
        for fn_ir in &self.fns {
            write!(f, "{}", fn_ir)?;
        }
        writeln!(f, "}}")
    }
}

#[cfg(test)]
mod fz_ir_test;
