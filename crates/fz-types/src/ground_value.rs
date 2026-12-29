//! A single ground literal value, shared by every subsystem that needs to
//! name one concrete runtime constant: map keys, lowered-body literals,
//! dispatch-matrix constants, and runtime-observed membership sets.
//!
//! The type kernel and compiler share this definition so that a map key has
//! the same identity in type projections, dispatch, and lowered code.
//!
//! `GroundValue` is a lossless superset of the carriers it will eventually
//! replace. Three distinctions are load-bearing and must never be collapsed:
//! floats are IEEE-754 bits (not `f64`, so the type can derive `Eq`/`Hash`/
//! `Ord` and codegen float dispatch stays bit-exact); `Binary` and
//! `Utf8Binary` are raw pre-brand bytes versus UTF-8-asserted bytes; and
//! `Bool` is its own variant, never `Atom("true")`/`Atom("false")`.
//!
//! `[]` (the empty list) has no variant here: source lowering never builds a
//! ground-value dispatch const for it. `Pattern::List`/`Expr::List` route
//! through the structurally distinct `Region::List(ListRegion::Empty/Cons)`
//! region (`dispatch_matrix::pattern::append_list_pattern`) instead, because
//! matching a cons cell needs head/tail projections a flat ground-value
//! equality test cannot express. `nil` (the atom) and `[]` (the empty list)
//! therefore stay distinct by construction: `Nil` is the only "nil-ish"
//! member of this enum, and nothing constructs an empty-list ground value to
//! confuse it with.
// The derived `Ord`/`PartialOrd` is bit-pattern order over the `Float(u64)`
// bits, NOT numeric order: negative floats and NaN sort by their raw bits.
// It is a stable total order suitable for map/set key ordering only; never
// use it to sort ground values by numeric magnitude.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum GroundValue {
    Int(i64),
    Float(u64),
    Atom(String),
    Bool(bool),
    Nil,
    Binary(Vec<u8>),
    Utf8Binary(Vec<u8>),
}

/// A map literal's entries in the runtime's key order with no key repeated,
/// when the compiler can know that order: every key is a ground literal, or
/// there is one entry, which has no order to keep. Of two entries with one key
/// the later one written is the one the map holds. `None` when a key is not a
/// ground literal among several, and when a float key is not finite, which the
/// runtime refuses as it orders the entries.
///
/// The order is the runtime's strict order of map keys: every integer before
/// every float, integers by value, floats by IEEE total order (so `-0.0` and
/// `0.0` are two keys), numbers before atoms, atoms by name, atoms before
/// binaries, binaries by their bytes with a prefix before what it begins.
/// `true`, `false` and `nil` are the atoms of those names, and a `Binary` and
/// a `Utf8Binary` of one text are one key. Atoms order by name and never by
/// id, so the answer is the same whatever numbers a build gives them.
pub fn entries_in_key_order<'a, T>(entries: impl IntoIterator<Item = (Option<&'a GroundValue>, T)>) -> Option<Vec<T>> {
    let entries: Vec<_> = entries.into_iter().collect();
    if entries.len() == 1 {
        return Some(entries.into_iter().map(|(_, entry)| entry).collect());
    }
    let mut by_key = std::collections::BTreeMap::new();
    for (key, entry) in entries {
        by_key.insert(StrictKey::of(key?)?, entry);
    }
    Some(by_key.into_values().collect())
}

/// A literal as the runtime's strict map-key order sees it. The variants are
/// in term order, so the derived order is the runtime's.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum StrictKey<'a> {
    Int(i64),
    Float(TotalFloat),
    Atom(&'a str),
    Binary(&'a [u8]),
}

impl<'a> StrictKey<'a> {
    fn of(value: &'a GroundValue) -> Option<Self> {
        Some(match value {
            GroundValue::Int(value) => Self::Int(*value),
            GroundValue::Float(bits) => {
                let float = f64::from_bits(*bits);
                float.is_finite().then_some(Self::Float(TotalFloat(float)))?
            }
            GroundValue::Atom(name) => Self::Atom(name),
            GroundValue::Bool(true) => Self::Atom("true"),
            GroundValue::Bool(false) => Self::Atom("false"),
            GroundValue::Nil => Self::Atom("nil"),
            GroundValue::Binary(bytes) | GroundValue::Utf8Binary(bytes) => Self::Binary(bytes),
        })
    }
}

/// A float in IEEE total order, as the runtime orders float keys: `-0.0`
/// before `0.0`.
struct TotalFloat(f64);

impl PartialEq for TotalFloat {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for TotalFloat {}

impl PartialOrd for TotalFloat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for TotalFloat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl GroundValue {
    /// The type of this value: the literal itself where a type can name one,
    /// and the binaries for a binary.
    pub fn ty(&self, types: &mut crate::Types) -> crate::Ty {
        match self {
            GroundValue::Int(value) => types.int_lit(*value),
            GroundValue::Float(bits) => types.float_lit(f64::from_bits(*bits)),
            GroundValue::Atom(name) => types.atom_lit(name),
            GroundValue::Bool(value) => types.bool_lit(*value),
            GroundValue::Nil => types.nil(),
            GroundValue::Binary(_) | GroundValue::Utf8Binary(_) => types.str_t(),
        }
    }

    /// Whether this value is an atom -- `true`, `false` and `nil` included --
    /// the one kind of literal that is its own type.
    pub fn is_atom(&self) -> bool {
        matches!(self, GroundValue::Atom(_) | GroundValue::Bool(_) | GroundValue::Nil)
    }

    pub fn from_f64(value: f64) -> Self {
        GroundValue::Float(value.to_bits())
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            GroundValue::Float(bits) => Some(f64::from_bits(*bits)),
            _ => None,
        }
    }

    /// The one mapping from a literal to the map key it names. `nil`, `true`
    /// and `false` are atoms, so they key a map as the atoms of those names;
    /// an integer keys as itself. A float or a binary has no `MapKey`, so it
    /// is `None`.
    pub fn as_map_key(&self) -> Option<MapKey> {
        match self {
            GroundValue::Atom(name) => Some(MapKey::Atom(name.clone())),
            GroundValue::Nil => Some(MapKey::Atom("nil".to_string())),
            GroundValue::Bool(value) => Some(MapKey::Atom(value.to_string())),
            GroundValue::Int(value) => Some(MapKey::Int(*value)),
            _ => None,
        }
    }

    /// Projects onto the `{Int, Float, Atom, Bool, Nil, Binary}` shape that
    /// lowered function bodies can express as a literal, or `None` for
    /// `Utf8Binary` -- lowering never produces it (brand erasure turns a
    /// dispatch-const `Utf8Binary` into a body-literal `Binary` before it
    /// reaches this projection).
    pub fn as_body_literal(&self) -> Option<BodyLiteral<'_>> {
        match self {
            GroundValue::Int(value) => Some(BodyLiteral::Int(*value)),
            GroundValue::Float(bits) => Some(BodyLiteral::Float(*bits)),
            GroundValue::Atom(name) => Some(BodyLiteral::Atom(name)),
            GroundValue::Bool(value) => Some(BodyLiteral::Bool(*value)),
            GroundValue::Nil => Some(BodyLiteral::Nil),
            GroundValue::Binary(bytes) => Some(BodyLiteral::Binary(bytes)),
            GroundValue::Utf8Binary(_) => None,
        }
    }

    /// Projects onto the `{Int, Float, Atom, Bool, Nil, Utf8Binary}` shape
    /// that the dispatch matrix constructs, or `None` for raw `Binary` --
    /// `dispatch_matrix::pattern` only ever builds `Utf8Binary` consts,
    /// never a raw `Binary`.
    pub fn as_dispatch_shape(&self) -> Option<DispatchShape<'_>> {
        match self {
            GroundValue::Int(value) => Some(DispatchShape::Int(*value)),
            GroundValue::Float(bits) => Some(DispatchShape::Float(*bits)),
            GroundValue::Atom(name) => Some(DispatchShape::Atom(name)),
            GroundValue::Bool(value) => Some(DispatchShape::Bool(*value)),
            GroundValue::Nil => Some(DispatchShape::Nil),
            GroundValue::Utf8Binary(bytes) => Some(DispatchShape::Utf8Binary(bytes)),
            GroundValue::Binary(_) => None,
        }
    }
}

/// The closed subset of [`GroundValue`] that a lowered function body can
/// express as a literal. Every consumer of a body literal matches this type
/// exhaustively instead of hand-copying an `unreachable!()` arm for the one
/// variant -- `Utf8Binary` -- that lowering never produces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyLiteral<'a> {
    Int(i64),
    Float(u64),
    Atom(&'a str),
    Bool(bool),
    Nil,
    Binary(&'a [u8]),
}

/// The closed subset of [`GroundValue`] that the dispatch matrix constructs.
/// Every dispatch-const consumer matches this type exhaustively instead of
/// hand-copying an `unreachable!()` arm for the one variant -- raw `Binary`
/// -- that the dispatch matrix never builds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchShape<'a> {
    Int(i64),
    Float(u64),
    Atom(&'a str),
    Bool(bool),
    Nil,
    Utf8Binary(&'a [u8]),
}

/// The atom/int projection of a [`GroundValue`] that open-shape map keys
/// need. This is the single canonical `{Atom, Int}` key shape: `crate::types`
/// re-exports it as `crate::types::MapKey` rather than defining its own, so
/// there is exactly one such enum in the crate.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MapKey {
    Atom(String),
    Int(i64),
}

#[cfg(test)]
#[path = "ground_value_test.rs"]
mod ground_value_test;
