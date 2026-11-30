//! Where a program reuses an object in place.
//!
//! A reuse site is one place that rebuilds a list cell or a struct from the
//! object it took apart. The object may be written in place, which is a hit,
//! or a new one is placed, which is a miss. Each reuse bumps exactly one of
//! its site's two counters, and every other figure is a sum over the sites.
//!
//! A compiled module's reuse sites share its table of sites with its
//! allocation sites; see [`crate::site_table`]. The interpreter's reuse sites
//! are in a table of its own, counted at the interpreter's calls into the
//! runtime.

/// What a reuse site rebuilds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ReuseKind {
    List,
    Struct,
    Tuple,
}

impl ReuseKind {
    pub const ALL: [Self; 3] = [Self::List, Self::Struct, Self::Tuple];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::List => "list",
            Self::Struct => "struct",
            Self::Tuple => "tuple",
        }
    }

    /// The kind whose discriminant is `byte`.
    pub fn from_u8(byte: u8) -> Result<Self, String> {
        Self::ALL
            .into_iter()
            .find(|kind| *kind as u8 == byte)
            .ok_or_else(|| format!("no reuse kind {byte}"))
    }
}

/// One compiled reuse site: what it rebuilds and the function it is in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReuseSite {
    pub kind: ReuseKind,
    /// The function the site is in, as diagnostics name it.
    pub function: String,
}

/// What reuses came to: written in place, or replaced by a new object.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReuseStat {
    pub hits: u64,
    pub misses: u64,
}

impl ReuseStat {
    pub fn attempts(self) -> u64 {
        self.hits + self.misses
    }

    pub fn add(&mut self, other: ReuseStat) {
        self.hits += other.hits;
        self.misses += other.misses;
    }
}

/// What one site did during a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReuseSiteCount {
    pub function: String,
    pub kind: ReuseKind,
    pub reused: ReuseStat,
}

/// What a program's reuses came to, for lists and for structs. The struct
/// figure includes tuple copies.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Retention {
    pub list: ReuseStat,
    pub struct_: ReuseStat,
}

impl Retention {
    /// The figure the sites come to: lists, and structs with their tuple
    /// copies.
    pub fn sum<'a>(sites: impl IntoIterator<Item = &'a ReuseSiteCount>) -> Self {
        let mut retention = Self::default();
        for site in sites {
            match site.kind {
                ReuseKind::List => retention.list.add(site.reused),
                ReuseKind::Struct | ReuseKind::Tuple => retention.struct_.add(site.reused),
            }
        }
        retention
    }
}
