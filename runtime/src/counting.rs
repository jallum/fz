//! Which counters a program counts.
//!
//! A counter is off unless its name is switched on, and a counter that is off
//! reads as disabled, never as zero. `memory` is the only name today: it
//! switches on every counter of what a program allocates and reuses. The
//! scheduling counters (reductions, yields, parks, destructors dispatched,
//! raises delivered) are written once per quantum, yield, park or raise and
//! are always on.

/// The set of counter names a program counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counting(u32);

impl Counting {
    /// Nothing is counted.
    pub const NONE: Self = Self(0);
    /// Allocations, reuses, binary stubs, old-target copies, shared binaries
    /// and the yield-continuation samples.
    pub const MEMORY: Self = Self(1);

    /// Every name there is.
    pub const ALL: Self = Self::MEMORY;

    /// The names a program is given a switch for, and what each switches on.
    /// `all` is every name.
    pub const NAMES: [(&'static str, Self); 2] = [("memory", Self::MEMORY), ("all", Self::ALL)];

    /// What `name` switches on.
    pub fn named(name: &str) -> Result<Self, String> {
        Self::NAMES
            .iter()
            .find(|(known, _)| *known == name)
            .map(|&(_, counting)| counting)
            .ok_or_else(|| {
                let known: Vec<&str> = Self::NAMES.iter().map(|(known, _)| *known).collect();
                format!("no counter named `{name}`; the names are {}", known.join(", "))
            })
    }

    /// The names of the counters this set switches on, one each, in the order
    /// of [`Counting::NAMES`] and never `all`.
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        Self::NAMES
            .into_iter()
            .filter(move |&(name, counting)| name != "all" && self.0 & counting.0 == counting.0)
            .map(|(name, _)| name)
    }

    /// Whether the memory counters are on.
    #[inline]
    pub const fn memory(self) -> bool {
        self.0 & Self::MEMORY.0 != 0
    }

    /// Both sets' names.
    pub const fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// The set as the word a built program carries.
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// The set a built program's word names.
    pub fn from_bits(bits: u32) -> Result<Self, String> {
        match bits & !Self::ALL.0 {
            0 => Ok(Self(bits)),
            unknown => Err(format!("counting word {bits:#x} names no counter in {unknown:#x}")),
        }
    }
}

#[cfg(test)]
#[path = "counting_test.rs"]
mod counting_test;
