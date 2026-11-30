//! What a dispatch question asks of a value, shaped like the value it asks
//! about.
//!
//! `DispatchDemand` is a lattice. `Ignore` is the bottom -- nothing is asked --
//! and `Whole` is the top -- the value itself is the answer. `Class` sits just
//! above the bottom: the value is read, but nothing that reads it can tell one
//! literal from another, so a key may name its kind and drop which literal it
//! was. `TupleFields` and `ListShape` say the question descends into one
//! structural position and asks nothing of the rest. A slot can be asked about
//! from more than one place, so `join_assign` raises a demand to the least
//! upper bound of what it already held and what the new question asks:
//! `Ignore < Class < {TupleFields, ListShape} < Whole`.
//!

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub enum DispatchDemand {
    #[default]
    Ignore,
    /// Read, but literal-blind: no reader tells one atom from another.
    Class,
    Whole,
    TupleFields(BTreeMap<u32, DispatchDemand>),
    ListShape(Box<DispatchDemand>),
    /// The question descends into the values a map or struct holds, and asks
    /// the same of each. It is never `Whole` (that is `Whole`) and never
    /// nothing (that is `Ignore`).
    MapValues(Box<DispatchDemand>),
}

impl DispatchDemand {
    /// Whether anything at all is asked of the value.
    pub fn asks_anything(&self) -> bool {
        *self != Self::Ignore
    }

    pub fn join_assign(&mut self, other: DispatchDemand) {
        match (self, other) {
            (Self::Whole, _) | (_, Self::Ignore) => {}
            (slot @ (Self::Ignore | Self::Class), next) => *slot = next,
            (_, Self::Class) => {}
            (slot, Self::Whole) => *slot = Self::Whole,
            (Self::ListShape(current), Self::ListShape(next)) => current.join_assign(*next),
            (Self::MapValues(current), Self::MapValues(next)) => current.join_assign(*next),
            (Self::TupleFields(current), Self::TupleFields(next)) => {
                for (field, demand) in next {
                    current.entry(field).or_default().join_assign(demand);
                }
            }
            (slot, _) => *slot = Self::Whole,
        }
    }
}

impl DispatchDemand {
    /// How many structural steps the demand descends before it asks about a
    /// value outright.
    pub fn depth(&self) -> usize {
        match self {
            Self::Ignore | Self::Class | Self::Whole => 0,
            Self::ListShape(element) | Self::MapValues(element) => 1 + element.depth(),
            Self::TupleFields(fields) => 1 + fields.values().map(Self::depth).max().unwrap_or(0),
        }
    }
}
