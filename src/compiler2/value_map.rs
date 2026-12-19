//! A table over the values of one body, stored as a vector indexed by the id.
//!
//! A body numbers its values from zero (`Lowerer::fresh_value`), so the ids of
//! one body are a small dense range and a slot per id is cheaper than hashing
//! one: no hasher, no second copy of the key, and iteration follows the id
//! rather than a per-process random seed. A set of values is a `ValueSet`.
//!
//! A table is made for a body's whole range at once (`for_values`) and holds a
//! slot for every value of it, so it belongs to work done once per body. It
//! grows only as its body does: `push` holds a value the body just minted. What
//! lives per entry, per visit or per call holds only the values it binds, in a
//! `BTreeMap<ValueId, _>`: a table over the body there would cost the body once
//! for each.

use super::body::ValueId;

/// No body mints more values than this; a larger id is a bug, not a request
/// for a huge allocation.
const MAX_SLOT: usize = 1 << 24;

#[derive(Clone)]
pub struct ValueMap<V> {
    slots: Vec<Option<V>>,
    len: usize,
}

impl<V> ValueMap<V> {
    /// An empty table over the values of a body that mints `value_count`
    /// values: a slot for each, so filling it never grows it.
    pub fn for_values(value_count: usize) -> Self {
        assert!(
            value_count <= MAX_SLOT,
            "a body of {value_count} values is outside any body's range"
        );
        let mut slots = Vec::with_capacity(value_count);
        slots.resize_with(value_count, || None);
        Self { slots, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, value: &ValueId) -> Option<&V> {
        self.slots.get(value.as_u32() as usize)?.as_ref()
    }

    fn get_mut(&mut self, value: &ValueId) -> Option<&mut V> {
        self.slots.get_mut(value.as_u32() as usize)?.as_mut()
    }

    pub fn contains_key(&self, value: &ValueId) -> bool {
        self.get(value).is_some()
    }

    pub fn insert(&mut self, value: ValueId, v: V) -> Option<V> {
        let slot = self.slot(value);
        let previous = slot.replace(v);
        if previous.is_none() {
            self.len += 1;
        }
        previous
    }

    /// A value newly minted in the body this table spans, holding `v`: its id
    /// is the body's old count, and the table now spans the larger body.
    pub fn push(&mut self, v: V) -> ValueId {
        let value = ValueId::from_u32(self.slots.len() as u32);
        assert!(
            self.slots.len() < MAX_SLOT,
            "a body mints more values than any body's range"
        );
        self.slots.push(Some(v));
        self.len += 1;
        value
    }

    /// Empty every slot; the table still spans its body.
    pub fn clear(&mut self) {
        self.slots.fill_with(|| None);
        self.len = 0;
    }

    /// A table over the same body holding what `make` makes of each entry it
    /// answers for.
    pub fn filter_map<W>(&self, mut make: impl FnMut(ValueId, &V) -> Option<W>) -> ValueMap<W> {
        let mut made = ValueMap::for_values(self.slots.len());
        for (value, v) in self.iter() {
            if let Some(w) = make(value, v) {
                made.insert(value, w);
            }
        }
        made
    }

    pub fn entry(&mut self, value: ValueId) -> ValueEntry<'_, V> {
        ValueEntry { map: self, value }
    }

    pub fn iter(&self) -> impl Iterator<Item = (ValueId, &V)> {
        self.slots
            .iter()
            .enumerate()
            .filter_map(|(index, slot)| slot.as_ref().map(|v| (ValueId::from_u32(index as u32), v)))
    }

    pub fn keys(&self) -> impl Iterator<Item = ValueId> + '_ {
        self.iter().map(|(value, _)| value)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.slots.iter_mut().filter_map(Option::as_mut)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.slots.iter().filter_map(Option::as_ref)
    }

    fn slot(&mut self, value: ValueId) -> &mut Option<V> {
        let count = self.slots.len();
        self.slots
            .get_mut(value.as_u32() as usize)
            .unwrap_or_else(|| panic!("value {value:?} is outside a table over {count} values"))
    }
}

impl<V: Default> ValueMap<V> {
    /// The value at `value`, made from `V::default()` when absent.
    pub fn or_default(&mut self, value: ValueId) -> &mut V {
        self.entry(value).or_default()
    }
}

pub struct ValueEntry<'a, V> {
    map: &'a mut ValueMap<V>,
    value: ValueId,
}

impl<'a, V> ValueEntry<'a, V> {
    pub fn or_insert(self, v: V) -> &'a mut V {
        self.or_insert_with(|| v)
    }

    pub fn or_insert_with(self, make: impl FnOnce() -> V) -> &'a mut V {
        let slot = self.map.slot(self.value);
        if slot.is_none() {
            *slot = Some(make());
            self.map.len += 1;
        }
        self.map.slots[self.value.as_u32() as usize]
            .as_mut()
            .expect("the slot was just filled")
    }

    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    /// Apply `change` to the entry when it is present.
    pub fn and_modify(self, change: impl FnOnce(&mut V)) -> Self {
        if let Some(v) = self.map.get_mut(&self.value) {
            change(v);
        }
        self
    }
}

impl<V: std::fmt::Debug> std::fmt::Debug for ValueMap<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map()
            .entries(self.iter().map(|(value, v)| (value.as_u32(), v)))
            .finish()
    }
}

impl<V: PartialEq> PartialEq for ValueMap<V> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<V: Eq> Eq for ValueMap<V> {}

impl<V> std::ops::Index<&ValueId> for ValueMap<V> {
    type Output = V;

    fn index(&self, value: &ValueId) -> &V {
        self.get(value).expect("value id has no entry")
    }
}

impl<V> Extend<(ValueId, V)> for ValueMap<V> {
    fn extend<I: IntoIterator<Item = (ValueId, V)>>(&mut self, iter: I) {
        for (value, v) in iter {
            self.insert(value, v);
        }
    }
}

impl<'a, V> IntoIterator for &'a ValueMap<V> {
    type Item = (ValueId, &'a V);
    type IntoIter = Box<dyn Iterator<Item = (ValueId, &'a V)> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

impl<V> IntoIterator for ValueMap<V> {
    type Item = (ValueId, V);
    type IntoIter = std::iter::FilterMap<
        std::iter::Enumerate<std::vec::IntoIter<Option<V>>>,
        fn((usize, Option<V>)) -> Option<(ValueId, V)>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        fn present<V>((index, slot): (usize, Option<V>)) -> Option<(ValueId, V)> {
            slot.map(|v| (ValueId::from_u32(index as u32), v))
        }
        self.slots.into_iter().enumerate().filter_map(present::<V>)
    }
}

#[cfg(test)]
#[path = "value_map_test.rs"]
mod value_map_test;
