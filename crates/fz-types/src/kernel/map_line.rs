//! A map clause as a product over keys, split by the shared walk.
//!
//! The positive signatures of a clause meet in a [`MapLine`]: what a map holds
//! under each key it names, and under each kind of key it does not. Every
//! negative signature whose kinds the line lies within cuts exactly a
//! rectangle over the named keys, so the line minus those negatives is the
//! product of the line's entries at the keys the line and the negatives name,
//! minus one product per negative (see `split`). A negative that admits less
//! than the line somewhere takes nothing from any key: kinds of key are
//! infinite, so a fresh key of that kind holds a value the negative rejects.
//!
//! A cut limits a key when its entry there is anything but every value, with
//! the key allowed to be absent. A key no cut limits is a factor of the
//! product that no cut touches, so the rectangle spans only the limited keys.
//!
//! Reads are of interned types, whose clauses are all inhabited: interning
//! drops an empty clause, and asserts none is left in a debug build. That is
//! what lets a read skip the line's emptiness test: a key no cut limits is the
//! line's own entry, and the walk over the limited keys starts from an
//! inhabited product. A clause that was empty all the same would hold no map,
//! so the read would owe it nothing; the walk asserts nothing and ends, and
//! what it reports for any key, limited or not, lies within the line's entry
//! there. The answer would be wider, never unsound.
//!
//! Emptiness is the first piece of that split; a read of a key is the join of
//! that key's entry over all of the pieces.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ops::ControlFlow;

use super::conj::Conj;
use super::descr::Descr;
use super::emptiness::FirstPiece;
use super::sigs::{MapDomain, MapField, MapSig};
use super::split::{Coordinate, Pieces, Projection, inhabited_pieces};
use super::{MapKey, MapKeyKinds, MapTypeKey, Ty, TyCtx};

/// What a map holds under one key: the type of the value, and whether the key
/// may be absent. A key that must be absent holds `none` and may be absent.
/// An entry read from a signature borrows its interned type; one computed here
/// owns it.
#[derive(Clone)]
pub(super) struct Entry<'a> {
    pub ty: Cow<'a, Descr>,
    pub absent: bool,
}

impl<'a> Entry<'a> {
    fn of(cx: TyCtx<'a>, field: MapField) -> Self {
        Self {
            ty: Cow::Borrowed(cx.descr(&field.ty)),
            absent: field.optional,
        }
    }
}

impl<'a> Coordinate for Entry<'a> {
    fn nothing() -> Self {
        Self {
            ty: Cow::Owned(Descr::none()),
            absent: false,
        }
    }

    fn is_empty(&self, cx: TyCtx<'_>) -> bool {
        !self.absent && self.ty.is_empty(cx)
    }

    fn is_disjoint(&self, cx: TyCtx<'_>, other: &Self) -> bool {
        !(self.absent && other.absent) && self.ty.is_disjoint(cx, &other.ty)
    }

    fn meet(&self, other: &Self) -> Self {
        Self {
            ty: Cow::Owned(self.ty.intersect(&other.ty)),
            absent: self.absent && other.absent,
        }
    }

    fn minus(&self, other: &Self) -> Self {
        Self {
            ty: Cow::Owned(self.ty.diff(&other.ty)),
            absent: self.absent && !other.absent,
        }
    }

    fn join(&self, cx: TyCtx<'_>, other: &Self) -> Self {
        Self {
            ty: Cow::Owned(self.ty.union(cx, &other.ty)),
            absent: self.absent || other.absent,
        }
    }

    fn count_emptiness_step(cx: TyCtx<'_>) {
        #[cfg(any(test, feature = "test-support"))]
        cx.count_map_emptiness_step();
        let _ = cx;
    }

    fn count_projection_step(cx: TyCtx<'_>) {
        #[cfg(any(test, feature = "test-support"))]
        cx.count_map_projection_step();
        let _ = cx;
    }
}

/// The meet of a clause's positive signatures, answered on demand from the
/// signatures themselves.
pub(super) struct MapLine<'p>(pub &'p [MapSig]);

impl<'p> MapLine<'p> {
    /// What the line holds at `key`: the meet of what each positive holds
    /// there; with no positive, anything, and the key may be absent.
    pub(super) fn entry_at<'a>(&self, cx: TyCtx<'a>, key: &MapKey) -> Entry<'a> {
        let mut held = self.0.iter().map(|sig| Entry::of(cx, sig.field_at(key)));
        match held.next() {
            Some(first) => held.fold(first, |met, next| met.meet(&next)),
            None => Entry {
                ty: Cow::Owned(Descr::any()),
                absent: true,
            },
        }
    }

    /// What the line holds under every key of one kind that it does not name.
    pub(super) fn domain<'a>(&self, cx: TyCtx<'a>, domain: MapDomain) -> Cow<'a, Descr> {
        let mut held = self.0.iter().map(|sig| cx.descr(&sig.domains[domain]));
        match held.next() {
            Some(first) => held.fold(Cow::Borrowed(first), |met, next| Cow::Owned(met.intersect(next))),
            None => Cow::Owned(Descr::any()),
        }
    }

    /// The keys the positives name.
    fn keys(&self) -> BTreeSet<&'p MapKey> {
        self.0.iter().flat_map(|sig| sig.fields.keys()).collect()
    }

    /// Whether every key kind the line allows, the negative allows too. A kind
    /// the negative allows every value of is within whatever the line holds.
    fn domains_within(&self, cx: TyCtx<'_>, negative: &MapSig) -> bool {
        negative.domains.iter().all(|(domain, ty)| {
            let allowed = cx.descr(&ty);
            allowed.is_full(cx) || self.domain(cx, domain).is_subtype(cx, allowed)
        })
    }

    /// The negatives that cut the line: those it lies within, which take
    /// exactly a rectangle over the named keys. A negative that admits less
    /// than the line somewhere takes nothing from any key. When nothing cuts
    /// the line, the line is its own only piece.
    pub(super) fn cuts<'n>(&self, cx: TyCtx<'_>, negatives: &'n [MapSig]) -> Vec<&'n MapSig> {
        negatives.iter().filter(|n| self.domains_within(cx, n)).collect()
    }

    /// Whether a key the positives name holds nothing: no piece is left.
    fn has_empty_entry(&self, cx: TyCtx<'_>) -> bool {
        self.0
            .iter()
            .flat_map(|sig| sig.fields.keys())
            .any(|key| self.entry_at(cx, key).is_empty(cx))
    }
}

/// The line's entry at each key either side names, and each cut's: a product
/// and the products taken from it, over the same keys.
struct Rectangle<'k, 'a> {
    keys: Vec<&'k MapKey>,
    product: Vec<Entry<'a>>,
    cuts: Vec<Vec<Entry<'a>>>,
}

impl<'k, 'a> Rectangle<'k, 'a> {
    /// The keys of `line`, of `cuts`, and of `extra` that some cut limits.
    /// The line is inhabited at each of them, and at every key it leaves out.
    fn of(cx: TyCtx<'a>, line: &MapLine<'k>, cuts: &[&'k MapSig], extra: &[&'k MapKey]) -> Self {
        let keys: BTreeSet<&MapKey> = line
            .keys()
            .into_iter()
            .chain(cuts.iter().flat_map(|cut| cut.fields.keys()))
            .chain(extra.iter().copied())
            .filter(|key| limited_by_any(cx, cuts.iter().copied(), key))
            .collect();
        let keys: Vec<&MapKey> = keys.into_iter().collect();
        let product = keys.iter().map(|key| line.entry_at(cx, key)).collect();
        let cuts = cuts
            .iter()
            .map(|cut| keys.iter().map(|key| Entry::of(cx, cut.field_at(key))).collect())
            .collect();
        Self { keys, product, cuts }
    }

    fn index_of(&self, key: &MapKey) -> usize {
        self.keys
            .binary_search(&key)
            .expect("the rectangle has every key it was asked for")
    }

    /// Visit the pieces of the product minus the cuts. The line must be
    /// inhabited at every key.
    fn walk<V: Pieces<Entry<'a>>>(&self, cx: TyCtx<'_>, visitor: &mut V) -> ControlFlow<()> {
        let product: Vec<&Entry> = self.product.iter().collect();
        let cuts: Vec<Vec<&Entry>> = self.cuts.iter().map(|cut| cut.iter().collect()).collect();
        inhabited_pieces(cx, &product, &cuts, visitor)
    }
}

/// Whether one of `sigs` limits `key`.
fn limited_by_any<'s>(cx: TyCtx<'_>, sigs: impl IntoIterator<Item = &'s MapSig>, key: &MapKey) -> bool {
    sigs.into_iter().any(|sig| sig.limits_key(cx, key))
}

/// A map clause: the maps every positive signature admits and no negative
/// signature does.
pub(crate) fn map_clause_empty(cx: TyCtx<'_>, c: &Conj<MapSig>) -> bool {
    let line = MapLine(&c.pos);
    if line.has_empty_entry(cx) {
        return true;
    }
    let cuts = line.cuts(cx, &c.neg);
    if cuts.is_empty() {
        return false;
    }
    Rectangle::of(cx, &line, &cuts, &[])
        .walk(cx, &mut FirstPiece)
        .is_continue()
}

/// What the maps of `line` minus `negatives` hold at each of `keys`, in order.
/// A key no cut limits holds the line's own entry; only the others are
/// projected, in one walk. Which negatives cut the line is asked only when
/// one of them limits a key that is read.
fn project_line<'a>(cx: TyCtx<'a>, line: &MapLine<'_>, negatives: &[MapSig], keys: &[&MapKey]) -> Vec<Entry<'a>> {
    let some_negative_limits = keys.iter().any(|key| limited_by_any(cx, negatives, key));
    let cuts = if some_negative_limits {
        line.cuts(cx, negatives)
    } else {
        Vec::new()
    };
    let asked: Vec<&MapKey> = keys
        .iter()
        .copied()
        .filter(|key| limited_by_any(cx, cuts.iter().copied(), key))
        .collect();
    if asked.is_empty() {
        return keys.iter().map(|key| line.entry_at(cx, key)).collect();
    }
    let rectangle = Rectangle::of(cx, line, &cuts, &asked);
    let wanted = asked.iter().map(|key| rectangle.index_of(key)).collect();
    let mut projection = Projection::new(cx, wanted);
    let _ = rectangle.walk(cx, &mut projection);
    let mut projected = projection.into_joined().into_iter();
    keys.iter()
        .map(|key| match asked.contains(key) {
            true => projected.next().expect("one projection per limited key"),
            false => line.entry_at(cx, key),
        })
        .collect()
}

/// What the maps of `map` hold at each of `keys`, joined over its clauses, or
/// `None` when `map` has no map clause.
pub(super) fn entries_at<'a>(cx: TyCtx<'a>, map: &Ty, keys: &[&MapKey]) -> Option<Vec<Entry<'a>>> {
    let mut held: Option<Vec<Entry<'a>>> = None;
    for clause in &cx.descr(map).maps {
        let read = project_line(cx, &MapLine(&clause.pos), &clause.neg, keys);
        held = Some(match held {
            None => read,
            Some(joined) => joined.iter().zip(&read).map(|(a, b)| a.join(cx, b)).collect(),
        });
    }
    held
}

/// What the maps of `map` hold at `key`, or `None` when it has no map clause.
pub(super) fn entry_at<'a>(cx: TyCtx<'a>, map: &Ty, key: &MapKey) -> Option<Entry<'a>> {
    entries_at(cx, map, &[key]).and_then(|mut entries| entries.pop())
}

/// What the maps of `map` hold under a key of `kinds`: the slots such a key may
/// be, which are the keys it may name and the kinds it covers. `None` when
/// `map` has no map clause.
pub(super) fn held_under_kinds(cx: TyCtx<'_>, map: &Ty, kinds: &MapKeyKinds) -> Option<Descr> {
    let maps = &cx.descr(map).maps;
    if maps.is_empty() {
        return None;
    }
    let mut held = Descr::none();
    for clause in maps {
        let line = MapLine(&clause.pos);
        let named = line
            .keys()
            .into_iter()
            .filter(|key| kinds.domains.contains(&MapDomain::of_key(key)));
        let keys: BTreeSet<&MapKey> = kinds.atoms.iter().chain(named).collect();
        let keys: Vec<&MapKey> = keys.into_iter().collect();
        for entry in project_line(cx, &line, &clause.neg, &keys) {
            held = held.union(cx, &entry.ty);
        }
        for domain in &kinds.domains {
            held = held.union(cx, &line.domain(cx, *domain));
        }
    }
    Some(held)
}

/// What the maps of `map` hold in `slot`, as the signatures wrote it: never
/// widened by absence. `None` when `map` has no map clause.
pub(super) fn slot_type(cx: TyCtx<'_>, map: &Ty, slot: &MapTypeKey) -> Option<Descr> {
    match slot {
        MapTypeKey::Literal(key) => entry_at(cx, map, key).map(|entry| entry.ty.into_owned()),
        MapTypeKey::Domain(domain) => {
            let maps = &cx.descr(map).maps;
            if maps.is_empty() {
                return None;
            }
            Some(maps.iter().fold(Descr::none(), |held, clause| {
                held.union(cx, &MapLine(&clause.pos).domain(cx, *domain))
            }))
        }
    }
}

/// The keys one slot of a map clause holds.
pub(super) enum SlotKey {
    Field(MapKey),
    Kind(MapDomain),
    EveryKey,
}

/// One slot of a map clause: its keys, and the type it holds under them.
pub(super) struct Slot {
    pub key: SlotKey,
    pub ty: Descr,
}

/// The slots each map clause of `map` holds.
pub(super) fn slots(cx: TyCtx<'_>, map: &Ty) -> Vec<Vec<Slot>> {
    cx.descr(map)
        .maps
        .iter()
        .map(|clause| clause_slots(cx, clause))
        .collect()
}

/// The slots one map clause holds: a slot for each key its line names that
/// holds something, and for each kind its line writes, or one slot for every
/// key when it writes every kind.
fn clause_slots(cx: TyCtx<'_>, clause: &Conj<MapSig>) -> Vec<Slot> {
    let line = MapLine(&clause.pos);
    let keys: Vec<&MapKey> = line.keys().into_iter().collect();
    let named: Vec<Slot> = keys
        .iter()
        .zip(project_line(cx, &line, &clause.neg, &keys))
        .filter(|(_, entry)| !entry.ty.is_empty(cx))
        .map(|(key, entry)| Slot {
            key: SlotKey::Field((*key).clone()),
            ty: entry.ty.into_owned(),
        })
        .collect();
    let written: Vec<(MapDomain, Cow<'_, Descr>)> = MapDomain::ALL
        .into_iter()
        .map(|domain| (domain, line.domain(cx, domain)))
        .filter(|(_, ty)| !ty.is_empty(cx))
        .collect();
    let kinds: Vec<Slot> = if written.len() == MapDomain::ALL.len() {
        let every = written.iter().fold(Descr::none(), |held, (_, ty)| held.union(cx, ty));
        vec![Slot {
            key: SlotKey::EveryKey,
            ty: every,
        }]
    } else {
        written
            .into_iter()
            .map(|(domain, ty)| Slot {
                key: SlotKey::Kind(domain),
                ty: ty.into_owned(),
            })
            .collect()
    };
    named.into_iter().chain(kinds).collect()
}

#[cfg(test)]
#[path = "map_line_test.rs"]
mod map_line_test;
