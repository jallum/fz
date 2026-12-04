use super::{Entry, MapLine, Rectangle, map_clause_empty, project_line};
use crate::kernel::conj::Conj;
use crate::kernel::sigs::{MapDomain, MapField, MapSig};
use crate::kernel::split::{Coordinate, Pieces, inhabited_pieces};
use crate::kernel::{MapKey, Ty, TyCtx, Types};
use std::collections::BTreeMap;
use std::ops::ControlFlow;

fn key(name: &str) -> MapKey {
    MapKey::Atom(name.into())
}

/// The open map holding exactly these fields.
fn open(t: &mut Types, fields: &[(&str, Ty, bool)]) -> MapSig {
    let fields: BTreeMap<MapKey, MapField> = fields
        .iter()
        .map(|(name, ty, optional)| {
            (
                key(name),
                MapField {
                    ty: *ty,
                    optional: *optional,
                },
            )
        })
        .collect();
    MapSig::open(fields, t.any())
}

/// The map holding exactly these fields and no other key of any kind.
fn closed(t: &mut Types, fields: &[(&str, Ty, bool)]) -> MapSig {
    let mut sig = open(t, fields);
    let none = t.none();
    for domain in MapDomain::ALL {
        sig.domains[domain] = none;
    }
    sig
}

fn clause(pos: Vec<MapSig>, neg: Vec<MapSig>) -> Conj<MapSig> {
    Conj { pos, neg }
}

fn held<'a>(cx: TyCtx<'a>, c: &Conj<MapSig>, name: &str) -> Entry<'a> {
    let key = key(name);
    project_line(cx, &MapLine(&c.pos), &c.neg, &[&key])
        .pop()
        .expect("one entry per key")
}

fn assert_holds(cx: TyCtx<'_>, entry: &Entry, expected: Ty, what: &str) {
    let expected = cx.descr(&expected);
    assert!(
        entry.ty.diff(expected).is_empty(cx) && expected.diff(&entry.ty).is_empty(cx),
        "{what}: the key holds a different type than expected"
    );
}

#[test]
fn two_positives_are_met_before_a_negative_is_subtracted() {
    let mut t = Types::new();
    let [a, b, c, x, y] = ["a", "b", "c", "x", "y"].map(|name| t.atom_lit(name));
    let (ab, bc, xy) = (t.union(a, b), t.union(b, c), t.union(x, y));
    let first = open(&mut t, &[("k", ab, false), ("j", xy, false)]);
    let second = open(&mut t, &[("k", bc, false)]);
    let cut = open(&mut t, &[("k", b, false), ("j", x, false)]);
    let d = clause(vec![first, second], vec![cut]);
    let cx = t.ctx();
    // The positives meet in `{k: b, j: x|y}`; taking `{k: b, j: x}` leaves `j: y`.
    assert_holds(cx, &held(cx, &d, "k"), b, "k");
    assert_holds(cx, &held(cx, &d, "j"), y, "j");
    assert!(!held(cx, &d, "k").absent);
}

#[test]
fn a_negative_that_admits_less_than_the_line_somewhere_leaves_every_key_as_it_was() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let line = open(&mut t, &[("k", ab, false)]);
    // Closed, it refuses every key but `k`, which the line allows: a map with
    // an extra key escapes it.
    let cut = closed(&mut t, &[("k", a, false)]);
    let d = clause(vec![line], vec![cut]);
    let cx = t.ctx();
    assert_holds(cx, &held(cx, &d, "k"), ab, "k beside a negative not within the line");
    assert!(!map_clause_empty(cx, &d));

    // A negative the line lies within still narrows beside it.
    let line = open(&mut t, &[("k", ab, false)]);
    let not_within = closed(&mut t, &[("k", a, false)]);
    let within = open(&mut t, &[("k", b, false)]);
    let d = clause(vec![line], vec![not_within, within]);
    let cx = t.ctx();
    assert_holds(cx, &held(cx, &d, "k"), a, "k beside one negative within and one not");
}

#[test]
fn a_key_only_a_negative_names_is_narrowed_by_it() {
    let mut t = Types::new();
    let [a, b, x] = ["a", "b", "x"].map(|name| t.atom_lit(name));
    let (ab, any) = (t.union(a, b), t.any());
    let line = open(&mut t, &[("k", ab, false)]);
    let cut = open(&mut t, &[("k", ab, false), ("j", x, false)]);
    let d = clause(vec![line], vec![cut]);
    // Every map that holds `k` and lacks `x` at `j` survives, `j` absent included.
    let not_x = t.difference(any, x);
    let cx = t.ctx();
    let j = held(cx, &d, "j");
    assert_holds(cx, &j, not_x, "j");
    assert!(j.absent, "a map that lacks j survives");
    assert_holds(cx, &held(cx, &d, "k"), ab, "k");
}

/// Keeps every piece the walk offers.
struct Collect<'a>(Vec<Vec<Entry<'a>>>);

impl<'a> Pieces<Entry<'a>> for Collect<'a> {
    fn count_step(_cx: TyCtx<'_>) {}

    fn piece(&mut self, _product: &[&Entry<'a>], piece: &[&Entry<'a>]) -> ControlFlow<()> {
        self.0.push(piece.iter().map(|entry| (*entry).clone()).collect());
        ControlFlow::Continue(())
    }
}

struct First;

impl Pieces<Entry<'_>> for First {
    fn count_step(_cx: TyCtx<'_>) {}

    fn piece(&mut self, _product: &[&Entry<'_>], _piece: &[&Entry<'_>]) -> ControlFlow<()> {
        ControlFlow::Break(())
    }
}

fn disjoint(cx: TyCtx<'_>, a: &[Entry<'_>], b: &[Entry<'_>]) -> bool {
    a.iter().zip(b).any(|(x, y)| x.is_disjoint(cx, y))
}

fn within(cx: TyCtx<'_>, a: &[Entry<'_>], of: &[Entry<'_>]) -> bool {
    a.iter().zip(of).all(|(x, y)| x.minus(y).is_empty(cx))
}

/// Whatever the line and its negatives, the pieces the walk offers have every
/// entry inhabited, lie inside the product, avoid every cut and one another,
/// and leave nothing of the difference out.
#[test]
fn the_pieces_of_a_map_product_are_inhabited_disjoint_and_cover_the_difference() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let entries = [(a, false), (b, false), (ab, false), (a, true)];
    let mut sigs: Vec<MapSig> = Vec::new();
    for (k, ko) in entries {
        for (j, jo) in entries {
            sigs.push(open(&mut t, &[("k", k, ko), ("j", j, jo)]));
        }
    }
    // `m` is named by no negative, so no cut limits it.
    let lines = [
        open(&mut t, &[("k", ab, false), ("j", ab, false), ("m", ab, false)]),
        open(&mut t, &[("k", ab, true), ("j", ab, true), ("m", a, true)]),
    ];
    let m = key("m");
    let cx = t.ctx();
    let mut walks = 0usize;
    for line in &lines {
        let line = MapLine(std::slice::from_ref(line));
        for first in &sigs {
            for second in &sigs {
                walks += 1;
                let negs = [first.clone(), second.clone()];
                let cuts = line.cuts(cx, &negs);
                let rectangle = Rectangle::of(cx, &line, &cuts, &[&m]);
                assert!(
                    !rectangle.keys.contains(&&m),
                    "no cut limits m, so the rectangle leaves it out"
                );
                let unlimited = &project_line(cx, &line, &negs, &[&m])[0];
                let own = line.entry_at(cx, &m);
                assert!(
                    unlimited.absent == own.absent
                        && unlimited.ty.diff(&own.ty).is_empty(cx)
                        && own.ty.diff(&unlimited.ty).is_empty(cx),
                    "a key no cut limits reads the line's own entry"
                );
                let mut pieces = Collect(Vec::new());
                let _ = rectangle.walk(cx, &mut pieces);
                for (i, piece) in pieces.0.iter().enumerate() {
                    assert!(
                        piece.iter().all(|entry| !entry.is_empty(cx)),
                        "a piece has an empty entry"
                    );
                    assert!(within(cx, piece, &rectangle.product), "a piece leaves the product");
                    assert!(
                        rectangle.cuts.iter().all(|cut| disjoint(cx, piece, cut)),
                        "a piece meets a negative"
                    );
                    for other in &pieces.0[i + 1..] {
                        assert!(disjoint(cx, piece, other), "two pieces overlap");
                    }
                }
                let product: Vec<&Entry> = rectangle.product.iter().collect();
                let every: Vec<Vec<&Entry>> = rectangle
                    .cuts
                    .iter()
                    .map(|cut| cut.iter().collect())
                    .chain(pieces.0.iter().map(|piece| piece.iter().collect()))
                    .collect();
                assert!(
                    inhabited_pieces(cx, &product, &every, &mut First).is_continue(),
                    "the pieces leave part of the difference out"
                );
            }
        }
    }
    assert!(walks > 500);
}

#[test]
fn map_walks_are_counted_apart_from_tuple_walks() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let universe = t.map(&[(key("k"), ab), (key("j"), ab)]);
    let row_a = t.map(&[(key("k"), a), (key("j"), a)]);
    let row_b = t.map(&[(key("k"), a), (key("j"), b)]);
    let cover = t.union(row_a, row_b);
    let rest = t.difference(universe, cover);

    let before = t.interning_work_stats();
    assert!(
        !t.is_subtype(&universe, &cover),
        "the maps holding b at k escape both rows"
    );
    let emptiness = t.interning_work_stats();
    let read = t.value_at(&rest, &crate::KeyAt::Exact(key("k"))).unwrap();
    let projection = t.interning_work_stats();
    assert!(t.is_equivalent(&read, &b));

    assert_eq!(
        (
            emptiness.map_emptiness_steps - before.map_emptiness_steps,
            emptiness.map_projection_steps - before.map_projection_steps,
        ),
        (EMPTINESS_STEPS, 0),
        "deciding the difference walks it once and projects nothing"
    );
    assert_eq!(
        (
            projection.map_emptiness_steps - emptiness.map_emptiness_steps,
            projection.map_projection_steps - emptiness.map_projection_steps,
        ),
        (0, PROJECTION_STEPS),
        "reading a key walks the difference and decides no emptiness"
    );
    assert_eq!(
        (
            projection.tuple_emptiness_steps - before.tuple_emptiness_steps,
            projection.tuple_projection_steps - before.tuple_projection_steps,
        ),
        (0, 0),
        "a map walk moves no tuple counter"
    );
}

#[test]
fn reading_a_key_of_a_map_nothing_is_subtracted_from_takes_no_walk_step() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let universe = t.map(&[(key("k"), ab), (key("j"), ab)]);

    let before = t.interning_work_stats();
    let read = t.value_at(&universe, &crate::KeyAt::Exact(key("k"))).unwrap();
    let missing = t.can_miss(&universe, &crate::KeyAt::Exact(key("k")));
    let after = t.interning_work_stats();

    assert!(t.is_equivalent(&read, &ab));
    assert!(!missing);
    assert_eq!(
        (
            after.map_emptiness_steps - before.map_emptiness_steps,
            after.map_projection_steps - before.map_projection_steps,
        ),
        (0, 0),
        "with no negative the line is its own only piece, so reading it walks nothing"
    );
}

const EMPTINESS_STEPS: usize = 3;
const PROJECTION_STEPS: usize = 5;

#[test]
fn reading_a_key_of_a_map_literals_type_walks_nothing_but_reading_its_struct_module_does() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let literal = t.map_literal_of_entries(&[
        crate::MapTypeEntry {
            key: crate::MapTypeKey::Literal(key("k")),
            optional: false,
            value: ab,
        },
        crate::MapTypeEntry {
            key: crate::MapTypeKey::Literal(key("j")),
            optional: false,
            value: a,
        },
    ]);
    // The literal's type excludes every struct, a negative that names only
    // `__struct__`.
    assert_eq!(
        t.descr(&literal).maps.iter().map(|c| c.neg.len()).collect::<Vec<_>>(),
        [1]
    );

    let before = t.interning_work_stats();
    let read = t.value_at(&literal, &crate::KeyAt::Exact(key("k"))).unwrap();
    let after = t.interning_work_stats();
    assert!(t.is_equivalent(&read, &ab));
    assert_eq!(
        (
            after.map_emptiness_steps - before.map_emptiness_steps,
            after.map_projection_steps - before.map_projection_steps,
        ),
        (0, 0),
        "the struct exclusion limits no key but `__struct__`, so a read of `k` is the line's own entry"
    );

    let atom = t.atom();
    let any = t.any();
    let before = t.interning_work_stats();
    let module = t.value_at(&literal, &crate::KeyAt::Exact(key("__struct__"))).unwrap();
    let after = t.interning_work_stats();
    let not_a_module = t.difference(any, atom);
    assert!(t.is_equivalent(&module, &not_a_module));
    assert_eq!(
        (
            after.map_emptiness_steps - before.map_emptiness_steps,
            after.map_projection_steps - before.map_projection_steps,
        ),
        (0, 2),
        "the exclusion limits `__struct__`: the walk cuts it once and visits the piece"
    );
}

#[test]
fn a_wide_line_minus_a_negative_costs_what_a_line_of_the_limited_key_alone_costs() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let names = ["k1", "k2", "k3", "k4", "k5", "k6"];
    let wide: Vec<(crate::kernel::MapKey, Ty)> = names.iter().map(|n| (key(n), ab)).collect();
    let wide = t.map(&wide);
    let narrow = t.map(&[(key("k1"), ab)]);
    let cut = t.map(&[(key("k1"), a)]);

    let steps = |t: &mut Types, line: Ty| {
        let before = t.interning_work_stats().map_emptiness_steps;
        assert!(!t.is_subtype(&line, &cut), "maps holding b at k1 escape the negative");
        t.interning_work_stats().map_emptiness_steps - before
    };
    let (wide_steps, narrow_steps) = (steps(&mut t, wide), steps(&mut t, narrow));
    assert_eq!(
        (wide_steps, narrow_steps),
        (2, 2),
        "only the key the negative limits is in the rectangle, however many keys the line names"
    );
}

#[test]
fn every_map_minus_every_map_is_empty_and_every_map_minus_the_structs_is_not() {
    let mut t = Types::new();
    let atom = t.atom();
    let every = open(&mut t, &[]);
    let structs = open(&mut t, &[("__struct__", atom, false)]);
    let cx = t.ctx();
    assert!(
        map_clause_empty(cx, &clause(Vec::new(), vec![every])),
        "a clause with no positive and the top map as its negative holds nothing"
    );
    assert!(
        !map_clause_empty(cx, &clause(Vec::new(), vec![structs])),
        "the maps that are no struct are a plain map, and there are some"
    );
}

/// A negative that allows every value of a kind of key holds the line's kind
/// within it whatever the line holds, so deciding the cut reads the negative's
/// type once per kind and never the line's own.
#[test]
fn a_negative_open_in_every_kind_cuts_a_line_without_reading_the_lines_kinds() {
    let mut t = Types::new();
    let line = open(&mut t, &[]);
    let cut = open(&mut t, &[]);
    let (pos, neg) = (vec![line], vec![cut]);
    let cx = t.ctx();
    let before = t.descr_reads();
    let cuts = MapLine(&pos).cuts(cx, &neg);
    let reads = t.descr_reads() - before;
    assert_eq!(
        cuts.len(),
        1,
        "the line lies within an open negative, so the negative cuts it"
    );
    assert_eq!(
        reads,
        MapDomain::ALL.len(),
        "one read of the negative's type per kind; the line's own kinds are not read"
    );
}
