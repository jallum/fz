use super::{Pieces, inhabited_pieces};
use crate::kernel::descr::Descr;
use crate::kernel::{TyCtx, Types};
use std::ops::ControlFlow;

/// Keeps every piece the walk offers.
struct Collect(Vec<Vec<Descr>>);

impl Pieces<Descr> for Collect {
    fn count_step(_cx: TyCtx<'_>) {}

    fn piece(&mut self, _product: &[&Descr], piece: &[&Descr]) -> ControlFlow<()> {
        self.0.push(piece.iter().map(|d| (*d).clone()).collect());
        ControlFlow::Continue(())
    }
}

/// Stops at the second piece.
struct SecondPiece(usize);

impl Pieces<Descr> for SecondPiece {
    fn count_step(_cx: TyCtx<'_>) {}

    fn piece(&mut self, _product: &[&Descr], _piece: &[&Descr]) -> ControlFlow<()> {
        self.0 += 1;
        if self.0 == 2 {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    }
}

fn rectangles(coords: &[Descr], arity: usize) -> Vec<Vec<&Descr>> {
    (0..arity).fold(vec![Vec::new()], |rows, _| {
        rows.into_iter()
            .flat_map(|row| {
                coords.iter().map(move |c| {
                    let mut next = row.clone();
                    next.push(c);
                    next
                })
            })
            .collect()
    })
}

fn disjoint_rectangles(cx: TyCtx<'_>, a: &[Descr], b: &[Descr]) -> bool {
    a.iter().zip(b).any(|(x, y)| x.is_disjoint(cx, y))
}

/// Whatever the product and its negations, the pieces the walk offers are
/// rectangles with every coordinate inhabited, they do not overlap, they lie
/// inside the product and outside every negation, and nothing of the
/// difference is left out.
#[test]
fn the_walk_offers_only_inhabited_disjoint_pieces_that_cover_the_difference() {
    let mut t = Types::new();
    let [a, b, c] = ["a", "b", "c"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let abc = t.union(ab, c);
    let int = t.int();
    let cx = t.ctx();
    let coords: Vec<Descr> = [a, ab, abc, int].iter().map(|ty| cx.descr(ty).clone()).collect();

    let mut walks = 0usize;
    for arity in [2usize, 3] {
        let rows = rectangles(&coords[..3], arity);
        for product in &rows {
            for negs in rows
                .iter()
                .flat_map(|n| rows.iter().map(move |m| vec![n.clone(), m.clone()]))
            {
                walks += 1;
                let mut pieces = Collect(Vec::new());
                let _ = inhabited_pieces(cx, product, &negs, &mut pieces);
                let owned_negs: Vec<Vec<Descr>> =
                    negs.iter().map(|n| n.iter().map(|d| (*d).clone()).collect()).collect();
                for (i, piece) in pieces.0.iter().enumerate() {
                    assert!(piece.iter().all(|d| !d.is_empty(cx)), "a piece has an empty coordinate");
                    assert!(
                        piece.iter().zip(product).all(|(p, q)| p.diff(q).is_empty(cx)),
                        "a piece leaves the product"
                    );
                    assert!(
                        owned_negs.iter().all(|n| disjoint_rectangles(cx, piece, n)),
                        "a piece meets a negation"
                    );
                    for other in &pieces.0[i + 1..] {
                        assert!(disjoint_rectangles(cx, piece, other), "two pieces overlap");
                    }
                }
                // The product minus the negations minus the pieces is empty.
                let every: Vec<Vec<&Descr>> = negs
                    .iter()
                    .cloned()
                    .chain(pieces.0.iter().map(|p| p.iter().collect()))
                    .collect();
                assert!(
                    super::super::emptiness::phi_tuple(cx, product, &every),
                    "the pieces leave part of the difference out"
                );
            }
        }
    }
    assert!(walks > 500);
}

/// A visitor that breaks ends the whole walk, not just its own branch.
#[test]
fn a_visitor_that_breaks_ends_the_walk() {
    let mut t = Types::new();
    let [a, b] = ["a", "b"].map(|name| t.atom_lit(name));
    let ab = t.union(a, b);
    let cx = t.ctx();
    let (a, ab) = (cx.descr(&a), cx.descr(&ab));
    // `{a|b, a|b} \ {a, a}` has two pieces, `{b, a|b}` and `{a, b}`.
    let mut all = Collect(Vec::new());
    let _ = inhabited_pieces(cx, &[ab, ab], &[[a, a]], &mut all);
    assert_eq!(all.0.len(), 2);
    let mut second = SecondPiece(0);
    assert!(inhabited_pieces(cx, &[ab, ab], &[[a, a]], &mut second).is_break());
    let mut second = SecondPiece(0);
    assert!(inhabited_pieces(cx, &[ab, ab], &[[a, ab]], &mut second).is_continue());
}
