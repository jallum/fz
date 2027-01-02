//! An equation's id follows from what the equation says, whichever way its
//! clauses were written before the solver read them.

use super::*;

/// `:nil | {m, x} | ({m} - {int})`.
fn chain_with_a_cut(t: &mut Types, m: Ty, x: Ty) -> Ty {
    let (nil, int) = (t.atom_lit("nil"), t.int());
    let (pair, one, one_int) = (t.tuple(&[m, x]), t.tuple(&[m]), t.tuple(&[int]));
    let cut = t.difference(one, one_int);
    let linked = t.union(nil, pair);
    t.union(linked, cut)
}

#[test]
fn an_equation_with_a_cut_rebuilt_over_a_finished_plain_type_is_the_finished_type() {
    let mut t = Types::new();
    let beside = t.recursive(2, |t, me| {
        let (int, k) = (t.int(), t.atom_lit("k"));
        vec![t.union(int, k), chain_with_a_cut(t, me[0], me[1])]
    });
    let (m, x) = (beside[0], beside[1]);
    let rebuilt = t.recursive(1, |t, me| vec![chain_with_a_cut(t, m, me[0])])[0];
    assert!(t.is_equivalent(&rebuilt, &x));
    assert_eq!(rebuilt, x, "`{}` is `{}`", t.display(&rebuilt), t.display(&x));
}
