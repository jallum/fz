#[cfg(test)]
mod tests {
    #[test]
    fn a_recursive_fold_must_keep_the_admitted_list() {
        let mut t = Types::new();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let ab = t.union(a, b);
        let x = t.atom_lit("x");
        let y = t.atom_lit("y");
        let xy = t.union(x, y);
        let all = t.cons(ab, xy);
        let xs = t.cons(ab, x);
        let cut = t.cons(a, xs);
        let source = t.difference(all, cut);
        let witness = t.cons(b, x);
        assert!(t.is_subtype(&witness, &source));
        let tree = t.recursive(1, |t, me| {
            let pair = t.tuple(&[me[0]]);
            vec![t.union(x, pair)]
        })[0];
        let grown = t.union(tree, source);
        let folded = t.clash_fold(tree, grown).unwrap_or(grown);
        assert!(
            t.is_subtype(&witness, &folded),
            "recursive fold lost [b | x]: {}",
            t.display(&folded)
        );
    }

    use fz_types::Types;
    #[test]
    fn forgetting_heads_must_contain_the_input() {
        let mut t = Types::new();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let ab = t.union(a, b);
        let x = t.atom_lit("x");
        let y = t.atom_lit("y");
        let xy = t.union(x, y);
        let all = t.cons(ab, xy);
        let xs = t.cons(ab, x);
        let cut = t.cons(a, xs);
        let source = t.difference(all, cut);
        let witness = t.cons(b, x);
        assert!(t.is_subtype(&witness, &source));
        let wide = t.forget_list_heads(&source);
        assert!(
            t.is_subtype(&witness, &wide),
            "legal [b | x] lost: {} -> {}",
            t.display(&source),
            t.display(&wide)
        );
    }
    #[test]
    fn two_terminator_cuts_eliminate_one_head() {
        let mut t = Types::new();
        let a = t.atom_lit("a");
        let b = t.atom_lit("b");
        let ab = t.union(a, b);
        let x = t.atom_lit("x");
        let y = t.atom_lit("y");
        let xy = t.union(x, y);
        let all = t.cons(ab, xy);
        let xs = t.cons(ab, x);
        let ys = t.cons(ab, y);
        let ax = t.cons(a, xs);
        let ay = t.cons(a, ys);
        let s = t.difference(all, ax);
        let s = t.difference(s, ay);
        let actual = t.list_head_type(&s);
        assert!(
            t.is_equivalent(&actual, &b),
            "only b survives, got {}",
            t.display(&actual)
        );
    }
}

#[test]
fn a_mixed_list_cannot_have_an_empty_tail() {
    let mut t = fz_types::Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let ab = t.union(a, b);
    let both = t.list(ab);
    let only_a = t.list(a);
    let only_b = t.list(b);
    let uniform = t.union(only_a, only_b);
    let mixed = t.difference(both, uniform);
    assert!(!t.is_empty(&mixed));
    let tails = t.list_tail_type(&mixed);
    let empty = t.empty_list();
    assert!(t.is_disjoint(&empty, &tails));
}

#[test]
fn named_empty_element_solves_in_both_orders() {
    let mut t = fz_types::Types::new();
    let none = t.none();
    let empty = t.empty_list();
    let forward = t.recursive(2, |t, v| vec![none, t.possibly_empty_cons(v[0], v[1])]);
    assert_eq!(forward, vec![none, empty]);
    let reverse = t.recursive(2, |t, v| vec![t.possibly_empty_cons(v[1], v[0]), none]);
    assert_eq!(reverse, vec![empty, none]);
}

#[test]
fn compare_four_rectangles_to_their_explicit_members() {
    use fz_types::Types;
    let mut t = Types::new();
    let a = t.atom_lit("a");
    let b = t.atom_lit("b");
    let x = t.atom_lit("x");
    let y = t.atom_lit("y");
    let ab = t.union(a, b);
    let xy = t.union(x, y);
    let all = t.cons(ab, xy);
    let rest_x = t.cons(ab, x);
    let rest_y = t.cons(ab, y);
    let cuts = [
        t.cons(a, rest_x),
        t.cons(a, rest_y),
        t.cons(b, rest_x),
        t.cons(b, rest_y),
    ];
    let mut mismatches = [0; 4];
    let mut checks = 0;
    for i in 0..4 {
        for j in 0..4 {
            for k in 0..4 {
                if i == j || i == k || j == k {
                    continue;
                }
                let l = 6 - i - j - k;
                for mask in 0..16usize {
                    checks += 1;
                    let mut residual = all;
                    for n in [i, j, k, l] {
                        if mask & (1 << n) != 0 {
                            residual = t.difference(residual, cuts[n]);
                        }
                    }
                    mismatches[0] += usize::from(t.is_empty(&residual) != (mask == 15));
                    if mask == 15 {
                        continue;
                    }
                    let mut heads = t.none();
                    let mut ends = t.none();
                    for n in 0..4 {
                        if mask & (1 << n) == 0 {
                            heads = t.union(heads, [a, b][n / 2]);
                            ends = t.union(ends, [x, y][n % 2]);
                        }
                    }
                    let h = t.list_head_type(&residual);
                    let e = t.list_terminator_type(&residual);
                    let w = t.forget_list_heads(&residual);
                    mismatches[1] += usize::from(!t.is_equivalent(&heads, &h));
                    mismatches[2] += usize::from(!t.is_equivalent(&ends, &e));
                    mismatches[3] += usize::from(!t.is_subtype(&residual, &w));
                }
            }
        }
    }
    println!(
        "{checks} mask/order cases: emptiness, head, terminator, widening mismatch counts = {mismatches:?}"
    );
    assert_eq!(mismatches, [0; 4]);
}
