//! Forgetting a list's first-cell type only widens: every value the input held
//! is still held. The witnesses are the nonempty lists over `:a | :b` ending in
//! `:x | :y`, minus the `:a`-headed ones ending in `:x`.

use fz_types::{Ty, Types};

struct Lists {
    x: Ty,
    y: Ty,
    /// `:a | :b`, the cells of every list below.
    cells: Ty,
    /// Every nonempty list over `:a | :b` ending in `:x | :y`.
    universe: Ty,
    /// The `:a`-headed lists over `:a | :b` ending in `:x`.
    a_headed_x: Ty,
    /// The universe minus the `:a`-headed lists ending in `:x`: `[:b | :x]` is in it.
    residual: Ty,
    /// `[:b | :x]`.
    witness: Ty,
}

impl Lists {
    fn new(types: &mut Types) -> Self {
        let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
        let cells = types.union(a, b);
        let ends = types.union(x, y);
        let universe = types.cons(cells, ends);
        let a_headed_x = Self::headed_ending(types, a, cells, x);
        let residual = types.difference(universe, a_headed_x);
        let witness = types.cons(b, x);
        assert!(
            types.is_subtype(&witness, &residual),
            "`[:b | :x]` survives the subtraction"
        );
        Self {
            x,
            y,
            cells,
            universe,
            a_headed_x,
            residual,
            witness,
        }
    }

    /// The lists whose first cell is `head`, whose cells lie in `cells`, ending in `end`.
    fn headed_ending(types: &mut Types, head: Ty, cells: Ty, end: Ty) -> Ty {
        let rest = types.cons(cells, end);
        let tail = types.union(rest, end);
        types.cons(head, tail)
    }
}

fn assert_holds(types: &Types, value: Ty, ty: Ty, what: &str) {
    assert!(
        types.is_subtype(&value, &ty),
        "{what}: {} must be inside {}",
        types.display(&value),
        types.display(&ty)
    );
}

#[test]
fn forgetting_heads_keeps_every_value_of_a_residual_whose_exclusion_names_a_head() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let widened = types.forget_list_heads(&lists.residual);
    assert_holds(&types, lists.residual, widened, "the residual");
    assert_holds(&types, lists.witness, widened, "the surviving `[:b | :x]`");
}

#[test]
fn clash_fold_of_a_residual_keeps_the_whole_input_and_its_witness() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let ends_y = types.cons(lists.cells, lists.y);
    let folded = types.clash_fold(ends_y, lists.residual).unwrap_or(lists.residual);
    assert_holds(&types, lists.residual, folded, "the input");
    assert_holds(&types, lists.witness, folded, "the surviving `[:b | :x]`");
}

#[test]
fn the_tail_of_a_surviving_improper_list_still_admits_its_terminator_after_folding() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let ends_y = types.cons(lists.cells, lists.y);
    let folded = types.clash_fold(ends_y, lists.residual).unwrap_or(lists.residual);
    let tail = types.list_tail_type(&folded);
    assert_holds(&types, lists.x, tail, "the tail of `[:b | :x]`");
}

#[test]
fn forgetting_heads_inside_a_tuple_keeps_the_values_the_tuple_held() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let held = types.tuple(&[lists.residual]);
    let witness = types.tuple(&[lists.witness]);
    let widened = types.forget_list_heads(&held);
    assert_holds(&types, held, widened, "the tuple of the residual");
    assert_holds(&types, witness, widened, "the tuple of `[:b | :x]`");
}

#[test]
fn a_list_nested_in_a_subtracted_tuple_is_subtracted_as_it_was_written() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let held = types.tuple(&[lists.universe]);
    let removed = types.tuple(&[lists.a_headed_x]);
    let residual = types.difference(held, removed);
    let witness = types.tuple(&[lists.witness]);
    assert_holds(&types, witness, residual, "`{[:b | :x]}` survives");
    let widened = types.forget_list_heads(&residual);
    assert_holds(&types, residual, widened, "the residual tuple");
    assert_holds(&types, witness, widened, "`{[:b | :x]}`");
}

#[test]
fn a_list_nested_in_a_subtracted_list_is_subtracted_as_it_was_written() {
    let mut types = Types::new();
    let lists = Lists::new(&mut types);
    let held = types.non_empty_list(lists.universe);
    let removed = types.non_empty_list(lists.a_headed_x);
    let residual = types.difference(held, removed);
    let witness = types.non_empty_list(lists.witness);
    assert_holds(&types, witness, residual, "`[[:b | :x]]` survives");
    let widened = types.forget_list_heads(&residual);
    assert_holds(&types, residual, widened, "the residual list");
    assert_holds(&types, witness, widened, "`[[:b | :x]]`");
}
