use super::super::descr::Descr;
use super::*;

/// What an exact cell says of its elements and its ending is what its head and
/// its tail say. So widening it reads the same list as naming the head and the
/// tail's own elements and endings, and a cell left by taking another away is
/// the cell built from the head and tail that remain.
#[test]
fn an_exact_cell_holds_the_elements_and_ending_its_head_and_tail_give() {
    let mut t = Types::new();
    let (int, atom, binary, empty) = (t.int(), t.atom(), t.str_t(), t.empty_list());
    let atoms = t.list(atom);
    let atom_cell = t.cons_cell(atom, empty);
    let atom_then_binary = t.cons_cell(atom, binary);
    let int_or_atom = t.union(int, atom);
    let float = t.float();
    let int_or_float = t.union(int, float);

    for (tail, elem, last) in [
        (empty, int, empty),
        (binary, int, binary),
        (atoms, int_or_atom, empty),
        (atom_cell, int_or_atom, empty),
        (atom_then_binary, int_or_atom, binary),
    ] {
        let cell = ConsSig::exact(&mut t, int, tail);
        assert_eq!((cell.head(), cell.tail()), (int, Some(tail)));
        assert_eq!((cell.elem(), cell.last()), (elem, last), "tail {}", t.display(&tail));

        let built = t.cons_cell(int, tail);
        let widened = t.forget_list_heads(&built);
        let named = t.intern(Descr::non_empty_list_of(elem, last));
        assert_eq!(widened, named, "{}", t.display(&built));

        let wider = t.cons_cell(int_or_float, tail);
        let float_headed = t.cons_cell(float, tail);
        let left = t.difference(wider, float_headed);
        assert_eq!(left, built, "{}", t.display(&left));
    }
}
