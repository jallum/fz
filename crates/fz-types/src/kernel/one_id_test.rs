//! Ways one meaning came to two ids.
//!
//! The sweep writes every closed type of at most seven constructors and leaves
//! and puts each through normal form again. Among those of at most five it
//! counts the pairs of ids that share a meaning. It says nothing of larger
//! types. The other tests are small types that once had a second id.

use super::*;
use std::collections::BTreeSet;
use std::rc::Rc;

/// A closed type, as the constructors would build it.
#[derive(Clone)]
enum Term {
    Int,
    Ok,
    EmptyList,
    ListOf(Rc<Term>),
    Pair(Rc<Term>, Rc<Term>),
    Cell(Rc<Term>, Rc<Term>),
    Either(Rc<Term>, Rc<Term>),
    Less(Rc<Term>, Rc<Term>),
}

impl Term {
    fn write(&self, t: &mut Types) -> Ty {
        match self {
            Self::Int => t.int(),
            Self::Ok => t.atom_lit("ok"),
            Self::EmptyList => t.empty_list(),
            Self::ListOf(elem) => {
                let elem = elem.write(t);
                t.list(elem)
            }
            Self::Pair(a, b) => {
                let fields = [a.write(t), b.write(t)];
                t.tuple(&fields)
            }
            Self::Cell(head, tail) => {
                let (head, tail) = (head.write(t), tail.write(t));
                t.cons_cell(head, tail)
            }
            Self::Either(a, b) => {
                let (a, b) = (a.write(t), b.write(t));
                t.union(a, b)
            }
            Self::Less(a, b) => {
                let (a, b) = (a.write(t), b.write(t));
                t.difference(a, b)
            }
        }
    }
}

/// Every term of at most `largest` constructors and leaves.
fn closed_terms(largest: usize) -> Vec<Term> {
    let mut by_size = vec![Vec::new(), vec![Term::Int, Term::Ok, Term::EmptyList]];
    for size in 2..=largest {
        let mut terms: Vec<Term> = by_size[size - 1]
            .iter()
            .map(|elem| Term::ListOf(Rc::new(elem.clone())))
            .collect();
        for left in 1..size - 1 {
            for a in &by_size[left] {
                for b in &by_size[size - 1 - left] {
                    let (a, b) = (Rc::new(a.clone()), Rc::new(b.clone()));
                    for binary in [Term::Pair, Term::Cell, Term::Either, Term::Less] {
                        terms.push(binary(a.clone(), b.clone()));
                    }
                }
            }
        }
        by_size.push(terms);
    }
    by_size.into_iter().flatten().collect()
}

fn ids_of(t: &mut Types, terms: &[Term]) -> BTreeSet<Ty> {
    terms.iter().map(|term| term.write(t)).collect()
}

/// Types whose stored descriptor a second normal form would rewrite.
fn rewritten_by_a_second_pass(t: &mut Types, ids: &BTreeSet<Ty>) -> usize {
    ids.iter()
        .filter(|id| {
            let stored = t.descr(id).clone();
            t.normal_form(stored.clone()) != stored
        })
        .count()
}

fn pairs_with_one_meaning(t: &Types, ids: &BTreeSet<Ty>) -> usize {
    ids.iter()
        .map(|a| ids.range(..*a).filter(|b| t.is_equivalent(a, b)).count())
        .sum()
}

/// A stored type of at most seven constructors and leaves is its own normal
/// form, and no two ids share a meaning among those of at most five.
#[test]
fn closed_types_of_five_nodes_have_one_id_and_of_seven_are_their_own_normal_form() {
    let mut t = Types::new();
    let all = ids_of(&mut t, &closed_terms(7));
    assert_eq!(rewritten_by_a_second_pass(&mut t, &all), 0, "of {} types", all.len());
    let small = ids_of(&mut t, &closed_terms(5));
    assert_eq!(pairs_with_one_meaning(&t, &small), 0, "among {} types", small.len());
}

/// The union of `parts`, handed to normal form as one descriptor.
fn joined_at_once(t: &mut Types, parts: &[Ty]) -> Ty {
    let whole = parts
        .iter()
        .fold(Descr::none(), |whole, part| whole.union(t.ctx(), t.descr(part)));
    t.intern(whole)
}

fn assert_is_its_own_normal_form(t: &mut Types, ty: Ty) {
    let stored = t.descr(&ty).clone();
    assert!(t.normal_form(stored.clone()) == stored, "{}", t.display(&ty));
}

/// `[:array | done] | [:array | more]` is `[:array | done or more]`, whose
/// tail is the `:object` cell's, so all three are one cell over either head.
#[test]
fn cells_that_agree_once_two_tails_are_joined_are_one_cell() {
    let mut t = Types::new();
    let (array, object) = (t.atom_lit("array"), t.atom_lit("object"));
    let (ok, empty) = (t.atom_lit("ok"), t.empty_list());
    let done = t.cons_cell(ok, empty);
    let more = t.cons_cell(empty, done);
    let (head, tail) = (t.union(array, object), t.union(done, more));
    let one = t.cons_cell(head, tail);
    let [a, b, c] = [(array, done), (array, more), (object, tail)].map(|(head, tail)| t.cons_cell(head, tail));
    for order in [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]] {
        let joined = joined_at_once(&mut t, &order);
        assert_eq!(joined, one, "{} is {}", t.display(&joined), t.display(&one));
    }
    assert_is_its_own_normal_form(&mut t, one);
}

/// Joining `{[], :ok}` and `{[int, ...], :ok}` gives a pair over `[int]`, the
/// very list another pair already has.
#[test]
fn a_joined_field_is_the_type_it_spells_when_the_next_pair_is_compared() {
    let mut t = Types::new();
    let (int, ok, other, last) = (t.int(), t.atom_lit("ok"), t.atom_lit("other"), t.atom_lit("last"));
    let (empty, some, ints) = (t.empty_list(), t.non_empty_list(int), t.list(int));
    let rows = [[empty, ok], [some, ok], [ints, other], [int, last]].map(|row| t.tuple(&row));
    let joined = joined_at_once(&mut t, &rows);
    let either = t.union(ok, other);
    let (lists, single) = (t.tuple(&[ints, either]), t.tuple(&[int, last]));
    let expected = t.union(lists, single);
    assert_eq!(joined, expected, "{} is {}", t.display(&joined), t.display(&expected));
    assert_is_its_own_normal_form(&mut t, joined);
}

/// The empty list has no cells, so no cell can be taken from it. That holds
/// for any number of cells, and for a cell of a type variable whatever is
/// substituted for it.
#[test]
fn the_empty_list_less_any_cells_is_the_empty_list() {
    let mut t = Types::new();
    let (int, ok, empty) = (t.int(), t.atom_lit("ok"), t.empty_list());
    let var = t.type_var(TypeVarId(0));
    let cells = [t.cons_cell(int, ok), t.cons_cell(ok, empty), t.cons_cell(var, ok)];
    for cell in cells {
        let left = t.difference(empty, cell);
        assert_eq!(left, empty, "{} is []", t.display(&left));
    }
    let less_two_cells = cells[..2]
        .iter()
        .fold(t.descr(&empty).clone(), |left, cell| left.diff(t.descr(cell)));
    let left = t.intern(less_two_cells);
    assert_eq!(left, empty, "{} is []", t.display(&left));
}
