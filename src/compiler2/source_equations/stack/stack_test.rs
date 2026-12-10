use crate::fast_hash::HashSet;
use std::collections::VecDeque;

use super::{
    CellIndex, ControlId, Error, FiniteGraph, FiniteLanguages, FiniteSeed, Function, FunctionId, LabelId, MatchCell,
    SignedPrefix, StackLanguages, Term, Transfer, WriteCell,
};
use fz_types::{Ty, Types};

impl StackLanguages {
    /// Label types belong to this type store. Symbolic equality and wildcards
    /// are decided during saturation; this step compiles each labelled
    /// edge as a cons of its mapped type onto the destination language.
    pub fn materialize(&self, types: &mut Types, labels: &[Ty]) -> Result<Vec<Ty>, Error> {
        let solved = self.materialize_equations(types, labels)?;
        let none = types.none();
        Ok(self
            .entries
            .iter()
            .map(|entry| entry.map_or(none, |id| solved[id.0]))
            .collect())
    }

    pub fn admits(&self, control: ControlId, word: &[LabelId]) -> bool {
        let Some(mut state) = self.entries.get(control.0).copied().flatten() else {
            return false;
        };
        for &cell in word {
            let edges = &self.equations[state.0].cells;
            let Ok(index) = edges.binary_search_by_key(&cell, |&(label, _)| label) else {
                return false;
            };
            state = edges[index].1;
        }
        self.equations[state.0].empty
    }
}

// The examples name abstract control states directly. Solve each seed
// through the same finite adapter used by the compiler, one graph per seed
// as the compiler does, then observe the union of the seeded states for
// each function in the example.
struct Graph {
    controls: usize,
    labels: usize,
    seeds: Vec<Seed>,
    rules: Vec<Rule>,
}

struct Rule {
    from: ControlId,
    to: ControlId,
    tests: Vec<SignedPrefix>,
    prefix: Vec<WriteCell>,
    retain: usize,
}

struct Seed {
    control: ControlId,
    word: Vec<LabelId>,
}

impl Graph {
    fn solve(&self) -> Result<ExampleLanguages, Error> {
        Ok(ExampleLanguages {
            solved: self
                .seeds
                .iter()
                .map(|seed| self.seeded(seed).solve())
                .collect::<Result<_, _>>()?,
            functions: self.controls,
        })
    }

    fn seeded(&self, seed: &Seed) -> FiniteGraph {
        FiniteGraph {
            labels: self.labels,
            functions: (0..self.controls).map(|_| Function { live: Vec::new() }).collect(),
            seed: FiniteSeed {
                function: FunctionId(seed.control.0),
                operands: Vec::new(),
                stack: seed.word.clone(),
            },
            transfers: self
                .rules
                .iter()
                .map(|rule| Transfer {
                    from: FunctionId(rule.from.0),
                    to: FunctionId(rule.to.0),
                    operands: Vec::new(),
                    stack: rule.tests.clone(),
                    destination: Vec::new(),
                    prefix: rule
                        .prefix
                        .iter()
                        .map(|&term| match term {
                            WriteCell::Label(label) => Term::Label(label),
                            WriteCell::Cell(cell) => Term::Cell(cell),
                        })
                        .collect(),
                    retain: rule.retain,
                })
                .collect(),
        }
    }
}

struct ExampleLanguages {
    solved: Vec<FiniteLanguages>,
    functions: usize,
}

fn admits(solved: &FiniteLanguages, function: ControlId, word: &[LabelId]) -> bool {
    solved
        .controls
        .iter()
        .enumerate()
        .any(|(index, control)| control.function.0 == function.0 && solved.stacks.admits(ControlId(index), word))
}

impl ExampleLanguages {
    fn admits(&self, function: ControlId, word: &[LabelId]) -> bool {
        self.solved.iter().any(|solved| admits(solved, function, word))
    }

    fn materialize(&self, types: &mut Types, labels: &[Ty]) -> Result<Vec<Ty>, Error> {
        let mut answers = vec![types.none(); self.functions];
        for solved in &self.solved {
            let alternatives = solved.stacks.materialize(types, labels)?;
            for (control, stack) in solved.controls.iter().zip(alternatives) {
                let answer = &mut answers[control.function.0];
                *answer = types.union(*answer, stack);
            }
        }
        Ok(answers)
    }
}

const A: LabelId = LabelId(0);
const M: LabelId = LabelId(1);
const B: LabelId = LabelId(2);
const N: LabelId = LabelId(3);

fn rule(from: usize, to: usize, read: &[LabelId], write: &[LabelId]) -> Rule {
    Rule {
        from: ControlId(from),
        to: ControlId(to),
        tests: vec![test(read, false, true)],
        prefix: write.iter().copied().map(WriteCell::Label).collect(),
        retain: read.len(),
    }
}

fn test(word: &[LabelId], exact: bool, positive: bool) -> SignedPrefix {
    SignedPrefix {
        offset: 0,
        cells: word.iter().copied().map(MatchCell::Exact).collect(),
        exact,
        positive,
    }
}

fn seed(control: usize, word: &[LabelId]) -> Seed {
    Seed {
        control: ControlId(control),
        word: word.to_vec(),
    }
}

fn atoms(types: &mut Types, names: &[&str]) -> Vec<Ty> {
    names.iter().map(|name| types.atom_lit(name)).collect()
}

fn prepend(types: &mut Types, prefix: &[Ty], tail: Ty) -> Ty {
    prefix
        .iter()
        .rev()
        .copied()
        .fold(tail, |tail, head| types.cons_cell(head, tail))
}

fn equivalent(types: &mut Types, actual: Ty, expected: Ty) {
    assert!(
        types.is_subtype(&actual, &expected),
        "unjustified stack: {}",
        types.display(&actual)
    );
    assert!(
        types.is_subtype(&expected, &actual),
        "missing stack: {}",
        types.display(&expected)
    );
}

#[test]
fn literal_scanner_equals_the_recursive_two_frame_word_language() {
    let graph = Graph {
        controls: 1,
        labels: 4,
        seeds: vec![seed(0, &[])],
        rules: vec![
            rule(0, 0, &[], &[A, M]),
            rule(0, 0, &[A, M], &[]),
            rule(0, 0, &[], &[B, N]),
            rule(0, 0, &[B, N], &[]),
        ],
    };
    let stacks = graph.solve().unwrap();
    let mut types = Types::new();
    let labels = atoms(&mut types, &["a", "m", "b", "n"]);
    let expected = types.recursive(1, |types, binders| {
        let left = prepend(types, &labels[0..2], binders[0]);
        let right = prepend(types, &labels[2..4], binders[0]);
        let nonempty = types.union(left, right);
        let nil = types.empty_list();
        vec![types.union(nil, nonempty)]
    })[0];
    let actual = stacks.materialize(&mut types, &labels).unwrap()[0];
    equivalent(&mut types, actual, expected);
    assert!(stacks.admits(ControlId(0), &[A, M, B, N].repeat(50)));
    assert!(!stacks.admits(ControlId(0), &[A, N, B, M]));
}

#[test]
fn a_bounded_gate_and_its_distinct_external_entry_do_not_share_witnesses() {
    let mut enter_a = rule(0, 1, &[], &[A, M]);
    enter_a.tests = vec![test(&[], true, true)];
    let mut enter_b = rule(2, 3, &[], &[B, N]);
    enter_b.tests = vec![test(&[], true, true)];
    let graph = Graph {
        controls: 5,
        labels: 4,
        seeds: vec![seed(0, &[]), seed(2, &[]), seed(4, &[])],
        rules: vec![enter_a, enter_b],
    };
    let stacks = graph.solve().unwrap();
    let mut types = Types::new();
    let labels = atoms(&mut types, &["a", "m", "b", "n"]);
    let nil = types.empty_list();
    let left = prepend(&mut types, &labels[0..2], nil);
    let right = prepend(&mut types, &labels[2..4], nil);
    let solved = stacks.materialize(&mut types, &labels).unwrap();
    equivalent(&mut types, solved[1], left);
    equivalent(&mut types, solved[3], right);
    equivalent(&mut types, solved[4], nil);
    assert!(!stacks.admits(ControlId(1), &[B, N]));
    assert!(!stacks.admits(ControlId(4), &[A, M]));
}

#[test]
fn a_mutual_gate_can_reopen_only_after_the_frame_was_popped() {
    let mut choose_a = rule(0, 1, &[], &[]);
    choose_a.tests = vec![test(&[], true, true)];
    let mut choose_b = rule(0, 2, &[], &[]);
    choose_b.tests = vec![test(&[], true, true)];
    let graph = Graph {
        controls: 3,
        labels: 4,
        seeds: vec![seed(0, &[])],
        rules: vec![
            choose_a,
            choose_b,
            rule(1, 0, &[], &[A, M]),
            rule(2, 0, &[], &[B, N]),
            rule(0, 0, &[A, M], &[]),
            rule(0, 0, &[B, N], &[]),
        ],
    };
    let mut types = Types::new();
    let labels = atoms(&mut types, &["a", "m", "b", "n"]);
    let nil = types.empty_list();
    let left = prepend(&mut types, &labels[0..2], nil);
    let right = prepend(&mut types, &labels[2..4], nil);
    let cases = types.union(left, right);
    let expected = types.union(nil, cases);
    let stacks = graph.solve().unwrap();
    let solved = stacks.materialize(&mut types, &labels).unwrap();
    equivalent(&mut types, solved[0], expected);
    equivalent(&mut types, solved[1], nil);
    equivalent(&mut types, solved[2], nil);
    assert!(!stacks.admits(ControlId(0), &[A, M, B, N]));
}

#[test]
fn copied_keys_preserve_the_positive_pair_and_the_negative_branch_is_a_complement() {
    let mut first = rule(0, 1, &[A, M], &[]);
    first.prefix = vec![WriteCell::Cell(CellIndex(1)), WriteCell::Cell(CellIndex(0))];
    let mut second = rule(0, 1, &[B, N], &[]);
    second.prefix = first.prefix.clone();
    let mut exclude_exact_pair = rule(0, 2, &[], &[]);
    exclude_exact_pair.tests = vec![test(&[A, M], true, false)];
    let graph = Graph {
        controls: 3,
        labels: 4,
        seeds: vec![seed(0, &[A, M]), seed(0, &[B, N]), seed(0, &[A]), seed(0, &[A, M, N])],
        rules: vec![first, second, exclude_exact_pair],
    };
    let stacks = graph.solve().unwrap();
    assert!(stacks.admits(ControlId(1), &[M, A]));
    assert!(stacks.admits(ControlId(1), &[N, B]));
    assert!(!stacks.admits(ControlId(1), &[M, B]));
    assert!(!stacks.admits(ControlId(1), &[N, A]));
    assert!(stacks.admits(ControlId(2), &[A]));
    assert!(stacks.admits(ControlId(2), &[A, M, N]));
    assert!(!stacks.admits(ControlId(2), &[A, M]));
    let mut types = Types::new();
    let labels = atoms(&mut types, &["key_a", "saved_a", "key_b", "saved_b"]);
    let solved = stacks.materialize(&mut types, &labels).unwrap();
    let nil = types.empty_list();
    let invalid = prepend(&mut types, &[labels[1], labels[2]], nil);
    let impossible = types.intersect(solved[1], invalid);
    let none = types.none();
    equivalent(&mut types, impossible, none);
}

fn concrete(graph: &Graph, seed: &Seed) -> HashSet<(ControlId, Vec<LabelId>)> {
    let initial = (seed.control, seed.word.clone());
    let mut found = HashSet::from_iter([initial.clone()]);
    let mut work = VecDeque::from([initial]);
    while let Some((control, word)) = work.pop_front() {
        for rule in graph.rules.iter().filter(|rule| rule.from == control) {
            let Some(tail) = word.get(rule.retain..) else {
                continue;
            };
            if !rule.tests.iter().all(|test| {
                let end = test.offset + test.cells.len();
                let result = word.get(test.offset..end).is_some_and(|seen| {
                    (!test.exact || end == word.len())
                        && seen.iter().zip(&test.cells).all(|(actual, expected)| match expected {
                            MatchCell::Any => true,
                            MatchCell::Exact(id) => actual == id,
                        })
                });
                result == test.positive
            }) {
                continue;
            }
            let output: Option<Vec<_>> = rule
                .prefix
                .iter()
                .map(|cell| match *cell {
                    WriteCell::Label(id) => Some(id),
                    WriteCell::Cell(index) => word.get(index.0).copied(),
                })
                .collect();
            if let Some(mut output) = output {
                output.extend_from_slice(tail);
                if found.insert((rule.to, output.clone())) {
                    work.push_back((rule.to, output));
                }
            }
        }
    }
    found
}

#[test]
fn saturation_equals_every_concrete_stack_on_finite_small_graphs() {
    let words = vec![vec![], vec![A], vec![M], vec![A, A], vec![A, M], vec![M, A], vec![M, M]];
    let mut random = 174_u64;
    let mut choose = |n| {
        random = (random * 48271) % 2147483647;
        random as usize % n
    };
    for case in 0..200 {
        let graph = Graph {
            controls: 3,
            labels: 2,
            seeds: (0..2).map(|_| seed(choose(3), &words[choose(words.len())])).collect(),
            rules: (0..9)
                .map(|_| {
                    let retain = choose(3);
                    Rule {
                        from: ControlId(choose(3)),
                        to: ControlId(choose(3)),
                        retain,
                        prefix: (0..choose(retain + 1))
                            .map(|_| {
                                if choose(2) == 0 {
                                    WriteCell::Label(LabelId(choose(2)))
                                } else {
                                    WriteCell::Cell(CellIndex(choose(3)))
                                }
                            })
                            .collect(),
                        tests: (0..choose(3))
                            .map(|_| SignedPrefix {
                                offset: choose(3),
                                exact: choose(2) == 0,
                                positive: choose(2) == 0,
                                cells: (0..choose(3))
                                    .map(|_| {
                                        if choose(2) == 0 {
                                            MatchCell::Exact(LabelId(choose(2)))
                                        } else {
                                            MatchCell::Any
                                        }
                                    })
                                    .collect(),
                            })
                            .collect(),
                    }
                })
                .collect(),
        };
        let actual = graph.solve().unwrap();
        for (origin, seed) in graph.seeds.iter().enumerate() {
            let expected = concrete(&graph, seed);
            for function in (0..graph.controls).map(ControlId) {
                for word in &words {
                    assert_eq!(
                        admits(&actual.solved[origin], function, word),
                        expected.contains(&(function, word.clone())),
                        "{case} seed {origin} {function:?} {word:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn input_validation_reports_invalid_control_and_unrecognized_label() {
    let invalid = Graph {
        controls: 1,
        labels: 1,
        seeds: vec![seed(1, &[])],
        rules: vec![],
    };
    assert!(matches!(invalid.solve(), Err(Error::UnknownFunction(FunctionId(1)))));
    let invalid = Graph {
        controls: 1,
        labels: 1,
        seeds: vec![seed(0, &[M])],
        rules: vec![],
    };
    assert!(matches!(invalid.solve(), Err(Error::UnknownLabel(M))));
}
