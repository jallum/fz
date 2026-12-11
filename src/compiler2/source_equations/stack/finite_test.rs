use super::{
    ArgumentSlot, CellIndex, ControlId, EquationId, Error, FiniteGraph, FiniteLanguages, FiniteSeed, Function,
    FunctionId, LabelId, OperandFilter, SeedIndex, Term, Transfer, TransferIndex,
};
use fz_types::Types;

impl FiniteGraph {
    pub fn solve(&self) -> Result<FiniteLanguages, Error> {
        self.solve_observing(None, &[], true)
    }
}

#[test]
fn a_matched_cell_can_select_the_target_without_merging_external_seeds() {
    let (key_a, saved_a, key_b, saved_b) = (LabelId(0), LabelId(1), LabelId(2), LabelId(3));
    let graph = FiniteGraph {
        labels: 4,
        functions: vec![
            Function { live: vec![] },
            Function {
                live: vec![ArgumentSlot(5)],
            },
            Function {
                live: vec![ArgumentSlot(1)],
            },
            Function { live: vec![] },
        ],
        seeds: [[key_a, saved_a], [key_b, saved_b], [key_a, saved_b]]
            .into_iter()
            .map(|stack| FiniteSeed {
                function: FunctionId(0),
                operands: vec![],
                stack: stack.to_vec(),
            })
            .collect(),
        transfers: vec![
            Transfer {
                from: FunctionId(0),
                to: FunctionId(1),
                operands: vec![],
                stack: vec![],
                destination: vec![Term::Cell(CellIndex(0))],
                prefix: vec![],
                retain: 0,
            },
            Transfer {
                from: FunctionId(1),
                to: FunctionId(2),
                operands: vec![OperandFilter {
                    argument: ArgumentSlot(5),
                    permitted: vec![key_a, key_b],
                }],
                stack: vec![],
                destination: vec![Term::Argument(ArgumentSlot(5))],
                prefix: vec![Term::Cell(CellIndex(1)), Term::Argument(ArgumentSlot(5))],
                retain: 2,
            },
            // This control is admitted only for key B.
            Transfer {
                from: FunctionId(1),
                to: FunctionId(3),
                operands: vec![OperandFilter {
                    argument: ArgumentSlot(5),
                    permitted: vec![key_b],
                }],
                stack: vec![],
                destination: vec![],
                prefix: vec![],
                retain: 0,
            },
        ],
    };
    let solved = graph.solve().unwrap();
    let mut types = Types::new();
    let labels: Vec<_> = ["key_a", "saved_a", "key_b", "saved_b"]
        .iter()
        .map(|name| types.atom_lit(name))
        .collect();
    let stack_types = solved.stacks.materialize(&mut types, &labels).unwrap();
    for (seed, (key, saved)) in [(key_a, saved_a), (key_b, saved_b), (key_a, saved_b)]
        .into_iter()
        .enumerate()
    {
        let (id, control) = solved
            .controls
            .iter()
            .enumerate()
            .find(|(_, control)| control.function == FunctionId(2) && control.seed == SeedIndex(seed))
            .unwrap();
        assert_eq!(control.operands, [key]);
        assert!(solved.stacks.admits(ControlId(id), &[saved, key]));
        let alternative = if saved == saved_a { saved_b } else { saved_a };
        assert!(!solved.stacks.admits(ControlId(id), &[alternative, key]));
        let nil = types.empty_list();
        let tail = types.cons_cell(labels[key.0], nil);
        let expected = types.cons_cell(labels[saved.0], tail);
        assert!(types.is_subtype(&stack_types[id], &expected));
        assert!(types.is_subtype(&expected, &stack_types[id]));
    }
    let observed: Vec<_> = solved
        .controls
        .iter()
        .filter(|control| control.function == FunctionId(3))
        .map(|control| control.seed)
        .collect();
    assert_eq!(observed, [SeedIndex(1)]);
}

#[test]
fn an_unclassified_operand_is_refused_instead_of_inventing_a_value() {
    let graph = FiniteGraph {
        labels: 1,
        functions: vec![Function { live: vec![] }],
        seeds: vec![FiniteSeed {
            function: FunctionId(0),
            operands: vec![],
            stack: vec![],
        }],
        transfers: vec![Transfer {
            from: FunctionId(0),
            to: FunctionId(0),
            operands: vec![],
            stack: vec![],
            destination: vec![],
            prefix: vec![Term::Argument(ArgumentSlot(4))],
            retain: 0,
        }],
    };
    assert!(matches!(
        graph.solve(),
        Err(Error::UnknownOperand {
            function: FunctionId(0),
            argument: ArgumentSlot(4)
        })
    ));
}

#[test]
fn observed_operand_rows_share_a_single_matched_prefix() {
    let (a, b, x, y) = (LabelId(0), LabelId(1), LabelId(2), LabelId(3));
    let graph = FiniteGraph {
        labels: 4,
        functions: vec![Function { live: vec![] }, Function { live: vec![] }],
        seeds: vec![
            FiniteSeed {
                function: FunctionId(0),
                operands: vec![],
                stack: vec![a, x],
            },
            FiniteSeed {
                function: FunctionId(0),
                operands: vec![],
                stack: vec![b, y],
            },
            FiniteSeed {
                function: FunctionId(0),
                operands: vec![],
                stack: vec![],
            },
        ],
        transfers: vec![Transfer {
            from: FunctionId(0),
            to: FunctionId(1),
            operands: vec![],
            stack: vec![],
            destination: vec![],
            prefix: vec![],
            retain: 0,
        }],
    };
    let default = graph.solve().unwrap();
    assert!(default.reached.is_empty());
    let observed = graph.solve_with_observed_cells(&[2]).unwrap();
    let mut rows: Vec<_> = observed
        .reached
        .iter()
        .map(|record| {
            assert_eq!(record.transfer, TransferIndex(0));
            let source = &observed.controls[record.source.0];
            let target = &observed.controls[record.target.0];
            assert_eq!(source.seed, target.seed);
            (source.seed, record.heads.clone(), record.ended)
        })
        .collect();
    rows.sort();
    assert_eq!(
        rows,
        [
            (SeedIndex(0), vec![a, x], false),
            (SeedIndex(1), vec![b, y], false),
            (SeedIndex(2), vec![], true)
        ]
    );
    for (index, control) in observed.controls.iter().enumerate() {
        let before = default.controls.iter().position(|prior| prior == control).unwrap();
        let accepted = match control.seed.0 {
            0 => vec![a, x],
            1 => vec![b, y],
            2 => vec![],
            _ => unreachable!(),
        };
        assert!(observed.stacks.admits(ControlId(index), &accepted));
        assert!(default.stacks.admits(ControlId(before), &accepted));
    }
}

#[test]
fn a_publishing_root_keeps_only_its_emitted_word_and_matched_suffix() {
    use super::super::{MatchCell, SignedPrefix};

    let (head, tail) = (LabelId(0), LabelId(1));
    let (caller, callee) = (FunctionId(0), FunctionId(1));
    let transfer = |prefix, stack, retain| Transfer {
        from: caller,
        to: callee,
        operands: Vec::new(),
        stack,
        destination: Vec::new(),
        prefix,
        retain,
    };
    let graph = FiniteGraph {
        labels: 2,
        functions: vec![Function { live: Vec::new() }, Function { live: Vec::new() }],
        seeds: vec![FiniteSeed {
            function: caller,
            operands: Vec::new(),
            stack: vec![tail],
        }],
        transfers: vec![
            transfer(vec![Term::Label(head)], Vec::new(), 0),
            transfer(vec![Term::Label(head), Term::Label(head)], Vec::new(), 0),
            transfer(Vec::new(), Vec::new(), 0),
            transfer(
                Vec::new(),
                vec![SignedPrefix {
                    offset: 0,
                    cells: vec![MatchCell::Any],
                    exact: false,
                    positive: true,
                }],
                1,
            ),
            transfer(
                vec![Term::Label(head)],
                vec![SignedPrefix {
                    offset: 0,
                    cells: Vec::new(),
                    exact: true,
                    positive: true,
                }],
                0,
            ),
        ],
    };
    let result = graph.solve_with_publications(&[0; 5], &[callee]).unwrap();
    let plain = graph.solve_with_observed_cells(&[0; 5]).unwrap();
    assert!(plain.publications.is_empty());
    let words = [vec![head, tail], vec![head, head, tail], vec![tail], vec![]];
    assert_eq!(result.publications.len(), words.len());
    let reaches = |mut root: EquationId, word: &[LabelId]| {
        for &label in word {
            let Some(&(_, tail)) = result.stacks.equations[root.0]
                .cells
                .iter()
                .find(|edge| edge.0 == label)
            else {
                return false;
            };
            root = tail;
        }
        result.stacks.equations[root.0].empty
    };
    for (index, publication) in result.publications.iter().enumerate() {
        assert_eq!(publication.transfer, TransferIndex(index));
        assert_eq!(result.controls[publication.source.0].function, caller);
        assert_eq!(result.controls[publication.target.0].function, callee);
        for (candidate, word) in words.iter().enumerate() {
            assert_eq!(reaches(publication.root, word), index == candidate);
            assert!(
                result.stacks.entries.is_empty(),
                "a site-only query builds no receiver roots"
            );
            assert!(plain.stacks.admits(publication.target, word));
        }
    }
}
