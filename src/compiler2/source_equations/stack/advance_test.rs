use super::super::{Edge, MatchCell, Probe, Symbol};
use super::*;

#[test]
fn only_a_positive_literal_mismatch_prevents_offering_a_probed_prefix() {
    let graph = FiniteGraph {
        labels: 2,
        functions: Vec::new(),
        seed: FiniteSeed {
            function: FunctionId(0),
            operands: Vec::new(),
            stack: Vec::new(),
        },
        transfers: Vec::new(),
    };
    let mut solver = Saturation::new(2, FiniteIndex::new(&graph, Vec::new()));
    let source = solver.new_state();
    let target = solver.new_state();
    let a = LabelId(0);
    let b = LabelId(1);
    let prefix = Some(solver.prefixes.append(None, Symbol::Cell(b)));
    let tests = [
        (1, true, MatchCell::Exact(a)),
        (1, true, MatchCell::Exact(b)),
        (1, false, MatchCell::Exact(a)),
        (1, false, MatchCell::Exact(b)),
        (1, true, MatchCell::Any),
        (2, true, MatchCell::Exact(a)),
    ]
    .map(|(offset, positive, cell)| SignedPrefix {
        offset,
        cells: vec![cell],
        exact: false,
        positive,
    });
    let offers = [a, b].map(|label| {
        let first_rule = solver.plans.len();
        for test in &tests {
            let rule = solver.plans.len();
            solver.plans.push(Plan {
                tests: std::slice::from_ref(test),
                width: 3,
                retain: 0,
                prefix: Vec::new(),
                target: PlannedTarget {
                    function: FunctionId(0),
                    operands: Vec::new(),
                },
                observation: ObservationPlan {
                    source: ControlId(0),
                    transfer: TransferIndex(0),
                },
            });
            solver.advance(
                Probe {
                    rule,
                    prefix,
                    state: source,
                },
                Edge {
                    from: source,
                    symbol: Symbol::Cell(label),
                    to: target,
                },
            );
        }
        (first_rule..solver.plans.len())
            .map(|rule| {
                solver
                    .probes
                    .iter()
                    .any(|probe| probe.rule == rule && probe.state == target)
            })
            .collect::<Vec<_>>()
    });
    assert_eq!(
        offers,
        [
            vec![true, false, true, true, true, true],
            vec![false, true, true, true, true, true],
        ],
    );
}
