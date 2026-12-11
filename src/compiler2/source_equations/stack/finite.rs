use crate::fast_hash::IndexSet;

use super::{
    ArgumentSlot, CellIndex, ControlId, EquationId, Error, LabelId, ObservationPlan, Plan, PlannedTarget, Saturation,
    SeedIndex, SignedPrefix, StackLanguages, TransferIndex, WriteCell, checked_cell, checked_label, test_width,
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FunctionId(pub usize);

#[derive(Clone, Debug)]
pub struct Function {
    /// Increasing original argument indices included in finite control.
    pub live: Vec<ArgumentSlot>,
}

#[derive(Clone, Copy, Debug)]
pub enum Term {
    Label(LabelId),
    Argument(ArgumentSlot),
    Cell(CellIndex),
}

#[derive(Clone, Debug)]
pub struct OperandFilter {
    pub argument: ArgumentSlot,
    /// Labels for which this extracted branch is possible. A caller must
    /// resolve any type/domain predicate to its finite label partition.
    pub permitted: Vec<LabelId>,
}

#[derive(Clone, Debug)]
pub struct Transfer {
    pub from: FunctionId,
    pub to: FunctionId,
    pub operands: Vec<OperandFilter>,
    pub stack: Vec<SignedPrefix>,
    /// One term per live destination argument, in that function's order.
    pub destination: Vec<Term>,
    pub prefix: Vec<Term>,
    pub retain: usize,
}

#[derive(Clone, Debug)]
pub struct FiniteSeed {
    pub function: FunctionId,
    pub operands: Vec<LabelId>,
    pub stack: Vec<LabelId>,
}

#[derive(Clone, Debug)]
pub struct FiniteGraph {
    pub labels: usize,
    pub functions: Vec<Function>,
    pub seeds: Vec<FiniteSeed>,
    pub transfers: Vec<Transfer>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct FiniteControl {
    /// Seed declaration index. Two external seeds never share a control.
    pub seed: SeedIndex,
    pub function: FunctionId,
    pub operands: Vec<LabelId>,
}

#[derive(Debug)]
pub struct FiniteLanguages {
    pub controls: Vec<FiniteControl>,
    pub stacks: StackLanguages,
    pub reached: Vec<ReachedTransfer>,
    pub publications: Vec<PublishedStack>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReachedTransfer {
    pub source: ControlId,
    pub transfer: TransferIndex,
    pub target: ControlId,
    pub heads: Vec<LabelId>,
    /// True when the probe saw the end of the stack. A false flag only
    /// records that the probe stopped at its requested width.
    pub ended: bool,
}

/// The post-transfer language at one publishing control edge. Its root
/// shares the minimized stack equation graph with the activation languages.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublishedStack {
    pub source: ControlId,
    pub transfer: TransferIndex,
    pub target: ControlId,
    pub root: EquationId,
}

impl FiniteGraph {
    fn function(&self, id: FunctionId) -> Result<&Function, Error> {
        self.functions.get(id.0).ok_or(Error::UnknownFunction(id))
    }

    fn check_count(&self, id: FunctionId, actual: usize) -> Result<(), Error> {
        let expected = self.function(id)?.live.len();
        if expected != actual {
            return Err(Error::OperandCount {
                function: id,
                expected,
                actual,
            });
        }
        Ok(())
    }

    fn widths(&self) -> Result<Vec<usize>, Error> {
        for (index, fun) in self.functions.iter().enumerate() {
            if !fun.live.is_sorted_by(|left, right| left < right) {
                return Err(Error::UnsortedOperands(FunctionId(index)));
            }
        }
        for seed in &self.seeds {
            self.check_count(seed.function, seed.operands.len())?;
            for &label in seed.operands.iter().chain(&seed.stack) {
                checked_label(self.labels, label)?;
            }
        }
        self.transfers
            .iter()
            .map(|transfer| {
                let inputs = &self.function(transfer.from)?.live;
                let check_argument = |argument: ArgumentSlot| {
                    inputs
                        .binary_search(&argument)
                        .map(|_| ())
                        .map_err(|_| Error::UnknownOperand {
                            function: transfer.from,
                            argument,
                        })
                };
                self.check_count(transfer.to, transfer.destination.len())?;
                for filter in &transfer.operands {
                    check_argument(filter.argument)?;
                    for &label in &filter.permitted {
                        checked_label(self.labels, label)?;
                    }
                }
                let mut width = test_width(self.labels, &transfer.stack, transfer.retain)?;
                for &term in transfer.prefix.iter().chain(&transfer.destination) {
                    match term {
                        Term::Argument(argument) => check_argument(argument)?,
                        Term::Cell(index) => width = width.max(checked_cell(index)?),
                        Term::Label(label) => checked_label(self.labels, label)?,
                    }
                }
                Ok(width)
            })
            .collect()
    }

    /// Capture one record for each distinct matched prefix with an accepted
    /// suffix, even when its transfer only needed to inspect fewer cells.
    /// The extra width does not add a requirement that those cells exist.
    pub fn solve_with_observed_cells(&self, widths: &[usize]) -> Result<FiniteLanguages, Error> {
        self.solve_observing(Some(widths), &[], true)
    }

    /// Also preserve the post-transfer language for each source and target
    /// control at sites publishing to a selected destination function.
    pub fn solve_with_publications(&self, widths: &[usize], targets: &[FunctionId]) -> Result<FiniteLanguages, Error> {
        for &target in targets {
            self.function(target)?;
        }
        self.solve_observing(Some(widths), targets, false)
    }

    fn solve_observing(
        &self,
        observed: Option<&[usize]>,
        publication_targets: &[FunctionId],
        receiver_roots: bool,
    ) -> Result<FiniteLanguages, Error> {
        let mut widths = self.widths()?;
        if let Some(extra) = observed {
            if extra.len() != widths.len() {
                return Err(Error::ObservedWidths {
                    expected: widths.len(),
                    actual: extra.len(),
                });
            }
            for (width, extra) in widths.iter_mut().zip(extra) {
                *width = (*width).max(*extra);
            }
        }
        let finite = FiniteIndex::new(self, widths, observed.is_some());
        let mut saturation = Saturation::new(self.labels, finite);
        for (index, seed) in self.seeds.iter().enumerate() {
            let control = saturation.intern(FiniteControl {
                seed: SeedIndex(index),
                function: seed.function,
                operands: seed.operands.clone(),
            });
            saturation.seed(control, &seed.stack);
        }
        saturation.run();
        let live = saturation.productive();
        Ok(saturation.languages(live, publication_targets, receiver_roots))
    }
}

pub(super) struct FiniteIndex<'a> {
    graph: &'a FiniteGraph,
    transfers: Vec<Vec<(TransferIndex, &'a Transfer, usize)>>,
    observe: bool,
    pub(super) controls: IndexSet<FiniteControl>,
}

impl<'a> FiniteIndex<'a> {
    fn new(graph: &'a FiniteGraph, widths: Vec<usize>, observe: bool) -> Self {
        let mut transfers = vec![Vec::new(); graph.functions.len()];
        for (id, (transfer, width)) in graph.transfers.iter().zip(widths).enumerate() {
            transfers[transfer.from.0].push((TransferIndex(id), transfer, width));
        }
        Self {
            graph,
            transfers,
            observe,
            controls: IndexSet::default(),
        }
    }

    pub(super) fn plans(&self, id: ControlId) -> Vec<Plan<'a>> {
        let control = self.controls.get_index(id.0).unwrap();
        let current_live = &self.graph.functions[control.function.0].live;
        let argument = |slot| control.operands[current_live.binary_search(&slot).unwrap()];
        let resolve = |term| match term {
            Term::Label(label) => WriteCell::Label(label),
            Term::Argument(slot) => WriteCell::Label(argument(slot)),
            Term::Cell(index) => WriteCell::Cell(index),
        };
        self.transfers[control.function.0]
            .iter()
            .filter(|(_, transfer, _)| {
                transfer
                    .operands
                    .iter()
                    .all(|filter| filter.permitted.contains(&argument(filter.argument)))
            })
            .map(|(index, transfer, width)| Plan {
                tests: &transfer.stack,
                retain: transfer.retain,
                width: *width,
                prefix: transfer.prefix.iter().copied().map(resolve).collect(),
                observation: self.observe.then_some(ObservationPlan {
                    source: id,
                    transfer: *index,
                }),

                target: PlannedTarget {
                    seed: control.seed,
                    function: transfer.to,
                    operands: transfer.destination.iter().copied().map(resolve).collect(),
                },
            })
            .collect()
    }
}

#[cfg(test)]
#[path = "advance_test.rs"]
mod advance_test;
#[cfg(test)]
#[path = "finite_test.rs"]
mod finite_test;
