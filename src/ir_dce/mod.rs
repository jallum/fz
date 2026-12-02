//! Function-local use classification for native codegen.

use crate::fz_ir::{FnIr, Term, Var};

/// A set of one function's vars. A function's vars are numbered from zero by
/// one supply, so the set is a vector indexed by var id.
#[derive(Default, Clone, Debug)]
pub struct VarMarks(Vec<bool>);

impl VarMarks {
    /// Adds `v`; true when it was not already present.
    pub fn insert(&mut self, v: Var) -> bool {
        let at = v.0 as usize;
        if at >= self.0.len() {
            self.0.resize(at + 1, false);
        }
        !std::mem::replace(&mut self.0[at], true)
    }

    pub fn contains(&self, v: Var) -> bool {
        self.0.get(v.0 as usize).copied().unwrap_or(false)
    }

    pub fn iter(&self) -> impl Iterator<Item = Var> + '_ {
        self.0
            .iter()
            .enumerate()
            .filter(|(_, marked)| **marked)
            .map(|(at, _)| Var(at as u32))
    }
}

/// How one function reads each of its vars.
#[derive(Default)]
pub struct VarUses {
    /// Every var referenced by a prim operand or a terminator operand.
    pub used: VarMarks,
    /// Vars whose only readers are branches: a `Term::If` condition, or an
    /// argument a `Term::Goto` hands to a block parameter that is itself such
    /// a var. Only a block with exactly one predecessor, other than the entry,
    /// passes its parameters on: the entry is reached from outside the
    /// function (calls, frames, continuations), so its parameters carry real
    /// values. A boolean prim whose dest is here never builds a tagged form.
    pub branch_only: VarMarks,
    /// Vars something reads: a prim operand, an operand of any terminator but
    /// a `Goto`, or a `Goto` argument whose block parameter is itself read. A
    /// value that only travels to parameters nothing reads is not live,
    /// although it is `used`, because it appears as an argument.
    pub live: VarMarks,
}

impl VarUses {
    pub fn of(f: &FnIr) -> VarUses {
        let operands = Operands::of(f);
        let flow = Flow::of(f);
        let branch_only = flow.branch_only(&operands);
        let live = flow
            .reach_back(operands.reads.iter().chain(operands.if_conds.iter()), |_| true)
            .vars;
        VarUses {
            used: operands.used(),
            branch_only,
            live,
        }
    }
}

/// Every var referenced by a prim operand or a terminator operand: the one
/// `VarUses` fact that needs no flow between blocks.
pub fn used_vars(f: &FnIr) -> VarMarks {
    Operands::of(f).used()
}

/// One function's operands, by the kind of reader.
struct Operands {
    /// Prim operands, and operands of every terminator but `If` and `Goto`.
    reads: VarMarks,
    /// `If` conditions.
    if_conds: VarMarks,
    /// `If` conditions and `Goto` arguments.
    branch_reads: VarMarks,
}

impl Operands {
    fn of(f: &FnIr) -> Operands {
        let mut reads = VarMarks::default();
        let mut if_conds = VarMarks::default();
        let mut branch_reads = VarMarks::default();
        for block in &f.blocks {
            for stmt in &block.stmts {
                stmt.prim().for_each_used_var(&mut |v| {
                    reads.insert(v);
                });
            }
            match &block.terminator {
                Term::If { cond, .. } => {
                    if_conds.insert(*cond);
                    branch_reads.insert(*cond);
                }
                Term::Goto(_, args) => {
                    for arg in args {
                        branch_reads.insert(*arg);
                    }
                }
                t => collect_term_vars(t, &mut reads),
            }
        }
        Operands {
            reads,
            if_conds,
            branch_reads,
        }
    }

    fn used(&self) -> VarMarks {
        let mut used = self.reads.clone();
        for v in self.branch_reads.iter() {
            used.insert(v);
        }
        used
    }
}

/// The edges a `Term::Goto` makes from an argument to the block parameter it
/// fills, indexed by the receiving block so a parameter finds its arguments
/// without a table keyed by var.
pub(crate) struct Flow<'f> {
    f: &'f FnIr,
    /// Per block, the blocks whose `Goto` targets it.
    gotos_into: Vec<Vec<usize>>,
    /// Per block, how many terminators branch to it.
    predecessors: Vec<usize>,
    /// Per var, the block and position of the parameter it is.
    param_at: Vec<Option<(usize, usize)>>,
}

impl<'f> Flow<'f> {
    pub(crate) fn of(f: &'f FnIr) -> Flow<'f> {
        let mut gotos_into = vec![Vec::new(); f.blocks.len()];
        let mut predecessors = vec![0; f.blocks.len()];
        let mut param_at = Vec::new();
        for (at, block) in f.blocks.iter().enumerate() {
            for (position, param) in block.params.iter().enumerate() {
                let slot = param.0 as usize;
                if slot >= param_at.len() {
                    param_at.resize(slot + 1, None);
                }
                param_at[slot] = Some((at, position));
            }
            match &block.terminator {
                Term::If { then_b, else_b, .. } | Term::IfProperty { then_b, else_b, .. } => {
                    predecessors[then_b.0 as usize] += 1;
                    predecessors[else_b.0 as usize] += 1;
                }
                Term::Goto(target, _) => {
                    predecessors[target.0 as usize] += 1;
                    gotos_into[target.0 as usize].push(at);
                }
                Term::Try { body, .. } => predecessors[body.0 as usize] += 1,
                _ => {}
            }
        }
        Flow {
            f,
            gotos_into,
            predecessors,
            param_at,
        }
    }

    /// False for a parameter of the entry or of a block with more than one
    /// predecessor; true for every other var.
    fn passes_on(&self, v: Var) -> bool {
        match self.param_at.get(v.0 as usize).copied().flatten() {
            Some((block, _)) => self.f.blocks[block].id != self.f.entry && self.predecessors[block] == 1,
            None => true,
        }
    }

    /// The vars only branches read: walk back from the `If` conditions
    /// through vars no prim or other terminator reads and that are not a
    /// parameter of the entry or of a join, then drop each one handed to a
    /// parameter outside that walk, and every var handed on to one dropped.
    fn branch_only(&self, operands: &Operands) -> VarMarks {
        let only_branches =
            |v: Var| operands.branch_reads.contains(v) && !operands.reads.contains(v) && self.passes_on(v);
        let toward_branch = self
            .reach_back(operands.if_conds.iter().filter(|v| only_branches(*v)), only_branches)
            .vars;
        let mut handed_to_a_value = Vec::new();
        for block in &self.f.blocks {
            if let Term::Goto(target, args) = &block.terminator {
                let params = &self.f.block(*target).params;
                handed_to_a_value.extend(
                    args.iter()
                        .zip(params)
                        .filter(|(arg, param)| toward_branch.contains(**arg) && !toward_branch.contains(**param))
                        .map(|(arg, _)| *arg),
                );
            }
        }
        let read_as_value = self.reach_back(handed_to_a_value, |v| toward_branch.contains(v)).vars;
        let mut branch_only = VarMarks::default();
        for v in toward_branch.iter().filter(|v| !read_as_value.contains(*v)) {
            branch_only.insert(v);
        }
        branch_only
    }

    /// The arguments every `Goto` into `param`'s block hands to `param`.
    fn args_into(&self, param: Var) -> impl Iterator<Item = Var> + '_ {
        let home = self.param_at.get(param.0 as usize).copied().flatten();
        home.into_iter().flat_map(move |(block, position)| {
            self.gotos_into[block]
                .iter()
                .filter_map(move |from| match &self.f.blocks[*from].terminator {
                    Term::Goto(_, args) => args.get(position).copied(),
                    _ => None,
                })
        })
    }

    /// The seeds, and every argument a reached parameter is handed that
    /// `within` admits, followed back to where it was made.
    pub(crate) fn reach_back(&self, seeds: impl IntoIterator<Item = Var>, within: impl Fn(Var) -> bool) -> Reached {
        let mut vars = VarMarks::default();
        let mut pending: Vec<Var> = seeds.into_iter().filter(|v| vars.insert(*v)).collect();
        #[cfg(test)]
        let mut edges_followed = 0;
        while let Some(param) = pending.pop() {
            for arg in self.args_into(param) {
                #[cfg(test)]
                {
                    edges_followed += 1;
                }
                if within(arg) && vars.insert(arg) {
                    pending.push(arg);
                }
            }
        }
        Reached {
            vars,
            #[cfg(test)]
            edges_followed,
        }
    }
}

pub(crate) struct Reached {
    pub(crate) vars: VarMarks,
    /// Edges followed. Each var is expanded once, so this never exceeds the
    /// edge count, however long a chain of forwards runs.
    #[cfg(test)]
    pub(crate) edges_followed: usize,
}

fn collect_term_vars(t: &Term, used: &mut VarMarks) {
    match t {
        Term::Goto(_, args) => {
            for v in args {
                used.insert(*v);
            }
        }
        Term::If { cond, .. } => {
            used.insert(*cond);
        }
        Term::IfProperty { subject, .. } => {
            used.insert(*subject);
        }
        Term::Call {
            ident: _,
            args,
            continuation,
            ..
        } => {
            for v in args {
                used.insert(*v);
            }
            for v in &continuation.captured {
                used.insert(*v);
            }
        }
        Term::TailCall { args, .. } => {
            for v in args {
                used.insert(*v);
            }
        }
        Term::CallClosure {
            ident: _,
            closure,
            args,
            continuation,
            ..
        } => {
            used.insert(*closure);
            for v in args {
                used.insert(*v);
            }
            for v in &continuation.captured {
                used.insert(*v);
            }
        }
        Term::TailCallClosure { closure, args, .. } => {
            used.insert(*closure);
            for v in args {
                used.insert(*v);
            }
        }
        Term::Try { captures, .. } => {
            for v in captures {
                used.insert(*v);
            }
        }
        Term::Return(a) => {
            used.insert(*a);
        }
        Term::Raise { value, reason } => {
            used.insert(*value);
            if let Some(reason) = reason {
                used.insert(*reason);
            }
        }
        Term::Reraise { kind, value, reason } => {
            used.insert(*kind);
            used.insert(*value);
            used.insert(*reason);
        }
        Term::RaiseUndefined {
            receiver,
            function,
            modules_without,
            arity: _,
        } => {
            for v in [*receiver, *function, *modules_without] {
                used.insert(v);
            }
        }
        Term::Unreachable => {}
        Term::ReturnLanes(lanes) => {
            for v in lanes {
                used.insert(*v);
            }
        }
        Term::ReceiveAnswer { values, .. } => {
            for v in values {
                used.insert(*v);
            }
        }
        // fz-yxs — Vars referenced by ReceiveMatched: pinned and captures
        // are live (passed to matcher / clause-body fns), as is the
        // computed timeout Var if there's an after clause.
        Term::ReceiveMatched {
            pinned,
            captures,
            after,
            ..
        } => {
            for v in pinned {
                used.insert(*v);
            }
            for v in captures {
                used.insert(*v);
            }
            if let Some(a) = after {
                used.insert(a.timeout);
            }
        }
    }
}

#[cfg(test)]
#[path = "ir_dce_test.rs"]
mod ir_dce_test;
