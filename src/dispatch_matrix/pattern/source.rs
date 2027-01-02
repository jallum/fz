use std::collections::BTreeSet;

use crate::ast::{Expr, Pattern, Spanned, Var};
use crate::fast_hash::HashSet;
use crate::source::Span;
use std::hash::Hash;

use super::{PatternDispatchPlan, PatternPinnedInput, PatternSubjectRef, PinnedKind};

/// Opaque handle into the caller's body table. Source-pattern dispatch never
/// lowers bodies; it routes graph outcomes to caller-owned body lowering by id.
pub(crate) type PatternBodyId = u32;

#[derive(Debug, Clone)]
pub(crate) struct PatternRow<TypeHandle> {
    /// Column patterns. `patterns.len()` must equal `SourcePatternRows::input_count`.
    pub(crate) patterns: Vec<Spanned<Pattern>>,
    /// `@spec` annotation tests evaluated at leaf-resolution time, before the guard.
    pub(crate) preconditions: Vec<(PatternSubjectRef, TypeHandle)>,
    pub(crate) guard: Option<Spanned<Expr>>,
    pub(crate) target: RowTarget,
}

impl<TypeHandle> PatternRow<TypeHandle> {
    /// The body this row selects, or `None` when it leads to the miss.
    pub(crate) fn body(&self) -> Option<PatternBodyId> {
        match self.target {
            RowTarget::Body(body) => Some(body),
            RowTarget::Miss => None,
        }
    }

    /// Whether the row matches whatever it is given: it has no guard and asks
    /// nothing of its inputs.
    pub(crate) fn always_matches(&self) -> bool {
        let mut bound = HashSet::default();
        self.guard.is_none()
            && self
                .patterns
                .iter()
                .all(|pattern| asks_nothing(&pattern.node, &mut bound))
    }
}

/// Whether `pattern` matches every value. A name `bound` already holds asks
/// that the two values be equal.
fn asks_nothing<'a>(pattern: &'a Pattern, bound: &mut HashSet<&'a Var>) -> bool {
    match pattern {
        Pattern::Wildcard => true,
        Pattern::Var(var) => bound.insert(var),
        Pattern::Both(left, right) => asks_nothing(&left.node, bound) && asks_nothing(&right.node, bound),
        _ => false,
    }
}

/// Where a row that matches leads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RowTarget {
    /// A body of the caller's. Body rows carry strictly increasing ids.
    Body(PatternBodyId),
    /// The plan's miss: the decision ends with no outcome, as when no row
    /// matches, so the construct takes its miss or the plan raises its last
    /// resort. `cond` reads `nil -> miss; false -> miss; _ -> body`.
    Miss,
}

#[derive(Debug, Clone)]
pub(crate) struct SourcePatternRows<TypeHandle> {
    pub(crate) input_count: usize,
    pub(crate) rows: Vec<PatternRow<TypeHandle>>,
    /// The bindings that existed before these patterns began. A pin resolves
    /// against this snapshot and nothing else.
    pub(crate) prematch: Prematch,
    /// What the plan raises when no row claims the subject; see
    /// [`PatternDispatchPlan::last_resort`](super::PatternDispatchPlan::last_resort).
    pub(crate) last_resort: Option<super::LastResort>,
}

impl<TypeHandle> SourcePatternRows<TypeHandle> {
    /// Rows matched inside a live scope: `case`, `with`, `receive`, `cond`, and
    /// the rows built to ask a question about patterns. The bindings that came
    /// before are held by that scope rather than by any input, so each pin is
    /// carried to the lowerer, which resolves it by name.
    pub(crate) fn lexical(input_count: usize, rows: Vec<PatternRow<TypeHandle>>) -> Self {
        Self {
            input_count,
            rows,
            prematch: Prematch::Lexical,
            last_resort: None,
        }
    }

    /// Rows matched on entry to a function, where the bindings that came before
    /// arrive as `inputs`: a lambda's captures, each named and paired with the
    /// input that delivers it. A `def` closes over nothing and passes an empty
    /// list. Those inputs are the whole of the outside here, so a name they do
    /// not carry was never bound, and the pin reaching for it is refused.
    pub(crate) fn entry(input_count: usize, rows: Vec<PatternRow<TypeHandle>>, inputs: Vec<(Var, u32)>) -> Self {
        Self {
            input_count,
            rows,
            prematch: Prematch::Inputs(inputs),
            last_resort: None,
        }
    }

    /// These rows as the rows of a decision that raises `last_resort` when
    /// none of them claims the subject.
    pub(crate) fn raising(self, last_resort: super::LastResort) -> Self {
        Self {
            last_resort: Some(last_resort),
            ..self
        }
    }
}

/// The bindings that existed before a pattern began, in the form the rows' site
/// can offer them.
#[derive(Debug, Clone)]
pub(crate) enum Prematch {
    /// An enclosing scope holds them and resolves each pin by name.
    Lexical,
    /// These inputs deliver them, and they are all there is.
    Inputs(Vec<(Var, u32)>),
}

impl Prematch {
    pub(crate) fn input_for(&self, name: &Var) -> Option<u32> {
        match self {
            Prematch::Lexical => None,
            Prematch::Inputs(inputs) => inputs
                .iter()
                .find_map(|(bound, input)| (bound == name).then_some(*input)),
        }
    }

    /// The pins this snapshot cannot account for. `Lexical` accounts for all of
    /// them by deferring to the enclosing scope, so only an entry's inputs can
    /// come up short.
    pub(crate) fn undefined_pins(&self, pinned: &[PatternPinnedInput]) -> Vec<PatternPinnedInput> {
        match self {
            Prematch::Lexical => Vec::new(),
            Prematch::Inputs(_) => pinned.iter().filter(|pin| pin.input.is_none()).cloned().collect(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SourcePatternError {
    UnresolvedStruct(crate::ast::ModuleTarget),
    /// A resolver with no type calculator met a pattern that tests a type:
    /// `Pattern::AnyAtom`, or a bitstring pattern that is one whole rest.
    UnresolvedType,
    UnsupportedGuardExpr,
    UnsupportedMapKey,
    UnknownSubject(PatternSubjectRef),
    UnknownPinned(String),
    UnknownGuardVar(String),
    /// Names these patterns reached for that were never bound. Every one is
    /// reported, the way Elixir reports every undefined variable in a head.
    UndefinedPins(Vec<PatternPinnedInput>),
    GuardCallCycle(String, usize),
    /// An extern a guard calls whose parameters or return are not a number, a
    /// reference word, a stored word and kind or a boolean, the classes both
    /// run-time guard evaluators carry, or whose checked return is a stored
    /// word and kind.
    GuardExternClass {
        symbol: String,
        why: String,
    },
    DispatchMatrix(String),
    RowPatternArity {
        expected: usize,
        actual: usize,
        target: RowTarget,
    },
    NonMonotonicBodyId {
        previous: PatternBodyId,
        current: PatternBodyId,
    },
}

/// The names these rows reach for but do not bind: a `^name` pattern, or a
/// guard variable no pattern in the same row binds. Each is resolved against
/// the rows' prematch here, where the whole row set is in view.
pub(crate) fn collect_pinned_names<'a, TypeHandle: 'a>(
    prematch: &Prematch,
    rows: impl Iterator<Item = &'a PatternRow<TypeHandle>>,
) -> Vec<PatternPinnedInput> {
    let mut out = Vec::new();
    for row in rows {
        let mut bound = BTreeSet::new();
        for pattern in &row.patterns {
            collect_pinned_names_in_pattern(pattern, &mut out);
            collect_bound_names_in_pattern(&pattern.node, &mut bound);
        }
        if let Some(guard) = &row.guard {
            collect_guard_capture_names(guard, &bound, &mut out);
        }
    }
    for pin in &mut out {
        pin.input = prematch.input_for(&pin.name);
    }
    out
}

fn record_pinned_name(name: &Var, span: Span, kind: PinnedKind, out: &mut Vec<PatternPinnedInput>) {
    if !out.iter().any(|pin| pin.name == *name) {
        out.push(PatternPinnedInput {
            name: name.clone(),
            input: None,
            span,
            kind,
        });
    }
}

pub(crate) fn collect_bound_names_in_pattern(pattern: &Pattern, out: &mut BTreeSet<Var>) {
    match pattern {
        Pattern::Var(name) => {
            out.insert(name.clone());
        }
        Pattern::Both(left, right) => {
            collect_bound_names_in_pattern(&left.node, out);
            collect_bound_names_in_pattern(&right.node, out);
        }
        Pattern::Tuple(elems) | Pattern::List(elems, _) => {
            for elem in elems {
                collect_bound_names_in_pattern(&elem.node, out);
            }
            if let Pattern::List(_, Some(tail)) = pattern {
                collect_bound_names_in_pattern(&tail.node, out);
            }
        }
        Pattern::Map(entries) => {
            for (key, val) in entries {
                collect_bound_names_in_pattern(&key.node, out);
                collect_bound_names_in_pattern(&val.node, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, val) in fields {
                collect_bound_names_in_pattern(&val.node, out);
            }
        }
        Pattern::Bitstring(fields) => {
            for field in fields {
                collect_bound_names_in_pattern(&field.value.node, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Pinned(_)
        | Pattern::Int(_)
        | Pattern::Float(_)
        | Pattern::Binary(_)
        | Pattern::Atom(_)
        | Pattern::Bool(_)
        | Pattern::AnyAtom
        | Pattern::Nil => {}
    }
}

pub(crate) fn collect_guard_capture_names(
    expr: &Spanned<Expr>,
    bound: &BTreeSet<Var>,
    out: &mut Vec<PatternPinnedInput>,
) {
    match &expr.node {
        Expr::Var(name) if !bound.contains(name) => record_pinned_name(name, expr.span, PinnedKind::Variable, out),
        Expr::BinOp(_, a, b) => {
            collect_guard_capture_names(a, bound, out);
            collect_guard_capture_names(b, bound, out);
        }
        Expr::UnOp(_, a) | Expr::Ascribe(a, _) => collect_guard_capture_names(a, bound, out),
        Expr::Call(target, args) => {
            // A target the callee authority recognises names a callable, not a
            // captured value; anything else is an expression to walk.
            if crate::ast::CallableName::for_call(&target.node, args.len()).is_none() {
                collect_guard_capture_names(target, bound, out);
            }
            for arg in args {
                collect_guard_capture_names(arg, bound, out);
            }
        }
        aggregate => {
            for part in aggregate.aggregate_parts().unwrap_or_default() {
                collect_guard_capture_names(part, bound, out);
            }
        }
    }
}

fn collect_pinned_names_in_pattern(pattern: &Spanned<Pattern>, out: &mut Vec<PatternPinnedInput>) {
    match &pattern.node {
        Pattern::Pinned(name) => record_pinned_name(name, pattern.span, PinnedKind::Pin, out),
        Pattern::Tuple(elems) | Pattern::List(elems, _) => {
            for elem in elems {
                collect_pinned_names_in_pattern(elem, out);
            }
            if let Pattern::List(_, Some(tail)) = &pattern.node {
                collect_pinned_names_in_pattern(tail, out);
            }
        }
        Pattern::Map(entries) => {
            for (key, val) in entries {
                collect_pinned_names_in_pattern(key, out);
                collect_pinned_names_in_pattern(val, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, val) in fields {
                collect_pinned_names_in_pattern(val, out);
            }
        }
        Pattern::Both(left, right) => {
            collect_pinned_names_in_pattern(left, out);
            collect_pinned_names_in_pattern(right, out);
        }
        Pattern::Bitstring(fields) => {
            for field in fields {
                collect_pinned_names_in_pattern(&field.value, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Var(_)
        | Pattern::Int(_)
        | Pattern::Float(_)
        | Pattern::Binary(_)
        | Pattern::Atom(_)
        | Pattern::Bool(_)
        | Pattern::AnyAtom
        | Pattern::Nil => {}
    }
}

pub(crate) fn direct_bitfield_bindings(pattern: &Pattern) -> Vec<Var> {
    match pattern {
        Pattern::Var(name) => vec![name.clone()],
        Pattern::Both(left, right) => {
            let mut out = direct_bitfield_bindings(&left.node);
            out.extend(direct_bitfield_bindings(&right.node));
            out
        }
        _ => Vec::new(),
    }
}

/// A row whose body the compiled plan proves no path reaches, paired with
/// the earliest earlier row whose coverage already matches everything that
/// row could see. Both are positions in the rows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RedundantRow {
    pub(crate) row: usize,
    pub(crate) covered_by: usize,
}

/// Rows whose bodies `plan` proves no path reaches because earlier rows
/// already match everything they could see, each paired with the row that
/// completes that coverage. A row that can never match even alone is not
/// redundant: no earlier row covers it. A row that leads to the miss has no
/// body to lose, so it is never reported, though it may be the row that
/// covers a later one. `plan` is the caller's own
/// compiled dispatch plan for `patterns` — real guards, real annotation
/// preconditions, nothing normalized away — so a guarded row is never
/// mistaken for redundant, and an annotation that actually partitions the
/// input is never mistaken for overlap.
pub(crate) fn find_redundant_rows_with_resolver<TypeHandle: Clone + Eq + Hash>(
    patterns: &SourcePatternRows<TypeHandle>,
    plan: &PatternDispatchPlan<TypeHandle>,
    resolver: &mut impl super::PatternResolver<TypeHandle>,
) -> Vec<RedundantRow> {
    let reached = resolver.reachable_bodies(plan);
    patterns
        .rows
        .iter()
        .enumerate()
        .filter_map(|(row, pattern)| Some((row, pattern.body()?)))
        .filter(|(_, body)| !reached.contains(body))
        .filter_map(|(row, body)| {
            earliest_row_that_already_matches(patterns, row, body, resolver)
                .map(|covered_by| RedundantRow { row, covered_by })
        })
        .collect()
}

/// The earliest row before `row` whose coverage, added to whatever precedes
/// it, already matches everything `row` could reach. Coverage only grows as
/// earlier rows are added — each one can only intercept values, never
/// release them back — so the prefixes that leave `body` reachable come before
/// those that do not, and the first of the rest names the row that completes
/// its coverage. None when no prefix does: the row can never match on its own.
fn earliest_row_that_already_matches<TypeHandle: Clone + Eq + Hash>(
    patterns: &SourcePatternRows<TypeHandle>,
    row: usize,
    body: PatternBodyId,
    resolver: &mut impl super::PatternResolver<TypeHandle>,
) -> Option<usize> {
    let prefix_ends = (0..row).collect::<Vec<_>>();
    let completes_coverage = prefix_ends.partition_point(|&prefix_end| {
        let candidate = patterns.rows[..=prefix_end].iter().chain([&patterns.rows[row]]);
        let plan =
            super::pattern_dispatch_from_rows(patterns.input_count, &patterns.prematch, None, candidate, resolver)
                .expect("a prefix of already-compiled rows must still compile");
        resolver.reachable_bodies(&plan).contains(&body)
    });
    prefix_ends.get(completes_coverage).copied()
}

#[cfg(test)]
#[path = "source_test.rs"]
mod source_test;
