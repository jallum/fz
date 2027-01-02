//! The scoping rules of a function body, walked once: where each name is
//! bound, and which binding each reference reaches. Lowering asks of it which
//! names an expression reads from outside itself (what a nested block or lambda
//! captures), and what to warn about: a binding nothing reads, an underscored
//! name a match repeats, and an underscored name that is read.

use crate::ast::{
    BitSize, CatchClause, Expr, FnClause, LambdaClause, MatchClause, Pattern, PatternBitSize, RescueClause, Spanned,
    Var, WithBinding,
};
use crate::diag::{Diagnostic, codes};
use crate::fast_hash::{HashMap, HashSet};
use crate::source::Span;

type BindingId = usize;

/// One place a name is bound.
struct Binding {
    var: Var,
    span: Span,
    /// The name was already bound where this binding was made.
    shadows: bool,
    used: bool,
}

#[derive(Default)]
pub(super) struct ScopeWalk {
    scope: HashMap<Var, BindingId>,
    bindings: Vec<Binding>,
    /// Each later occurrence of an underscored name in one match.
    repeated_underscored: Vec<(Var, Span)>,
    /// Each read, at a place in the source, of a binding of an underscored
    /// name.
    underscored_reads: Vec<(Var, Span)>,
    /// Each read of a name no binding here gives.
    free: Vec<(Var, Span)>,
}

/// The names `expr` reads that it does not bind itself.
pub(super) fn free_names(expr: &Spanned<Expr>) -> HashSet<Var> {
    let mut walk = ScopeWalk::default();
    walk.expr(expr);
    walk.free_names()
}

/// What `expr` does to the names around it when it runs as a statement of a
/// block: the names it reads that it does not bind itself, and the names it
/// leaves bound for the statements after it, in the order of their last
/// bindings in the source.
pub(crate) struct BlockNames {
    pub(crate) free: HashSet<Var>,
    pub(crate) bound: Vec<Var>,
}

pub(crate) fn block_names(expr: &Spanned<Expr>) -> BlockNames {
    let mut walk = ScopeWalk::default();
    walk.expr(expr);
    let bound = walk
        .bindings
        .iter()
        .enumerate()
        .filter(|(id, binding)| walk.scope.get(&binding.var) == Some(id))
        .map(|(_, binding)| binding.var.clone())
        .collect();
    BlockNames {
        free: walk.free_names(),
        bound,
    }
}

/// The names a lambda's clauses read from the scope around the lambda.
pub(super) fn lambda_free_names(clauses: &[LambdaClause]) -> HashSet<Var> {
    let mut walk = ScopeWalk::default();
    walk.lambda_clauses(clauses);
    walk.free_names()
}

/// The names a `receive` reads from the scope around it: its clauses and its
/// `after`.
pub(super) fn receive_free_names(
    clauses: &[MatchClause],
    after: Option<(&Spanned<Expr>, &Spanned<Expr>)>,
) -> HashSet<Var> {
    let mut walk = ScopeWalk::default();
    walk.match_clauses(clauses);
    if let Some((timeout, body)) = after {
        walk.expr(timeout);
        walk.expr(body);
    }
    walk.free_names()
}

/// The names a `try`'s `rescue` and `catch` clauses read from the scope
/// around them.
pub(super) fn handler_free_names(rescue: &[RescueClause], catch: &[CatchClause]) -> HashSet<Var> {
    let mut walk = ScopeWalk::default();
    walk.rescue_clauses(rescue);
    walk.catch_clauses(catch);
    walk.free_names()
}

/// Elixir's warnings about the variables of a function's clauses, clause by
/// clause: every variable bound and never read, every underscored name a match
/// repeats, and every read of an underscored name. A name a macro wrote is not
/// warned about.
pub(super) fn variable_diagnostics(clauses: &[FnClause]) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for clause in clauses {
        let mut walk = ScopeWalk::default();
        walk.clause(&clause.params, clause.guard.as_ref(), &clause.body);
        diagnostics.extend(
            walk.bindings
                .iter()
                .filter(|binding| !binding.used && is_warned(&binding.var))
                .map(unused_variable_diagnostic),
        );
        diagnostics.extend(
            walk.repeated_underscored
                .iter()
                .map(|(var, span)| repeated_underscored_diagnostic(var, *span)),
        );
        diagnostics.extend(
            walk.underscored_reads
                .iter()
                .map(|(var, span)| underscored_read_diagnostic(var, *span)),
        );
    }
    diagnostics
}

fn repeated_underscored_diagnostic(var: &Var, span: Span) -> Diagnostic {
    let name = &var.name;
    Diagnostic::warning(
        codes::LOWER_REPEATED_UNDERSCORED_VARIABLE,
        format!(
            "the underscored variable \"{name}\" appears more than once in a match. This means the pattern will only \
             match if all \"{name}\" bind to the same value. If this is the intended behaviour, please remove the \
             leading underscore from the variable name, otherwise give the variables different names"
        ),
        span,
    )
}

fn underscored_read_diagnostic(var: &Var, span: Span) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_UNDERSCORED_VARIABLE_READ,
        format!(
            "the underscored variable \"{}\" is used after being set. A leading underscore indicates that the value of \
             the variable should be ignored. If this is intended please rename the variable to remove the underscore",
            var.name
        ),
        span,
    )
}

/// Whether the source, and not a macro, names a variable whose value is meant
/// to be ignored.
fn is_written_underscored(var: &Var) -> bool {
    var.context.is_user() && var.name.starts_with('_')
}

fn is_warned(var: &Var) -> bool {
    var.context.is_user() && !var.name.starts_with('_')
}

fn unused_variable_diagnostic(binding: &Binding) -> Diagnostic {
    let advice = if binding.shadows {
        "there is a variable with the same name in the context, use the pin operator (^) to match on it or prefix \
         this variable with underscore if it is not meant to be used"
    } else {
        "if the variable is not meant to be used, prefix it with an underscore"
    };
    Diagnostic::warning(
        codes::LOWER_UNUSED_VARIABLE,
        format!("variable \"{}\" is unused ({advice})", binding.var.name),
        binding.span,
    )
}

impl ScopeWalk {
    fn free_names(self) -> HashSet<Var> {
        self.free.into_iter().map(|(var, _)| var).collect()
    }

    fn reference(&mut self, var: &Var, span: Span) {
        match self.scope.get(var) {
            Some(&binding) => self.read(binding, span),
            None => self.free.push((var.clone(), span)),
        }
    }

    /// A name in a pattern's size: an earlier name of the same head, or else
    /// one from before it.
    fn reference_from_head(&mut self, var: &Var, before: &Var, span: Span, head: &HashMap<Var, BindingId>) {
        match head.get(var) {
            Some(&binding) => self.read(binding, span),
            None => self.reference(before, span),
        }
    }

    fn read(&mut self, binding: BindingId, span: Span) {
        let binding = &mut self.bindings[binding];
        binding.used = true;
        if is_written_underscored(&binding.var) && !span.is_dummy() {
            self.underscored_reads.push((binding.var.clone(), span));
        }
    }

    /// Walks `walk` in a scope of its own: nothing it binds is seen after it.
    fn branch(&mut self, walk: impl FnOnce(&mut Self)) {
        let saved = self.scope.clone();
        walk(self);
        self.scope = saved;
    }

    /// Binds the names of `patterns`, matched together as one head. A pin
    /// reads the scope before the head; a name written twice in the head is
    /// bound by its first occurrence and compared by the rest.
    fn bind_head<'p>(&mut self, patterns: impl IntoIterator<Item = &'p Spanned<Pattern>>) {
        let mut head = HashMap::default();
        for pattern in patterns {
            self.pattern(pattern, &mut head);
        }
        self.scope.extend(head);
    }

    fn bind(&mut self, var: &Var, span: Span, head: &mut HashMap<Var, BindingId>) {
        match head.get(var) {
            Some(&binding) => {
                self.bindings[binding].used = true;
                if is_written_underscored(var) {
                    self.repeated_underscored.push((var.clone(), span));
                }
            }
            None => {
                let binding = self.bindings.len();
                self.bindings.push(Binding {
                    var: var.clone(),
                    span,
                    shadows: self.scope.contains_key(var),
                    used: false,
                });
                head.insert(var.clone(), binding);
            }
        }
    }

    fn pattern(&mut self, pattern: &Spanned<Pattern>, head: &mut HashMap<Var, BindingId>) {
        match &pattern.node {
            Pattern::Var(var) => self.bind(var, pattern.span, head),
            Pattern::Pinned(var) => self.reference(var, pattern.span),
            Pattern::Tuple(items) => {
                for item in items {
                    self.pattern(item, head);
                }
            }
            Pattern::List(items, tail) => {
                for item in items.iter().chain(tail.as_deref()) {
                    self.pattern(item, head);
                }
            }
            Pattern::Both(left, right) => {
                self.pattern(left, head);
                self.pattern(right, head);
            }
            Pattern::Map(entries) => {
                for (key, value) in entries {
                    self.pattern(key, head);
                    self.pattern(value, head);
                }
            }
            Pattern::Struct { fields, .. } => {
                for (_, value) in fields {
                    self.pattern(value, head);
                }
            }
            Pattern::Bitstring(fields) => {
                for field in fields {
                    match &field.spec.size {
                        Some(PatternBitSize::Var(size)) => {
                            self.reference_from_head(&size.node, &size.node, size.span, head)
                        }
                        Some(PatternBitSize::Expr { expr, pins }) => {
                            let mut size = ScopeWalk::default();
                            size.expr(expr);
                            for (var, span) in &size.free {
                                self.reference_from_head(var, pins.get(var).unwrap_or(var), *span, head);
                            }
                        }
                        Some(PatternBitSize::Pinned(size)) => self.reference(&size.node, size.span),
                        // The segment's value is the pin this is the length of, and is
                        // where it is read.
                        Some(PatternBitSize::ByteSizeOf(_)) => {}
                        Some(PatternBitSize::Literal(_)) | None => {}
                    }
                    self.pattern(&field.value, head);
                }
            }
            Pattern::Wildcard
            | Pattern::Int(_)
            | Pattern::Float(_)
            | Pattern::Binary(_)
            | Pattern::Atom(_)
            | Pattern::Bool(_)
            | Pattern::AnyAtom
            | Pattern::Nil => {}
        }
    }

    fn clause<'p>(
        &mut self,
        params: impl IntoIterator<Item = &'p Spanned<Pattern>>,
        guard: Option<&Spanned<Expr>>,
        body: &Spanned<Expr>,
    ) {
        self.branch(|walk| {
            walk.bind_head(params);
            if let Some(guard) = guard {
                walk.expr(guard);
            }
            walk.expr(body);
        });
    }

    fn lambda_clauses(&mut self, clauses: &[LambdaClause]) {
        for clause in clauses {
            self.clause(&clause.params, clause.guard.as_ref(), &clause.body);
        }
    }

    fn match_clauses(&mut self, clauses: &[MatchClause]) {
        for clause in clauses {
            self.clause([&clause.pattern], clause.guard.as_ref(), &clause.body);
        }
    }

    fn rescue_clauses(&mut self, clauses: &[RescueClause]) {
        for clause in clauses {
            self.branch(|walk| {
                if let Some(binding) = &clause.binding {
                    let mut head = HashMap::default();
                    walk.bind(&binding.node, binding.span, &mut head);
                    walk.scope.extend(head);
                }
                walk.expr(&clause.body);
            });
        }
    }

    fn catch_clauses(&mut self, clauses: &[CatchClause]) {
        for clause in clauses {
            self.clause([&clause.kind, &clause.value], clause.guard.as_ref(), &clause.body);
        }
    }

    fn exprs<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Spanned<Expr>>) {
        for expr in exprs {
            self.expr(expr);
        }
    }

    fn expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Int(_)
            | Expr::Float(_)
            | Expr::Binary(_)
            | Expr::Atom(_)
            | Expr::Bool(_)
            | Expr::Nil
            | Expr::Alias(_)
            | Expr::FnRef { .. }
            | Expr::CaptureArg(_) => {}
            // A quote's own text names quoted data, not a reference to
            // anything in the enclosing scope. Its `unquote` splices are
            // ordinary code, already decoded.
            Expr::Quote(_, _, splices) => self.exprs(splices),
            Expr::Capture(body) => self.expr(body),
            Expr::Var(var) => self.reference(var, expr.span),
            Expr::List(items, tail) => self.exprs(items.iter().chain(tail.as_deref())),
            Expr::Tuple(items) => self.exprs(items),
            Expr::Bitstring(fields) => {
                for field in fields {
                    self.expr(&field.value);
                    match &field.spec.size {
                        Some(BitSize::Var(size)) => self.reference(&size.node, size.span),
                        Some(BitSize::Expr(expr)) => self.expr(expr),
                        Some(BitSize::Literal(_)) | None => {}
                    }
                }
            }
            Expr::Map(entries) => self.exprs(entries.iter().flat_map(|(key, value)| [key, value])),
            Expr::MapUpdate(base, entries, _) => {
                self.expr(base);
                self.exprs(entries.iter().flat_map(|(key, value)| [key, value]));
            }
            Expr::Struct { fields, .. } => self.exprs(fields.iter().map(|(_, value)| value)),
            Expr::Field(base, _) => self.expr(base),
            Expr::Index(base, key) => self.exprs([&**base, &**key]),
            Expr::Call(callee, args) => {
                if !matches!(callee.node, Expr::Var(_)) {
                    self.expr(callee);
                }
                self.exprs(args);
            }
            Expr::ClosureCall(callee, args) => {
                self.expr(callee);
                self.exprs(args);
            }
            Expr::BinOp(_, left, right) => self.exprs([&**left, &**right]),
            Expr::UnOp(_, expr) | Expr::Ascribe(expr, _) | Expr::Unquote(expr) => self.expr(expr),
            Expr::If(condition, then_expr, else_expr) => {
                self.expr(condition);
                self.branch(|walk| walk.expr(then_expr));
                if let Some(else_expr) = else_expr {
                    self.branch(|walk| walk.expr(else_expr));
                }
            }
            Expr::Case(subject, clauses) => {
                if let Some(subject) = subject {
                    self.expr(subject);
                }
                self.match_clauses(clauses);
            }
            Expr::Cond(arms) => {
                for (test, body) in arms {
                    self.branch(|walk| walk.expr(test));
                    self.branch(|walk| walk.expr(body));
                }
            }
            Expr::With(bindings, body, else_clauses) => {
                self.branch(|walk| {
                    for binding in bindings {
                        match binding {
                            WithBinding::Bare(expr) => walk.expr(expr),
                            WithBinding::Match { pattern, guard, expr } => {
                                walk.expr(expr);
                                walk.bind_head([pattern]);
                                if let Some(guard) = guard {
                                    walk.expr(guard);
                                }
                            }
                        }
                    }
                    walk.expr(body);
                });
                self.match_clauses(else_clauses);
            }
            Expr::Try {
                body,
                rescue,
                catch,
                else_clauses,
                after,
                form: _,
            } => {
                self.branch(|walk| walk.expr(body));
                self.rescue_clauses(rescue);
                self.catch_clauses(catch);
                self.match_clauses(else_clauses);
                if let Some(after) = after {
                    self.branch(|walk| walk.expr(after));
                }
            }
            Expr::Receive { clauses, after } => {
                self.match_clauses(clauses);
                if let Some(after) = after {
                    self.exprs([&after.timeout, &after.body]);
                }
            }
            Expr::Match(pattern, value) => {
                self.expr(value);
                self.bind_head([pattern]);
            }
            Expr::Block(exprs) => self.exprs(exprs),
            Expr::Lambda { clauses, .. } => self.lambda_clauses(clauses),
        }
    }
}
