//! Code that runs while a module is being defined.
//!
//! Elixir runs a module's body when it defines the module. fz reads a body as
//! forms, and runs an expression in it only where a form needs a value, such
//! as a `defstruct` field list that calls something. Such an expression
//! becomes the body of a private macro of the module that escapes its value,
//! as `Macro.escape(expr)` does. Running that macro is running the expression
//! in the module's namespace as the walk has it, and what comes back is the
//! quoted code that rebuilds its value, ready to stand where the expression
//! stood. A definition with an `unquote` in it runs the same way, as the
//! `quote` of the definition: the macro's value is the definition with each
//! `unquote` replaced by its value.

use fz_runtime::any_value::Stored;

use crate::ast::Var;
use crate::source::{SourceMap, Span};

use super::drive::JobEffects;
use super::jobs::{BlockNames, block_names};
use super::quoted_function::decode_standalone_expr;
use super::source::{QuotedSourceError, QuotedSourceMetadata, QuotedSourceRoot};

/// A value the walk has, or the waits it needs before it can have it.
pub(crate) enum Evaluated<T> {
    Value(T),
    Blocked(Box<JobEffects>),
}

/// The name of the macro that evaluates the `ordinal`-th definition-time
/// expression of a module. A name no source can write, so it shadows nothing.
pub(crate) fn evaluator_name(ordinal: usize) -> String {
    format!("{EVALUATOR_PREFIX}{ordinal}__")
}

/// Whether `name` is an evaluator's. An evaluator stands for an expression
/// the source wrote, so a diagnostic points at that expression and never
/// names the evaluator.
pub(crate) fn is_evaluator_name(name: &str) -> bool {
    name.starts_with(EVALUATOR_PREFIX)
}

/// The head of the call that builds an unquote fragment. A name no source can
/// write, so only an evaluator holds one.
pub(crate) const FRAGMENT_HEAD: &str = "unquote fragment";

const EVALUATOR_PREFIX: &str = "__definition_time_";

/// What the evaluator's macro makes of the source it holds.
#[derive(Clone, Copy)]
pub(crate) enum Evaluation<'a> {
    /// The quoted code that rebuilds the value of the expression, by the
    /// library function that escapes it, given as its module and name.
    Escape(&'a str, &'a str),
    /// The source itself, a definition, as quoted code, with each `unquote` in
    /// it replaced by its value. The rest stays as the source wrote it, so its
    /// variables are its own and not a macro's, as with Elixir's
    /// `Macro.escape(source, unquote: true)`.
    Fragment,
    /// `nil`, once the source has run: what the source evaluates to is not
    /// wanted, so it need not be code or anything a quote can hold.
    Run,
    /// The source is run for the variables it binds: the quoted list of the
    /// values it leaves them with, in order.
    Bind(&'a [Var]),
}

/// A variable the module body has bound, with the quoted code that rebuilds
/// its value, or that raises when no code can.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct BodyBinding {
    pub(crate) var: Var,
    pub(crate) value: QuotedSourceRoot,
}

/// The names `expr` reads and binds, as a statement of a module body.
pub(crate) fn names_of(expr: &QuotedSourceRoot, sources: &SourceMap) -> Result<BlockNames, QuotedSourceError> {
    let decoded = decode_standalone_expr(&expr.cursor(), None, sources)?;
    Ok(block_names(&decoded))
}

/// `defmacro <name>(), do: <what the evaluation makes>`, published as
/// private, and the call that runs it.
#[derive(Clone)]
pub(crate) struct Evaluator {
    pub(crate) definition: QuotedSourceRoot,
    pub(crate) invocation: QuotedSourceRoot,
}

pub(crate) fn evaluator(
    expr: &QuotedSourceRoot,
    evaluation: Evaluation,
    bindings: &[BodyBinding],
    name: &str,
    span: Span,
) -> Evaluator {
    let builder = expr.builder();
    let meta = QuotedSourceMetadata {
        span: Some(span),
        ..QuotedSourceMetadata::default()
    };
    let escape = |module: &str, function: &str, value: Stored| {
        let dot = builder.ast_node(
            builder.atom("."),
            &meta,
            builder.list(&[builder.atom(&format!("Elixir.{module}")), builder.atom(function)]),
        );
        builder.call_callee(dot, &meta, &[value])
    };
    let evaluated = match evaluation {
        Evaluation::Escape(module, function) => escape(module, function, expr.root()),
        Evaluation::Fragment => builder.call(FRAGMENT_HEAD, &meta, &[expr.root()]),
        Evaluation::Run => {
            let dropped = builder.call("=", &meta, &[builder.user_variable("_", &meta), expr.root()]);
            builder.call("__block__", &meta, &[dropped, builder.atom("nil")])
        }
        Evaluation::Bind(vars) => {
            // No source wrote these reads, so they stand at no place in it.
            let unwritten = QuotedSourceMetadata::default();
            let values: Vec<_> = vars.iter().map(|var| builder.variable(var, &unwritten)).collect();
            let escaped = escape("Kernel.Utils", "body_values", builder.list(&values));
            builder.call("__block__", &meta, &[expr.root(), escaped])
        }
    };
    let mut statements: Vec<_> = bindings
        .iter()
        .map(|binding| {
            let variable = builder.variable(&binding.var, &meta);
            builder.call("=", &meta, &[variable, binding.value.root()])
        })
        .collect();
    let body = if statements.is_empty() {
        evaluated
    } else {
        statements.push(evaluated);
        builder.call("__block__", &meta, &statements)
    };
    let head = builder.call(name, &meta, &[]);
    let do_kw = builder.list(&[builder.keyword("do", body)]);
    let clause = builder.call("defmacro", &meta, &[head, do_kw]);
    Evaluator {
        definition: expr.subroot(builder.list(&[clause])),
        invocation: expr.subroot(builder.call(name, &meta, &[])),
    }
}
