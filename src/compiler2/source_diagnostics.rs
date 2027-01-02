use crate::ast::TryForm;
use crate::diag::{Diagnostic, codes};
use crate::source::Span;

use super::quoted_surface::UngroupedClause;
use super::source::{QuotedSourceCursor, QuotedSourceError};

/// A definition of a name and arity already defined as `first_kind`. Elixir
/// refuses it in these words, wherever in the module the two stand.
pub(crate) fn defined_as_another_kind(later_kind: &str, name: &str, arity: usize, first_kind: &str) -> String {
    format!("{later_kind} {name}/{arity} already defined as {first_kind}")
}

/// The earlier clause that leaves a later one nothing to match.
pub(crate) struct CoveringClause {
    pub(crate) line: u32,
    /// It matches whatever it is given, and not only what the later one would.
    pub(crate) always_matches: bool,
}

/// A clause the compiler proves can never run, because an earlier clause
/// already matches everything that could reach it. Elixir has two warnings
/// for it, and names `function`, the one the clause belongs to, only in the
/// first.
pub(crate) fn redundant_clause_diagnostic(
    clause_span: Span,
    covering: &CoveringClause,
    function: Option<(&str, usize)>,
) -> Diagnostic {
    let line = covering.line;
    let message = if covering.always_matches {
        let owner = function.map_or_else(String::new, |(name, arity)| format!(" for {name}/{arity}"));
        format!("this clause{owner} cannot match because a previous clause at line {line} always matches")
    } else {
        format!(
            "this clause cannot match because a previous clause at line {line} matches the same pattern as this clause"
        )
    };
    Diagnostic::warning(codes::TYPE_REDUNDANT_CLAUSE, message, clause_span).with_label("unreachable")
}

/// A module name defined a second time. Elixir warns in these words at the
/// later definition and keeps it.
pub(crate) fn redefined_module_diagnostic(span: Span, module: &str) -> Diagnostic {
    Diagnostic::warning(
        codes::RESOLVE_MODULE_REDEFINED,
        format!("redefining module {module} (current version defined in memory)"),
        span,
    )
}

/// A clause of a name and arity written after another function's clause,
/// apart from the clauses written before it. Elixir warns in these words at
/// the later clause; when the clause before it has the same name and another
/// arity, the words leave out "and arity".
pub(crate) fn ungrouped_clause_diagnostic(clause: &UngroupedClause, first_file: &str, first_line: u32) -> Diagnostic {
    let same = if clause.follows_same_name {
        "name"
    } else {
        "name and arity (number of arguments)"
    };
    Diagnostic::warning(
        codes::RESOLVE_UNGROUPED_CLAUSES,
        format!(
            "clauses with the same {same} should be grouped together, \"{} {}/{}\" was previously defined ({first_file}:{first_line})",
            clause.head, clause.name, clause.arity
        ),
        clause.span,
    )
}

/// `@name` read where the module has not set it. Elixir warns in these words
/// and reads `nil`.
pub(crate) fn undefined_attribute_diagnostic(span: Span, name: &str) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_UNDEFINED_ATTRIBUTE,
        format!(
            "undefined module attribute @{name}, please remove access to @{name} or explicitly set it before access"
        ),
        span,
    )
}

/// A `@doc` the module ends without a definition to take it, or a `@typedoc`
/// without a type, and that no code read. `taker` is what was missing. Elixir
/// warns in these words.
pub(crate) fn unattached_doc_diagnostic(span: Span, attribute: &str, taker: &str) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_UNATTACHED_DOC,
        format!("module attribute @{attribute} was set but no {taker} follows it"),
        span,
    )
}

/// A `@doc`, `@moduledoc` or `@typedoc` written over one that nothing took or
/// read. Elixir warns in these words.
pub(crate) fn redefined_doc_diagnostic(span: Span, attribute: &str, first_line: u32) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_REDEFINED_DOC,
        format!("redefining @{attribute} attribute previously set at line {first_line}"),
        span,
    )
}

/// A `@doc` whose text a private definition takes. Elixir warns in these
/// words.
pub(crate) fn private_doc_diagnostic(span: Span, kind: &str, name: &str, arity: usize) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_PRIVATE_DOC,
        format!(
            "{kind} {name}/{arity} is private, @doc attribute is always discarded for private functions/macros/types"
        ),
        span,
    )
}

/// A `@typedoc` whose text a private type takes. Elixir warns in these words.
pub(crate) fn private_typedoc_diagnostic(span: Span, name: &str, arity: usize) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_PRIVATE_DOC,
        format!("type {name}/{arity} is private, @typedoc's are always discarded for private types"),
        span,
    )
}

/// A variable on a line of a block that is not its last, where nothing can
/// read it. Elixir warns in these words.
pub(crate) fn variable_without_effect_diagnostic(span: Span, name: &str) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_NO_EFFECT,
        format!(
            "variable {name} in code block has no effect as it is never returned (remove the variable or assign it to _ to avoid warnings)"
        ),
        span,
    )
}

/// `@name` on a line of a block that is not its last. Elixir warns in these
/// words.
pub(crate) fn attribute_without_effect_diagnostic(span: Span, name: &str) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_NO_EFFECT,
        format!(
            "module attribute @{name} in code block has no effect as it is never returned (remove the attribute or assign it to _ to avoid warnings)"
        ),
        span,
    )
}

/// A number or a string on a line of a block that is not its last, where
/// nothing can read it. Elixir warns in these words.
pub(crate) fn unused_literal_diagnostic(
    span: Span,
    literal: &QuotedSourceCursor,
) -> Result<Diagnostic, QuotedSourceError> {
    Ok(Diagnostic::warning(
        codes::LOWER_UNUSED_LITERAL,
        format!(
            "code block contains unused literal {} (remove the literal or assign it to _ to avoid warnings)",
            literal.inspect()?
        ),
        span,
    ))
}

/// A `try` with an `else` and none of `rescue`, `catch` or `after`. Elixir
/// warns in these words, naming the form that wrote the `try`, and compiles
/// it as the `case` it is.
pub(crate) fn try_else_only_diagnostic(span: Span, form: TryForm) -> Diagnostic {
    Diagnostic::warning(
        codes::LOWER_TRY_ELSE_ONLY,
        format!(
            "\"else\" shouldn't be used as the only clause in \"{}\", use \"case\" instead",
            form.keyword()
        ),
        span,
    )
}

/// A `defimpl` that omits a callback its protocol declares. Elixir's
/// behaviour checker raises the same warning, in the same words, for a
/// `@behaviour` that skips a callback (`module/behaviour.ex:17`); this is
/// its protocol counterpart. When the implementation defines the same
/// name at a different arity, that arity is named too, since it is almost
/// always the answer the author is looking for.
pub(crate) fn protocol_missing_callback_diagnostic(
    span: Span,
    callback_name: &str,
    callback_arity: usize,
    protocol: &str,
    implementation: &str,
    other_arity: Option<usize>,
) -> Diagnostic {
    let diagnostic = Diagnostic::warning(
        codes::PROTOCOL_MISSING_CALLBACK,
        format!(
            "function {callback_name}/{callback_arity} required by protocol {protocol} is not implemented \
             (in module {implementation})"
        ),
        span,
    );
    match other_arity {
        Some(arity) => diagnostic.with_note(format!("{implementation} defines {callback_name}/{arity} instead")),
        None => diagnostic,
    }
}

/// A `defimpl` naming a module that exists but was never declared with
/// `defprotocol`. Elixir raises this exact wording, as an `ArgumentError`,
/// from `Protocol.assert_protocol!/1` (`lib/elixir/lib/protocol.ex`) when the
/// named module has no `__protocol__/1`.
pub(crate) fn not_a_protocol_diagnostic(span: Span, module: &str) -> Diagnostic {
    Diagnostic::error(
        codes::RESOLVE_NOT_A_PROTOCOL,
        format!("{module} is not a protocol"),
        span,
    )
}

/// A module's own function used by a bare name an import also brings in.
/// Elixir refuses the module in these words, at the definition's name.
pub(crate) fn import_conflict_diagnostic(name_span: Span, importer: &str, name: &str, arity: usize) -> Diagnostic {
    Diagnostic::error(
        codes::RESOLVE_IMPORT_CONFLICT,
        format!("imported {importer}.{name}/{arity} conflicts with local function"),
        name_span,
    )
}

#[cfg(test)]
#[path = "source_diagnostics_test.rs"]
mod source_diagnostics_test;
