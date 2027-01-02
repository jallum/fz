//! DiagCode taxonomy (fz-ul4.20.5).
//!
//! Stable string codes for diagnostics the fz pipeline emits now.
//! Format: `<stage>/<kind>`. New codes land with the diagnostic site
//! that emits them.

pub use super::diagnostic::DiagCode;

// ----- parser -----

pub const PARSE_EXPECTED_TOKEN: DiagCode = DiagCode("parse/expected-token");
pub const PARSE_EMPTY_CLAUSE_BODY: DiagCode = DiagCode("parse/empty-clause-body");
pub const PARSE_DANGLING_FUNCTION_ATTR: DiagCode = DiagCode("parse/dangling-function-attr");
pub const PARSE_INVALID_FUNCTION_DEFINITION: DiagCode = DiagCode("parse/invalid-function-definition");
pub const PARSE_SPEC_NAME_MISMATCH: DiagCode = DiagCode("parse/spec-name-mismatch");
pub const PARSE_SPEC_ARITY_MISMATCH: DiagCode = DiagCode("parse/spec-arity-mismatch");
/// A `def`, `fn` or capture written with more arguments than a function takes.
pub const PARSE_TOO_MANY_ARGUMENTS: DiagCode = DiagCode("parse/too-many-arguments");
pub const PARSE_BITSTRING_BAD_MODIFIER: DiagCode = DiagCode("parse/bitstring-bad-modifier");
pub const PARSE_BITSTRING_BAD_SIZE: DiagCode = DiagCode("parse/bitstring-bad-size");
pub const PARSE_CONCAT_PATTERN_OPERAND: DiagCode = DiagCode("parse/concat-pattern-operand");
pub const PARSE_COMPREHENSION: DiagCode = DiagCode("parse/comprehension");
/// `first..last//0`, which Elixir refuses at compile time, with Elixir's text.
pub const PARSE_RANGE_ZERO_STEP: DiagCode = DiagCode("parse/range-zero-step");
/// A `\xH` or `\x{H*}` escape, which Elixir reads and warns about.
pub const PARSE_DEPRECATED_HEX_ESCAPE: DiagCode = DiagCode("parse/deprecated-hex-escape");
/// A `try` whose sections or rescue heads Elixir would reject, with Elixir's text.
pub const PARSE_INVALID_TRY: DiagCode = DiagCode("parse/invalid-try");
/// `__STACKTRACE__` written where a pattern binds a name, with Elixir's text.
pub const PARSE_STACKTRACE_PATTERN: DiagCode = DiagCode("parse/stacktrace-pattern");
/// `::` written in a pattern outside a bitstring segment, with Elixir's text.
pub const PARSE_MISPLACED_TYPE_OPERATOR: DiagCode = DiagCode("parse/misplaced-type-operator");
/// A call written in a pattern, with Elixir's text.
pub const PARSE_CALL_IN_PATTERN: DiagCode = DiagCode("parse/call-in-pattern");
/// `^` before anything but a variable in a pattern, with Elixir's text.
pub const PARSE_INVALID_PIN: DiagCode = DiagCode("parse/invalid-pin");
/// `%name{}` written as an expression, where Elixir only accepts a module.
pub const PARSE_STRUCT_NAME: DiagCode = DiagCode("parse/struct-name");

// ----- resolver -----

pub const RESOLVE_UNKNOWN_MODULE: DiagCode = DiagCode("resolve/unknown-module");
pub const RESOLVE_UNKNOWN_FUNCTION: DiagCode = DiagCode("resolve/unknown-function");
pub const RESOLVE_UNKNOWN_IMPORT: DiagCode = DiagCode("resolve/unknown-import");
/// A module used by the scope that is still defining it: `require` or `import`
/// of a module defined inside the scope, or a struct of the module being
/// defined or of one defined inside it.
pub const RESOLVE_MODULE_NOT_LOADED: DiagCode = DiagCode("resolve/module-not-loaded");
/// A module name defined twice; the later definition in source order is kept.
pub const RESOLVE_MODULE_REDEFINED: DiagCode = DiagCode("resolve/module-redefined");
/// A clause written apart from the other clauses of its name and arity.
pub const RESOLVE_UNGROUPED_CLAUSES: DiagCode = DiagCode("resolve/ungrouped-clauses");
/// An `alias` or `as:` that would rename `Elixir`, the root of every module.
pub const RESOLVE_ALIAS_NAME: DiagCode = DiagCode("resolve/alias-name");
pub const RESOLVE_TYPE_ALIAS: DiagCode = DiagCode("resolve/type-alias");
pub const RESOLVE_UNKNOWN_STRUCT_FIELD: DiagCode = DiagCode("resolve/unknown-struct-field");
pub const RESOLVE_NOT_A_STRUCT: DiagCode = DiagCode("resolve/not-a-struct");
pub const RESOLVE_NOT_AN_EXCEPTION: DiagCode = DiagCode("resolve/not-an-exception");
pub const RESOLVE_NOT_A_PROTOCOL: DiagCode = DiagCode("resolve/not-a-protocol");
pub const RESOLVE_DUPLICATE_STRUCT: DiagCode = DiagCode("resolve/duplicate-struct");
pub const RESOLVE_STRUCT_OUTSIDE_MODULE: DiagCode = DiagCode("resolve/struct-outside-module");
pub const RESOLVE_DUPLICATE_FUNCTION: DiagCode = DiagCode("resolve/duplicate-function");
pub const RESOLVE_OVERRIDABLE: DiagCode = DiagCode("resolve/overridable");
pub const RESOLVE_IMPORT_CONFLICT: DiagCode = DiagCode("resolve/import-conflict");
pub const RESOLVE_SCRIPT_AND_MAIN: DiagCode = DiagCode("resolve/script-and-main");

// ----- protocol -----

pub const PROTOCOL_MISSING_CALLBACK: DiagCode = DiagCode("protocol/missing-callback");

// ----- macro expansion -----

pub const MACRO_NOT_A_DEFMACRO: DiagCode = DiagCode("macro/not-a-defmacro");
pub const MACRO_NOT_REQUIRED: DiagCode = DiagCode("macro/not-required");
pub const MACRO_OWN_MODULE_ITEM_CALL: DiagCode = DiagCode("macro/own-module-item-call");
pub const MACRO_INVALID_QUOTED_EXPR: DiagCode = DiagCode("macro/invalid-quoted-expr");
pub const MACRO_WARNING: DiagCode = DiagCode("macro/warning");

// ----- ir_lower -----

pub const LOWER_UNSUPPORTED: DiagCode = DiagCode("lower/unsupported");
pub const LOWER_UNBOUND: DiagCode = DiagCode("lower/unbound");
pub const LOWER_TRY_ELSE_ONLY: DiagCode = DiagCode("lower/try-else-only");
pub const LOWER_UNDEFINED_ATTRIBUTE: DiagCode = DiagCode("lower/undefined-attribute");
pub const LOWER_UNATTACHED_DOC: DiagCode = DiagCode("lower/unattached-doc");
pub const LOWER_REDEFINED_DOC: DiagCode = DiagCode("lower/redefined-doc");
pub const LOWER_PRIVATE_DOC: DiagCode = DiagCode("lower/private-doc");
pub const LOWER_INVALID_DOCUMENTATION: DiagCode = DiagCode("lower/invalid-documentation");
pub const LOWER_NO_EFFECT: DiagCode = DiagCode("lower/no-effect");
pub const LOWER_UNUSED_LITERAL: DiagCode = DiagCode("lower/unused-literal");
pub const LOWER_UNUSED_VARIABLE: DiagCode = DiagCode("lower/unused-variable");
pub const LOWER_REPEATED_UNDERSCORED_VARIABLE: DiagCode = DiagCode("lower/repeated-underscored-variable");
pub const LOWER_UNDERSCORED_VARIABLE_READ: DiagCode = DiagCode("lower/underscored-variable-read");

// ----- planner (post-.11.24) -----

pub const TYPE_REDUNDANT_CLAUSE: DiagCode = DiagCode("type/redundant-clause");
pub const MODULE_VALUE_CALL: DiagCode = DiagCode("type/module-value-call");
pub const TYPE_NUMERIC_LITERAL_WIDENED: DiagCode = DiagCode("type/numeric-literal-widened");
pub const SPEC_VIOLATION: DiagCode = DiagCode("spec/violation");
pub const TYPE_POSSIBLE_ARGUMENT_ERROR: DiagCode = DiagCode("type/possible-argument-error");
pub const TYPE_ALWAYS_RAISES: DiagCode = DiagCode("type/always-raises");
pub const SPEC_GUARD_CONFLICT: DiagCode = DiagCode("spec/guard-conflict");
pub const SPEC_TYPE_PREDICATE_CLAUSE: DiagCode = DiagCode("spec/type-predicate-clause");
pub const TYPE_NOT_A_MAP: DiagCode = DiagCode("type/not-a-map");
pub const TYPE_MAYBE_NOT_A_MAP: DiagCode = DiagCode("type/maybe-not-a-map");

// ----- codegen -----

pub const ARTIFACT_INCOMPLETE_SEMANTIC_PLAN: DiagCode = DiagCode("artifact/incomplete-semantic-plan");

// ----- internal (compiler invariants) -----

pub const INTERNAL_POST_RESOLUTION_LEFTOVER: DiagCode = DiagCode("internal/post-resolution-leftover");
pub const INTERNAL_UNRESOLVED_WAIT: DiagCode = DiagCode("internal/unresolved-wait");

#[cfg(test)]
#[path = "codes_test.rs"]
mod codes_test;
