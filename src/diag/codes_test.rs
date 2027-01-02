use super::*;

/// Spot-check that every code follows the `<stage>/<kind>` shape.
/// This guards against typos creeping in as new codes get added.
#[test]
fn all_codes_follow_stage_slash_kind_format() {
    let codes: &[DiagCode] = &[
        PARSE_EXPECTED_TOKEN,
        PARSE_DANGLING_FUNCTION_ATTR,
        PARSE_INVALID_FUNCTION_DEFINITION,
        PARSE_MIXED_FUNCTION_VISIBILITY,
        PARSE_SPEC_NAME_MISMATCH,
        PARSE_SPEC_ARITY_MISMATCH,
        PARSE_TOO_MANY_ARGUMENTS,
        PARSE_BITSTRING_BAD_MODIFIER,
        PARSE_BITSTRING_BAD_SIZE,
        PARSE_CONCAT_PATTERN_OPERAND,
        PARSE_COMPREHENSION,
        RESOLVE_UNKNOWN_MODULE,
        RESOLVE_UNKNOWN_FUNCTION,
        RESOLVE_UNKNOWN_IMPORT,
        RESOLVE_MODULE_NOT_LOADED,
        RESOLVE_MODULE_REDEFINED,
        RESOLVE_UNGROUPED_CLAUSES,
        RESOLVE_ALIAS_NAME,
        RESOLVE_TYPE_ALIAS,
        RESOLVE_DUPLICATE_STRUCT,
        RESOLVE_STRUCT_OUTSIDE_MODULE,
        RESOLVE_DUPLICATE_FUNCTION,
        RESOLVE_OVERRIDABLE,
        RESOLVE_IMPORT_CONFLICT,
        RESOLVE_SCRIPT_AND_MAIN,
        RESOLVE_NOT_A_PROTOCOL,
        PROTOCOL_MISSING_CALLBACK,
        MACRO_NOT_A_DEFMACRO,
        MACRO_NOT_REQUIRED,
        MACRO_OWN_MODULE_ITEM_CALL,
        MACRO_INVALID_QUOTED_EXPR,
        MACRO_WARNING,
        LOWER_UNSUPPORTED,
        LOWER_UNBOUND,
        LOWER_TRY_ELSE_ONLY,
        LOWER_UNDEFINED_ATTRIBUTE,
        LOWER_UNATTACHED_DOC,
        LOWER_REDEFINED_DOC,
        LOWER_PRIVATE_DOC,
        LOWER_NO_EFFECT,
        LOWER_UNUSED_LITERAL,
        LOWER_REPEATED_UNDERSCORED_VARIABLE,
        LOWER_UNDERSCORED_VARIABLE_READ,
        TYPE_REDUNDANT_CLAUSE,
        MODULE_VALUE_CALL,
        TYPE_NUMERIC_LITERAL_WIDENED,
        SPEC_VIOLATION,
        SPEC_TYPE_PREDICATE_CLAUSE,
        ARTIFACT_INCOMPLETE_SEMANTIC_PLAN,
        INTERNAL_POST_RESOLUTION_LEFTOVER,
        INTERNAL_UNRESOLVED_WAIT,
    ];
    for c in codes {
        let parts: Vec<_> = c.0.split('/').collect();
        assert_eq!(parts.len(), 2, "code {} must be stage/kind", c.0);
        assert!(
            !parts[0].is_empty() && !parts[1].is_empty(),
            "both halves of {} must be non-empty",
            c.0
        );
        // Kebab-case after the slash.
        assert!(
            parts[1].chars().all(|c| c.is_ascii_lowercase() || c == '-'),
            "kind half of {} should be kebab-case",
            c.0
        );
    }
}
