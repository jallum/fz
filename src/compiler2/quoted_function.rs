use super::identity::TypePredicate;
use super::type_expr::{TypeExpr, parse_type_expr};
use crate::ast::{
    AfterClause, BinOp, BitField, BitFieldSpec, BitSize, BitType, CallableName, CatchClause, Endian, Expr, FnClause,
    LambdaClause, MatchClause, ModuleTarget, Pattern, PatternBitSize, PatternField, QuoteForm, RescueClause, Spanned,
    SpecDecl, TryForm, TypeExprBody, UnOp, Var, VarContext, WithBinding,
};
use crate::dispatch_matrix::ProjectedProperty;
use crate::function_surface::FunctionSurface;
use crate::modules::identity::ModuleName;
use crate::parser::lexer::{Tok, Token, function_name, keyword_spelling};
use crate::source::{SourceMap, Span};

use super::bad_arguments::{DeclaredFailure, failure_clause};
use super::definition_time::FRAGMENT_HEAD;
use super::frontdoor::infix_binding_power;
use super::quoted_concat_pattern::{concat_operands, decode_concat_pattern, refuse_concat_call};
use super::source::{
    META_ALIAS_KEY, META_FROM_OPERATOR_KEY, QuotedAstNode, QuotedSourceCursor, QuotedSourceError, QuotedSourceRoot,
};
use super::token_payload;

type DecodedFnHead = (String, Vec<Spanned<Pattern>>, Span, Option<Spanned<Expr>>);

const MISPLACED_TYPE_OPERATOR: &str = "misplaced operator ::/2\n\nThe :: operator is typically used in bitstrings to specify types and sizes of segments:\n\n    <<size::32-integer, letter::utf8, rest::binary>>\n\nIt is also used in typespecs, such as @type and @spec, to describe inputs and outputs";

const PINNED_UNDERSCORE: &str = "invalid use of _. _ can only be used inside patterns to ignore values and cannot be used in expressions. Make sure you are inside a pattern or change it accordingly";

type ExprPair = (Spanned<Expr>, Spanned<Expr>);

#[derive(Default)]
struct LambdaOccurrences(u32);

impl LambdaOccurrences {
    fn next(&mut self) -> crate::ast::LambdaOccurrence {
        let occurrence = crate::ast::LambdaOccurrence::from_u32(self.0);
        self.0 = self.0.checked_add(1).expect("source lambda occurrence space exhausted");
        occurrence
    }
}

pub(crate) struct SourceHeads {
    pub(crate) is_extern: bool,
    pub(crate) declares_spec: bool,
}

pub(crate) fn source_heads(root: &QuotedSourceRoot, sources: &SourceMap) -> Result<SourceHeads, QuotedSourceError> {
    let mut heads = SourceHeads {
        is_extern: false,
        declares_spec: false,
    };
    let mut first_form = true;
    for item in root.cursor().list_iter() {
        let item = item?;
        let node = expect_ast_node(&item, "grouped function item", sources)?;
        let head = node.head.atom_name()?;
        if head == "@spec" {
            heads.declares_spec = true;
        } else if !head.starts_with('@') && first_form {
            heads.is_extern = head == "extern";
            first_form = false;
        }
    }
    Ok(heads)
}

/// The type predicate a one-parameter function's grouped source declares, read
/// from its raw items with no fact and no expansion: the attributes sit among
/// the clause heads in source order, so each `@spec` is the contract of the
/// clause right below it. `None` for anything that is not exactly the shape
/// `TypePredicate` describes.
pub(crate) fn type_predicate(
    root: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<Option<TypePredicate>, QuotedSourceError> {
    if root.cursor().ast_node(sources)?.is_some() {
        return Ok(None);
    }
    let mut heads = Vec::new();
    for item in root.cursor().list_iter() {
        let item = item?;
        let node = expect_ast_node(&item, "grouped function item", sources)?;
        heads.push((item, node.head.atom_name()?));
    }
    let is_clause = |head: &str| head == "def" || head == "defp";
    let clauses = heads.iter().filter(|(_, head)| is_clause(head)).count();
    let specs = heads.iter().filter(|(_, head)| head == "@spec").count();
    let only_specs_and_clauses = heads.iter().all(|(_, head)| head == "@spec" || is_clause(head));
    if clauses < 2 || specs != clauses || !only_specs_and_clauses {
        return Ok(None);
    }
    let mut pending: Option<SpecDecl> = None;
    let mut answered = Vec::new();
    for (item, head) in &heads {
        if head == "@spec" {
            if pending.replace(decode_spec(item, sources)?).is_some() {
                return Ok(None);
            }
        } else if is_clause(head) {
            let Some(spec) = pending.take() else {
                return Ok(None);
            };
            let answer = match spec.result_body_tokens.0.as_slice() {
                [token] if matches!(token.tok, Tok::True) => true,
                [token] if matches!(token.tok, Tok::False) => false,
                _ => return Ok(None),
            };
            let [param] = spec.param_body_tokens.as_slice() else {
                return Ok(None);
            };
            if !spec.constraints.is_empty() {
                return Ok(None);
            }
            let Ok(domain) = parse_type_expr(&param.0) else {
                return Ok(None);
            };
            answered.push((domain, answer));
        }
    }
    let Some(((last, false), earlier)) = answered.split_last().map(|(last, earlier)| (last.clone(), earlier)) else {
        return Ok(None);
    };
    let last_is_any = matches!(&last, TypeExpr::Name { path, args, .. } if args.is_empty() && matches!(path.as_slice(), [name] if name == "any" || name == "term"));
    if !last_is_any || earlier.iter().any(|(_, answer)| !answer) {
        return Ok(None);
    }
    Ok(Some(TypePredicate { clauses: answered }))
}

/// Whether a surface form's source declares a contract: a grouped function
/// with a `@spec`, or an extern. A bare call node is never a grouped
/// definition, so it declares none.
pub(crate) fn source_declares_contract(
    root: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<bool, QuotedSourceError> {
    if root.cursor().ast_node(sources)?.is_some() {
        return Ok(false);
    }
    let heads = source_heads(root, sources)?;
    Ok(heads.declares_spec || heads.is_extern)
}

pub(crate) fn derive_function_surface(
    root: &QuotedSourceRoot,
    sources: &SourceMap,
) -> Result<FunctionSurface, QuotedSourceError> {
    let occurrences = &mut LambdaOccurrences::default();
    let mut specs = Vec::new();
    let mut spec_spans = Vec::new();
    let mut forms = Vec::new();
    let mut clause_specs = Vec::new();
    let mut pending_specs = Vec::new();
    let mut active_specs = std::sync::Arc::<[SpecDecl]>::default();
    for (index, item) in root.cursor().list_iter().enumerate() {
        let item = item?;
        let node = expect_ast_node(&item, "grouped function item", sources)?;
        let head = node.head.atom_name()?;
        if head.starts_with('@') {
            spec_spans.push(node.span.unwrap_or(Span::DUMMY));
            let mut spec = decode_spec(&item, sources)?;
            spec.item = index;
            pending_specs.push(spec.clone());
            specs.push(spec);
        } else {
            forms.push(item);
            if !pending_specs.is_empty() {
                active_specs = std::mem::take(&mut pending_specs).into();
            }
            clause_specs.push(active_specs.clone());
        }
    }

    if forms.is_empty() {
        return Err(QuotedSourceError::new("grouped quoted function source is empty"));
    }

    let first = expect_ast_node(&forms[0], "function form", sources)?;
    let form_head = first.head.atom_name()?;
    if form_head == "extern" {
        if forms.len() != 1 {
            return Err(QuotedSourceError::new(
                "grouped quoted extern source cannot contain multiple non-attribute forms",
            ));
        }
        return decode_extern_fn(&first, specs, sources);
    }

    let is_macro = super::quoted_surface::is_macro_definition_head(&form_head);
    let mut clauses = Vec::new();
    let mut declared_failure = None;
    let mut group_name: Option<String> = None;
    let mut name_span = Span::DUMMY;
    let mut group_span = Span::DUMMY;

    let form_count = forms.len();
    for (index, (form, specs)) in forms.into_iter().zip(clause_specs).enumerate() {
        let node = expect_ast_node(&form, "function clause", sources)?;
        let head_name = node.head.atom_name()?;
        if head_name != form_head {
            return Err(QuotedSourceError::new(format!(
                "grouped quoted function mixes `{form_head}` and `{head_name}`"
            )));
        }
        let (name, clause, clause_name_span, failure, has_body) = decode_function_clause(occurrences, &node, sources)?;
        match &group_name {
            None => {
                group_name = Some(name);
                name_span = clause_name_span;
            }
            Some(current) if current == &name => {}
            Some(current) => {
                return Err(QuotedSourceError::new(format!(
                    "grouped quoted function mixes `{current}` and `{name}` clauses"
                )));
            }
        }
        group_span = group_span.merge(clause.span);
        if let Some(failure) = failure {
            if declared_failure.is_some() {
                return Err(QuotedSourceError::user(
                    crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
                    Some(clause.span),
                    "only one clause of a function declares `raises:`: it states the domain of the whole function",
                ));
            }
            if !has_body && clause.guard.is_none() {
                if index + 1 != form_count {
                    return Err(QuotedSourceError::user(
                        crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
                        Some(clause.span),
                        "an unguarded `raises:` fallback must be the last clause",
                    ));
                }
                let mut fallback = super::bad_arguments::explicit_fallback(&failure, &clauses, &clause)?;
                fallback.specs = specs;
                clauses.push(fallback);
                continue;
            }
            declared_failure = Some(failure_clause(&failure, &clause)?);
        }
        if has_body {
            clauses.push(FnClause { specs, ..clause });
        }
    }

    if let Some(failure) = declared_failure {
        clauses.push(failure);
    }

    for (spec, spec_span) in specs.iter().zip(&spec_spans) {
        let expected_name = group_name.as_deref().unwrap_or_default();
        let expected_arity = clauses.first().map(|clause| clause.params.len()).unwrap_or_default();
        if spec.name != expected_name {
            return Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_SPEC_NAME_MISMATCH,
                Some(*spec_span),
                format!("@spec name `{}` doesn't match function `{expected_name}`", spec.name),
            ));
        }
        if spec.param_body_tokens.len() != expected_arity {
            return Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_SPEC_ARITY_MISMATCH,
                Some(*spec_span),
                format!(
                    "@spec arity {} doesn't match function `{expected_name}/{expected_arity}`",
                    spec.param_body_tokens.len()
                ),
            ));
        }
    }

    let name = group_name.expect("non-empty grouped function should establish a name");
    Ok(FunctionSurface {
        name,
        name_span,
        clauses,
        is_macro,
        extern_abi: None,
        extern_param_tokens: Vec::new(),
        extern_ret_tokens: TypeExprBody(Vec::new()),
        extern_constraints: Vec::new(),
        variadic: false,
        extern_raises: None,
        extern_delivers: None,
        extern_borrows: false,
        extern_projects: None,
        extern_reads: None,
        specs,
        span: group_span,
    })
}

fn decode_spec(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<SpecDecl, QuotedSourceError> {
    let node = expect_ast_node(cursor, "function attribute", sources)?;
    let head = node.head.atom_name()?;
    let Some(value) = node.tail.list_iter().next().transpose()? else {
        return Err(QuotedSourceError::new(format!(
            "quoted function attribute `{head}` is missing its payload"
        )));
    };
    match head.as_str() {
        "@spec" => decode_spec_decl(&value, sources),
        other => Err(QuotedSourceError::new(format!(
            "unsupported quoted function attribute `{other}`"
        ))),
    }
}

fn decode_extern_fn(
    node: &QuotedAstNode,
    specs: Vec<SpecDecl>,
    sources: &SourceMap,
) -> Result<FunctionSurface, QuotedSourceError> {
    let Some((abi, details)) = node.tail.list_pair()? else {
        return Err(QuotedSourceError::new("quoted extern expects ABI and detail map"));
    };
    let abi = abi.utf8_binary_text()?;
    let details = &details;
    let name = required_map_utf8(details, "name")?;
    let params = required_map_list_tokens(details, "params", sources)?;
    let ret = required_map_tokens(details, "return", sources)?;
    let variadic = required_map_bool(details, "variadic")?;
    let constraints = optional_map_keyword_tokens(details, "when", sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    let extern_raises = match details.map_value("raises")? {
        Some(exception) => {
            let exception = expect_ast_node(&exception, "extern exception", sources)?;
            Some(crate::function_surface::ExternRaises {
                exception: module_target(&exception)?,
                span: exception.span.unwrap_or(span),
                message: details
                    .map_value("message")?
                    .map(|text| text.utf8_binary_text())
                    .transpose()?,
                reason: match details.map_value("reason")? {
                    Some(reason) => Some(reason.atom_name()?.to_string()),
                    None => None,
                },
            })
        }
        None => None,
    };
    let extern_delivers = match details.map_value("delivers")? {
        Some(kind) => Some(
            fz_runtime::failure::RaiseKind::from_name(kind.atom_name()?.as_str())
                .ok_or_else(|| QuotedSourceError::new("quoted extern `delivers` expects :error, :throw or :exit"))?,
        ),
        None => None,
    };
    let extern_borrows = details.map_value("borrows")?.is_some();
    let extern_projects = match details.map_value("projects")? {
        Some(property) => Some(
            ProjectedProperty::from_name(property.atom_name()?.as_str()).ok_or_else(|| {
                QuotedSourceError::new("quoted extern `projects` expects :arity, :tuple_size, :map_size or :byte_size")
            })?,
        ),
        None => None,
    };
    let extern_reads = match details.map_value("reads")? {
        Some(name) => Some(
            crate::function_surface::ExternReads::from_name(name.atom_name()?.as_str()).ok_or_else(|| {
                QuotedSourceError::new("quoted extern `reads` expects :field, :keys, :values or :entries")
            })?,
        ),
        None => None,
    };

    let extern_param_tokens = params
        .into_iter()
        .map(strip_extern_param_name)
        .map(|result| result.map(TypeExprBody))
        .collect::<Result<Vec<_>, _>>()?;
    let extern_ret_tokens = TypeExprBody(ret);
    let extern_constraints = constraints
        .into_iter()
        .map(|(name, body)| Ok((name, TypeExprBody(body))))
        .collect::<Result<Vec<_>, QuotedSourceError>>()?;

    Ok(FunctionSurface {
        name,
        name_span: span,
        clauses: Vec::new(),
        is_macro: false,
        extern_abi: Some(abi),
        extern_param_tokens,
        extern_ret_tokens,
        extern_constraints,
        variadic,
        extern_raises,
        extern_delivers,
        extern_borrows,
        extern_projects,
        extern_reads,
        specs,
        span,
    })
}

fn decode_function_clause(
    occurrences: &mut LambdaOccurrences,
    node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<(String, FnClause, Span, Option<DeclaredFailure>, bool), QuotedSourceError> {
    let span = node.span.unwrap_or(Span::DUMMY);
    let Some((function_head, do_body)) = node.tail.list_pair()? else {
        return Err(QuotedSourceError::new(
            "quoted function clause expects head and do-body",
        ));
    };
    let (name, params, name_span, guard) = decode_function_head(occurrences, &function_head, sources)?;
    let form = TryForm::definition(node.head.atom_name()?.as_str())
        .ok_or_else(|| QuotedSourceError::new("quoted function clause expects a definition form"))?;
    let failure = decode_declared_failure(occurrences, &do_body, span, sources)?;
    let has_body = failure.is_none() || has_body_entry(&do_body)?;
    let body = if has_body {
        decode_function_body(occurrences, &do_body, span, form, sources)?
    } else {
        Spanned::new(Expr::Nil, span)
    };
    Ok((
        name,
        FnClause {
            params,
            guard,
            body,
            specs: Default::default(),
            declared_failure: None,
            span,
        },
        name_span,
        failure,
        has_body,
    ))
}

/// Whether a definition's keyword tail carries a body beside its failure
/// keys. A tail of failure keys alone is a statement of the function's domain
/// that adds no clause.
fn has_body_entry(cursor: &QuotedSourceCursor) -> Result<bool, QuotedSourceError> {
    Ok(decode_keyword_entries(cursor)?
        .iter()
        .any(|(key, _)| !is_failure_key(key)))
}

/// The tail keys that declare a definition's failure rather than its body.
fn is_failure_key(key: &str) -> bool {
    matches!(key, "raises" | "reason" | "message")
}

/// The failure a definition's keyword tail declares with `raises:` and
/// `reason:`. Its message is the one the arguments' wording derives, so a
/// `message:` is refused.
fn decode_declared_failure(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Option<DeclaredFailure>, QuotedSourceError> {
    let invalid = |why: &str| {
        QuotedSourceError::user(
            crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
            Some(span),
            why.to_string(),
        )
    };
    let (mut exception, mut reason) = (None, None);
    for (key, value) in decode_keyword_entries(cursor)? {
        match key.as_str() {
            "raises" => match decode_expr(occurrences, &value, Some(span), sources)?.node {
                Expr::Alias(name) => exception = Some(name),
                _ => return Err(invalid("`raises:` names the exception a call outside the head raises")),
            },
            "reason" => match decode_expr(occurrences, &value, Some(span), sources)?.node {
                Expr::Atom(name) => reason = Some(name),
                _ => return Err(invalid("`reason:` is the atom of the Erlang reason `catch` sees")),
            },
            "message" => {
                return Err(invalid(
                    "words its failure from the tests of its guard, so it takes no `message:`",
                ));
            }
            _ => {}
        }
    }
    match (exception, reason) {
        (None, None) => Ok(None),
        (Some(exception), Some(reason)) => Ok(Some(DeclaredFailure { exception, reason })),
        (Some(_), None) => Err(invalid("`raises:` needs a `reason:` beside it")),
        (None, Some(_)) => Err(invalid("`reason:` needs a `raises:` beside it")),
    }
}

fn decode_function_head(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<DecodedFnHead, QuotedSourceError> {
    let node = expect_ast_node(cursor, "function head", sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    if node.head.atom_name()? == "when" {
        let Some((function_head, guard)) = node.tail.list_pair()? else {
            return Err(QuotedSourceError::new(
                "quoted `when` function head expects head and guard",
            ));
        };
        let (name, params, name_span, _) = decode_function_head(occurrences, &function_head, sources)?;
        let guard = decode_expr(occurrences, &guard, Some(span), sources)?;
        return Ok((name, params, name_span, Some(guard)));
    }

    let name = node.head.atom_name()?;
    let mut params = Vec::new();
    for arg in node.tail.call_args() {
        params.push(decode_pattern(&arg?, Some(span), sources)?);
    }
    Ok((name.to_string(), params, span, None))
}

/// A function clause's body. A body of `do` alone is that expression; a body
/// that also carries `rescue`, `catch`, `else` or `after` is, as in Elixir, a
/// `try` around it, judged as any `try` is and named after its definition.
fn decode_function_body(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    span: Span,
    form: TryForm,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let mut entries = decode_keyword_entries(cursor)?;
    entries.retain(|(key, _)| !is_failure_key(key));
    if entries.len() > 1 {
        return decode_try(occurrences, cursor, span, form, sources);
    }
    match entries.pop() {
        Some((key, body)) if key == "do" => decode_expr(occurrences, &body, Some(span), sources),
        _ => Err(QuotedSourceError::new(
            "quoted function clause is missing its `do` body",
        )),
    }
}

/// An expression decoded on its own, outside any function's lambda
/// numbering: a guard from an expansion, or a struct field's default.
pub(crate) fn decode_standalone_expr(
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    decode_expr(&mut LambdaOccurrences::default(), cursor, fallback_span, sources)
}

fn decode_expr(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    if let Some(node) = cursor.ast_node(sources)? {
        let span = node.span.unwrap_or(Span::DUMMY);
        if !node.tail.is_list_like() {
            let name = node.head.atom_name()?.to_string();
            let var = if crate::ast::is_scope_special_form(&name) {
                Var::user(name)
            } else {
                Var {
                    name,
                    context: decode_var_context(&node)?,
                }
            };
            return Ok(Spanned::new(Expr::Var(var), span));
        }

        let args = node.tail.list_items()?;
        if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
            if let Some(head_node) = node.head.ast_node(sources)?
                && head_node.head.atom_name()? == "."
            {
                let callee_arity = head_node.tail.list_len()?;
                if callee_arity == 1
                    && let Some(callee) = head_node.tail.list_iter().next()
                {
                    let callee = decode_expr(occurrences, &callee?, Some(span), sources)?;
                    let call_args = decode_exprs(occurrences, &args, Some(span), sources)?;
                    return Ok(Spanned::new(Expr::ClosureCall(Box::new(callee), call_args), span));
                }
                if callee_arity == 2 && args.is_empty() && is_no_parens_call(&node)? {
                    return decode_remote_target(occurrences, &head_node, sources);
                }
                if callee_arity == 2 && is_bracket_access_callee(&head_node)? && args.len() == 2 {
                    let base = decode_expr(occurrences, &args[0], Some(span), sources)?;
                    let key = decode_expr(occurrences, &args[1], Some(span), sources)?;
                    return Ok(Spanned::new(Expr::Index(Box::new(base), Box::new(key)), span));
                }
            }
            // This is an ordinary call with an expression callee (a remote
            // call, most often).
            let call_args = decode_exprs(occurrences, &args, Some(span), sources)?;
            let callee = match node.head.ast_node(sources)? {
                Some(head_node) if is_remote_target(&head_node)? => {
                    decode_remote_target(occurrences, &head_node, sources)?
                }
                _ => decode_expr(occurrences, &node.head, Some(span), sources)?,
            };
            return Ok(Spanned::new(Expr::Call(Box::new(callee), call_args), span));
        }

        let head = node.head.atom_name()?;
        if head == "__aliases__" {
            return Ok(Spanned::new(Expr::Alias(module_target(&node)?), span));
        }
        return decode_named_expr(occurrences, head.to_string(), &args, span, sources);
    }

    let span = fallback_span.unwrap_or(Span::DUMMY);
    match cursor.root().value_kind() {
        fz_runtime::any_value::ValueKind::INT => Ok(Spanned::new(Expr::Int(cursor.int_value()?), span)),
        fz_runtime::any_value::ValueKind::FLOAT => Ok(Spanned::new(Expr::Float(cursor.float_value()?), span)),
        fz_runtime::any_value::ValueKind::ATOM => {
            let atom = cursor.atom_name()?;
            Ok(Spanned::new(
                match atom.as_str() {
                    "true" => Expr::Bool(true),
                    "false" => Expr::Bool(false),
                    "nil" => Expr::Nil,
                    _ => Expr::Atom(atom.to_string()),
                },
                span,
            ))
        }
        fz_runtime::any_value::ValueKind::BITSTRING | fz_runtime::any_value::ValueKind::BINVIEW => {
            Ok(Spanned::new(Expr::Binary(cursor.raw_bytes()?), span))
        }
        fz_runtime::any_value::ValueKind::LIST => decode_list_expr(occurrences, cursor, span, sources),
        fz_runtime::any_value::ValueKind::STRUCT => {
            let items = cursor.tuple_items()?;
            let elems = decode_exprs(occurrences, &items, Some(span), sources)?;
            Ok(Spanned::new(Expr::Tuple(elems), span))
        }
        fz_runtime::any_value::ValueKind::MAP => {
            let entries = cursor
                .map_entries()?
                .iter()
                .map(|(key, value)| {
                    Ok((
                        decode_expr(occurrences, key, Some(span), sources)?,
                        decode_expr(occurrences, value, Some(span), sources)?,
                    ))
                })
                .collect::<Result<Vec<_>, QuotedSourceError>>()?;
            Ok(Spanned::new(Expr::Map(entries), span))
        }
        other => Err(QuotedSourceError::new(format!(
            "unsupported quoted expression runtime kind {:?}",
            other
        ))),
    }
}

fn decode_named_expr(
    occurrences: &mut LambdaOccurrences,
    name: String,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    if name == "%" && args.len() == 2 && names_a_module(&args[0], sources)? {
        return decode_struct_expr(occurrences, args, span, sources);
    }
    if name == "%" && args.len() == 2 && is_struct_payload(&args[1], sources)? {
        return Err(struct_name_refusal(
            "expected struct name to be a compile time atom or alias",
            &args[0],
            span,
            sources,
        )?);
    }
    if let Some(op) = binop_from_name(&name)
        && args.len() == 2
    {
        let left = decode_expr(occurrences, &args[0], Some(span), sources)?;
        let right = decode_expr(occurrences, &args[1], Some(span), sources)?;
        return Ok(Spanned::new(Expr::BinOp(op, Box::new(left), Box::new(right)), span));
    }
    match (name.as_str(), args.len()) {
        ("-", 1) => {
            let inner = decode_expr(occurrences, &args[0], Some(span), sources)?;
            // A negative LITERAL is a literal, exactly as in patterns
            // (`decode_negative_pattern`). Folding it keeps `-3` a constant
            // instead of a call to `Kernel.-/1`, which is what
            // `source_sugar` rewrites every other unary minus into.
            match inner.node {
                Expr::Int(value) => Ok(Spanned::new(Expr::Int(-value), span)),
                Expr::Float(value) => Ok(Spanned::new(Expr::Float(-value), span)),
                _ => Ok(Spanned::new(Expr::UnOp(UnOp::Neg, Box::new(inner)), span)),
            }
        }
        ("not", 1) => {
            let inner = decode_expr(occurrences, &args[0], Some(span), sources)?;
            Ok(Spanned::new(Expr::UnOp(UnOp::Not, Box::new(inner)), span))
        }
        ("=", 2) => {
            let lhs = decode_pattern(&args[0], Some(span), sources)?;
            let rhs = decode_expr(occurrences, &args[1], Some(span), sources)?;
            Ok(Spanned::new(Expr::Match(lhs, Box::new(rhs)), span))
        }
        ("::", 2) => {
            let value = decode_expr(occurrences, &args[0], Some(span), sources)?;
            let ty = quoted_type_expr_body(&args[1], sources)?;
            Ok(Spanned::new(Expr::Ascribe(Box::new(value), ty), span))
        }
        ("__block__", _) => Ok(Spanned::new(
            Expr::Block(decode_exprs(occurrences, args, Some(span), sources)?),
            span,
        )),
        ("if", 2) if quoted_do_entry(&args[1]).is_some() => decode_if(occurrences, args, span, sources),
        ("case", 1 | 2)
            if args
                .last()
                .and_then(quoted_do_entry)
                .is_some_and(|body| quoted_clause_list_shaped(&body, sources)) =>
        {
            decode_case(occurrences, args, span, sources)
        }
        ("cond", 1) if quoted_do_entry(&args[0]).is_some_and(|body| quoted_clause_list_shaped(&body, sources)) => {
            decode_cond(occurrences, args, span, sources)
        }
        ("with", _) if args.last().is_some_and(|kw| quoted_do_entry(kw).is_some()) => {
            decode_with(occurrences, args, span, sources)
        }
        ("receive", 1) if quoted_do_entry(&args[0]).is_some_and(|body| quoted_clause_list_shaped(&body, sources)) => {
            decode_receive(occurrences, args, span, sources)
        }
        ("try", 1) if quoted_do_entry(&args[0]).is_some() => {
            decode_try(occurrences, &args[0], span, TryForm::Try, sources)
        }
        ("fn", _) => decode_lambda(occurrences, args, span, sources),
        ("quote", 1 | 2) if args.last().is_some_and(|last| quoted_do_entry(last).is_some()) => {
            decode_quote(occurrences, args, span, sources)
        }
        (FRAGMENT_HEAD, 1) => decode_quoted(occurrences, QuoteForm::Fragment, args[0].clone(), span, sources),
        ("unquote", 1) => {
            let inner = decode_expr(occurrences, &args[0], Some(span), sources)?;
            Ok(Spanned::new(Expr::Unquote(Box::new(inner)), span))
        }
        ("{}", _) => Ok(Spanned::new(
            Expr::Tuple(decode_exprs(occurrences, args, Some(span), sources)?),
            span,
        )),
        ("%{}", _) => decode_map_expr(occurrences, args, span, sources),
        ("<<>>", _) => decode_bitstring_expr(occurrences, args, span, sources),
        ("&", 1) => decode_fn_ref_expr(&args[0], span, sources),
        _ => {
            // An ordinary call named `name`.
            let callee = Spanned::new(Expr::Var(Var::user(name)), span);
            let call_args = decode_exprs(occurrences, args, Some(span), sources)?;
            Ok(Spanned::new(Expr::Call(Box::new(callee), call_args), span))
        }
    }
}

/// A call written where only a pattern may be: Elixir's text for a local
/// call names it and shows it as written, and for an operator names the Erlang
/// function it would invoke.
fn call_in_pattern(name: &str, arity: usize, span: Span, sources: &SourceMap) -> QuotedSourceError {
    let is_operator = !name.starts_with(|c: char| c.is_alphabetic() || c == '_');
    let message = if is_operator {
        format!("cannot invoke remote function :erlang.{name}/{arity} inside a match")
    } else {
        format!(
            "cannot find or invoke local {name}/{arity} inside a match. Only macros can be invoked inside a match and they must be defined before their invocation. Called as: {}",
            source_text(sources, span)
        )
    };
    QuotedSourceError::user(crate::diag::codes::PARSE_CALL_IN_PATTERN, Some(span), message)
}

pub(super) fn decode_pattern(
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    if let Some(node) = cursor.ast_node(sources)? {
        let span = node.span.unwrap_or(Span::DUMMY);
        if !node.tail.is_list_like() {
            let name = node.head.atom_name()?;
            if name == crate::ast::STACKTRACE {
                return Err(QuotedSourceError::user(
                    crate::diag::codes::PARSE_STACKTRACE_PATTERN,
                    Some(span),
                    "invalid pattern in match, __STACKTRACE__ is not allowed in matches",
                ));
            }
            return Ok(Spanned::new(
                if name == "_" {
                    Pattern::Wildcard
                } else {
                    Pattern::Var(Var {
                        name: name.to_string(),
                        context: decode_var_context(&node)?,
                    })
                },
                span,
            ));
        }
        let args = node.tail.list_items()?;
        if let Some(concat) = concat_operands(&node, &args)? {
            return decode_concat_pattern(&concat, span, sources);
        }
        refuse_concat_call(&node, span, sources)?;
        return match node.head.atom_name()?.as_str() {
            "=" => {
                let left = decode_pattern(&args[0], Some(span), sources)?;
                let right = decode_pattern(&args[1], Some(span), sources)?;
                Ok(Spanned::new(Pattern::Both(Box::new(left), Box::new(right)), span))
            }
            "^" => decode_pinned(&args[0], span, sources),
            "%{}" => decode_map_pattern(&args, span, sources),
            "%" if names_a_module(&args[0], sources)? => decode_struct_pattern(&args, span, sources),
            "%" if args.len() == 2 && is_struct_payload(&args[1], sources)? => {
                if !binds_struct_name(&args[0], sources)? {
                    return Err(struct_name_refusal(
                        "expected struct name in a match to be a compile time atom, alias or a variable",
                        &args[0],
                        span,
                        sources,
                    )?);
                }
                decode_struct_binder_pattern(&args, span, sources)
            }
            "{}" => Ok(Spanned::new(
                Pattern::Tuple(
                    args.iter()
                        .map(|arg| decode_pattern(arg, Some(span), sources))
                        .collect::<Result<Vec<_>, _>>()?,
                ),
                span,
            )),
            "<<>>" => decode_bitstring_pattern(&args, span, sources),
            "-" if args.len() == 1 => decode_negative_pattern(&args[0], span, sources),
            "__aliases__" => Err(QuotedSourceError::new("module aliases are not valid patterns")),
            "::" => Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_MISPLACED_TYPE_OPERATOR,
                Some(span),
                MISPLACED_TYPE_OPERATOR,
            )),
            other => Err(call_in_pattern(other, args.len(), span, sources)),
        };
    }

    let span = fallback_span.unwrap_or(Span::DUMMY);
    match cursor.root().value_kind() {
        fz_runtime::any_value::ValueKind::INT => Ok(Spanned::new(Pattern::Int(cursor.int_value()?), span)),
        fz_runtime::any_value::ValueKind::FLOAT => Ok(Spanned::new(Pattern::Float(cursor.float_value()?), span)),
        fz_runtime::any_value::ValueKind::ATOM => {
            let atom = cursor.atom_name()?;
            Ok(Spanned::new(
                match atom.as_str() {
                    "true" => Pattern::Bool(true),
                    "false" => Pattern::Bool(false),
                    "nil" => Pattern::Nil,
                    _ => Pattern::Atom(atom.to_string()),
                },
                span,
            ))
        }
        fz_runtime::any_value::ValueKind::BITSTRING | fz_runtime::any_value::ValueKind::BINVIEW => {
            Ok(Spanned::new(Pattern::Binary(cursor.raw_bytes()?), span))
        }
        fz_runtime::any_value::ValueKind::LIST => decode_list_pattern(cursor, span, sources),
        fz_runtime::any_value::ValueKind::STRUCT => {
            let elems = cursor
                .tuple_iter()?
                .map(|item| decode_pattern(&item?, Some(span), sources))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Spanned::new(Pattern::Tuple(elems), span))
        }
        other => Err(QuotedSourceError::new(format!(
            "unsupported quoted pattern runtime kind {:?}",
            other
        ))),
    }
}

fn decode_if(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let cond = decode_expr(occurrences, &args[0], Some(span), sources)?;
    let entries = decode_keyword_entries(&args[1])?;
    let mut then_branch = None;
    let mut else_branch = None;
    for (key, value) in entries {
        match key.as_str() {
            "do" => then_branch = Some(decode_expr(occurrences, &value, Some(span), sources)?),
            "else" => else_branch = Some(decode_expr(occurrences, &value, Some(span), sources)?),
            other => {
                return Err(QuotedSourceError::new(format!(
                    "unsupported quoted `if` keyword `{other}`"
                )));
            }
        }
    }
    Ok(Spanned::new(
        Expr::If(
            Box::new(cond),
            Box::new(then_branch.ok_or_else(|| QuotedSourceError::new("quoted `if` is missing `do`"))?),
            else_branch.map(Box::new),
        ),
        span,
    ))
}

fn decode_case(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let (subject, kw_cursor) = match args {
        [kw] => (None, kw),
        [subject, kw] => (Some(decode_expr(occurrences, subject, Some(span), sources)?), kw),
        _ => {
            return Err(QuotedSourceError::new("quoted `case` expects a subject and `do` body"));
        }
    };
    let entries = decode_keyword_entries(kw_cursor)?;
    let Some((_, body)) = entries.into_iter().find(|(key, _)| key == "do") else {
        return Err(QuotedSourceError::new("quoted `case` is missing `do` clauses"));
    };
    let clauses = decode_clause_list_or_empty_block(occurrences, &body, "case", sources)?;
    Ok(Spanned::new(Expr::Case(subject.map(Box::new), clauses), span))
}

/// A clause-list `do` body, such as `case`'s, is ordinarily a list of `->`
/// clauses. An *empty* body is the one exception: Elixir quotes `case x do
/// end` with `{:__block__, [], []}` in that position rather than `[]`, since
/// the same do-block grammar produces an empty block everywhere else. This
/// reads either shape as the same empty clause list, so a case with no
/// clauses compiles and only aborts if it is ever reached, matching Elixir.
/// `receive` reads its `do:` body the same way: `receive do after 20 -> :ok
/// end` has no message clauses.
fn decode_clause_list_or_empty_block(
    occurrences: &mut LambdaOccurrences,
    body: &QuotedSourceCursor,
    head: &str,
    sources: &SourceMap,
) -> Result<Vec<MatchClause>, QuotedSourceError> {
    if let Some(node) = body.ast_node(sources)?
        && node.head.atom_name()? == "__block__"
    {
        if node.tail.list_len()? == 0 {
            return Ok(Vec::new());
        }
        return Err(QuotedSourceError::new(format!(
            "quoted `{head}` body expects `->` clauses"
        )));
    }
    body.list_iter()
        .map(|clause| decode_match_clause(occurrences, &clause?, sources))
        .collect()
}

fn decode_cond(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let entries = decode_keyword_entries(&args[args.len() - 1])?;
    let Some((_, body)) = entries.into_iter().find(|(key, _)| key == "do") else {
        return Err(QuotedSourceError::new("quoted `cond` is missing `do` clauses"));
    };
    let mut clauses = Vec::new();
    for clause in body.list_items()? {
        let node = expect_ast_node(&clause, "cond clause", sources)?;
        if node.head.atom_name()? != "->" {
            return Err(QuotedSourceError::new("quoted `cond` body expects `->` clauses"));
        }
        let parts = node.tail.list_items()?;
        if parts.len() != 2 {
            return Err(QuotedSourceError::new(
                "quoted `cond` clause expects test list and body",
            ));
        }
        let tests = parts[0].list_items()?;
        if tests.len() != 1 {
            return Err(QuotedSourceError::new("quoted `cond` clause expects one test"));
        }
        clauses.push((
            decode_expr(occurrences, &tests[0], Some(span), sources)?,
            decode_expr(occurrences, &parts[1], Some(span), sources)?,
        ));
    }
    Ok(Spanned::new(Expr::Cond(clauses), span))
}

fn decode_with(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let Some((kw_cursor, binding_args)) = args.split_last() else {
        return Err(QuotedSourceError::new("quoted `with` expects bindings and a body"));
    };
    let entries = decode_keyword_entries(kw_cursor)?;
    let mut body = None;
    let mut else_clauses = Vec::new();
    for (key, value) in entries {
        match key.as_str() {
            "do" => body = Some(decode_expr(occurrences, &value, Some(span), sources)?),
            "else" => {
                else_clauses = value
                    .list_iter()
                    .map(|clause| decode_match_clause(occurrences, &clause?, sources))
                    .collect::<Result<Vec<_>, _>>()?;
            }
            other => {
                return Err(QuotedSourceError::new(format!(
                    "unsupported quoted `with` keyword `{other}`"
                )));
            }
        }
    }

    let mut bindings = Vec::new();
    for binding in binding_args {
        if let Some(node) = binding.ast_node(sources)?
            && node_head_is_atom_named(&node, "<-")?
        {
            let Some((head, expr)) = node.tail.list_pair()? else {
                return Err(QuotedSourceError::new(
                    "quoted `with` match binding expects pattern and expression",
                ));
            };
            let (pattern, guard) = decode_guarded_pattern(occurrences, &head, span, sources)?;
            bindings.push(WithBinding::Match {
                pattern,
                guard: guard.map(Box::new),
                expr: decode_expr(occurrences, &expr, Some(span), sources)?,
            });
            continue;
        }
        bindings.push(WithBinding::Bare(decode_expr(
            occurrences,
            binding,
            Some(span),
            sources,
        )?));
    }

    Ok(Spanned::new(
        Expr::With(
            bindings,
            Box::new(body.ok_or_else(|| QuotedSourceError::new("quoted `with` is missing `do`"))?),
            else_clauses,
        ),
        span,
    ))
}

fn decode_receive(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let entries = decode_keyword_entries(&args[0])?;
    let mut clauses = Vec::new();
    let mut after = None;
    for (key, value) in entries {
        match key.as_str() {
            "do" => {
                clauses = decode_clause_list_or_empty_block(occurrences, &value, "receive", sources)?;
            }
            "after" => {
                let after_items = value.list_items()?;
                let Some(clause) = after_items.first() else {
                    return Err(QuotedSourceError::new("quoted `receive after` is empty"));
                };
                after = Some(Box::new(decode_after_clause(occurrences, clause, sources)?));
            }
            other => {
                return Err(QuotedSourceError::new(format!(
                    "unsupported quoted `receive` keyword `{other}`"
                )));
            }
        }
    }
    Ok(Spanned::new(Expr::Receive { clauses, after }, span))
}

/// `try do … rescue … else … after … end`, judged the way Elixir judges it and
/// refused with Elixir's words: a `try` needs `do` and at least one of
/// `rescue`, `catch`, `else` and `after`; a section appears at most once;
/// `rescue` holds `->` clauses whose heads are one of the five rescue shapes;
/// `catch` holds `->` clauses of one head (a throw) or two (kind and value).
fn decode_try(
    occurrences: &mut LambdaOccurrences,
    sections: &QuotedSourceCursor,
    span: Span,
    form: TryForm,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let mut entries = decode_keyword_entries(sections)?;
    entries.retain(|(key, _)| !is_failure_key(key));
    if entries.len() == 1 {
        return Err(invalid_try(span, "missing :catch/:rescue/:after option in \"try\""));
    }
    let mut body = None;
    let mut rescue = None;
    let mut catch = None;
    let mut else_clauses = None;
    let mut after = None;
    for (key, value) in &entries {
        let taken = match key.as_str() {
            "do" => body
                .replace(decode_expr(occurrences, value, Some(span), sources)?)
                .is_some(),
            "rescue" => rescue
                .replace(decode_rescue_clauses(occurrences, value, span, form, sources)?)
                .is_some(),
            "else" => else_clauses
                .replace(decode_try_else_clauses(occurrences, value, span, form, sources)?)
                .is_some(),
            "after" => after
                .replace(Box::new(decode_expr(occurrences, value, Some(span), sources)?))
                .is_some(),
            "catch" => catch
                .replace(decode_catch_clauses(occurrences, value, span, form, sources)?)
                .is_some(),
            other => {
                return Err(QuotedSourceError::new(format!(
                    "unsupported quoted `try` keyword `{other}`"
                )));
            }
        };
        if taken {
            return Err(invalid_try(
                span,
                format!("duplicate \"{key}\" clauses given for \"try\""),
            ));
        }
    }
    let body = body.ok_or_else(|| invalid_try(span, "missing :do option in \"try\""))?;
    Ok(Spanned::new(
        Expr::Try {
            body: Box::new(body),
            rescue: rescue.unwrap_or_default(),
            catch: catch.unwrap_or_default(),
            else_clauses: else_clauses.unwrap_or_default(),
            after,
            form,
        },
        span,
    ))
}

fn invalid_try(span: Span, message: impl Into<String>) -> QuotedSourceError {
    QuotedSourceError::user(crate::diag::codes::PARSE_INVALID_TRY, Some(span), message)
}

/// A `catch` or `else` section that is not `->` clauses, named after the form
/// that wrote the `try`, as Elixir names it.
fn invalid_try_section(span: Span, section: &str, form: TryForm) -> QuotedSourceError {
    invalid_try(
        span,
        format!("expected -> clauses for :{section} in \"{}\"", form.keyword()),
    )
}

fn decode_try_else_clauses(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    try_span: Span,
    form: TryForm,
    sources: &SourceMap,
) -> Result<Vec<MatchClause>, QuotedSourceError> {
    let invalid_block = || invalid_try_section(try_span, "else", form);
    if !cursor.is_list_like() {
        return Err(invalid_block());
    }
    cursor
        .list_items()?
        .iter()
        .map(|clause| {
            let is_arrow = match clause.ast_node(sources)? {
                Some(node) => node_head_is_atom_named(&node, "->")?,
                None => false,
            };
            if !is_arrow {
                return Err(invalid_block());
            }
            decode_match_clause(occurrences, clause, sources)
        })
        .collect()
}

fn decode_rescue_clauses(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    try_span: Span,
    form: TryForm,
    sources: &SourceMap,
) -> Result<Vec<RescueClause>, QuotedSourceError> {
    let invalid_block = || {
        invalid_try(
            try_span,
            format!(
                "invalid \"rescue\" block in \"{}\", it expects \"pattern -> expr\" clauses",
                form.keyword()
            ),
        )
    };
    if !cursor.is_list_like() {
        return Err(invalid_block());
    }
    cursor
        .list_items()?
        .iter()
        .map(|clause| {
            let Some(node) = clause.ast_node(sources)? else {
                return Err(invalid_block());
            };
            if !node_head_is_atom_named(&node, "->")? {
                return Err(invalid_block());
            }
            let span = node.span.unwrap_or(try_span);
            let parts = node.tail.list_items()?;
            if parts.len() != 2 {
                return Err(QuotedSourceError::new("quoted clause expects pattern list and body"));
            }
            let heads = parts[0].list_items()?;
            let [head] = heads.as_slice() else {
                return Err(invalid_try(
                    span,
                    "expected one argument for \"rescue\" clauses (->) in \"try\"",
                ));
            };
            let (binding, exceptions) = decode_rescue_head(head, span, sources)?;
            Ok(RescueClause {
                binding,
                exceptions,
                body: decode_expr(occurrences, &parts[1], Some(span), sources)?,
                span,
            })
        })
        .collect()
}

fn decode_catch_clauses(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    try_span: Span,
    form: TryForm,
    sources: &SourceMap,
) -> Result<Vec<CatchClause>, QuotedSourceError> {
    let invalid_block = || invalid_try_section(try_span, "catch", form);
    if !cursor.is_list_like() {
        return Err(invalid_block());
    }
    cursor
        .list_items()?
        .iter()
        .map(|clause| {
            let Some(node) = clause.ast_node(sources)? else {
                return Err(invalid_block());
            };
            if !node_head_is_atom_named(&node, "->")? {
                return Err(invalid_block());
            }
            let span = node.span.unwrap_or(try_span);
            let parts = node.tail.list_items()?;
            if parts.len() != 2 {
                return Err(QuotedSourceError::new("quoted clause expects pattern list and body"));
            }
            let (heads, guard) = split_guarded_heads(&parts[0], sources)?;
            let (kind, value) = match heads.as_slice() {
                [value] => (
                    Spanned::new(Pattern::Atom("throw".to_string()), span),
                    decode_pattern(value, Some(span), sources)?,
                ),
                [kind, value] => (
                    decode_pattern(kind, Some(span), sources)?,
                    decode_pattern(value, Some(span), sources)?,
                ),
                _ => {
                    return Err(invalid_try(
                        span,
                        "expected one or two args for :catch clauses (->) in \"try\"",
                    ));
                }
            };
            Ok(CatchClause {
                kind,
                value,
                guard: guard
                    .map(|guard| decode_expr(occurrences, &guard, Some(span), sources))
                    .transpose()?,
                body: decode_expr(occurrences, &parts[1], Some(span), sources)?,
                span,
            })
        })
        .collect()
}

/// The heads of a clause and its guard: `a, b when g` is one `when` call whose
/// last argument is the guard and whose others are the heads.
fn split_guarded_heads(
    heads: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<(Vec<QuotedSourceCursor>, Option<QuotedSourceCursor>), QuotedSourceError> {
    let heads = heads.list_items()?;
    let [only] = heads.as_slice() else {
        return Ok((heads, None));
    };
    let Some(node) = only.ast_node(sources)? else {
        return Ok((heads, None));
    };
    if !node_head_is_atom_named(&node, "when")? {
        return Ok((heads, None));
    }
    let mut args = node.tail.list_items()?;
    let guard = args
        .pop()
        .ok_or_else(|| QuotedSourceError::new("quoted guarded clause expects a guard"))?;
    Ok((args, Some(guard)))
}

/// What a rescue head says: the variable it binds, if any, and the
/// exceptions it takes, each with the span of its name.
type RescueHead = (Option<Spanned<Var>>, Vec<Spanned<ModuleTarget>>);

/// The head of a rescue clause: `e`, `_`, `Alias`, `[A, B]`, `e in Alias` or
/// `e in [A, B]`. Anything else is refused with Elixir's words and the head
/// as the user wrote it.
fn decode_rescue_head(
    cursor: &QuotedSourceCursor,
    clause_span: Span,
    sources: &SourceMap,
) -> Result<RescueHead, QuotedSourceError> {
    let invalid = |span: Span| {
        invalid_try(
            span,
            format!(
                "invalid \"rescue\" clause. The clause should match on an alias, a variable or be in the \"var in [alias]\" format. Got: {}",
                source_text(sources, span)
            ),
        )
    };
    if cursor.is_list_like() {
        return Ok((
            None,
            rescue_exceptions(cursor, clause_span, sources)?.ok_or_else(|| invalid(clause_span))?,
        ));
    }
    if let Some(exception) = rescue_exception(cursor, clause_span, sources)? {
        return Ok((None, vec![exception]));
    }
    let Some(node) = cursor.ast_node(sources)? else {
        return Err(invalid(clause_span));
    };
    let span = node.span.unwrap_or(clause_span);
    if !node.tail.is_list_like() {
        return Ok((
            rescue_binding(cursor, span, sources)?.ok_or_else(|| invalid(span))?,
            Vec::new(),
        ));
    }
    let Some((left, right)) = rescue_in_operands(&node)? else {
        return Err(invalid(span));
    };
    let binding = rescue_binding(&left, span, sources)?.ok_or_else(|| invalid(span))?;
    let exceptions = if right.is_list_like() {
        rescue_exceptions(&right, span, sources)?
    } else {
        rescue_exception(&right, span, sources)?.map(|exception| vec![exception])
    };
    Ok((binding, exceptions.ok_or_else(|| invalid(span))?))
}

/// The operands of `left in right` in a rescue head, whether the operator is
/// still spelled `in` or source sugar already turned it into the
/// `Enum.member?(right, left)` call it stamps with the operator.
fn rescue_in_operands(
    node: &QuotedAstNode,
) -> Result<Option<(QuotedSourceCursor, QuotedSourceCursor)>, QuotedSourceError> {
    let args = node.tail.list_items()?;
    let [first, second] = args.as_slice() else {
        return Ok(None);
    };
    if node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM {
        return Ok((node.head.atom_name()? == "in").then(|| (first.clone(), second.clone())));
    }
    let stamped_in = match node.meta.meta_value(META_FROM_OPERATOR_KEY)? {
        Some(stamp) => stamp.atom_name()? == "in",
        None => false,
    };
    Ok(stamped_in.then(|| (second.clone(), first.clone())))
}

fn rescue_binding(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Option<Option<Spanned<Var>>>, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(None);
    };
    if node.tail.is_list_like() {
        return Ok(None);
    }
    let pattern = decode_pattern(cursor, Some(span), sources)?;
    Ok(match pattern.node {
        Pattern::Wildcard => Some(None),
        Pattern::Var(var) => Some(Some(Spanned::new(var, pattern.span))),
        _ => None,
    })
}

/// The exceptions of a `[A, B]` rescue list; `None` when an item names none.
fn rescue_exceptions(
    cursor: &QuotedSourceCursor,
    clause_span: Span,
    sources: &SourceMap,
) -> Result<Option<Vec<Spanned<ModuleTarget>>>, QuotedSourceError> {
    let mut exceptions = Vec::new();
    for item in cursor.list_items()? {
        let Some(exception) = rescue_exception(&item, clause_span, sources)? else {
            return Ok(None);
        };
        exceptions.push(exception);
    }
    Ok((!exceptions.is_empty()).then_some(exceptions))
}

/// One rescued exception with the span it was written at: an alias, or the
/// atom an alias became where the scope had moved past the definition's. An
/// atom carries no span, so it takes the head's.
fn rescue_exception(
    cursor: &QuotedSourceCursor,
    head_span: Span,
    sources: &SourceMap,
) -> Result<Option<Spanned<ModuleTarget>>, QuotedSourceError> {
    if let Some(module) = module_atom(cursor) {
        return Ok(Some(Spanned::new(ModuleTarget::Exact(module), head_span)));
    }
    if !is_alias(cursor, sources)? {
        return Ok(None);
    }
    let node = expect_ast_node(cursor, "rescue alias", sources)?;
    Ok(Some(Spanned::new(
        module_target(&node)?,
        node.span.unwrap_or(head_span),
    )))
}

fn source_text(sources: &SourceMap, span: Span) -> String {
    if span == Span::DUMMY {
        return String::new();
    }
    sources.code(span.source_version).bytes[span.start as usize..span.end as usize].to_string()
}

fn decode_lambda(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let occurrence = occurrences.next();
    let clauses = args
        .iter()
        .map(|clause| decode_lambda_clause(occurrences, clause, sources))
        .collect::<Result<Vec<_>, _>>()?;
    require_one_arity(&clauses, span)?;
    Ok(Spanned::new(Expr::Lambda { occurrence, clauses }, span))
}

/// An anonymous function has one arity, so it has a first clause and every
/// other clause takes as many arguments. Only a macro can build one with no
/// clauses; the parser refuses it in source text.
fn require_one_arity(clauses: &[LambdaClause], lambda: Span) -> Result<(), QuotedSourceError> {
    let Some((first, rest)) = clauses.split_first() else {
        return Err(QuotedSourceError::user(
            crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
            Some(lambda),
            "an anonymous function needs at least one clause",
        ));
    };
    let arity = first.params.len();
    let Some(odd) = rest.iter().find(|clause| clause.params.len() != arity) else {
        return Ok(());
    };
    Err(QuotedSourceError::user(
        crate::diag::codes::PARSE_INVALID_FUNCTION_DEFINITION,
        Some(odd.span),
        format!(
            "cannot mix clauses with different arities in anonymous functions: the first clause takes {arity}, this one takes {}",
            odd.params.len()
        ),
    ))
}

fn decode_quote(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let entries = decode_keyword_entries(&args[args.len() - 1])?;
    let Some((_, body)) = entries.into_iter().find(|(key, _)| key == "do") else {
        return Err(QuotedSourceError::new("quoted `quote` is missing `do` body"));
    };
    decode_quoted(occurrences, QuoteForm::Quote, body, span, sources)
}

fn decode_quoted(
    occurrences: &mut LambdaOccurrences,
    form: QuoteForm,
    body: QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let mut splices = Vec::new();
    collect_quoted_splices(occurrences, &body, sources, &mut splices)?;
    Ok(Spanned::new(Expr::Quote(form, body, splices), span))
}

/// Every `unquote(e)` inside a quote's body, each decoded as an ordinary
/// expression with the same `LambdaOccurrences` counter the rest of the
/// enclosing function uses, in the same depth-first order quote lowering
/// later walks the same cursor. Everything else in the body stays quoted
/// data, untouched, until the cursor or one of these splices is used.
fn collect_quoted_splices(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
    out: &mut Vec<Spanned<Expr>>,
) -> Result<(), QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return match cursor.root().value_kind() {
            fz_runtime::any_value::ValueKind::LIST => {
                for item in cursor.list_items()? {
                    collect_quoted_splices(occurrences, &item, sources, out)?;
                }
                Ok(())
            }
            fz_runtime::any_value::ValueKind::STRUCT => {
                for item in cursor.tuple_items()? {
                    collect_quoted_splices(occurrences, &item, sources, out)?;
                }
                Ok(())
            }
            _ => Ok(()),
        };
    };
    if !node.tail.is_list_like() {
        return Ok(()); // a bare variable mention, nothing to splice
    }
    let args = node.tail.list_items()?;
    if node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM {
        let name = node.head.atom_name()?;
        // An `unquote` inside a nested `quote` belongs to that quote.
        if name == "quote" {
            return Ok(());
        }
        if (name == "unquote" || name == "unquote_splicing") && args.len() == 1 {
            out.push(decode_expr(occurrences, &args[0], node.span, sources)?);
            return Ok(());
        }
    } else {
        collect_quoted_splices(occurrences, &node.head, sources, out)?;
    }
    for arg in &args {
        collect_quoted_splices(occurrences, arg, sources, out)?;
    }
    Ok(())
}

fn decode_map_expr(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    if args.len() == 1
        && let Some(node) = args[0].ast_node(sources)?
        && node_head_is_atom_named(&node, "|")?
    {
        let parts = node.tail.list_items()?;
        if parts.len() != 2 {
            return Err(QuotedSourceError::new(
                "quoted map update expects base and keyword list",
            ));
        }
        let base = decode_expr(occurrences, &parts[0], Some(span), sources)?;
        let entries = decode_expr_keyword_pairs(occurrences, &parts[1], Some(span), sources)?;
        return Ok(Spanned::new(Expr::MapUpdate(Box::new(base), entries), span));
    }

    let entries = args
        .iter()
        .map(|entry| decode_expr_pair(occurrences, entry, Some(span), sources))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Spanned::new(Expr::Map(entries), span))
}

fn decode_struct_expr(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let module = decode_module_target(&args[0], sources)?;
    let map = expect_ast_node(&args[1], "struct map payload", sources)?;
    if map.head.atom_name()? != "%{}" {
        return Err(QuotedSourceError::new("quoted struct payload must be a `%{}` node"));
    }
    let mut fields = Vec::new();
    for entry in map.tail.list_items()? {
        let (key, value) = decode_expr_pair(occurrences, &entry, Some(span), sources)?;
        let Expr::Atom(field) = key.node else {
            return Err(QuotedSourceError::new("quoted struct keys must be atoms"));
        };
        fields.push((field, value));
    }
    Ok(Spanned::new(Expr::Struct { module, fields }, span))
}

fn decode_bitstring_expr(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let mut fields = Vec::new();
    for field in args {
        if let Some(node) = field.ast_node(sources)?
            && node_head_is_atom_named(&node, "::")?
        {
            let parts = node.tail.list_items()?;
            if parts.len() != 2 {
                return Err(QuotedSourceError::new("quoted bitstring field expects value and spec"));
            }
            let field_span = node.span.unwrap_or(Span::DUMMY);
            fields.push(BitField {
                value: decode_expr(occurrences, &parts[0], Some(span), sources)?,
                spec: decode_bit_spec(&parts[1], field_span, sources)?,
            });
            continue;
        }
        let value = decode_expr(occurrences, field, Some(span), sources)?;
        let spec = match &value.node {
            Expr::Binary(bytes) => binary_literal_bit_spec(BitFieldSpec::default(), bytes.len(), false),
            _ => BitFieldSpec::default(),
        };
        fields.push(BitField { value, spec });
    }
    Ok(Spanned::new(Expr::Bitstring(fields), span))
}

fn decode_fn_ref_expr(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let node = expect_ast_node(cursor, "function reference payload", sources)?;
    if node.head.atom_name()? != "/" {
        return Err(QuotedSourceError::new("quoted `&` expects a `/` target"));
    }
    let parts = node.tail.list_items()?;
    if parts.len() != 2 {
        return Err(QuotedSourceError::new(
            "quoted function reference expects target and arity",
        ));
    }
    let name = decode_fn_ref_target(&parts[0], span, sources)?;
    let arity = parts[1].int_value()? as usize;
    Ok(Spanned::new(Expr::FnRef { name, arity }, span))
}

/// The function a capture names. `Mod.fun` is a call written without
/// parentheses, `{{:., _, [Mod, :fun]}, _, []}`, which is how `Macro.escape/1`
/// writes it, or the bare dot the parser writes; `Mod` is an alias or the
/// module's atom. Anything else is read as the expression it is.
fn decode_fn_ref_target(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<CallableName, QuotedSourceError> {
    let unsupported = || QuotedSourceError::new("unsupported quoted function-ref target");
    let read_as_expr = |cursor: &QuotedSourceCursor| {
        let target = decode_expr(&mut LambdaOccurrences::default(), cursor, Some(span), sources)?;
        CallableName::from_expr(&target.node).ok_or_else(unsupported)
    };
    let Some(node) = cursor.ast_node(sources)? else {
        return read_as_expr(cursor);
    };
    let Some(dot) = node
        .head
        .ast_node(sources)?
        .filter(|_| node.tail.list_len().is_ok_and(|len| len == 0))
    else {
        return read_as_expr(cursor);
    };
    if dot.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM || dot.head.atom_name()? != "." {
        return read_as_expr(cursor);
    }
    let parts = dot.tail.list_items()?;
    let [module, function] = parts.as_slice() else {
        return read_as_expr(cursor);
    };
    let name = function.atom_name()?.to_string();
    match module_atom(module) {
        Some(module) => Ok(CallableName {
            module: Some(crate::ast::ModuleTarget::Exact(module)),
            name,
        }),
        None => {
            let module = decode_expr(&mut LambdaOccurrences::default(), module, Some(span), sources)?;
            let target = Spanned::new(Expr::Field(Box::new(module), name), span);
            CallableName::from_expr(&target.node).ok_or_else(unsupported)
        }
    }
}

fn decode_match_clause(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<MatchClause, QuotedSourceError> {
    let node = expect_ast_node(cursor, "match clause", sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    if node.head.atom_name()? != "->" {
        return Err(QuotedSourceError::new("quoted clause expects a `->` head"));
    }
    let parts = node.tail.list_items()?;
    if parts.len() != 2 {
        return Err(QuotedSourceError::new("quoted clause expects pattern list and body"));
    }
    let patterns = parts[0].list_items()?;
    if patterns.len() != 1 {
        return Err(QuotedSourceError::new("quoted match clause expects one pattern"));
    }
    let (pattern, guard) = decode_guarded_pattern(occurrences, &patterns[0], span, sources)?;
    Ok(MatchClause {
        pattern,
        guard,
        body: decode_expr(occurrences, &parts[1], Some(span), sources)?,
        span,
    })
}

/// One pattern and the guard it may carry: `pattern when guard`, as a clause
/// of `case` or a `<-` of `with` writes it.
fn decode_guarded_pattern(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<(Spanned<Pattern>, Option<Spanned<Expr>>), QuotedSourceError> {
    let when = match cursor.ast_node(sources)? {
        Some(node) if node_head_is_atom_named(&node, "when")? => node,
        _ => return Ok((decode_pattern(cursor, Some(span), sources)?, None)),
    };
    let args = when.tail.list_items()?;
    if args.len() != 2 {
        return Err(QuotedSourceError::new(
            "quoted guarded clause expects pattern and guard",
        ));
    }
    Ok((
        decode_pattern(&args[0], Some(span), sources)?,
        Some(decode_expr(occurrences, &args[1], Some(span), sources)?),
    ))
}

fn decode_after_clause(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<AfterClause, QuotedSourceError> {
    let node = expect_ast_node(cursor, "after clause", sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    if node.head.atom_name()? != "->" {
        return Err(QuotedSourceError::new("quoted `after` clause expects `->`"));
    }
    let parts = node.tail.list_items()?;
    if parts.len() != 2 {
        return Err(QuotedSourceError::new("quoted `after` clause expects timeout and body"));
    }
    let patterns = parts[0].list_items()?;
    if patterns.len() != 1 {
        return Err(QuotedSourceError::new(
            "quoted `after` clause expects one timeout expression",
        ));
    }
    Ok(AfterClause {
        timeout: decode_expr(occurrences, &patterns[0], Some(span), sources)?,
        body: decode_expr(occurrences, &parts[1], Some(span), sources)?,
        span,
    })
}

fn decode_lambda_clause(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<LambdaClause, QuotedSourceError> {
    let node = expect_ast_node(cursor, "lambda clause", sources)?;
    let span = node.span.unwrap_or(Span::DUMMY);
    if node.head.atom_name()? != "->" {
        return Err(QuotedSourceError::new("quoted lambda clause expects `->`"));
    }
    let parts = node.tail.list_items()?;
    if parts.len() != 2 {
        return Err(QuotedSourceError::new("quoted lambda clause expects params and body"));
    }
    let params_root = parts[0].list_items()?;
    let (params, guard) = if params_root.len() == 1 {
        if let Some(when) = params_root[0].ast_node(sources)?
            && node_head_is_atom_named(&when, "when")?
        {
            let args = when.tail.list_items()?;
            let Some((guard_cursor, param_cursors)) = args.split_last() else {
                return Err(QuotedSourceError::new("quoted guarded lambda clause is empty"));
            };
            let params = param_cursors
                .iter()
                .map(|param| decode_pattern(param, Some(span), sources))
                .collect::<Result<Vec<_>, _>>()?;
            let guard = decode_expr(occurrences, guard_cursor, Some(span), sources)?;
            (params, Some(guard))
        } else {
            (
                params_root
                    .iter()
                    .map(|param| decode_pattern(param, Some(span), sources))
                    .collect::<Result<Vec<_>, _>>()?,
                None,
            )
        }
    } else {
        (
            params_root
                .iter()
                .map(|param| decode_pattern(param, Some(span), sources))
                .collect::<Result<Vec<_>, _>>()?,
            None,
        )
    };
    Ok(LambdaClause {
        params,
        guard,
        body: decode_expr(occurrences, &parts[1], Some(span), sources)?,
        span,
    })
}

fn decode_map_pattern(
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let entries = args
        .iter()
        .map(|entry| decode_pattern_pair(entry, Some(span), sources))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Spanned::new(Pattern::Map(entries), span))
}

/// The key a struct keeps its module under.
const STRUCT_KEY: &str = "__struct__";

/// `%m{f: p}` is the map pattern `%{__struct__: m, f: p}` whose `__struct__`
/// is also an atom, as Elixir guards it: `m` is a variable, `_` or a pin.
fn decode_struct_binder_pattern(
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let module = decode_pattern(&args[0], Some(span), sources)?;
    let Pattern::Map(mut entries) = decode_map_pattern(&expect_struct_payload(&args[1], sources)?, span, sources)?.node
    else {
        unreachable!("decode_map_pattern builds a map pattern");
    };
    let atom_module = Spanned::new(
        Pattern::Both(Box::new(module), Box::new(Spanned::new(Pattern::AnyAtom, span))),
        span,
    );
    entries.insert(
        0,
        (Spanned::new(Pattern::Atom(STRUCT_KEY.to_string()), span), atom_module),
    );
    Ok(Spanned::new(Pattern::Map(entries), span))
}

/// Whether a pattern's struct name stands for whatever module the value has: a
/// variable, `_` or a pin.
fn binds_struct_name(name: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(node) = name.ast_node(sources)? else {
        return Ok(false);
    };
    Ok(!node.tail.is_list_like() || node_head_is_atom_named(&node, "^")?)
}

fn struct_name_refusal(
    expected: &str,
    name: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<QuotedSourceError, QuotedSourceError> {
    Ok(QuotedSourceError::user(
        crate::diag::codes::PARSE_STRUCT_NAME,
        Some(span),
        format!("{expected}, got: {}", struct_name_written(name, sources)?),
    ))
}

/// What a refused `%name{}` put in the name's place: a variable's name, a call
/// as the source wrote it, or a literal as `inspect` prints it.
fn struct_name_written(name: &QuotedSourceCursor, sources: &SourceMap) -> Result<String, QuotedSourceError> {
    let Some(node) = name.ast_node(sources)? else {
        return name.inspect();
    };
    if !node.tail.is_list_like() {
        return Ok(node.head.atom_name()?.to_string());
    }
    Ok(source_text(sources, node.span.unwrap_or(Span::DUMMY)))
}

/// The entries of a struct's `%{}` payload.
fn expect_struct_payload(
    payload: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Vec<QuotedSourceCursor>, QuotedSourceError> {
    expect_ast_node(payload, "struct pattern payload", sources)?
        .tail
        .list_items()
}

/// Whether a `%` node's second operand is the `%{}` map a struct names its
/// fields in, which is what tells `%m{}` from the `%` operator.
fn is_struct_payload(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(false);
    };
    node_head_is_atom_named(&node, "%{}")
}

fn decode_struct_pattern(
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let module = decode_module_target(&args[0], sources)?;
    let map = expect_ast_node(&args[1], "struct pattern payload", sources)?;
    if map.head.atom_name()? != "%{}" {
        return Err(QuotedSourceError::new("quoted struct pattern payload must be `%{}`"));
    }
    let mut fields = Vec::new();
    for entry in map.tail.list_items()? {
        let (key, value) = decode_pattern_pair(&entry, Some(span), sources)?;
        let Pattern::Atom(field) = key.node else {
            return Err(QuotedSourceError::new("quoted struct pattern keys must be atoms"));
        };
        fields.push((field, value));
    }
    Ok(Spanned::new(Pattern::Struct { module, fields }, span))
}

/// A STRING LITERAL segment is a binary, not the integer field default.
///
/// Quoted source represents an unsuffixed string field as the raw binary value,
/// with no `:: binary` node to carry its type. This is the one place that turns
/// that source shape into the binary field spec used by both construction and
/// matching.
///
/// A construction consumes the whole source binary when size is absent. A
/// pattern may put another field after the literal, so it needs the literal's
/// byte length made explicit. An authored size remains authoritative.
fn binary_literal_bit_spec(mut spec: BitFieldSpec, byte_len: usize, size_when_missing: bool) -> BitFieldSpec {
    if spec.size.is_some() {
        return spec;
    }
    spec.ty = BitType::Binary;
    if size_when_missing {
        // BYTES, not bits: a `binary` segment's size is in units of 8, which is
        // what `binary-size(1)` means for one byte.
        spec.size = Some(BitSize::Literal(byte_len as u32));
    }
    spec
}

/// A `binary` segment whose value is already known has the length of that
/// value: a literal is as long as its bytes, and a pinned variable as long as
/// the binary it holds. An authored size stays authoritative.
pub(super) fn sized_for_known_binary(value: &Pattern, spec: BitFieldSpec) -> BitFieldSpec<PatternBitSize> {
    match value {
        Pattern::Binary(bytes) => binary_literal_bit_spec(spec, bytes.len(), true).into(),
        Pattern::Pinned(name) if spec.ty == BitType::Binary && spec.size.is_none() => {
            let mut spec = BitFieldSpec::<PatternBitSize>::from(spec);
            spec.size = Some(PatternBitSize::ByteSizeOf(name.clone()));
            spec
        }
        _ => spec.into(),
    }
}

/// The bitstring pattern over `fields`, built once for every source form that
/// makes one (`<<...>>` and `<>`). A literal binary segment is the integer
/// fields its bytes spell: the pattern tests `<<"ab">>` exactly as it tests
/// `<<0x6162 :: 16>>`, so everything downstream sees only integer and binary
/// fields.
pub(super) fn bitstring_pattern(fields: Vec<PatternField>, span: Span) -> Spanned<Pattern> {
    let fields = fields.into_iter().flat_map(literal_as_integer_fields).collect();
    Spanned::new(Pattern::Bitstring(fields), span)
}

/// The integer fields of a `binary` field whose value is a literal exactly as
/// long as the field's size, as `binary_literal_fields`; any other field is
/// returned as it is.
fn literal_as_integer_fields(field: PatternField) -> Vec<PatternField> {
    let Pattern::Binary(bytes) = &field.value.node else {
        return vec![field];
    };
    let spec = &field.spec;
    let whole_literal = spec.ty == BitType::Binary
        && spec.unit.is_none()
        && matches!(spec.size, Some(PatternBitSize::Literal(len)) if len as usize == bytes.len());
    if !whole_literal {
        return vec![field];
    }
    crate::ast::binary_literal_fields(bytes, field.value.span)
}

pub(super) fn decode_bitstring_pattern(
    args: &[QuotedSourceCursor],
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let mut fields = Vec::new();
    for field in args {
        if let Some(node) = field.ast_node(sources)?
            && node_head_is_atom_named(&node, "::")?
        {
            let parts = node.tail.list_items()?;
            if parts.len() != 2 {
                return Err(QuotedSourceError::new(
                    "quoted bitstring pattern field expects value and spec",
                ));
            }
            let field_span = node.span.unwrap_or(Span::DUMMY);
            let value = decode_pattern(&parts[0], Some(span), sources)?;
            let spec = sized_for_known_binary(&value.node, decode_bit_spec(&parts[1], field_span, sources)?);
            fields.push(BitField { value, spec });
            continue;
        }
        let value = decode_pattern(field, Some(span), sources)?;
        let spec = sized_for_known_binary(&value.node, BitFieldSpec::default());
        fields.push(BitField { value, spec });
    }
    Ok(bitstring_pattern(fields, span))
}

fn decode_negative_pattern(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let decoded = decode_pattern(cursor, Some(span), sources)?;
    match decoded.node {
        Pattern::Int(value) => Ok(Spanned::new(Pattern::Int(-value), span)),
        Pattern::Float(value) => Ok(Spanned::new(Pattern::Float(-value), span)),
        other => Err(QuotedSourceError::new(format!(
            "quoted negative pattern expects a number, got {:?}",
            other
        ))),
    }
}

fn decode_list_expr(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let items = cursor.list_items()?;
    let (items, tail) = split_improper_list(occurrences, items, span, sources)?;
    Ok(Spanned::new(
        Expr::List(
            decode_exprs(occurrences, &items, Some(span), sources)?,
            tail.map(Box::new),
        ),
        span,
    ))
}

fn decode_list_pattern(
    cursor: &QuotedSourceCursor,
    span: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let items = cursor.list_items()?;
    let (items, tail) = split_improper_pattern_list(items, span, sources)?;
    Ok(Spanned::new(
        Pattern::List(
            items
                .iter()
                .map(|item| decode_pattern(item, Some(span), sources))
                .collect::<Result<Vec<_>, _>>()?,
            tail.map(Box::new),
        ),
        span,
    ))
}

fn split_improper_list(
    occurrences: &mut LambdaOccurrences,
    items: Vec<QuotedSourceCursor>,
    span: Span,
    sources: &SourceMap,
) -> Result<(Vec<QuotedSourceCursor>, Option<Spanned<Expr>>), QuotedSourceError> {
    let Some((last, prefix)) = items.split_last() else {
        return Ok((Vec::new(), None));
    };
    if let Some(node) = last.ast_node(sources)?
        && node_head_is_atom_named(&node, "|")?
    {
        let parts = node.tail.list_items()?;
        if parts.len() != 2 {
            return Err(QuotedSourceError::new(
                "quoted improper list marker expects head and tail",
            ));
        }
        let mut heads = prefix.to_vec();
        heads.push(parts[0].clone());
        return Ok((heads, Some(decode_expr(occurrences, &parts[1], Some(span), sources)?)));
    }
    Ok((items, None))
}

fn split_improper_pattern_list(
    items: Vec<QuotedSourceCursor>,
    span: Span,
    sources: &SourceMap,
) -> Result<(Vec<QuotedSourceCursor>, Option<Spanned<Pattern>>), QuotedSourceError> {
    let Some((last, prefix)) = items.split_last() else {
        return Ok((Vec::new(), None));
    };
    if let Some(node) = last.ast_node(sources)?
        && node_head_is_atom_named(&node, "|")?
    {
        let parts = node.tail.list_items()?;
        if parts.len() != 2 {
            return Err(QuotedSourceError::new(
                "quoted improper pattern list marker expects head and tail",
            ));
        }
        let mut heads = prefix.to_vec();
        heads.push(parts[0].clone());
        return Ok((heads, Some(decode_pattern(&parts[1], Some(span), sources)?)));
    }
    Ok((items, None))
}

fn decode_exprs(
    occurrences: &mut LambdaOccurrences,
    args: &[QuotedSourceCursor],
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<Vec<Spanned<Expr>>, QuotedSourceError> {
    args.iter()
        .map(|arg| decode_expr(occurrences, arg, fallback_span, sources))
        .collect::<Result<Vec<_>, _>>()
}

fn decode_expr_pair(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<(Spanned<Expr>, Spanned<Expr>), QuotedSourceError> {
    let items = cursor.tuple_items()?;
    if items.len() != 2 {
        return Err(QuotedSourceError::new("quoted pair expects a 2-tuple"));
    }
    Ok((
        decode_expr(occurrences, &items[0], fallback_span, sources)?,
        decode_expr(occurrences, &items[1], fallback_span, sources)?,
    ))
}

fn decode_pattern_pair(
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<(Spanned<Pattern>, Spanned<Pattern>), QuotedSourceError> {
    let items = cursor.tuple_items()?;
    if items.len() != 2 {
        return Err(QuotedSourceError::new("quoted pair expects a 2-tuple"));
    }
    Ok((
        decode_pattern(&items[0], fallback_span, sources)?,
        decode_pattern(&items[1], fallback_span, sources)?,
    ))
}

fn decode_expr_keyword_pairs(
    occurrences: &mut LambdaOccurrences,
    cursor: &QuotedSourceCursor,
    fallback_span: Option<Span>,
    sources: &SourceMap,
) -> Result<Vec<ExprPair>, QuotedSourceError> {
    cursor
        .list_iter()
        .map(|entry| decode_expr_pair(occurrences, &entry?, fallback_span, sources))
        .collect::<Result<Vec<_>, _>>()
}

fn decode_keyword_entries(cursor: &QuotedSourceCursor) -> Result<Vec<(String, QuotedSourceCursor)>, QuotedSourceError> {
    let mut out = Vec::new();
    for entry in cursor.list_iter() {
        let entry = entry?;
        if entry.tuple_arity() != Some(2) {
            return Err(QuotedSourceError::new("quoted keyword entry expects a 2-tuple"));
        }
        out.push((entry.tuple_item(0)?.atom_name()?.to_string(), entry.tuple_item(1)?));
    }
    Ok(out)
}

/// The `do:` entry of a quoted keyword list, if the cursor is a keyword
/// list at all and carries one. `decode_named_expr` asks this before
/// handing a call named `if`/`case`/`cond`/`with`/`receive`/`quote` to its
/// decoder: those decoders assume their trailing argument already has this
/// shape, so a call that doesn't reach it — a bare value where a keyword
/// list belongs, or a keyword list with no `do:` — is not that special
/// form, whatever its name, and falls through to the ordinary call it
/// looks like instead.
fn quoted_do_entry(cursor: &QuotedSourceCursor) -> Option<QuotedSourceCursor> {
    decode_keyword_entries(cursor)
        .ok()?
        .into_iter()
        .find(|(key, _)| key == "do")
        .map(|(_, value)| value)
}

/// Whether a quoted value is shaped like a `->` clause list: `case`,
/// `cond` and `receive` all quote their `do:` body this way, either as an
/// actual list or, for an empty `do ... end`, as `{:__block__, [], []}`
/// (see `decode_clause_list_or_empty_block`). A `do:` value that is
/// neither — a bare literal, say — means the call only looks like the
/// special form; `decode_named_expr` treats it as the ordinary call it
/// actually is rather than handing it to a decoder built to assume a
/// clause list is already there.
fn quoted_clause_list_shaped(cursor: &QuotedSourceCursor, sources: &SourceMap) -> bool {
    cursor.is_list_like()
        || matches!(cursor.ast_node(sources), Ok(Some(node)) if node.head.atom_name().is_ok_and(|name| name == "__block__"))
}

pub(super) fn decode_module_target(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<crate::ast::ModuleTarget, QuotedSourceError> {
    if let Some(module) = module_atom(cursor) {
        return Ok(crate::ast::ModuleTarget::Exact(module));
    }
    let node = expect_ast_node(cursor, "module alias", sources)?;
    if node.head.atom_name()? != "__aliases__" {
        return Err(QuotedSourceError::new("quoted module path expects an __aliases__ node"));
    }
    module_target(&node)
}

/// What an `__aliases__` node names: what its `alias:` metadata records, as
/// Elixir's `elixir_aliases:expand/4` reads it, or the name as written when
/// no `quote` recorded anything.
pub(super) fn module_target(node: &QuotedAstNode) -> Result<ModuleTarget, QuotedSourceError> {
    let name = alias_from_args(&node.tail.list_items()?)?;
    let Some(recorded) = node.meta.meta_value(META_ALIAS_KEY)? else {
        return Ok(ModuleTarget::Unresolved(name));
    };
    if recorded.atom_name().is_ok_and(|recorded| recorded == "false") {
        return Ok(ModuleTarget::Quoted {
            name,
            expansion: node.meta.var_counter()?,
        });
    }
    module_atom(&recorded)
        .map(ModuleTarget::Exact)
        .ok_or_else(|| QuotedSourceError::new("`alias:` metadata is a module or `false`"))
}

/// The variable a pin names. Only a variable holds a value from before the
/// match, so anything else after `^` is refused in Elixir's words, with the pin
/// as the source wrote it: by now `__MODULE__` is the atom it stands for.
fn decode_pinned(
    operand: &QuotedSourceCursor,
    pin: Span,
    sources: &SourceMap,
) -> Result<Spanned<Pattern>, QuotedSourceError> {
    let names_a_variable = operand.ast_node(sources)?.is_some_and(|node| !node.tail.is_list_like());
    let (span, message) = if names_a_variable {
        let decoded = decode_pattern(operand, Some(pin), sources)?;
        match decoded.node {
            Pattern::Var(var) => return Ok(Spanned::new(Pattern::Pinned(var), pin)),
            _ => (decoded.span, PINNED_UNDERSCORE.to_string()),
        }
    } else {
        let written = source_text(sources, pin);
        (
            pin,
            format!("invalid argument for unary operator ^, expected an existing variable, got: {written}"),
        )
    };
    Err(QuotedSourceError::user(
        crate::diag::codes::PARSE_INVALID_PIN,
        Some(span),
        message,
    ))
}

fn quoted_type_expr_body(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<TypeExprBody, QuotedSourceError> {
    Ok(TypeExprBody(token_payload::decode_tokens(cursor, sources)?))
}

/// Whether a token may name a spec head: a reserved-word operator or an
/// operator symbol. `when`, `<-`, `//`, `=`, `|` and `::` are syntax, not
/// function names, as in Elixir; `^`, `@` and `&` only open forms.
fn spec_operator_name(tok: &Tok) -> Option<&'static str> {
    let reserved_word = keyword_spelling(tok).is_some();
    let word_operator = matches!(tok, Tok::Not | Tok::And | Tok::Or | Tok::In);
    let syntax = matches!(
        tok,
        Tok::LArrow | Tok::SlashSlash | Tok::Eq | Tok::Bar | Tok::ColonColon | Tok::Caret | Tok::At | Tok::Amp
    );
    if syntax || (reserved_word && !word_operator) {
        return None;
    }
    function_name(tok)
}

/// The name a `@spec name(...)` head opens with, when the head is exactly that
/// call: a name, then a parenthesised parameter list that ends the head.
fn spec_call_name(head: &[Token]) -> Option<String> {
    let name = match &head.first()?.tok {
        Tok::Ident(name) => name.clone(),
        tok => spec_operator_name(tok)?.to_string(),
    };
    if !matches!(head.get(1)?.tok, Tok::LParen) {
        return None;
    }
    let mut depth = 0_i32;
    for (index, token) in head.iter().enumerate().skip(1) {
        depth += bracket_depth_change(&token.tok);
        if depth == 0 {
            return (index + 1 == head.len()).then_some(name);
        }
    }
    None
}

fn bracket_depth_change(tok: &Tok) -> i32 {
    match tok {
        Tok::LParen | Tok::LBrack | Tok::LBrace | Tok::PercentLBrace | Tok::LBitstr => 1,
        Tok::RParen | Tok::RBrack | Tok::RBrace | Tok::RBitstr => -1,
        _ => 0,
    }
}

/// Where an infix head splits: the top-level operator that binds loosest, as
/// the front door's parser would make it the root of the expression. Of equal
/// operators a left-associative one splits at the last, a right-associative
/// one at the first.
fn infix_split(head: &[Token]) -> Option<usize> {
    let mut depth = 0_i32;
    let mut loosest: Option<(usize, u8, u8)> = None;
    for (index, token) in head.iter().enumerate() {
        let at_top = depth == 0;
        depth += bracket_depth_change(&token.tok);
        let Some((left, right)) = infix_binding_power(&token.tok) else {
            continue;
        };
        let after_operand = index > 0 && !is_operator_token(&head[index - 1].tok);
        if !at_top || !after_operand {
            continue;
        }
        let looser = match loosest {
            None => true,
            Some((_, best, _)) if left < best => true,
            Some((_, best, best_right)) => left == best && best_right > best,
        };
        // A left-associative tie (`a - b - c`) splits at the later operator, a
        // right-associative one (`a ++ b ++ c`) at the first.
        if looser {
            loosest = Some((index, left, right));
        }
    }
    loosest.map(|(index, _, _)| index)
}

/// Whether a token is an operator, so that a `-` after it is unary.
fn is_operator_token(tok: &Tok) -> bool {
    infix_binding_power(tok).is_some() || matches!(tok, Tok::Not | Tok::Bang)
}

fn spec_head_error(span: Span, message: &str) -> QuotedSourceError {
    QuotedSourceError::user(crate::diag::codes::PARSE_EXPECTED_TOKEN, Some(span), message)
}

fn operand_body(operand: &[Token], span: Span, message: &str) -> Result<TypeExprBody, QuotedSourceError> {
    if operand.is_empty() {
        return Err(spec_head_error(span, message));
    }
    Ok(TypeExprBody(operand.to_vec()))
}

/// The name and parameter types an `@spec` head declares: a call
/// `name(T1, T2)`, an infix `T1 <op> T2`, or `not T` / `! T`.
fn decode_spec_head(head: &[Token], head_span: Span) -> Result<(String, Vec<TypeExprBody>), QuotedSourceError> {
    let expected = "expected `@spec name(`, `@spec T1 <op> T2` or `@spec not T`";
    if let Some(name) = spec_call_name(head) {
        let mut params = FragmentCursor::new(&head[2..head.len() - 1]);
        return Ok((name, spec_call_params(&mut params)?));
    }
    if let Some(split) = infix_split(head) {
        let operator = &head[split];
        let name = spec_operator_name(&operator.tok).ok_or_else(|| spec_head_error(operator.span, expected))?;
        let left = operand_body(
            &head[..split],
            head_span,
            "expected type expression before operator in @spec",
        )?;
        let right = operand_body(
            &head[split + 1..],
            operator.span,
            "expected type expression after operator in @spec",
        )?;
        return Ok((name.to_string(), vec![left, right]));
    }
    match head.split_first() {
        Some((operator, operand)) if matches!(operator.tok, Tok::Not | Tok::Bang) => {
            let name = function_name(&operator.tok).expect("`not` and `!` name functions");
            let operand = operand_body(
                operand,
                operator.span,
                "expected type expression after operator in @spec",
            )?;
            Ok((name.to_string(), vec![operand]))
        }
        _ => Err(spec_head_error(head_span, expected)),
    }
}

fn spec_call_params(params: &mut FragmentCursor<'_>) -> Result<Vec<TypeExprBody>, QuotedSourceError> {
    let mut bodies = Vec::new();
    if matches!(params.peek(), Tok::Eof) {
        return Ok(bodies);
    }
    loop {
        let span = params.current_span();
        let tokens = params.collect_type_tokens(TypeTokenBoundary::SpecParam);
        if tokens.is_empty() {
            return Err(spec_head_error(span, "expected type expression in @spec param list"));
        }
        bodies.push(TypeExprBody(tokens));
        if !params.eat_comma() {
            return Ok(bodies);
        }
    }
}

pub(crate) fn decode_spec_decl(
    payload: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<SpecDecl, QuotedSourceError> {
    let tokens = token_payload::decode_tokens(payload, sources)?;
    let mut parser = FragmentCursor::new(&tokens);
    let head_span = parser.current_span();
    let head = parser.collect_type_tokens(TypeTokenBoundary::SpecHead);
    let (name, param_body_tokens) = decode_spec_head(&head, head_span)?;

    parser.expect_colon_colon("`::` in @spec")?;
    let result_span = parser.current_span();
    let result_body_tokens = parser.collect_type_tokens(TypeTokenBoundary::TypeBody);
    if result_body_tokens.is_empty() {
        return Err(QuotedSourceError::user(
            crate::diag::codes::PARSE_EXPECTED_TOKEN,
            Some(result_span),
            "expected result type expression after `::` in @spec",
        ));
    }

    let mut constraints = Vec::new();
    if parser.eat_when() {
        loop {
            let var_span = parser.current_span();
            let (var, kw_colon) = match parser.bump() {
                Some(Tok::Ident(name)) => (name.clone(), false),
                Some(Tok::KwKey(name)) => (name.clone(), true),
                Some(other) => {
                    return Err(QuotedSourceError::user(
                        crate::diag::codes::PARSE_EXPECTED_TOKEN,
                        Some(var_span),
                        format!("expected type variable after `when`, got {:?}", other),
                    ));
                }
                None => {
                    return Err(QuotedSourceError::user(
                        crate::diag::codes::PARSE_EXPECTED_TOKEN,
                        Some(var_span),
                        "expected type variable after `when`",
                    ));
                }
            };
            if !kw_colon {
                parser.expect_colon("`:` after constrained type variable")?;
            }
            let body_span = parser.current_span();
            let body = parser.collect_type_tokens(TypeTokenBoundary::Constraint);
            if body.is_empty() {
                return Err(QuotedSourceError::user(
                    crate::diag::codes::PARSE_EXPECTED_TOKEN,
                    Some(body_span),
                    format!("expected constraint type expression after `{}:`", var),
                ));
            }
            constraints.push((var, TypeExprBody(body)));
            if !parser.eat_comma() {
                break;
            }
        }
    }

    parser.expect_eof("end of @spec")?;
    Ok(SpecDecl {
        name,
        item: 0,
        param_body_tokens,
        result_body_tokens: TypeExprBody(result_body_tokens),
        constraints,
    })
}

/// `field_span` brackets the whole `value :: spec` bitstring field. It is the
/// fallback error span for a bare-literal modifier (`3.14`, `[1]`, a 2-tuple),
/// since frontdoor quotes literals without their own span metadata (only
/// call/var nodes carry one). A modifier shaped as a node -- `size(...)`,
/// `unit(...)`, a variable, or an unsupported name-with-args -- carries its own
/// `__fz_span__`, and `apply_bit_spec_modifier` threads that tighter node span
/// through to the error instead.
fn decode_bit_spec(
    cursor: &QuotedSourceCursor,
    field_span: Span,
    sources: &SourceMap,
) -> Result<BitFieldSpec, QuotedSourceError> {
    let mut spec = BitFieldSpec::default();
    apply_bit_spec_modifier(cursor, &mut spec, field_span, sources)?;
    Ok(spec)
}

fn apply_bit_spec_modifier(
    cursor: &QuotedSourceCursor,
    spec: &mut BitFieldSpec,
    field_span: Span,
    sources: &SourceMap,
) -> Result<(), QuotedSourceError> {
    if let Some(node) = cursor.ast_node(sources)? {
        let node_span = node.span.unwrap_or(Span::DUMMY);
        let args = if node.tail.is_list_like() {
            node.tail.list_items()?
        } else {
            Vec::new()
        };
        return match node.head.atom_name()?.as_str() {
            "-" if args.len() == 2 => {
                apply_bit_spec_modifier(&args[0], spec, field_span, sources)?;
                apply_bit_spec_modifier(&args[1], spec, field_span, sources)
            }
            "size" if args.len() == 1 => {
                spec.size = Some(decode_bit_size(&args[0], node_span, sources)?);
                Ok(())
            }
            "unit" if args.len() == 1 => {
                spec.unit = Some(decode_bit_unit(&args[0], node_span)?);
                Ok(())
            }
            name if args.is_empty() => apply_bit_modifier_name(spec, name, node_span),
            other => Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_BITSTRING_BAD_MODIFIER,
                Some(node_span),
                format!("unsupported quoted bit-spec modifier `{other}`"),
            )),
        };
    }

    match cursor.root().value_kind() {
        fz_runtime::any_value::ValueKind::INT => {
            let raw = cursor.int_value()?;
            let size = u32::try_from(raw).map_err(|_| {
                QuotedSourceError::user(
                    crate::diag::codes::PARSE_BITSTRING_BAD_SIZE,
                    Some(field_span),
                    format!("bitstring size literal must fit in u32, got {raw}"),
                )
            })?;
            spec.size = Some(BitSize::Literal(size));
            Ok(())
        }
        fz_runtime::any_value::ValueKind::ATOM => apply_bit_modifier_name(spec, &cursor.atom_name()?, field_span),
        fz_runtime::any_value::ValueKind::BITSTRING | fz_runtime::any_value::ValueKind::BINVIEW => {
            apply_bit_modifier_name(spec, &cursor.utf8_binary_text()?, field_span)
        }
        // Reachable from valid source: a bitstring segment's `::` modifier is
        // parsed as a fully generic expr (frontdoor `parse_bitstring_literal`),
        // so a float literal (`<<x :: 3.14>>`), a list literal (`<<x :: [1]>>`,
        // including `nil`/`[]`), or a bare 2-element tuple literal
        // (`<<x :: {1, 2}>>` -- Elixir represents exactly-2-tuples as a raw
        // struct rather than wrapping them in a `{}` call node) all land here
        // with none of INT/ATOM/BITSTRING/BINVIEW. Every other modifier shape
        // (calls, atoms with args, N-tuples with N != 2) is caught earlier by
        // the `ast_node()` arm above. This is a plain user typo, not an
        // internal-compiler-bug shape. None of these literal kinds carry their
        // own span (frontdoor quotes bare literals unwrapped), so `field_span`
        // -- the enclosing `value :: spec` field -- is the tightest bracket
        // available.
        other => Err(QuotedSourceError::user(
            crate::diag::codes::PARSE_BITSTRING_BAD_MODIFIER,
            Some(field_span),
            format!("unsupported bitstring modifier value of kind {:?}", other),
        )),
    }
}

/// `error_span` is the tightest span the caller has for this modifier: the
/// enclosing `size(...)` call construct when reached from the `size` branch,
/// so a bad size argument points at the modifier itself.
fn decode_bit_size(
    cursor: &QuotedSourceCursor,
    error_span: Span,
    sources: &SourceMap,
) -> Result<BitSize, QuotedSourceError> {
    if let Ok(value) = cursor.int_value() {
        return u32::try_from(value).map(BitSize::Literal).map_err(|_| {
            QuotedSourceError::user(
                crate::diag::codes::PARSE_BITSTRING_BAD_SIZE,
                Some(error_span),
                format!("bitstring size literal must fit in u32, got {value}"),
            )
        });
    }
    if let Some(node) = cursor.ast_node(sources)?
        && !node.tail.is_list_like()
    {
        let variable = Var {
            name: node.head.atom_name()?.to_string(),
            context: decode_var_context(&node)?,
        };
        return Ok(BitSize::Var(Spanned::new(variable, node.span.unwrap_or(error_span))));
    }
    if cursor.ast_node(sources)?.is_some() {
        return Ok(BitSize::Expr(Box::new(decode_standalone_expr(
            cursor,
            Some(error_span),
            sources,
        )?)));
    }
    match cursor.root().value_kind() {
        // A bare atom, unlike the `Var`-shaped node above, has no tail and no
        // meta to carry a macro's or sugar's context in — it is structurally
        // only ever a variable the user wrote. No producer in this compiler
        // emits a bitstring size this way today; a future one that does
        // still cannot mean anything but `User`.
        fz_runtime::any_value::ValueKind::ATOM => Ok(BitSize::Var(Spanned::new(
            Var::user(cursor.atom_name()?.to_string()),
            error_span,
        ))),
        other => Err(QuotedSourceError::user(
            crate::diag::codes::PARSE_BITSTRING_BAD_SIZE,
            Some(error_span),
            format!(
                "bitstring size expects an int, a variable or an expression, got {:?}",
                other
            ),
        )),
    }
}

fn decode_bit_unit(cursor: &QuotedSourceCursor, error_span: Span) -> Result<u32, QuotedSourceError> {
    let raw = cursor.int_value()?;
    u32::try_from(raw).map_err(|_| {
        QuotedSourceError::user(
            crate::diag::codes::PARSE_BITSTRING_BAD_SIZE,
            Some(error_span),
            format!("bitstring unit must fit in u32, got {raw}"),
        )
    })
}

/// `error_span` is the tightest span the caller has for this modifier: the
/// modifier's own variable/call node when reached from the name branch of
/// `apply_bit_spec_modifier`, or the enclosing `::` field for a bare atom or
/// binary literal (frontdoor gives those no span of their own).
fn apply_bit_modifier_name(spec: &mut BitFieldSpec, name: &str, error_span: Span) -> Result<(), QuotedSourceError> {
    match name {
        "integer" => spec.ty = BitType::Integer,
        "float" => spec.ty = BitType::Float,
        "binary" | "bytes" => spec.ty = BitType::Binary,
        "bits" | "bitstring" => spec.ty = BitType::Bits,
        "utf8" => spec.ty = BitType::Utf8,
        "utf16" => spec.ty = BitType::Utf16,
        "utf32" => spec.ty = BitType::Utf32,
        "big" => spec.endian = Endian::Big,
        "little" => spec.endian = Endian::Little,
        "native" => spec.endian = Endian::Native,
        "signed" => spec.signed = true,
        "unsigned" => spec.signed = false,
        other => {
            return Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_BITSTRING_BAD_MODIFIER,
                Some(error_span),
                format!("unknown bitstring modifier: {other}"),
            ));
        }
    }
    Ok(())
}

fn strip_extern_param_name(tokens: Vec<Token>) -> Result<Vec<Token>, QuotedSourceError> {
    let mut depth = 0_i32;
    for (index, token) in tokens.iter().enumerate() {
        match token.tok {
            Tok::LParen | Tok::LBrack | Tok::LBrace => depth += 1,
            Tok::RParen | Tok::RBrack | Tok::RBrace => depth -= 1,
            Tok::ColonColon if depth == 0 => {
                let body = tokens[index + 1..].to_vec();
                if body.is_empty() {
                    return Err(QuotedSourceError::new("expected extern parameter type after `::`"));
                }
                return Ok(body);
            }
            _ => {}
        }
    }
    Ok(tokens)
}

#[derive(Debug, Clone, Copy)]
enum TypeTokenBoundary {
    SpecParam,
    SpecHead,
    TypeBody,
    Constraint,
}

impl TypeTokenBoundary {
    fn stops_before(self, tok: &Tok, depth: i32) -> bool {
        if depth != 0 {
            return false;
        }
        match self {
            TypeTokenBoundary::SpecParam => matches!(tok, Tok::Comma | Tok::RParen | Tok::Eof),
            TypeTokenBoundary::SpecHead => matches!(tok, Tok::ColonColon | Tok::Eof),
            TypeTokenBoundary::TypeBody => matches!(tok, Tok::When | Tok::Eof),
            TypeTokenBoundary::Constraint => matches!(tok, Tok::Comma | Tok::Eof),
        }
    }
}

struct FragmentCursor<'t> {
    toks: &'t [Token],
    pos: usize,
}

impl<'t> FragmentCursor<'t> {
    fn new(toks: &'t [Token]) -> Self {
        Self { toks, pos: 0 }
    }

    /// The span of the next unconsumed token. Falls back to the last token's
    /// end (or `Span::DUMMY` for an empty fragment) at end-of-fragment, so an
    /// "expected X, got eof" error still points at a real location.
    fn current_span(&self) -> Span {
        self.toks
            .get(self.pos)
            .or_else(|| self.toks.last())
            .map(|token| token.span)
            .unwrap_or(Span::DUMMY)
    }

    fn peek(&self) -> &'t Tok {
        self.peek_at(0).unwrap_or(&Tok::Eof)
    }

    fn peek_at(&self, off: usize) -> Option<&'t Tok> {
        self.toks.get(self.pos + off).map(|token| &token.tok)
    }

    fn bump(&mut self) -> Option<&'t Tok> {
        let tok = self.peek_at(0);
        if tok.is_some() {
            self.pos += 1;
        }
        tok
    }

    fn eat_comma(&mut self) -> bool {
        self.eat(|tok| matches!(tok, Tok::Comma))
    }

    fn eat_when(&mut self) -> bool {
        self.eat(|tok| matches!(tok, Tok::When))
    }

    fn expect_colon_colon(&mut self, label: &str) -> Result<(), QuotedSourceError> {
        self.expect(|tok| matches!(tok, Tok::ColonColon), label)
    }

    fn expect_colon(&mut self, label: &str) -> Result<(), QuotedSourceError> {
        self.expect(|tok| matches!(tok, Tok::Colon), label)
    }

    fn expect_eof(&mut self, label: &str) -> Result<(), QuotedSourceError> {
        let span = self.current_span();
        match self.peek_at(0) {
            None => Ok(()),
            Some(Tok::Eof) => {
                self.pos += 1;
                Ok(())
            }
            Some(other) => Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_EXPECTED_TOKEN,
                Some(span),
                format!("expected {label}, got {:?}", other),
            )),
        }
    }

    fn collect_type_tokens(&mut self, boundary: TypeTokenBoundary) -> Vec<Token> {
        let start = self.pos;
        let mut depth = 0_i32;
        while let Some(tok) = self.peek_at(0) {
            if boundary.stops_before(tok, depth) {
                break;
            }
            match tok {
                Tok::LParen | Tok::LBrack | Tok::LBrace | Tok::PercentLBrace | Tok::LBitstr => depth += 1,
                Tok::RParen | Tok::RBrack | Tok::RBrace | Tok::RBitstr => depth -= 1,
                _ => {}
            }
            self.pos += 1;
        }
        self.toks[start..self.pos].to_vec()
    }

    fn eat(&mut self, pred: impl FnOnce(&Tok) -> bool) -> bool {
        if self.peek_at(0).is_some_and(pred) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, pred: impl FnOnce(&Tok) -> bool, label: &str) -> Result<(), QuotedSourceError> {
        let span = self.current_span();
        match self.bump() {
            Some(tok) if pred(tok) => Ok(()),
            Some(other) => Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_EXPECTED_TOKEN,
                Some(span),
                format!("expected {label}, got {:?}", other),
            )),
            None => Err(QuotedSourceError::user(
                crate::diag::codes::PARSE_EXPECTED_TOKEN,
                Some(span),
                format!("expected {label}, got eof"),
            )),
        }
    }
}

fn required_map_utf8(cursor: &QuotedSourceCursor, key: &str) -> Result<String, QuotedSourceError> {
    cursor
        .map_value(key)?
        .ok_or_else(|| QuotedSourceError::new(format!("quoted map is missing `{key}`")))?
        .utf8_binary_text()
}

fn required_map_tokens(
    cursor: &QuotedSourceCursor,
    key: &str,
    sources: &SourceMap,
) -> Result<Vec<Token>, QuotedSourceError> {
    let value = cursor
        .map_value(key)?
        .ok_or_else(|| QuotedSourceError::new(format!("quoted map is missing `{key}`")))?;
    token_payload::decode_tokens(&value, sources)
}

fn required_map_list_tokens(
    cursor: &QuotedSourceCursor,
    key: &str,
    sources: &SourceMap,
) -> Result<Vec<Vec<Token>>, QuotedSourceError> {
    cursor
        .map_value(key)?
        .ok_or_else(|| QuotedSourceError::new(format!("quoted map is missing `{key}`")))?
        .list_iter()
        .map(|item| token_payload::decode_tokens(&item?, sources))
        .collect::<Result<Vec<_>, _>>()
}

fn required_map_bool(cursor: &QuotedSourceCursor, key: &str) -> Result<bool, QuotedSourceError> {
    let value = cursor
        .map_value(key)?
        .ok_or_else(|| QuotedSourceError::new(format!("quoted map is missing `{key}`")))?;
    match value.atom_name()?.as_str() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(QuotedSourceError::new(format!(
            "quoted map bool `{key}` expected true/false, got `{other}`"
        ))),
    }
}

fn optional_map_keyword_tokens(
    cursor: &QuotedSourceCursor,
    key: &str,
    sources: &SourceMap,
) -> Result<Vec<(String, Vec<Token>)>, QuotedSourceError> {
    let Some(list) = cursor.map_value(key)? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    for entry in list.list_items()? {
        let items = entry.tuple_items()?;
        if items.len() != 2 {
            return Err(QuotedSourceError::new("quoted keyword entry expects a 2-tuple"));
        }
        out.push((
            items[0].atom_name()?.to_string(),
            token_payload::decode_tokens(&items[1], sources)?,
        ));
    }
    Ok(out)
}

fn expect_ast_node(
    cursor: &QuotedSourceCursor,
    context: &str,
    sources: &SourceMap,
) -> Result<QuotedAstNode, QuotedSourceError> {
    cursor
        .ast_node(sources)?
        .ok_or_else(|| QuotedSourceError::new(format!("expected quoted AST node for {context}")))
}

/// A `Var`-shaped node's identity, as [`super::source::QuotedSourceBuilder::variable`]
/// writes it: its tail is the context atom (`nil` for code the user wrote)
/// and its meta may carry a `counter`.
fn decode_var_context(node: &QuotedAstNode) -> Result<VarContext, QuotedSourceError> {
    let atom = node.tail.atom_name()?;
    Ok(VarContext {
        context: (atom.as_str() != "nil").then_some(atom),
        counter: node.meta.var_counter()?,
    })
}

/// True when `node.head` is itself an atom equal to `name`.
///
/// An AST node's `head` is not always an atom: remote calls and closure
/// calls carry a quoted callee AST there instead (see `decode_expr`'s own
/// `node.head.root().value_kind() != ATOM` guard). Special-form markers such as the
/// improper-list `|` node are only ever atom-headed, so a non-atom head just
/// means "not this marker" rather than a decode error.
fn node_head_is_atom_named(node: &QuotedAstNode, name: &str) -> Result<bool, QuotedSourceError> {
    if node.head.root().value_kind() != fz_runtime::any_value::ValueKind::ATOM {
        return Ok(false);
    }
    Ok(node.head.atom_name()? == name)
}

fn alias_from_args(args: &[QuotedSourceCursor]) -> Result<ModuleName, QuotedSourceError> {
    let segments = args
        .iter()
        .map(|segment| segment.atom_name().map(|name| name.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    if segments.iter().any(String::is_empty) || segments.is_empty() {
        return Err(QuotedSourceError::new(
            "a module alias needs at least one non-empty segment",
        ));
    }
    Ok(ModuleName::from_segments(segments))
}

/// The module an atom literal names, as `__MODULE__` is once it is expanded.
pub(crate) fn module_atom(cursor: &QuotedSourceCursor) -> Option<ModuleName> {
    ModuleName::from_atom_name(cursor.atom_name().ok()?.as_ref())
}

/// Whether the name position of a `%Name{}` holds a module: an alias as
/// written, or the atom of one.
fn names_a_module(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    Ok(module_atom(cursor).is_some() || is_alias(cursor, sources)?)
}

fn is_alias(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(false);
    };
    node_head_is_atom_named(&node, "__aliases__")
}

/// True for the callee the front door synthesises for `lhs[key]`, and for
/// nothing a user can write.
///
/// Recognising the access by its `Access` alias is not sound: this decode runs
/// BEFORE alias resolution, so `alias Foo, as: Access` and `alias Foo.Access`
/// present the same segments as the real thing, and a user's `get/2` was
/// silently replaced by a map index with no diagnostic. The front door stamps
/// `__fz_from_brackets__` instead, which no source text can produce -- the same
/// separation Elixir makes with `from_brackets: true`.
pub(super) fn is_bracket_access_callee(head_node: &QuotedAstNode) -> Result<bool, QuotedSourceError> {
    let Some(value) = head_node
        .meta
        .meta_value(crate::compiler2::source::META_FROM_BRACKETS_KEY)?
    else {
        return Ok(false);
    };
    Ok(value.atom_name()? == "true")
}

fn is_remote_target(head_node: &QuotedAstNode) -> Result<bool, QuotedSourceError> {
    Ok(
        head_node.head.root().value_kind() == fz_runtime::any_value::ValueKind::ATOM
            && head_node.head.atom_name()? == "."
            && head_node.tail.list_len()? == 2,
    )
}

/// The `target.name` a `{:., meta, [target, :name]}` head names, read as the
/// field or function of `target` it selects.
fn decode_remote_target(
    occurrences: &mut LambdaOccurrences,
    head_node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<Spanned<Expr>, QuotedSourceError> {
    let span = head_node.span.unwrap_or(Span::DUMMY);
    let parts = head_node.tail.list_items()?;
    let base = decode_expr(occurrences, &parts[0], Some(span), sources)?;
    let field = parts[1].atom_name()?.to_string();
    Ok(Spanned::new(Expr::Field(Box::new(base), field), span))
}

/// True for a call written without parentheses, `target.name`, which Elixir
/// marks `no_parens: true` and which reads as the field or zero-argument
/// function it names.
pub(super) fn is_no_parens_call(node: &QuotedAstNode) -> Result<bool, QuotedSourceError> {
    let Some(value) = node.meta.meta_value(crate::compiler2::source::META_NO_PARENS_KEY)? else {
        return Ok(false);
    };
    Ok(value.atom_name()? == "true")
}

fn binop_from_name(name: &str) -> Option<BinOp> {
    Some(match name {
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "*" => BinOp::Mul,
        "/" => BinOp::Div,
        "%" => BinOp::Rem,
        "==" => BinOp::Eq,
        "!=" => BinOp::Neq,
        "<" => BinOp::Lt,
        "<=" => BinOp::LtEq,
        ">" => BinOp::Gt,
        ">=" => BinOp::GtEq,
        "and" => BinOp::And,
        "or" => BinOp::Or,
        "|" => BinOp::Cons,
        "++" => BinOp::ListConcat,
        "--" => BinOp::ListSubtract,
        "<>" => BinOp::BinConcat,
        ".." => BinOp::Range,
        "//" => BinOp::RangeStep,
        "in" => BinOp::In,
        "not in" => BinOp::NotIn,
        _ => return None,
    })
}
