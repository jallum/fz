//! Source-only rewrites over compiler2 quoted AST.
//!
//! These rules remove syntax sugar during staged function expansion, after raw
//! `FunctionSource` publication and before `DefineFunction` decodes the body.

use fz_runtime::any_value::{Stored, ValueKind};

use super::quoted_expander::ExpansionContext;
use super::source::{
    META_FROM_OPERATOR_KEY, QuotedAstNode, QuotedSourceBuilder, QuotedSourceCursor, QuotedSourceError,
    QuotedSourceMetadata, QuotedSourceRoot,
};
use crate::ast::{Var, VarContext};
use crate::source::{SourceMap, Span};

/// Rewrites one sugared form. A guard admits `|>` alone: the other rewrites
/// build calls a guard may not make, and `in` has its own guard expansion.
pub(crate) fn rewrite_source_sugar(
    owner: &QuotedSourceRoot,
    source: Stored,
    node: &QuotedAstNode,
    sources: &SourceMap,
    context: ExpansionContext,
) -> Result<Option<Stored>, QuotedSourceError> {
    let pipe_only = context == ExpansionContext::Guard;
    if let Some(rewritten) = owner.source_sugar_rewrite(source) {
        return Ok(Some(rewritten));
    }
    if !is_list_like(&node.tail) {
        return Ok(None);
    }
    if node.head.root().value_kind() != ValueKind::ATOM {
        let rewritten = rewrite_remote_primitive(owner, node, sources)?;
        if let Some(rewritten) = rewritten {
            owner.memoize_source_sugar_rewrite(source, rewritten);
        }
        return Ok(rewritten);
    }
    let head = node.head.atom_name()?;
    let arity = node.tail.list_len()?;
    let rewritten = match head.as_str() {
        "|>" if arity == 2 => rewrite_pipe(owner, node, &node.tail.list_items()?, sources),
        _ if pipe_only => Ok(None),
        "&" if arity == 1 => rewrite_capture(owner, node, &node.tail.list_items()?[0], sources),
        "-" if arity == 1 => Ok(rewrite_unary_minus(owner, node, &node.tail.list_items()?[0])),
        "fn" => rewrite_lambda(owner, node, &node.tail.list_items()?, sources),
        "for" => rewrite_comprehension(owner, node, &node.tail.list_items()?, sources),
        "++" | "--" | "<>" | ".." | "//" | "in" | "not in" if arity == 2 => {
            rewrite_operator(owner, node, head.as_str(), &node.tail.list_items()?, sources, context)
        }
        _ => Ok(None),
    }?;
    if let Some(rewritten) = rewritten {
        owner.memoize_source_sugar_rewrite(source, rewritten);
    }
    Ok(rewritten)
}

/// `Kernel.not(x)`, `Kernel.and(a, b)`, `Kernel.or(a, b)` and `Kernel.in(x, xs)`
/// become the local call each spelling already is, so the remote call and the
/// operator are one implementation: Elixir's `Kernel` names these four too.
fn rewrite_remote_primitive(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    let Some(head) = node.head.ast_node(sources)? else {
        return Ok(None);
    };
    let args = node.tail.list_items()?;
    let Some(name) = kernel_primitive_name(&head, sources)? else {
        return Ok(None);
    };
    if primitive_arity(&name) != args.len() {
        return Ok(None);
    }
    Ok(Some(named_call(
        &owner.builder(),
        &name,
        node.meta.root(),
        &roots(&args),
    )))
}

/// `&Kernel.not/1` and its kin capture the operator as a lambda over the
/// primitive, since the primitive is no function to point at.
fn rewrite_primitive_capture(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    body: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    let Some(reference) = body.ast_node(sources)? else {
        return Ok(None);
    };
    if reference.head.root().value_kind() != ValueKind::ATOM || reference.head.atom_name()? != "/" {
        return Ok(None);
    }
    let parts = reference.tail.list_items()?;
    if parts.len() != 2 || parts[1].root().value_kind() != ValueKind::INT {
        return Ok(None);
    }
    // `Kernel.not` written without parens is a call with no arguments.
    let Some(target) = parts[0].ast_node(sources)? else {
        return Ok(None);
    };
    let Some(dot) = target.head.ast_node(sources)? else {
        return Ok(None);
    };
    let Some(name) = kernel_primitive_name(&dot, sources)? else {
        return Ok(None);
    };
    let arity = parts[1].int_value()?;
    if usize::try_from(arity).ok() != Some(primitive_arity(&name)) {
        return Ok(None);
    }
    let builder = owner.builder();
    let params = (1..=primitive_arity(&name))
        .map(|index| generated_variable(&builder, "__fz_capture_arg", index, node.span))
        .collect::<Vec<_>>();
    let call = named_call(&builder, &name, node.meta.root(), &params);
    Ok(Some(capture_lambda(
        &builder,
        params.len(),
        call,
        node.meta.root(),
        node.span,
    )))
}

fn primitive_arity(name: &str) -> usize {
    if name == "not" { 1 } else { 2 }
}

/// `not`, `and`, `or` or `in` when `dot` is `{:., _, [Kernel, name]}`.
fn kernel_primitive_name(dot: &QuotedAstNode, sources: &SourceMap) -> Result<Option<String>, QuotedSourceError> {
    if dot.head.root().value_kind() != ValueKind::ATOM || dot.head.atom_name()? != "." || dot.tail.list_len()? != 2 {
        return Ok(None);
    }
    let parts = dot.tail.list_items()?;
    let name = parts[1].atom_name()?;
    if !matches!(name.as_str(), "not" | "and" | "or" | "in") || !names_kernel(&parts[0], sources)? {
        return Ok(None);
    }
    Ok(Some(name.to_string()))
}

fn names_kernel(target: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(alias) = target.ast_node(sources)? else {
        return Ok(false);
    };
    if alias.head.root().value_kind() != ValueKind::ATOM || alias.head.atom_name()? != "__aliases__" {
        return Ok(false);
    }
    let segments = alias.tail.list_items()?;
    Ok(segments.len() == 1
        && segments[0].root().value_kind() == ValueKind::ATOM
        && segments[0].atom_name()? == "Kernel")
}

fn rewrite_pipe(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    args: &[QuotedSourceCursor],
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    let lhs = args[0].root();
    let rhs = &args[1];
    let Some(rhs_node) = rhs.ast_node(sources)? else {
        return Ok(None);
    };
    let rhs_args = if is_list_like(&rhs_node.tail) {
        roots(&rhs_node.tail.list_items()?)
    } else if rhs_node.tail.root().value_kind() == ValueKind::ATOM {
        // A bare name is a variable-shaped node, `{name, meta, context}`;
        // piping into it calls `name` with the piped value alone, as
        // `Macro.pipe/3` does, whether or not a variable of that name is bound.
        Vec::new()
    } else {
        return Ok(None);
    };
    let is_case = rhs_node.head.root().value_kind() == ValueKind::ATOM && rhs_node.head.atom_name()? == "case";
    if is_case {
        if rhs_args.len() != 1 {
            return Ok(None);
        }
        return Ok(Some(ast_call(
            &owner.builder(),
            rhs_node.head.root(),
            node.meta.root(),
            &[lhs, rhs_args[0]],
        )));
    }

    let mut piped_args = Vec::with_capacity(rhs_args.len() + 1);
    piped_args.push(lhs);
    piped_args.extend(rhs_args);
    Ok(Some(ast_call(
        &owner.builder(),
        rhs_node.head.root(),
        node.meta.root(),
        &piped_args,
    )))
}

/// `-x` becomes `Kernel.-(x)`, a typed clause family like every BINARY
/// operator.
///
/// Lowered instead to one machine instruction, unary minus read a single lane,
/// so `-x` aborted natively for an operand that might be an integer or a float
/// while `0 - x` on the same value worked (fz-5xp.38). Routing it through
/// `Kernel` makes the two agree by construction, and makes an unsupported
/// operand a missing clause rather than a wrong instruction.
///
/// A numeric LITERAL is left alone for the decoder to fold into a negative
/// literal: `-3` should not become a call.
fn rewrite_unary_minus(owner: &QuotedSourceRoot, node: &QuotedAstNode, operand: &QuotedSourceCursor) -> Option<Stored> {
    if matches!(operand.root().value_kind(), ValueKind::INT | ValueKind::FLOAT) {
        return None;
    }
    let builder = owner.builder();
    Some(remote_call(&builder, "Kernel.-", node.meta.root(), &[operand.root()]))
}

fn rewrite_operator(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    op: &str,
    args: &[QuotedSourceCursor],
    sources: &SourceMap,
    context: ExpansionContext,
) -> Result<Option<Stored>, QuotedSourceError> {
    let builder = owner.builder();
    let left = args[0].root();
    let right = args[1].root();
    let meta = node.meta.root();
    let rewritten = match op {
        "++" => remote_call(
            &builder,
            "Kernel.++",
            operator_meta(&builder, node, op)?,
            &[left, right],
        ),
        "--" => remote_call(&builder, "Kernel.--", meta, &[left, right]),
        "<>" if context == ExpansionContext::Expression => binary_construction(owner, node, sources)?,
        "<>" => remote_call(
            &builder,
            "Kernel.<>",
            operator_meta(&builder, node, op)?,
            &[left, right],
        ),
        ".." => match literal_range_of(node, sources)? {
            Some((first, last, step)) => range_struct(&builder, meta, first, last, step),
            None => remote_call(&builder, "Range.new", meta, &[left, right]),
        },
        "//" => {
            let Some((first, last)) = range_parts(&args[0], sources)? else {
                return Ok(None);
            };
            if literal_int(&args[1], sources)? == Some(0) {
                return Err(zero_step_error(node.span));
            }
            match literal_range_of(node, sources)? {
                Some((first, last, step)) => range_struct(&builder, meta, first, last, step),
                None => remote_call(&builder, "Range.new", meta, &[first, last, right]),
            }
        }
        "in" => remote_call(
            &builder,
            "Enum.member?",
            operator_meta(&builder, node, op)?,
            &[right, left],
        ),
        "not in" => {
            let member = remote_call(&builder, "Enum.member?", meta, &[right, left]);
            named_call(&builder, "not", meta, &[member])
        }
        _ => return Ok(None),
    };
    Ok(Some(rewritten))
}

/// `a <> b <> c` in an expression: the one construction `<<a::binary, b::binary,
/// c::binary>>`, as Elixir expands it. A literal binary operand is a literal
/// field. A pattern keeps the operator, which it reads as the bitstring pattern
/// it stands for.
fn binary_construction(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    sources: &SourceMap,
) -> Result<Stored, QuotedSourceError> {
    let builder = owner.builder();
    let meta = node.meta.root();
    let mut fields = Vec::new();
    collect_binary_fields(&builder, meta, &node.tail.list_items()?, sources, &mut fields)?;
    Ok(named_call(&builder, "<<>>", meta, &fields))
}

/// The fields of the one construction a chain of `<>` written in the source
/// builds, left to right. A nested `<>` contributes the fields of its own
/// operands, and an operand that is itself a construction of whole binaries,
/// as an interpolated string is, contributes its fields: `w <> "a#{x}"` and
/// `<<w::binary, "a", Kernel.to_string(x)::binary>>` are one value written
/// two ways. Any other operand is one `::binary` field, or a literal field
/// when it is a literal binary.
fn collect_binary_fields(
    builder: &QuotedSourceBuilder,
    meta: Stored,
    operands: &[QuotedSourceCursor],
    sources: &SourceMap,
    into: &mut Vec<Stored>,
) -> Result<(), QuotedSourceError> {
    for operand in operands {
        match operand.ast_node(sources)? {
            Some(inner) if is_written_concatenation(&inner)? => {
                collect_binary_fields(builder, meta, &inner.tail.list_items()?, sources, into)?;
            }
            Some(inner) if constructs_from_whole_binaries(&inner, sources)? => {
                into.extend(inner.tail.list_items()?.iter().map(QuotedSourceCursor::root));
            }
            _ if is_literal_binary(operand) => into.push(operand.root()),
            _ => into.push(named_call(
                builder,
                "::",
                meta,
                &[operand.root(), builder.atom("binary")],
            )),
        }
    }
    Ok(())
}

fn is_literal_binary(cursor: &QuotedSourceCursor) -> bool {
    matches!(cursor.root().value_kind(), ValueKind::BITSTRING | ValueKind::BINVIEW)
}

fn is_written_concatenation(node: &QuotedAstNode) -> Result<bool, QuotedSourceError> {
    Ok(node.head.root().value_kind() == ValueKind::ATOM
        && node.head.atom_name()? == "<>"
        && is_list_like(&node.tail)
        && node.tail.list_len()? == 2)
}

/// Whether `node` is a `<<...>>` every field of which is a literal binary or
/// a `value::binary` segment.
fn constructs_from_whole_binaries(node: &QuotedAstNode, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    if !(is_atom_named_node(node, "<<>>")? && is_list_like(&node.tail)) {
        return Ok(false);
    }
    for field in node.tail.list_items()? {
        if !(is_literal_binary(&field) || is_whole_binary_segment(&field, sources)?) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `field` is `value::binary`, with nothing else in its spec. The
/// spec is the atom the expander writes or the bare name the source writes.
fn is_whole_binary_segment(field: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(segment) = field.ast_node(sources)? else {
        return Ok(false);
    };
    if !(is_atom_named_node(&segment, "::")? && is_list_like(&segment.tail)) {
        return Ok(false);
    }
    let parts = segment.tail.list_items()?;
    let [_value, spec] = parts.as_slice() else {
        return Ok(false);
    };
    if spec.root().value_kind() == ValueKind::ATOM {
        return Ok(spec.atom_name()? == "binary");
    }
    match spec.ast_node(sources)? {
        Some(name) => Ok(is_atom_named_node(&name, "binary")? && !is_list_like(&name.tail)),
        None => Ok(false),
    }
}

fn is_atom_named_node(node: &QuotedAstNode, name: &str) -> Result<bool, QuotedSourceError> {
    Ok(node.head.root().value_kind() == ValueKind::ATOM && node.head.atom_name()? == name)
}

/// `left in right` and `left not in right` in a guard, expanded as Elixir's
/// `in` macro does there: a literal list becomes an `or` chain of `===`
/// comparisons and an integer range becomes a bounds test, so dispatch
/// evaluates the membership itself. `None` when `right` is no literal list
/// or integer range, which a guard cannot test.
///
/// `left` appears once per comparison, which is sound because a guard is pure.
pub(crate) fn rewrite_guard_membership(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    op: &str,
    left: &QuotedSourceCursor,
    right: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    let builder = owner.builder();
    let meta = node.meta.root();
    let left = left.root();
    let member = if is_list_like(right) {
        let Some(items) = literal_list_items(right, sources)? else {
            return Ok(None);
        };
        let mut comparisons = Vec::with_capacity(items.len());
        for item in items {
            comparisons.push(named_call(&builder, "===", meta, &[left, item]));
        }
        match comparisons
            .into_iter()
            .reduce(|chain, next| named_call(&builder, "or", meta, &[chain, next]))
        {
            Some(chain) => chain,
            None => builder.bool(false),
        }
    } else {
        let Some((first, last, step)) = literal_range(right, sources)? else {
            return Ok(None);
        };
        integer_range_membership(&builder, meta, left, first, last, step)
    };
    Ok(Some(match op {
        "not in" => named_call(&builder, "not", meta, &[member]),
        _ => member,
    }))
}

/// The elements of a literal list, with a trailing `| tail` that is itself a
/// literal list spliced in; `None` when the list has a tail that is not.
fn literal_list_items(
    list: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<Vec<Stored>>, QuotedSourceError> {
    let mut items = Vec::new();
    for item in list.list_items()? {
        let Some(node) = item.ast_node(sources)? else {
            items.push(item.root());
            continue;
        };
        let is_cons = node.head.root().value_kind() == ValueKind::ATOM && node.head.atom_name()? == "|";
        let parts = if is_cons { node.tail.list_items()? } else { Vec::new() };
        let [head, tail] = parts.as_slice() else {
            items.push(item.root());
            continue;
        };
        if !is_list_like(tail) {
            return Ok(None);
        }
        items.push(head.root());
        match literal_list_items(tail, sources)? {
            Some(rest) => items.extend(rest),
            None => return Ok(None),
        }
    }
    Ok(Some(items))
}

/// The bounds and step of `first..last` or `first..last//step` when all are
/// integer literals. A bare `first..last` steps down when `first > last`.
fn literal_range(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<(i64, i64, i64)>, QuotedSourceError> {
    match cursor.ast_node(sources)? {
        Some(node) => literal_range_of(&node, sources),
        None => Ok(None),
    }
}

/// [`literal_range`] of a range node already read. A literal step of zero is
/// no literal range: it is left for the caller to refuse.
fn literal_range_of(node: &QuotedAstNode, sources: &SourceMap) -> Result<Option<(i64, i64, i64)>, QuotedSourceError> {
    if node.head.root().value_kind() != ValueKind::ATOM || !is_list_like(&node.tail) {
        return Ok(None);
    }
    let args = node.tail.list_items()?;
    match (node.head.atom_name()?.as_str(), args.as_slice()) {
        ("..", [first, last]) => {
            let (Some(first), Some(last)) = (literal_int(first, sources)?, literal_int(last, sources)?) else {
                return Ok(None);
            };
            Ok(Some((first, last, if first <= last { 1 } else { -1 })))
        }
        ("//", [range, step]) => {
            let Some(step) = literal_int(step, sources)?.filter(|step| *step != 0) else {
                return Ok(None);
            };
            let Some(inner) = range.ast_node(sources)? else {
                return Ok(None);
            };
            let inner_args = inner.tail.list_items()?;
            match (inner.head.atom_name()?.as_str(), inner_args.as_slice()) {
                ("..", [first, last]) => {
                    let (Some(first), Some(last)) = (literal_int(first, sources)?, literal_int(last, sources)?) else {
                        return Ok(None);
                    };
                    Ok(Some((first, last, step)))
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

/// An integer literal, written plainly or under a unary minus.
fn literal_int(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Option<i64>, QuotedSourceError> {
    if cursor.root().value_kind() == ValueKind::INT {
        return Ok(Some(cursor.int_value()?));
    }
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(None);
    };
    if node.head.root().value_kind() != ValueKind::ATOM || node.head.atom_name()? != "-" || !is_list_like(&node.tail) {
        return Ok(None);
    }
    match node.tail.list_items()?.as_slice() {
        [operand] if operand.root().value_kind() == ValueKind::INT => Ok(operand.int_value()?.checked_neg()),
        _ => Ok(None),
    }
}

/// `left` is an integer in the range `first..last//step`.
fn integer_range_membership(
    builder: &QuotedSourceBuilder,
    meta: Stored,
    left: Stored,
    first: i64,
    last: i64,
    step: i64,
) -> Stored {
    if first == last {
        return named_call(builder, "===", meta, &[left, builder.int(first)]);
    }
    let (low, high) = if step > 0 { (first, last) } else { (last, first) };
    let is_integer = named_call(builder, "is_integer", meta, &[left]);
    let at_least = named_call(builder, ">=", meta, &[left, builder.int(low)]);
    let at_most = named_call(builder, "<=", meta, &[left, builder.int(high)]);
    let bounded = named_call(builder, "and", meta, &[at_least, at_most]);
    let within = named_call(builder, "and", meta, &[is_integer, bounded]);
    if step == 1 || step == -1 {
        return within;
    }
    let offset = named_call(builder, "-", meta, &[left, builder.int(first)]);
    let remainder = named_call(builder, "rem", meta, &[offset, builder.int(step)]);
    let on_step = named_call(builder, "===", meta, &[remainder, builder.int(0)]);
    named_call(builder, "and", meta, &[within, on_step])
}

/// The operator call's metadata with the operator stamped on it, so a pattern
/// can tell this call from one the user spelled out.
fn operator_meta(builder: &QuotedSourceBuilder, node: &QuotedAstNode, op: &str) -> Result<Stored, QuotedSourceError> {
    builder.meta_put(&node.meta, META_FROM_OPERATOR_KEY, builder.atom(op))
}

/// `%Range{first: first, last: last, step: step}`, as Elixir's `..` macros build it
/// when every part is an integer literal.
fn range_struct(builder: &QuotedSourceBuilder, meta: Stored, first: i64, last: i64, step: i64) -> Stored {
    let alias = ast_call(builder, builder.atom("__aliases__"), meta, &[builder.atom("Range")]);
    let field = |name: &str, value: i64| builder.tuple(&[builder.atom(name), builder.int(value)]);
    let fields = [field("first", first), field("last", last), field("step", step)];
    named_call(builder, "%", meta, &[alias, named_call(builder, "%{}", meta, &fields)])
}

fn range_parts(
    cursor: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<(Stored, Stored)>, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(None);
    };
    if node.head.root().value_kind() != ValueKind::ATOM {
        return Ok(None);
    }
    let head = node.head.atom_name()?;
    if head != ".." && head != "Range.new" {
        return Ok(None);
    }
    let mut args = node.tail.list_iter();
    let (Some(first), Some(second)) = (args.next(), args.next()) else {
        return Ok(None);
    };
    Ok(Some((first?.root(), second?.root())))
}

fn rewrite_capture(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    body: &QuotedSourceCursor,
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    if is_function_ref_payload(body, sources)? {
        return rewrite_primitive_capture(owner, node, body, sources);
    }

    let builder = owner.builder();
    let meta = node.meta.root();
    if body.root().value_kind() == ValueKind::INT {
        let arity = body.int_value()?;
        if arity < 1 {
            return Ok(None);
        }
        let body = generated_variable(&builder, "__fz_capture_arg", arity as usize, node.span);
        return Ok(Some(capture_lambda(&builder, arity as usize, body, meta, node.span)));
    }

    let arity = max_capture_arg(body, sources)?.unwrap_or(0);
    let body = replace_capture_args(&builder, body, node.span, sources)?.0;
    Ok(Some(capture_lambda(&builder, arity, body, meta, node.span)))
}

fn rewrite_lambda(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    clauses: &[QuotedSourceCursor],
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    if !lambda_source_sugar_shape(clauses, sources)? {
        return Ok(None);
    }
    if lambda_is_direct_clause(clauses, sources)? {
        return Ok(None);
    }

    let mut decoded = Vec::with_capacity(clauses.len());
    for clause in clauses {
        decoded.push(lambda_clause(clause, sources)?);
    }
    let Some(arity) = decoded.first().map(|clause| clause.params.len()) else {
        return Ok(None);
    };
    if decoded.iter().any(|clause| clause.params.len() != arity) {
        return Ok(None);
    }

    let builder = owner.builder();
    let meta = node.meta.root();
    let lambda_params = (0..arity)
        .map(|index| generated_variable(&builder, "__fz_lambda_arg", index, node.span))
        .collect::<Vec<_>>();
    let subject = if arity == 1 {
        lambda_params[0]
    } else {
        builder.tuple(&lambda_params)
    };

    let mut arms = Vec::with_capacity(decoded.len());
    for clause in decoded {
        let pattern = if arity == 1 {
            clause.params[0]
        } else {
            builder.tuple(&clause.params)
        };
        let pattern = if let Some(guard) = clause.guard {
            named_call(&builder, "when", clause.meta, &[pattern, guard])
        } else {
            pattern
        };
        let patterns = builder.list(&[pattern]);
        arms.push(named_call(&builder, "->", clause.meta, &[patterns, clause.body]));
    }

    let case_body = builder.list(&arms);
    let case_kw = builder.list(&[builder.keyword("do", case_body)]);
    let case = named_call(&builder, "case", meta, &[subject, case_kw]);
    let params = builder.list(&lambda_params);
    let clause = named_call(&builder, "->", meta, &[params, case]);
    Ok(Some(named_call(&builder, "fn", meta, &[clause])))
}

/// `for` becomes nested `Enum.reduce` calls, one per generator, threading an
/// accumulator inward:
///
/// - `p <- e` wraps the step in `Enum.reduce(e, acc, fn p, acc' -> STEP end)`.
///   A refutable `p` is matched inside a `case` whose `_` arm returns `acc'`,
///   so a non-matching element is skipped. An irrefutable `p` (a variable)
///   gets no skip arm: it would be a redundant clause.
/// - a filter `f` wraps the step in `if f, do: STEP, else: acc`.
/// - the innermost step is `[body | acc]`, `fun.(acc, {:cont, body})` for
///   `into:`, or `case acc do <clauses> end` for `reduce:`.
///
/// The outermost reduce starts from `[]` and is reversed; from the collector's
/// `init` and is finished with `fun.(result, :done)`; or from the `reduce:`
/// value and is returned as is.
fn rewrite_comprehension(
    owner: &QuotedSourceRoot,
    node: &QuotedAstNode,
    args: &[QuotedSourceCursor],
    sources: &SourceMap,
) -> Result<Option<Stored>, QuotedSourceError> {
    let span = node.span;
    let qualifier_count = args.len() - args.iter().rev().take_while(|arg| is_keyword_list(arg)).count();
    let (qualifiers, option_lists) = args.split_at(qualifier_count);
    if option_lists.is_empty() {
        return Err(comprehension_error(span, "comprehension needs a `do` body"));
    }
    let options = ComprehensionOptions::read(option_lists, span, sources)?;
    let qualifiers = qualifiers
        .iter()
        .map(|qualifier| Qualifier::read(qualifier, span, sources))
        .collect::<Result<Vec<_>, _>>()?;
    if !matches!(qualifiers.first(), Some(Qualifier::Generator { .. })) {
        return Err(comprehension_error(span, "comprehension must start with a generator"));
    }
    let builder = owner.builder();
    let build = ComprehensionBuild {
        builder: &builder,
        meta: node.meta.root(),
        span: node.span,
        options: &options,
        qualifiers: &qualifiers,
    };
    Ok(Some(build.finish()?))
}

/// `first..last//0`, refused as Elixir's `..//` macro refuses it, at the range.
fn zero_step_error(span: Option<Span>) -> QuotedSourceError {
    QuotedSourceError::user(
        crate::diag::codes::PARSE_RANGE_ZERO_STEP,
        span,
        "ranges (first..last//step) expect the step to be a non-zero integer, got: 0",
    )
}

/// A comprehension the rewrite refuses is a user error at the `for`, not an
/// internal leftover.
fn comprehension_error(span: Option<Span>, message: impl Into<String>) -> QuotedSourceError {
    QuotedSourceError::user(crate::diag::codes::PARSE_COMPREHENSION, span, message)
}

struct ComprehensionOptions {
    body: Stored,
    collector: Option<Stored>,
    reduce: Option<Stored>,
}

impl ComprehensionOptions {
    /// The trailing keyword lists, which the parser delivers separately when
    /// a `do` block follows (`reduce: 0 do ... end`), read as one.
    fn read(
        option_lists: &[QuotedSourceCursor],
        span: Option<Span>,
        sources: &SourceMap,
    ) -> Result<Self, QuotedSourceError> {
        let mut body = None;
        let mut collector = None;
        let mut reduce = None;
        for entry in option_lists.iter().flat_map(QuotedSourceCursor::list_iter) {
            let entry = entry?;
            if entry.tuple_arity() != Some(2) {
                return Err(comprehension_error(
                    span,
                    "comprehension option expects a key and a value",
                ));
            }
            let value = entry.tuple_item(1)?;
            match entry.tuple_item(0)?.atom_name()?.as_str() {
                "do" => body = Some(value),
                "into" => collector = Some(value.root()),
                "reduce" => reduce = Some(value.root()),
                other => {
                    return Err(comprehension_error(
                        span,
                        format!("comprehension `{other}:` is not built"),
                    ));
                }
            }
        }
        let Some(body) = body else {
            return Err(comprehension_error(span, "comprehension needs a `do` body"));
        };
        if collector.is_some() && reduce.is_some() {
            return Err(comprehension_error(
                span,
                "comprehension takes `into:` or `reduce:`, not both",
            ));
        }
        if reduce.is_some() && !lambda_source_sugar_shape(&body.list_items().unwrap_or_default(), sources)? {
            return Err(comprehension_error(
                span,
                "comprehension `reduce:` takes a `do` block of `->` clauses",
            ));
        }
        Ok(Self {
            body: body.root(),
            collector,
            reduce,
        })
    }
}

fn is_keyword_list(cursor: &QuotedSourceCursor) -> bool {
    cursor.root().value_kind() == ValueKind::LIST
        && cursor.list_iter().all(|entry| {
            entry.is_ok_and(|entry| {
                entry.tuple_arity() == Some(2)
                    && entry
                        .tuple_item(0)
                        .is_ok_and(|key| key.root().value_kind() == ValueKind::ATOM)
            })
        })
}

enum Qualifier {
    Generator {
        pattern: Stored,
        source: Stored,
        refutable: bool,
    },
    Filter(Stored),
}

impl Qualifier {
    fn read(cursor: &QuotedSourceCursor, span: Option<Span>, sources: &SourceMap) -> Result<Self, QuotedSourceError> {
        let Some(node) = cursor.ast_node(sources)? else {
            return Ok(Self::Filter(cursor.root()));
        };
        if node.head.root().value_kind() != ValueKind::ATOM || !is_list_like(&node.tail) {
            return Ok(Self::Filter(cursor.root()));
        }
        let head = node.head.atom_name()?;
        if head == "<<>>" && Self::holds_generator(&node, sources)? {
            return Err(comprehension_error(
                span,
                "comprehension bitstring generators are not built",
            ));
        }
        if head != "<-" {
            return Ok(Self::Filter(cursor.root()));
        }
        let Some((pattern, source)) = node.tail.list_pair()? else {
            return Err(comprehension_error(
                span,
                "comprehension generator takes a pattern and an enumerable",
            ));
        };
        let refutable = match pattern.ast_node(sources)? {
            None => true,
            Some(pattern_node) => is_list_like(&pattern_node.tail),
        };
        Ok(Self::Generator {
            pattern: pattern.root(),
            source: source.root(),
            refutable,
        })
    }
}

impl Qualifier {
    /// Whether a `<<...>>` qualifier is the `<<x <- bin>>` generator form.
    fn holds_generator(bitstring: &QuotedAstNode, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
        for part in bitstring.tail.list_iter() {
            if let Some(node) = part?.ast_node(sources)?
                && node.head.root().value_kind() == ValueKind::ATOM
                && node.head.atom_name()? == "<-"
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

struct ComprehensionBuild<'a> {
    builder: &'a QuotedSourceBuilder,
    meta: Stored,
    span: Option<Span>,
    options: &'a ComprehensionOptions,
    qualifiers: &'a [Qualifier],
}

impl ComprehensionBuild<'_> {
    fn finish(&self) -> Result<Stored, QuotedSourceError> {
        let builder = self.builder;
        if let Some(initial) = self.options.reduce {
            return self.nest(0, 0, initial);
        }
        if let Some(collector) = self.options.collector {
            let init = self.generated("__fz_for_init", 0);
            let fun = self.generated("__fz_for_fun", 0);
            let collectable = remote_call(builder, "Collectable.into", self.meta, &[collector]);
            let bind = named_call(builder, "=", self.meta, &[builder.tuple(&[init, fun]), collectable]);
            let reduced = self.nest(0, 0, init)?;
            let collected = self.halting_on_a_raise(reduced, init, fun);
            return Ok(named_call(builder, "__block__", self.meta, &[bind, collected]));
        }
        let reduced = self.nest(0, 0, builder.empty_list())?;
        Ok(remote_call(builder, "Enum.reverse", self.meta, &[reduced]))
    }

    /// The qualifiers from `index` inward, given the expression holding the
    /// accumulator at that point and the number of generators outside it.
    fn nest(&self, index: usize, depth: usize, acc: Stored) -> Result<Stored, QuotedSourceError> {
        let builder = self.builder;
        let Some(qualifier) = self.qualifiers.get(index) else {
            return Ok(self.step(acc));
        };
        match qualifier {
            Qualifier::Filter(condition) => {
                let step = self.nest(index + 1, depth, acc)?;
                let branches = builder.list(&[builder.keyword("do", step), builder.keyword("else", acc)]);
                Ok(named_call(builder, "if", self.meta, &[*condition, branches]))
            }
            Qualifier::Generator {
                pattern,
                source,
                refutable,
            } => {
                let inner_acc = self.generated("__fz_for_acc", depth);
                let step = self.nest(index + 1, depth + 1, inner_acc)?;
                let (param, body) = if *refutable {
                    let elem = self.generated("__fz_for_elem", depth);
                    (elem, self.skipping_case(elem, *pattern, step, inner_acc))
                } else {
                    (*pattern, step)
                };
                let params = builder.list(&[param, inner_acc]);
                let clause = named_call(builder, "->", self.meta, &[params, body]);
                let reducer = named_call(builder, "fn", self.meta, &[clause]);
                Ok(remote_call(builder, "Enum.reduce", self.meta, &[*source, acc, reducer]))
            }
        }
    }

    fn step(&self, acc: Stored) -> Stored {
        let builder = self.builder;
        let options = self.options;
        if options.reduce.is_some() {
            let kw = builder.list(&[builder.keyword("do", options.body)]);
            return named_call(builder, "case", self.meta, &[acc, kw]);
        }
        if options.collector.is_some() {
            let fun = self.generated("__fz_for_fun", 0);
            let cont = builder.tuple(&[builder.atom("cont"), options.body]);
            return self.closure_call(fun, &[acc, cont]);
        }
        builder.list(&[named_call(builder, "|", self.meta, &[options.body, acc])])
    }

    fn skipping_case(&self, elem: Stored, pattern: Stored, step: Stored, acc: Stored) -> Stored {
        let builder = self.builder;
        let matched = named_call(builder, "->", self.meta, &[builder.list(&[pattern]), step]);
        let wildcard = builder.variable(
            &Var {
                name: "_".to_string(),
                context: VarContext::user(),
            },
            &QuotedSourceMetadata::default(),
        );
        let skip = named_call(builder, "->", self.meta, &[builder.list(&[wildcard]), acc]);
        let kw = builder.list(&[builder.keyword("do", builder.list(&[matched, skip]))]);
        named_call(builder, "case", self.meta, &[elem, kw])
    }

    /// `fun.(args)`: a call whose head is the dot applied to the callee alone.
    fn closure_call(&self, fun: Stored, args: &[Stored]) -> Stored {
        let callee = named_call(self.builder, ".", self.meta, &[fun]);
        ast_call(self.builder, callee, self.meta, args)
    }

    /// The reduction under a `try`: a finished accumulator goes to the
    /// collector with `:done`; a raise, throw or exit tells the collector
    /// `:halt` with the initial accumulator and then goes on with its own kind and
    /// the value it was handed.
    fn halting_on_a_raise(&self, reduced: Stored, init: Stored, fun: Stored) -> Stored {
        let builder = self.builder;
        let kind = self.generated("__fz_for_kind", 0);
        let reason = self.generated("__fz_for_reason", 0);
        let acc = self.generated("__fz_for_acc", 0);
        let halt = self.closure_call(fun, &[init, builder.atom("halt")]);
        let raise_again = named_call(builder, "__reraise__", self.meta, &[]);
        let halted = named_call(builder, "__block__", self.meta, &[halt, raise_again]);
        let caught = named_call(builder, "->", self.meta, &[builder.list(&[kind, reason]), halted]);
        let done = self.closure_call(fun, &[acc, builder.atom("done")]);
        let finished = named_call(builder, "->", self.meta, &[builder.list(&[acc]), done]);
        let clauses = builder.list(&[
            builder.keyword("do", reduced),
            builder.keyword("catch", builder.list(&[caught])),
            builder.keyword("else", builder.list(&[finished])),
        ]);
        named_call(builder, "try", self.meta, &[clauses])
    }

    fn generated(&self, name: &str, ordinal: usize) -> Stored {
        generated_variable(self.builder, name, ordinal, self.span)
    }
}

fn lambda_source_sugar_shape(clauses: &[QuotedSourceCursor], sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    for clause in clauses {
        let Some(node) = clause.ast_node(sources)? else {
            return Ok(false);
        };
        if node.head.root().value_kind() != ValueKind::ATOM || node.head.atom_name()? != "->" {
            return Ok(false);
        }
    }
    Ok(!clauses.is_empty())
}

struct LambdaClauseSource {
    params: Vec<Stored>,
    guard: Option<Stored>,
    body: Stored,
    meta: Stored,
}

fn lambda_is_direct_clause(clauses: &[QuotedSourceCursor], sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let [clause] = clauses else {
        return Ok(false);
    };
    Ok(lambda_clause(clause, sources)?.guard.is_none())
}

fn lambda_clause(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<LambdaClauseSource, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Err(QuotedSourceError::new("lambda clause expected quoted AST"));
    };
    if node.head.atom_name()? != "->" {
        return Err(QuotedSourceError::new("lambda clause expected `->`"));
    }
    let Some((params, body)) = node.tail.list_pair()? else {
        return Err(QuotedSourceError::new("lambda clause expected params and body"));
    };
    let params = params.list_items()?;
    if params.len() == 1
        && let Some(when) = params[0].ast_node(sources)?
        && when.head.atom_name()? == "when"
    {
        let args = when.tail.list_items()?;
        let Some((guard, params)) = args.split_last() else {
            return Err(QuotedSourceError::new("guarded lambda clause is empty"));
        };
        return Ok(LambdaClauseSource {
            params: roots(params),
            guard: Some(guard.root()),
            body: body.root(),
            meta: node.meta.root(),
        });
    }
    Ok(LambdaClauseSource {
        params: roots(&params),
        guard: None,
        body: body.root(),
        meta: node.meta.root(),
    })
}

fn is_function_ref_payload(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<bool, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(false);
    };
    if node.head.root().value_kind() != ValueKind::ATOM {
        return Ok(false);
    }
    Ok(node.head.atom_name()? == "/" && is_list_like(&node.tail))
}

fn max_capture_arg(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Option<usize>, QuotedSourceError> {
    if let Some(index) = capture_arg_index(cursor, sources)? {
        return Ok(Some(index));
    }
    let mut max = None;
    let mut visit = |child: &QuotedSourceCursor| -> Result<(), QuotedSourceError> {
        if let Some(index) = max_capture_arg(child, sources)? {
            max = Some(max.map_or(index, |current: usize| current.max(index)));
        }
        Ok(())
    };
    match cursor.root().value_kind() {
        ValueKind::LIST => {
            for child in cursor.list_iter() {
                visit(&child?)?;
            }
        }
        ValueKind::STRUCT => {
            for item in cursor.tuple_iter()? {
                visit(&item?)?;
            }
        }
        ValueKind::MAP => {
            for (key, value) in cursor.map_entries()? {
                visit(&key)?;
                visit(&value)?;
            }
        }
        _ => {}
    }
    Ok(max)
}

fn replace_capture_args(
    builder: &QuotedSourceBuilder,
    cursor: &QuotedSourceCursor,
    span: Option<Span>,
    sources: &SourceMap,
) -> Result<(Stored, bool), QuotedSourceError> {
    if let Some(index) = capture_arg_index(cursor, sources)? {
        return Ok((generated_variable(builder, "__fz_capture_arg", index, span), true));
    }

    match cursor.root().value_kind() {
        ValueKind::LIST => {
            let mut changed = false;
            let mut out = Vec::with_capacity(cursor.list_len()?);
            for item in cursor.list_iter() {
                let item = item?;
                let (root, item_changed) = replace_capture_args(builder, &item, span, sources)?;
                changed |= item_changed;
                out.push(root);
            }
            if changed {
                Ok((builder.list(&out), true))
            } else {
                Ok((cursor.root(), false))
            }
        }
        ValueKind::STRUCT => {
            let mut changed = false;
            let mut out = Vec::new();
            for item in cursor.tuple_iter()? {
                let item = item?;
                let (root, item_changed) = replace_capture_args(builder, &item, span, sources)?;
                changed |= item_changed;
                out.push(root);
            }
            if changed {
                Ok((builder.tuple(&out), true))
            } else {
                Ok((cursor.root(), false))
            }
        }
        ValueKind::MAP => {
            let entries = cursor.map_entries()?;
            let mut changed = false;
            let mut out = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                let (key, key_changed) = replace_capture_args(builder, &key, span, sources)?;
                let (value, value_changed) = replace_capture_args(builder, &value, span, sources)?;
                changed |= key_changed || value_changed;
                out.push((key, value));
            }
            if changed {
                Ok((builder.map(&out), true))
            } else {
                Ok((cursor.root(), false))
            }
        }
        _ => Ok((cursor.root(), false)),
    }
}

fn capture_arg_index(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Option<usize>, QuotedSourceError> {
    let Some(node) = cursor.ast_node(sources)? else {
        return Ok(None);
    };
    if node.head.root().value_kind() != ValueKind::ATOM || node.head.atom_name()? != "&" || !is_list_like(&node.tail) {
        return Ok(None);
    }
    let mut args = node.tail.list_iter();
    let (Some(arg), None) = (args.next(), args.next()) else {
        return Ok(None);
    };
    let arg = arg?;
    if arg.root().value_kind() != ValueKind::INT {
        return Ok(None);
    }
    let index = arg.int_value()?;
    if index < 1 {
        return Ok(None);
    }
    Ok(Some(index as usize))
}

fn capture_lambda(
    builder: &QuotedSourceBuilder,
    arity: usize,
    body: Stored,
    meta: Stored,
    span: Option<Span>,
) -> Stored {
    let params = (1..=arity)
        .map(|index| generated_variable(builder, "__fz_capture_arg", index, span))
        .collect::<Vec<_>>();
    let params = builder.list(&params);
    let clause = named_call(builder, "->", meta, &[params, body]);
    named_call(builder, "fn", meta, &[clause])
}

/// The context of the names this sugar mints. Elixir names a minted
/// variable's context after the compiler module that minted it, as its
/// capture sugar mints `&1` in context `:elixir_fn`.
const SUGAR_CONTEXT: &str = "fz_source_sugar";

/// The one shape a sugar-synthesised parameter or reference takes: the
/// `ordinal`-th name in [`SUGAR_CONTEXT`], so it can never collide with a
/// same-spelled variable the user wrote, no matter how it reads on the page.
fn generated_variable(builder: &QuotedSourceBuilder, name: &str, ordinal: usize, span: Option<Span>) -> Stored {
    let var = Var {
        name: name.to_string(),
        context: VarContext::minted(SUGAR_CONTEXT, ordinal as i64),
    };
    let meta = QuotedSourceMetadata {
        from_brackets: false,
        from_interpolation: false,
        no_parens: false,
        span,
        counter: None,
    };
    builder.variable(&var, &meta)
}

fn named_call(builder: &QuotedSourceBuilder, name: &str, meta: Stored, args: &[Stored]) -> Stored {
    ast_call(builder, builder.atom(name), meta, args)
}

fn remote_call(builder: &QuotedSourceBuilder, name: &str, meta: Stored, args: &[Stored]) -> Stored {
    let Some((module, function)) = name.rsplit_once('.') else {
        return named_call(builder, name, meta, args);
    };
    let segments = module
        .split('.')
        .map(|segment| builder.atom(segment))
        .collect::<Vec<_>>();
    let alias = ast_call(builder, builder.atom("__aliases__"), meta, &segments);
    let callee = ast_call(builder, builder.atom("."), meta, &[alias, builder.atom(function)]);
    ast_call(builder, callee, meta, args)
}

fn ast_call(builder: &QuotedSourceBuilder, head: Stored, meta: Stored, args: &[Stored]) -> Stored {
    builder.tuple(&[head, meta, builder.list(args)])
}

fn roots(cursors: &[QuotedSourceCursor]) -> Vec<Stored> {
    cursors.iter().map(QuotedSourceCursor::root).collect()
}

fn is_list_like(cursor: &QuotedSourceCursor) -> bool {
    cursor.root().is_empty_list() || cursor.root().value_kind() == ValueKind::LIST
}

#[cfg(test)]
#[path = "source_sugar_test.rs"]
mod source_sugar_test;
