//! A condition that is a question about the names it reads.
//!
//! `if is_integer(x)` asks of `x` what `case x do n when is_integer(n)` asks,
//! so it is the same decision: each branch knows what the answer proves of
//! `x`. A condition is such a question when it is a type predicate of a name,
//! a comparison of names and literals, or `and`, `or`, `not` of those. None of
//! these can raise or answer anything but a boolean, so a guard answers as the
//! condition would. A guard that raises fails, where a condition that raises
//! raises, so a condition that may raise is no question: it runs as written
//! and is decided on its value.

use crate::ast::{BinOp, CallableName, Expr, Spanned, UnOp};
use crate::fast_hash::HashSet;
use fz_engine::FactUse;

use super::super::drive::FactKey;
use super::super::identity::FunctionId;
use super::super::namespace::{Namespace, NamespaceSymbol};
use super::super::world::World;
use super::type_predicate::is_type_predicate;

/// Whether `cond` is a question, recording the source of each function that
/// answer rests on. While one is awaited the answer is not settled.
pub(super) fn require_question(
    world: &mut World,
    namespace: Namespace,
    cond: &Spanned<Expr>,
    reads: &mut Vec<FactKey>,
    waits: &mut HashSet<FactUse<FactKey>>,
) -> bool {
    let mut callees = Vec::new();
    let question = is_question(world, namespace, cond, &mut callees);
    let mut settled = true;
    for callee in callees {
        let source = FactKey::FunctionSource(callee);
        if world.function_source(callee).is_some() {
            reads.push(source);
        } else {
            waits.insert(FactUse::current(source));
            settled = false;
        }
    }
    settled && question
}

/// Whether `cond` is a question. `callees` gathers the functions it calls as a
/// type predicate would be called.
pub(super) fn is_question(
    world: &mut World,
    namespace: Namespace,
    cond: &Spanned<Expr>,
    callees: &mut Vec<FunctionId>,
) -> bool {
    match &cond.node {
        Expr::Bool(_) => true,
        Expr::UnOp(UnOp::Not, inner) => is_question(world, namespace, inner, callees),
        Expr::BinOp(BinOp::And | BinOp::Or, left, right) => {
            is_question(world, namespace, left, callees) && is_question(world, namespace, right, callees)
        }
        Expr::BinOp(BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq, left, right) => {
            is_operand(left) && is_operand(right)
        }
        Expr::Call(target, args) => match args.as_slice() {
            [Spanned { node: Expr::Var(_), .. }] => asks_a_type(world, namespace, target, callees),
            _ => false,
        },
        _ => false,
    }
}

fn asks_a_type(world: &mut World, namespace: Namespace, target: &Spanned<Expr>, callees: &mut Vec<FunctionId>) -> bool {
    let callee = CallableName::for_call(&target.node, 1).and_then(|name| world.lookup_callee(namespace, &name, 1));
    let Some(NamespaceSymbol::Function(function) | NamespaceSymbol::Callable(function)) = callee else {
        return false;
    };
    callees.push(function);
    is_type_predicate(world, function)
}

/// A name or a literal: reading either cannot raise.
fn is_operand(expr: &Spanned<Expr>) -> bool {
    matches!(
        expr.node,
        Expr::Var(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Nil | Expr::Atom(_) | Expr::Binary(_)
    )
}
