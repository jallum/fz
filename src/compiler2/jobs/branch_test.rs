//! An `if` condition read as a guard.
//!
//! An `if` narrows each branch by its condition exactly as a guard clause
//! narrows its body. The lowering builds that question as a two-row guard
//! dispatch beside the condition: analysis reads it and never runs it, and the
//! condition itself runs as written. This module decides when the question is
//! worth building.
//!
//! A condition earns a test when it is
//! - boolean-shaped, so its truth is its guard's: comparisons, `and`, `or`,
//!   `not` and type predicates. Any other value could be truthy without being
//!   `true`; and
//! - a question of a name's type: a type predicate applied to a variable. It
//!   is the one shape that narrows. An equality or a comparison leaves every
//!   name as typed, so a test for it would only be run; and
//! - reifiable as a guard, by the same query that reifies a helper.

use super::super::namespace::{Namespace, NamespaceSymbol};
use super::super::world::World;
use super::dispatch::{ExprRefusal, GuardNeeds, Requirements};
use super::type_predicate::is_type_predicate;
use crate::ast::{BinOp, CallableName, Expr, Spanned, UnOp};
use fz_engine::FatalError;

/// What a test for `cond` needs settled, when `cond` is a condition to build
/// one for; `None` when it is not and the `if` is left unnarrowed.
pub(super) fn branch_test_needs(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    namespace: Namespace,
    cond: &Spanned<Expr>,
) -> Result<Option<GuardNeeds>, FatalError> {
    if !is_boolean(world, namespace, cond) || !asks_a_name_its_type(world, namespace, cond) {
        return Ok(None);
    }
    match Requirements::new(world, tel).of_expr(namespace, cond) {
        Ok(needs) => Ok(Some(needs)),
        Err(ExprRefusal::InPlace(_) | ExprRefusal::Unreifiable(_)) => Ok(None),
        Err(ExprRefusal::Fatal(error)) => Err(error),
    }
}

fn is_boolean(world: &mut World, namespace: Namespace, expr: &Spanned<Expr>) -> bool {
    match &expr.node {
        Expr::BinOp(BinOp::And | BinOp::Or, left, right) => {
            is_boolean(world, namespace, left) && is_boolean(world, namespace, right)
        }
        Expr::BinOp(BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq, _, _) => true,
        Expr::UnOp(UnOp::Not, inner) | Expr::Ascribe(inner, _) => is_boolean(world, namespace, inner),
        Expr::Call(target, args) => is_type_predicate_call(world, namespace, target, args),
        _ => false,
    }
}

fn asks_a_name_its_type(world: &mut World, namespace: Namespace, expr: &Spanned<Expr>) -> bool {
    match &expr.node {
        Expr::BinOp(BinOp::And | BinOp::Or, left, right) => {
            asks_a_name_its_type(world, namespace, left) || asks_a_name_its_type(world, namespace, right)
        }
        Expr::UnOp(UnOp::Not, inner) | Expr::Ascribe(inner, _) => asks_a_name_its_type(world, namespace, inner),
        Expr::Call(target, args) => {
            args.iter().any(|arg| matches!(arg.node, Expr::Var(_)))
                && is_type_predicate_call(world, namespace, target, args)
        }
        _ => false,
    }
}

fn is_type_predicate_call(
    world: &mut World,
    namespace: Namespace,
    target: &Spanned<Expr>,
    args: &[Spanned<Expr>],
) -> bool {
    CallableName::for_call(&target.node, args.len())
        .and_then(|callee| world.lookup_callee(namespace, &callee, args.len()))
        .is_some_and(|symbol| matches!(symbol, NamespaceSymbol::Function(function) | NamespaceSymbol::Callable(function) if is_type_predicate(world, function)))
}
