use super::BitSizeKnowledge::{Absent, ByteSizeOf, Literal, Runtime};
use super::BitType::{Binary, Bits, Float, Integer, Utf8, Utf16, Utf32};
use super::bit_remainder;

/// Construction and matching both ask this one question of a segment: how many
/// bits does it span past a whole byte, if the program text says.
#[test]
fn a_segment_reports_the_bits_it_spans_past_whole_bytes() {
    // (type, size, unit, source is binary, remainder)
    let table = [
        (Integer, Absent, None, false, Some(0)),
        (Integer, Literal(3), None, false, Some(3)),
        (Integer, Literal(16), None, false, Some(0)),
        (Integer, Literal(2), Some(8), false, Some(0)),
        (Integer, Literal(5), Some(3), false, Some(7)),
        (Integer, Runtime, None, false, None),
        (Integer, Runtime, Some(8), false, Some(0)),
        (Float, Absent, None, false, Some(0)),
        (Float, Literal(32), None, false, Some(0)),
        (Binary, Absent, None, false, Some(0)),
        (Binary, Literal(2), None, false, Some(0)),
        (Binary, Literal(2), Some(3), false, Some(6)),
        (Binary, Runtime, None, false, Some(0)),
        (Binary, Runtime, Some(3), false, None),
        (Binary, ByteSizeOf, None, false, Some(0)),
        (Bits, Absent, None, false, None),
        (Bits, Absent, None, true, Some(0)),
        (Bits, Literal(3), None, false, Some(3)),
        (Bits, Literal(8), None, false, Some(0)),
        (Bits, Runtime, None, false, None),
        (Bits, ByteSizeOf, None, false, Some(0)),
        (Utf8, Absent, None, false, Some(0)),
        (Utf16, Absent, None, false, Some(0)),
        (Utf32, Absent, None, false, Some(0)),
    ];
    for (ty, size, unit, source_is_binary, expected) in table {
        assert_eq!(
            bit_remainder(ty, size, unit, source_is_binary),
            expected,
            "{ty:?} {size:?} unit {unit:?} source_is_binary {source_is_binary}"
        );
    }
}

fn pin(name: &str) -> super::Spanned<super::Expr> {
    use super::{Expr, Spanned, Var};
    let caret = Spanned::dummy(Expr::Var(Var::user("^")));
    Spanned::dummy(Expr::Call(
        Box::new(caret),
        vec![Spanned::dummy(Expr::Var(Var::user(name)))],
    ))
}

fn var(name: &str) -> super::Spanned<super::Expr> {
    super::Spanned::dummy(super::Expr::Var(super::Var::user(name)))
}

fn times(left: super::Spanned<super::Expr>, right: super::Spanned<super::Expr>) -> super::Spanned<super::Expr> {
    super::Spanned::dummy(super::Expr::BinOp(super::BinOp::Mul, Box::new(left), Box::new(right)))
}

fn pattern_size(expr: super::Spanned<super::Expr>) -> super::PatternBitSize {
    super::PatternBitSize::from(super::BitSize::Expr(Box::new(expr)))
}

/// `size(^n)` names only the binding from before the pattern began, so it is
/// its own size form, never an expression that calls `^`.
#[test]
fn a_size_that_is_one_pin_names_the_binding_from_before_the_pattern() {
    let super::PatternBitSize::Pinned(name) = pattern_size(pin("n")) else {
        panic!("`size(^n)` is a pinned size");
    };
    assert_eq!(name, super::Var::user("n"));
}

/// A pin inside a size expression is read as the variable it pins, and the
/// expression remembers that the name means the binding from before the
/// pattern, whatever an earlier segment binds.
#[test]
fn a_pin_inside_a_size_expression_is_its_variable_named_as_pinned() {
    let super::PatternBitSize::Expr { expr, pinned } = pattern_size(times(pin("m"), var("k"))) else {
        panic!("`size(^m * k)` is a size expression");
    };
    assert_eq!(pinned, vec![super::Var::user("m")]);
    let super::Expr::BinOp(_, left, _) = &expr.node else {
        panic!("the product stays a product");
    };
    assert!(
        matches!(&left.node, super::Expr::Var(name) if name.name == "m"),
        "the pin is read as its variable: {:?}",
        left.node
    );
}

/// A size expression without a pin names nothing pinned.
#[test]
fn a_size_expression_without_a_pin_names_nothing_pinned() {
    let super::PatternBitSize::Expr { pinned, .. } = pattern_size(times(var("m"), var("k"))) else {
        panic!("`size(m * k)` is a size expression");
    };
    assert!(pinned.is_empty());
}
