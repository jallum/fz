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
    assert_eq!(name.node, super::Var::user("n"));
}

/// The two factors of `size(left * right)` in a pattern, and what its pins
/// read.
fn pattern_product(
    left: super::Spanned<super::Expr>,
    right: super::Spanned<super::Expr>,
) -> ([super::Var; 2], std::collections::BTreeMap<super::Var, super::Var>) {
    let super::PatternBitSize::Expr { expr, pins } = pattern_size(times(left, right)) else {
        panic!("a product is a size expression");
    };
    let super::Expr::BinOp(_, left, right) = expr.node else {
        panic!("the product stays a product");
    };
    let factors = [left.node, right.node].map(|factor| match factor {
        super::Expr::Var(name) => name,
        other => panic!("each factor is read as a variable: {other:?}"),
    });
    (factors, pins)
}

/// `^n` and `n` in one size name two bindings: the one from before the pattern
/// and an earlier segment's. They are two variables, and the pin's says which
/// name it reads from before the pattern.
#[test]
fn a_name_both_pinned_and_bare_in_one_size_is_two_variables() {
    let ([pinned, bare], pins) = pattern_product(pin("n"), var("n"));
    assert_eq!(bare, super::Var::user("n"));
    assert_ne!(pinned, bare);
    assert_eq!(pins, [(pinned, super::Var::user("n"))].into());
}

/// Pins of two names stay apart: each variable reads the name it pinned.
#[test]
fn two_pins_in_one_size_each_read_the_name_they_pin() {
    let ([first, second], pins) = pattern_product(pin("m"), pin("n"));
    assert_eq!(pins.get(&first), Some(&super::Var::user("m")));
    assert_eq!(pins.get(&second), Some(&super::Var::user("n")));
}

/// A size expression without a pin is read as it was written.
#[test]
fn a_size_expression_without_a_pin_names_nothing_pinned() {
    let (factors, pins) = pattern_product(var("m"), var("k"));
    assert_eq!(factors, [super::Var::user("m"), super::Var::user("k")]);
    assert!(pins.is_empty());
}
