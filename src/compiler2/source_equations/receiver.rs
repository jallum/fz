use fz_types::{Ty, Types};

use super::adapter::TypedStackRow;
use super::stack::ArgumentSlot;

/// Restrict the operands of this call to one source-derived control product.
pub(super) fn publication(
    types: &mut Types,
    actual: &[Ty],
    slot: ArgumentSlot,
    control: &TypedStackRow,
) -> Option<Vec<Ty>> {
    let mut row = actual.to_vec();
    for &(column, domain) in &control.operands {
        if let Some(domain) = domain {
            row[column.0] = meet(types, row[column.0], domain)?;
        }
    }
    if let Some(stack) = control.stack {
        row[slot.0] = meet(types, row[slot.0], stack)?;
    }
    Some(row)
}
pub(super) fn meet(types: &mut Types, actual: Ty, bound: Ty) -> Option<Ty> {
    let meet = if types.row_column_dominates(&actual, &bound) {
        actual
    } else if types.row_column_dominates(&bound, &actual) {
        bound
    } else {
        types.intersect(actual, bound)
    };
    (!types.is_empty(&meet)).then_some(meet)
}

/// A tail call removes `popped` cells of the current argument, writes
/// `written` cells, and carries the remaining suffix unchanged.
pub(super) fn transferred_suffix(types: &mut Types, mut source: Ty, popped: usize, written: usize) -> Ty {
    for _ in 0..popped {
        source = types.list_tail_type(&source);
    }
    let any = types.any();
    for _ in 0..written {
        source = types.cons_cell(any, source);
    }
    source
}

#[cfg(test)]
#[path = "receiver_test.rs"]
mod receiver_test;
