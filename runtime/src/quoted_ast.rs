//! The shallow test `unquote(value)` applies to a value spliced into quoted
//! code, as Elixir's `elixir_quote:shallow_valid_ast/1` does: the value is
//! looked at one level deep, so a nested list is accepted without being read.

use crate::any_value::{AnyValue, AnyValueRef, ValueKind, struct_schema_id};
use crate::heap::{Heap, SchemaIdentity, list_head_stored, list_tail_stored};

/// Whether `value` may stand where `unquote(value)` is written: a proper list
/// of valid elements, or a valid element.
pub fn shallow_valid_ast(heap: &Heap, value: AnyValueRef) -> bool {
    valid_ast(heap, AnyValue::from_ref(value).expect("shallow_valid_ast: a value"))
}

fn valid_ast(heap: &Heap, value: AnyValue) -> bool {
    if value.kind() == ValueKind::LIST {
        return shallow_valid_list(heap, value);
    }
    shallow_valid_elem(heap, value)
}

fn shallow_valid_list(heap: &Heap, list: AnyValue) -> bool {
    let mut rest = list;
    loop {
        let cell = match rest {
            AnyValue::EmptyList => return true,
            AnyValue::HeapRef(cell) if cell.tag() == ValueKind::LIST => cell,
            _ => return false,
        };
        let (Ok(head), Ok(tail)) = (list_head_stored(cell), list_tail_stored(cell)) else {
            return false;
        };
        if !shallow_valid_elem(heap, head.value("shallow_valid_list head")) {
            return false;
        }
        rest = tail.value("shallow_valid_list tail");
    }
}

/// A list, atom, binary, number, pid or function; a pair of valid elements; or
/// a three-tuple `{call, meta, args}` whose meta is a list, whose args are a
/// list or an atom (a variable's context), and whose call is an atom or valid.
fn shallow_valid_elem(heap: &Heap, value: AnyValue) -> bool {
    match value.kind() {
        ValueKind::LIST
        | ValueKind::ATOM
        | ValueKind::BITSTRING
        | ValueKind::BINVIEW
        | ValueKind::BINREF
        | ValueKind::INT
        | ValueKind::FLOAT
        | ValueKind::PID
        | ValueKind::CLOSURE => true,
        ValueKind::STRUCT => match tuple_fields(heap, value).as_deref() {
            Some([left, right]) => shallow_valid_elem(heap, *left) && shallow_valid_elem(heap, *right),
            Some([call, meta, args]) => {
                meta.kind() == ValueKind::LIST
                    && matches!(args.kind(), ValueKind::LIST | ValueKind::ATOM)
                    && (call.kind() == ValueKind::ATOM || (args.kind() == ValueKind::LIST && valid_ast(heap, *call)))
            }
            _ => false,
        },
        _ => false,
    }
}

/// The fields of a tuple; `None` for a struct, which shares the tag.
fn tuple_fields(heap: &Heap, value: AnyValue) -> Option<Vec<AnyValue>> {
    let AnyValue::HeapRef(object) = value else {
        return None;
    };
    let addr = object.struct_addr().ok()?;
    let schema_id = unsafe { struct_schema_id(addr as *const u8) };
    let registry = heap.schemas_registry();
    let registry = registry.borrow();
    let schema = registry.get(schema_id);
    if !matches!(schema.identity, SchemaIdentity::Tuple(_)) {
        return None;
    }
    schema
        .fields
        .iter()
        .map(|field| {
            heap.read_struct_field_stored(object, field.offset)
                .ok()
                .map(|stored| stored.value("tuple_fields field"))
        })
        .collect()
}

#[cfg(test)]
#[path = "quoted_ast_test.rs"]
mod quoted_ast_test;
