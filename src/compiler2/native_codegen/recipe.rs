//! Inline recipes: the runtime functions compiled code computes in place.
//!
//! A row of [`RECIPES`] names a runtime function by its Rust item and emits
//! Cranelift instructions that compute the answer that function computes.
//! Every place compiled code would call the function asks this table first:
//! with a row the instructions are emitted and no import is declared, without
//! one the call is emitted. Adding an intrinsic is adding one row.
//!
//! The Rust function stays the definition. The interpreter keeps calling it,
//! and the parity test in `recipe_test.rs` walks the table, comparing each
//! row's instructions with the function over inputs for its signature; a row
//! without such inputs fails the test.
//!
//! A row answers in place or it places an object. An in-place row is a pure
//! function of its arguments, and the test compares its words. An allocation
//! row takes the process as its first argument, as the runtime function does,
//! and writes the object itself: it places through `emit_place`, which calls
//! the runtime only for room, and fills the object's words. A call site asks
//! for one through [`emit_cell`], which also registers the site. The test
//! compares what an allocation row does to a heap: it runs the runtime
//! function and the instructions on two fresh heaps and compares the placed
//! object's words, the words of every object the row may share and the tip each
//! leaves; it also checks that the instructions count their site once per
//! placement.
//!
//! A struct or tuple and a closure are allocation rows too, which place the
//! object and write its header (and a closure's code address) and leave its
//! fields or captures to the code that builds it. The runtime has no extern
//! for them, so their rows are named by the heap method the interpreter calls,
//! `Heap::alloc_struct_unwritten` and `Heap::alloc_closure`, and a call site
//! asks for one through [`emit_object`]. Like a closure's other arguments, its
//! code address is a constant the row reads back: the function a `func_addr`
//! names, whose header and address the closure copies from one read-only head.
//!
//! The two list-reuse rows, `fz_list_reuse_or_cons_parts` and the same function
//! applied to a head given as a ref word ([`REUSE_REF_HEAD`]), answer a list cell that is either the source
//! cell or a new one. They are asked for through [`emit_reuse`], which reads
//! the head's kind and the rewrite permission as constants. The test compares
//! the answer, the cells' words, the retention counters and everything a
//! placement leaves.
//!
//! The scalar boxes, `fz_box_int_for_any`, `fz_box_float_for_any` and
//! `fz_box_opaque_for_any`, are allocation rows too, asked for through
//! [`emit_box`]. A row is for a body compiled code runs in the pinned register;
//! a body entered from Rust with the process as a parameter calls the runtime
//! function instead.
//!
//! The binary slice row, `fz_bs_slice_ref`, is an allocation row asked for
//! through [`emit_slice`]. It copies a small whole-byte window in place and
//! calls the runtime function for every other window; the caller has proved the
//! window lies inside the source. The test compares the binary it makes, the
//! source's header, the tip and the placements it counts with the function's.
//!
//! The map count row, `fz_map_count`, answers the entry count of a map from its
//! header word and calls the runtime function for a struct and for a map
//! destination still being filled. It is asked for through [`emit_with_runtime`], and
//! the test compares its answer over every layout.
//!
//! A recipe does not validate its arguments. The Rust function panics on a
//! malformed word; the instructions read whatever the word says.
//!
//! A row answers in one of three shapes, and no others:
//!
//! - [`Emitted::Value`]: one word or float.
//! - [`Emitted::Condition`]: an `I8` the next branch uses directly. A consumer
//!   that needs the atom boolean converts it there.
//! - [`Emitted::Checked`]: a value and the `I8` condition that says it failed,
//!   in place of the C scalar pair the function returns.
//!
//! A recipe may decline an instance, as `fz_value_eq_raw_const` does for a
//! kind it has no instructions for; the call is then emitted as if the table
//! had no row.

use super::atom_compare::emit_atom_compare;
use super::binary_compare::{BinaryCompare, emit_binary_compare};
use super::binary_slice::emit_binary_slice;
use super::inline_object::{Placed, emit_closure, emit_flat_map, emit_struct};
use super::list_cell::{HeadLane, emit_list_cell};
use super::list_reuse::{ReuseLane, emit_list_reuse};
use super::map_count::emit_map_count;
use super::prim::bit_len_of_header;
use super::scalar_box::{BoxLane, emit_scalar_box};
use super::tuple_row::{emit_tuple_elem, emit_tuple_put, emit_tuple_size};
use super::*;
use cranelift_codegen::ir::{
    self, BlockArg, InstBuilder, InstructionData, MemFlagsData, Opcode, ValueDef,
    condcodes::{FloatCC, IntCC},
    types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::FuncId;
use fz_runtime::any_value::{
    ClosureDenotationId, FALSE_ATOM_ID, NIL_ATOM_ID, STRUCT_HEADER_NAMED_MASK, STRUCT_HEADER_SCHEMA_SHIFT, ValueKind,
    closure_captured_field, closure_header_word, lambda_size_for_count,
};
use fz_runtime::heap::{Heap, HeapAllocKind};
use fz_runtime::ir_runtime::{
    fz_bitstring_bit_extent, fz_bitstring_byte_extent, fz_box_float_for_any, fz_box_int_for_any, fz_box_opaque_for_any,
    fz_bs_slice_ref, fz_c_pointer_null, fz_list_cons_any, fz_list_cons_stored, fz_list_reuse_or_cons_parts,
    fz_map_count, fz_op_abs_f, fz_op_add_ii, fz_op_band_ii, fz_op_bnot_i, fz_op_bor_ii, fz_op_bsl_ii, fz_op_bsr_ii,
    fz_op_bxor_ii, fz_op_eq, fz_op_eq_bb, fz_op_eq_ff, fz_op_eq_ii, fz_op_gt_bb, fz_op_gt_ff, fz_op_gt_ii,
    fz_op_gte_bb, fz_op_gte_ff, fz_op_gte_ii, fz_op_identical, fz_op_identical_ii, fz_op_lt_bb, fz_op_lt_ff,
    fz_op_lt_ii, fz_op_lte_bb, fz_op_lte_ff, fz_op_lte_ii, fz_op_mul_ii, fz_op_neg_f, fz_op_neg_i, fz_op_neq,
    fz_op_neq_bb, fz_op_neq_ff, fz_op_neq_ii, fz_op_not_identical, fz_op_not_identical_ii, fz_op_sub_ii,
    fz_struct_is_named_ref, fz_struct_schema_id_ref, fz_truthy_ref, fz_tuple_elem, fz_tuple_put, fz_tuple_size,
    fz_type_of, fz_unbox_atom, fz_unbox_int, fz_value_cmp_ref, fz_value_eq_raw_const,
};

/// What a recipe computed, in one of the three shapes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Emitted {
    Value(ir::Value),
    Condition(ir::Value),
    Checked {
        value: ir::Value,
        failed: ir::Value,
    },
    /// A field read as the word a container stores and the kind it stores it
    /// as, both `I64`: `CodegenValue::Stored`.
    Stored {
        word: ir::Value,
        kind: ir::Value,
    },
}

type InPlace = fn(&mut FunctionBuilder<'_>, &[ir::Value]) -> Option<Emitted>;

/// What a row emits: instructions that compute the function's answer, or the
/// object the function places.
#[derive(Clone, Copy)]
enum Emit {
    InPlace(InPlace),
    Cell(HeadLane),
    Reuse(ReuseLane),
    Struct,
    Map,
    Closure,
    Box(BoxLane),
    /// The window of a binary: a copy placed in place, or the runtime function
    /// on a cold path.
    Slice,
    /// An in-place answer that may call the runtime function on a cold path,
    /// so it needs the body that declares the import.
    BinaryCompare(BinaryCompare),
    /// An in-place answer from two atoms' name prefixes that may call the
    /// runtime function on a cold path, so it needs the body that declares the
    /// import.
    AtomCompare,
    /// A tuple copied with one field replaced: it places the copy through the
    /// runtime and writes the field in place, so it needs the body.
    TuplePut,
    /// A tuple's arity from its header word, calling the runtime function on
    /// a cold path, so it needs the body that declares the import.
    TupleSize,
    /// A tuple's field by index, as its stored word and kind.
    TupleElem,
    /// The entry count of a map or struct from its header word, calling the
    /// runtime function on a cold path, so it needs the body that declares the
    /// import.
    MapCount,
}

/// One row: the runtime function's symbol, its parameter count, and the
/// instructions that compute its answer or place its object.
pub(crate) struct Recipe {
    pub(crate) symbol: &'static str,
    pub(crate) arity: usize,
    emit: Emit,
}

/// Count of the identifiers given.
macro_rules! count {
    () => { 0usize };
    ($head:ident $($rest:ident)*) => { 1usize + count!($($rest)*) };
}

/// A row. The runtime function is named by its Rust item, which must exist and
/// take as many parameters as the row names; its name is the symbol. The body
/// sees each parameter as an `ir::Value`.
macro_rules! recipe {
    ($item:ident($($param:ident),+), |$b:ident| $body:expr) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn($(recipe!(@lane $param)),+) -> _ = $item;
                stringify!($item)
            },
            arity: count!($($param)+),
            emit: Emit::InPlace(|$b, args| {
                let &[$($param),+] = args else {
                    panic!("recipe `{}` takes {} arguments, got {}", stringify!($item), count!($($param)+), args.len());
                };
                $body
            }),
        }
    };
    (@lane $param:ident) => {
        _
    };
}

/// An allocation row: the runtime function places a list cell whose head
/// reaches it as `$lane` says.
macro_rules! list_cell {
    ($item:ident($process:ident, $head:ident, $tail:ident, $tail_kind:ident), $lane:expr) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn(_, _, _, _) -> _ = $item;
                stringify!($item)
            },
            arity: 4,
            emit: Emit::Cell($lane),
        }
    };
}

/// An allocation row: the runtime function answers the cell that holds a
/// rebuilt list, reusing the source cell or placing a new one. The head
/// reaches it as `$lane` says.
macro_rules! list_reuse {
    ($item:ident($($param:ident),+), $lane:expr) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn($(recipe!(@lane $param)),+) -> _ = $item;
                stringify!($item)
            },
            arity: count!($($param)+),
            emit: Emit::Reuse($lane),
        }
    };
}

/// An allocation row: the runtime function boxes a scalar that reaches the box
/// as `$lane` says.
macro_rules! scalar_box {
    ($item:ident($($param:ident),+), $lane:expr) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn($(recipe!(@lane $param)),+) -> _ = $item;
                stringify!($item)
            },
            arity: count!($($param)+),
            emit: Emit::Box($lane),
        }
    };
}

/// An allocation row for an object the heap method `$definition` places: the
/// symbol is the method's path, which the `let` checks names a method. The row
/// takes the method's arguments after the process, and `$emit` says how the
/// object is written.
macro_rules! heap_object {
    ($definition:literal, $check:path, $arity:expr, $emit:expr) => {
        Recipe {
            symbol: {
                let _ = $check;
                $definition
            },
            arity: $arity,
            emit: $emit,
        }
    };
}

/// An allocation row: the runtime function slices a window of a binary the
/// caller has proved lies inside it.
macro_rules! binary_slice {
    ($item:ident($($param:ident),+)) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn($(recipe!(@lane $param)),+) -> _ = $item;
                stringify!($item)
            },
            arity: count!($($param)+),
            emit: Emit::Slice,
        }
    };
}

/// A binary comparison row: the runtime function compares two binaries, and
/// the row answers `$which` of them, calling it only to read bytes. The row
/// takes the process first, as the `fz` extern does.
macro_rules! binary_compare {
    ($item:ident, $which:expr) => {
        Recipe {
            symbol: {
                let _: unsafe extern "C" fn(_, _, _) -> _ = $item;
                stringify!($item)
            },
            arity: 3,
            emit: Emit::BinaryCompare($which),
        }
    };
}

/// An atom ordering row: the runtime function orders two atoms by name, and
/// the row answers `$which` of them from their name prefixes, calling it only
/// when the prefixes tie. The row takes the process first, as the `fz` extern
/// does.
macro_rules! atom_compare {
    ($item:ident) => {
        Recipe {
            symbol: {
                let _: extern "C" fn(_, _, _, _, _) -> _ = $item;
                stringify!($item)
            },
            arity: 5,
            emit: Emit::AtomCompare,
        }
    };
}

/// The map count row: the runtime function counts the entries of a map or
/// struct, and the row reads a flat map's count from its header, calling it
/// otherwise. The row takes the process first, as the `fz` extern does.
macro_rules! map_count {
    ($item:ident) => {
        Recipe {
            symbol: {
                let _: extern "C" fn(_, _) -> _ = $item;
                stringify!($item)
            },
            arity: 2,
            emit: Emit::MapCount,
        }
    };
}

/// An integer comparison row: an `icmp` of the two words.
macro_rules! int_compare {
    ($item:ident, $cc:expr) => {
        recipe!($item(left, right), |b| Some(Emitted::Condition(
            b.ins().icmp($cc, left, right)
        )))
    };
}

/// A float comparison row: an `fcmp` that answers as the Rust operator does.
macro_rules! float_compare {
    ($item:ident, $cc:expr) => {
        recipe!($item(left, right), |b| Some(Emitted::Condition(
            b.ins().fcmp($cc, left, right)
        )))
    };
}

/// A checked integer row: the wrapped result and whether it overflowed.
macro_rules! overflowing {
    ($item:ident, $op:ident) => {
        recipe!($item(left, right), |b| {
            let (value, failed) = b.ins().$op(left, right);
            Some(Emitted::Checked { value, failed })
        })
    };
}

/// Which way a shift moves for a non-negative count; a negative count moves it
/// the other way.
#[derive(Clone, Copy)]
enum Shift {
    Left,
    Right,
}

/// `fz_op_bsl_ii` and `fz_op_bsr_ii`: an arithmetic shift of `value` by `count`.
/// A shift right keeps the sign and never fails. A shift left fails when the
/// bits shifted out are not the sign extension of the result, and answers the
/// wrapped bits then, as the runtime function does. Hardware shifts count
/// modulo 64, so a left count outside 0..64 needs the range test.
fn emit_shift(b: &mut FunctionBuilder<'_>, value: ir::Value, count: ir::Value, direction: Shift) -> Emitted {
    let zero = b.ins().iconst(types::I64, 0);
    let is_forward = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, count, zero);
    let negated = b.ins().ineg(count);
    let (left_count, left_active, right_count) = match direction {
        Shift::Left => (count, is_forward, negated),
        Shift::Right => (negated, b.ins().icmp(IntCC::SignedLessThan, count, zero), count),
    };
    let widest = b.ins().iconst(types::I64, i64::from(i64::BITS - 1));
    let right_amount = b.ins().umin(right_count, widest);
    let shifted_right = b.ins().sshr(value, right_amount);
    let shifted_left = b.ins().ishl(value, left_count);
    let back = b.ins().sshr(shifted_left, left_count);
    let round_trips = b.ins().icmp(IntCC::Equal, back, value);
    let in_range = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, left_count, i64::from(i64::BITS));
    let is_zero = b.ins().icmp(IntCC::Equal, value, zero);
    let in_range_and_round_trips = b.ins().band(in_range, round_trips);
    let fits = b.ins().bor(in_range_and_round_trips, is_zero);
    let doesnt_fit = b.ins().icmp_imm_u(IntCC::Equal, fits, 0);
    let failed = b.ins().band(left_active, doesnt_fit);
    let value = b.ins().select(left_active, shifted_left, shifted_right);
    Emitted::Checked { value, failed }
}

/// The reuse row whose head is a ref word. Its definition is
/// `fz_list_reuse_or_cons_parts` applied to the payload word and kind the ref
/// word decodes to (`AnyValueRef::storage_raw` and `tag`).
pub(crate) const REUSE_REF_HEAD: &str = "fz_list_reuse_or_cons_parts(ref head)";

pub(crate) const RECIPES: &[Recipe] = &[
    // Helpers compiled code calls on a ref word.
    recipe!(fz_type_of(word), |b| {
        let kind = kind_field(b, word);
        Some(Emitted::Value(b.ins().ireduce(types::I8, kind)))
    }),
    recipe!(fz_truthy_ref(word), |b| Some(Emitted::Condition(truthy(b, word)))),
    recipe!(fz_unbox_int(word), |b| {
        let address = address_field(b, word);
        Some(Emitted::Value(b.ins().load(
            types::I64,
            MemFlagsData::trusted(),
            address,
            0,
        )))
    }),
    recipe!(fz_unbox_atom(word), |b| Some(Emitted::Value(address_field(b, word)))),
    recipe!(fz_struct_schema_id_ref(word), |b| {
        let address = address_field(b, word);
        let header = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
        let schema = b.ins().ushr_imm_u(header, STRUCT_HEADER_SCHEMA_SHIFT);
        Some(Emitted::Value(b.ins().ireduce(types::I32, schema)))
    }),
    recipe!(fz_struct_is_named_ref(word), |b| {
        let address = address_field(b, word);
        let header = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
        let named = b.ins().band_imm_u(header, STRUCT_HEADER_NAMED_MASK as i64);
        Some(Emitted::Condition(b.ins().icmp_imm_s(IntCC::NotEqual, named, 0)))
    }),
    recipe!(fz_value_eq_raw_const(word, expected_kind, raw), |b| {
        let expected = ValueKind::new(u8::try_from(constant_of(b, expected_kind)?).ok()?)?;
        Some(Emitted::Condition(word_is_scalar(b, word, expected, raw)?))
    }),
    // Binary extents: the header word is the first word of both binary forms.
    recipe!(fz_bitstring_byte_extent(word, bit_pos), |b| {
        let bits = bits_from(b, word, bit_pos);
        let rounded = b.ins().iadd_imm_u(bits, 7);
        Some(Emitted::Value(b.ins().ushr_imm_u(rounded, 3)))
    }),
    recipe!(fz_bitstring_bit_extent(word, bit_pos), |b| Some(Emitted::Value(
        bits_from(b, word, bit_pos)
    ))),
    // Binary comparison: in place unless the bytes themselves must be read.
    binary_compare!(fz_op_eq_bb, BinaryCompare::Eq),
    binary_compare!(fz_op_neq_bb, BinaryCompare::Neq),
    binary_compare!(fz_op_lt_bb, BinaryCompare::Lt),
    binary_compare!(fz_op_lte_bb, BinaryCompare::Lte),
    binary_compare!(fz_op_gt_bb, BinaryCompare::Gt),
    binary_compare!(fz_op_gte_bb, BinaryCompare::Gte),
    // The window of a binary.
    binary_slice!(fz_bs_slice_ref(process, source, pos, bit_len)),
    // Integer arithmetic.
    overflowing!(fz_op_add_ii, sadd_overflow),
    overflowing!(fz_op_sub_ii, ssub_overflow),
    overflowing!(fz_op_mul_ii, smul_overflow),
    recipe!(fz_op_neg_i(operand), |b| {
        let zero = b.ins().iconst(types::I64, 0);
        let (value, failed) = b.ins().ssub_overflow(zero, operand);
        Some(Emitted::Checked { value, failed })
    }),
    // Integer bit operations.
    recipe!(fz_op_band_ii(left, right), |b| Some(Emitted::Value(
        b.ins().band(left, right)
    ))),
    recipe!(fz_op_bor_ii(left, right), |b| Some(Emitted::Value(
        b.ins().bor(left, right)
    ))),
    recipe!(fz_op_bxor_ii(left, right), |b| Some(Emitted::Value(
        b.ins().bxor(left, right)
    ))),
    recipe!(fz_op_bnot_i(operand), |b| Some(Emitted::Value(b.ins().bnot(operand)))),
    recipe!(fz_op_bsl_ii(value, count), |b| Some(emit_shift(
        b,
        value,
        count,
        Shift::Left
    ))),
    recipe!(fz_op_bsr_ii(value, count), |b| Some(emit_shift(
        b,
        value,
        count,
        Shift::Right
    ))),
    // Integer comparison.
    int_compare!(fz_op_lt_ii, IntCC::SignedLessThan),
    int_compare!(fz_op_lte_ii, IntCC::SignedLessThanOrEqual),
    int_compare!(fz_op_gt_ii, IntCC::SignedGreaterThan),
    int_compare!(fz_op_gte_ii, IntCC::SignedGreaterThanOrEqual),
    int_compare!(fz_op_eq_ii, IntCC::Equal),
    int_compare!(fz_op_neq_ii, IntCC::NotEqual),
    int_compare!(fz_op_identical_ii, IntCC::Equal),
    int_compare!(fz_op_not_identical_ii, IntCC::NotEqual),
    // A null C pointer is the zero word.
    recipe!(fz_c_pointer_null(_process, stream), |b| Some(Emitted::Condition(
        b.ins().icmp_imm_s(IntCC::Equal, stream, 0)
    ))),
    // Two atoms are the same atom exactly when their ids are equal, so a
    // comparison whose operands are both known atoms is an `icmp` of their
    // stored words; any other pair is the runtime function's.
    recipe!(fz_op_eq(_process, left, left_kind, right, right_kind), |b| {
        both_atoms(b, left_kind, right_kind).then(|| Emitted::Condition(b.ins().icmp(IntCC::Equal, left, right)))
    }),
    recipe!(fz_op_identical(_process, left, left_kind, right, right_kind), |b| {
        both_atoms(b, left_kind, right_kind).then(|| Emitted::Condition(b.ins().icmp(IntCC::Equal, left, right)))
    }),
    recipe!(fz_op_neq(_process, left, left_kind, right, right_kind), |b| {
        both_atoms(b, left_kind, right_kind).then(|| Emitted::Condition(b.ins().icmp(IntCC::NotEqual, left, right)))
    }),
    recipe!(fz_op_not_identical(_process, left, left_kind, right, right_kind), |b| {
        both_atoms(b, left_kind, right_kind).then(|| Emitted::Condition(b.ins().icmp(IntCC::NotEqual, left, right)))
    }),
    atom_compare!(fz_value_cmp_ref),
    // The entry count of a map or struct.
    map_count!(fz_map_count),
    // Tuples: the arity from the header word and the field layout.
    Recipe {
        symbol: {
            let _: unsafe extern "C" fn(_, _) -> _ = fz_tuple_size;
            stringify!(fz_tuple_size)
        },
        arity: 2,
        emit: Emit::TupleSize,
    },
    Recipe {
        symbol: {
            let _: unsafe extern "C" fn(_, _, _) -> _ = fz_tuple_elem;
            stringify!(fz_tuple_elem)
        },
        arity: 3,
        emit: Emit::TupleElem,
    },
    Recipe {
        symbol: {
            let _: unsafe extern "C" fn(_, _, _, _, _) -> _ = fz_tuple_put;
            stringify!(fz_tuple_put)
        },
        arity: 5,
        emit: Emit::TuplePut,
    },
    // Float comparison. `NotEqual` is Cranelift's unordered-or-not-equal and
    // the rest are ordered, which is how Rust's `!=`, `<`, `<=`, `>`, `>=` and
    // `==` treat a NaN.
    float_compare!(fz_op_lt_ff, FloatCC::LessThan),
    float_compare!(fz_op_lte_ff, FloatCC::LessThanOrEqual),
    float_compare!(fz_op_gt_ff, FloatCC::GreaterThan),
    float_compare!(fz_op_gte_ff, FloatCC::GreaterThanOrEqual),
    float_compare!(fz_op_eq_ff, FloatCC::Equal),
    float_compare!(fz_op_neq_ff, FloatCC::NotEqual),
    // Float negation and absolute value.
    recipe!(fz_op_neg_f(operand), |b| Some(Emitted::Value(b.ins().fneg(operand)))),
    recipe!(fz_op_abs_f(operand), |b| Some(Emitted::Value(b.ins().fabs(operand)))),
    // List cells.
    Recipe {
        symbol: {
            let _: unsafe extern "C" fn(_, _, _, _, _) -> _ = fz_list_cons_stored;
            stringify!(fz_list_cons_stored)
        },
        arity: HeadLane::Stored.arity(),
        emit: Emit::Cell(HeadLane::Stored),
    },
    list_cell!(fz_list_cons_any(process, head, tail, tail_kind), HeadLane::Ref),
    // List cells rebuilt from the cell they replace.
    Recipe {
        symbol: {
            let _: unsafe extern "C" fn(_, _, _, _, _, _, _) -> _ = fz_list_reuse_or_cons_parts;
            REUSE_REF_HEAD
        },
        arity: 6,
        emit: Emit::Reuse(ReuseLane::Ref),
    },
    list_reuse!(
        fz_list_reuse_or_cons_parts(process, list, head_raw, head_kind, tail, tail_kind, rewrite),
        ReuseLane::Parts
    ),
    // Scalar boxes.
    scalar_box!(fz_box_int_for_any(process, raw), BoxLane::Int),
    scalar_box!(fz_box_float_for_any(process, raw), BoxLane::Float),
    scalar_box!(fz_box_opaque_for_any(process, raw, kind), BoxLane::Opaque),
    // Structs, tuples and closures: the heap methods the interpreter calls.
    heap_object!(
        "Heap::alloc_struct_unwritten",
        Heap::alloc_struct_unwritten,
        3,
        Emit::Struct
    ),
    heap_object!(
        "Heap::alloc_flat_map_unwritten",
        Heap::alloc_flat_map_unwritten,
        3,
        Emit::Map
    ),
    heap_object!("Heap::alloc_closure", Heap::alloc_closure, 6, Emit::Closure),
];

/// The row for the runtime function `symbol`, if the table has one.
pub(crate) fn recipe_for(symbol: &str) -> Option<&'static Recipe> {
    RECIPES.iter().find(|row| row.symbol == symbol)
}

/// Emit the instructions for the in-place runtime function `symbol` applied
/// to `args`, or `None` when the table has no row for it or the row declines
/// this instance, and the call is to be emitted instead. Only the builder is
/// needed, because an in-place row never calls the runtime. A row that may
/// call the runtime on a cold path, or that places an object, is not emitted
/// here: asking for one is a bug, and answered by a panic rather than a call
/// that would quietly bring the runtime path back.
pub(crate) fn emit_inline(b: &mut FunctionBuilder<'_>, symbol: &str, args: &[ir::Value]) -> Option<Emitted> {
    let row = recipe_for(symbol)?;
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    match row.emit {
        Emit::InPlace(emit) => emit(b, args),
        Emit::BinaryCompare(_) | Emit::AtomCompare | Emit::MapCount => {
            panic!("`{symbol}` may call the runtime on a cold path; ask for it through `emit_with_runtime`")
        }
        Emit::TuplePut | Emit::TupleSize | Emit::TupleElem => {
            panic!("`{symbol}` reads the function body's lanes; ask for it through `emit_in_body`")
        }
        Emit::Cell(_) | Emit::Reuse(_) | Emit::Struct | Emit::Map | Emit::Closure | Emit::Box(_) | Emit::Slice => {
            panic!(
                "`{symbol}` places an object; ask for it through `emit_cell`, `emit_reuse`, `emit_box`, `emit_slice` or `emit_object`"
            )
        }
    }
}

/// [`emit_inline`] for a site that can call the runtime: it also answers the
/// rows that call the runtime function on a cold path. Every runtime call
/// whose answer is read goes through here, so a row's fast path is taken
/// wherever the call is made. The tuple rows read the lanes only a function
/// body has: at any other site they are the runtime call.
pub(crate) fn emit_with_runtime<B: RuntimeCaller>(body: &mut B, symbol: &str, args: &[ir::Value]) -> Option<Emitted> {
    match recipe_for(symbol)?.emit {
        Emit::BinaryCompare(which) => Some(Emitted::Condition(emit_binary_compare(body, which, args))),
        Emit::AtomCompare => emit_atom_compare(body, args),
        Emit::MapCount => Some(Emitted::Value(emit_map_count(body, args))),
        Emit::TuplePut | Emit::TupleSize | Emit::TupleElem => None,
        _ => body.with_builder(|b| emit_inline(b, symbol, args)),
    }
}

/// [`emit_with_runtime`] for a call site in a function body: it also answers
/// the tuple rows, which read the body's lanes.
pub(crate) fn emit_in_body<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> Option<Emitted> {
    match recipe_for(symbol)?.emit {
        Emit::TuplePut => Some(Emitted::Value(emit_tuple_put(body, args))),
        Emit::TupleSize => Some(emit_tuple_size(body, args)),
        Emit::TupleElem => Some(emit_tuple_elem(body, args)),
        _ => emit_with_runtime(body, symbol, args),
    }
}

/// Place the list cell the runtime function `symbol` places, applied to
/// `args` (the process, the head, and the tail's address and kind), and answer
/// its ref word. The
/// site is registered in `scope`.
pub(crate) fn emit_cell<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> ir::Value {
    let row = recipe_for(symbol).unwrap_or_else(|| panic!("`{symbol}` has no recipe"));
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    match row.emit {
        Emit::Cell(lane) => emit_list_cell(body, lane, args),
        Emit::InPlace(_)
        | Emit::BinaryCompare(_)
        | Emit::AtomCompare
        | Emit::MapCount
        | Emit::TuplePut
        | Emit::TupleSize
        | Emit::TupleElem => {
            panic!("`{symbol}` answers in place; ask for it through `emit_in_body`")
        }
        Emit::Reuse(_) => panic!("`{symbol}` reuses or places a list cell; ask for it through `emit_reuse`"),
        Emit::Struct | Emit::Map | Emit::Closure => {
            panic!("`{symbol}` places a struct or closure; ask for it through `emit_object`")
        }
        Emit::Box(_) => panic!("`{symbol}` places a scalar box; ask for it through `emit_box`"),
        Emit::Slice => panic!("`{symbol}` slices a binary; ask for it through `emit_slice`"),
    }
}

/// Answer the cell the runtime function `symbol` answers: the source cell
/// reused, or a new cell placed. `args` are the function's, process first; the
/// head kind of the parts row and the rewrite permission are constants. The
/// site of a new cell is registered in the body's scope.
pub(crate) fn emit_reuse<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> ir::Value {
    let row = recipe_for(symbol).unwrap_or_else(|| panic!("`{symbol}` has no recipe"));
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    match row.emit {
        Emit::Reuse(lane) => emit_list_reuse(body, lane, args, |body, value| {
            constant_of(body.b, value).unwrap_or_else(|| panic!("`{symbol}` needs its permission constant"))
        }),
        Emit::InPlace(_)
        | Emit::BinaryCompare(_)
        | Emit::AtomCompare
        | Emit::MapCount
        | Emit::TuplePut
        | Emit::TupleSize
        | Emit::TupleElem => {
            panic!("`{symbol}` answers in place; ask for it through `emit_in_body`")
        }
        Emit::Cell(_) => panic!("`{symbol}` places a list cell; ask for it through `emit_cell`"),
        Emit::Struct | Emit::Map | Emit::Closure => {
            panic!("`{symbol}` places a struct or closure; ask for it through `emit_object`")
        }
        Emit::Box(_) => panic!("`{symbol}` places a scalar box; ask for it through `emit_box`"),
        Emit::Slice => panic!("`{symbol}` slices a binary; ask for it through `emit_slice`"),
    }
}

/// Place the scalar box the runtime function `symbol` places, applied to
/// `args` (the process, the payload and, for an opaque box, its kind), and
/// answer its ref word. The site is registered in the body's scope.
pub(crate) fn emit_box<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> ir::Value {
    let row = recipe_for(symbol).unwrap_or_else(|| panic!("`{symbol}` has no recipe"));
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    match row.emit {
        Emit::Box(lane) => emit_scalar_box(body, lane, args),
        Emit::InPlace(_)
        | Emit::BinaryCompare(_)
        | Emit::AtomCompare
        | Emit::MapCount
        | Emit::TuplePut
        | Emit::TupleSize
        | Emit::TupleElem => {
            panic!("`{symbol}` answers in place; ask for it through `emit_in_body`")
        }
        Emit::Cell(_) => panic!("`{symbol}` places a list cell; ask for it through `emit_cell`"),
        Emit::Reuse(_) => panic!("`{symbol}` reuses or places a list cell; ask for it through `emit_reuse`"),
        Emit::Struct | Emit::Map | Emit::Closure => {
            panic!("`{symbol}` places a struct or closure; ask for it through `emit_object`")
        }
        Emit::Slice => panic!("`{symbol}` slices a binary; ask for it through `emit_slice`"),
    }
}

/// The binary the runtime function `symbol` makes of a window of a binary:
/// `args` are the function's, process first, and the window must lie inside
/// the source. The site of a copy placed in place is registered in the body's
/// scope.
pub(crate) fn emit_slice<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> ir::Value {
    let row = recipe_for(symbol).unwrap_or_else(|| panic!("`{symbol}` has no recipe"));
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    match row.emit {
        Emit::Slice => emit_binary_slice(body, args),
        Emit::InPlace(_)
        | Emit::BinaryCompare(_)
        | Emit::AtomCompare
        | Emit::MapCount
        | Emit::TuplePut
        | Emit::TupleSize
        | Emit::TupleElem => {
            panic!("`{symbol}` answers in place; ask for it through `emit_in_body`")
        }
        Emit::Cell(_) => panic!("`{symbol}` places a list cell; ask for it through `emit_cell`"),
        Emit::Reuse(_) => panic!("`{symbol}` reuses or places a list cell; ask for it through `emit_reuse`"),
        Emit::Struct | Emit::Map | Emit::Closure => {
            panic!("`{symbol}` places a struct or closure; ask for it through `emit_object`")
        }
        Emit::Box(_) => panic!("`{symbol}` places a scalar box; ask for it through `emit_box`"),
    }
}

/// Place the struct or closure the heap method `symbol` places, applied to
/// `args`, and write its header. The arguments after the process are
/// constants, except a closure's code address: they fix the object's size and
/// header words when the code is emitted. The site is registered in `scope`.
pub(crate) fn emit_object<M: cranelift_module::Module>(
    body: &mut CodegenFn<'_, '_, M>,
    symbol: &str,
    args: &[ir::Value],
) -> Placed {
    let row = recipe_for(symbol).unwrap_or_else(|| panic!("`{symbol}` has no recipe"));
    assert_eq!(
        args.len(),
        row.arity,
        "recipe `{symbol}` takes {} arguments, got {}",
        row.arity,
        args.len()
    );
    let constant_word = |index: usize| {
        constant_of(body.b, args[index]).unwrap_or_else(|| panic!("`{symbol}` needs argument {index} to be a constant"))
    };
    let constant = |index: usize| constant_word(index) as u32;
    match row.emit {
        Emit::Struct => emit_struct(body, constant_word(1) as u64, constant(2) as usize),
        Emit::Map => emit_flat_map(body, constant_word(1) as u64, constant(2) as usize),
        Emit::Closure => {
            let count = constant(3) as usize;
            let header = closure_header_word(
                ClosureDenotationId::from_runtime_word(constant(1)),
                closure_captured_field(count).unwrap_or_else(|overflow| panic!("{overflow}")),
                u16::try_from(constant(4)).expect("a halt kind fits the closure header"),
                u16::try_from(constant(2)).expect("an arity fits the closure header"),
            );
            let code = function_of(body.b, args[5])
                .unwrap_or_else(|| panic!("`{symbol}` needs argument 5 to be a function's address"));
            emit_closure(body, HeapAllocKind::Closure, header, lambda_size_for_count(count), code)
        }
        Emit::InPlace(_)
        | Emit::BinaryCompare(_)
        | Emit::AtomCompare
        | Emit::MapCount
        | Emit::TuplePut
        | Emit::TupleSize
        | Emit::TupleElem
        | Emit::Cell(_)
        | Emit::Reuse(_)
        | Emit::Box(_)
        | Emit::Slice => {
            panic!("`{symbol}` does not place a struct or closure")
        }
    }
}

/// The header word of the binary `word` names: the first word of both forms.
pub(super) fn header_word(b: &mut FunctionBuilder<'_>, word: ir::Value) -> ir::Value {
    let address = address_field(b, word);
    b.ins().load(types::I64, MemFlagsData::trusted(), address, 0)
}

/// The bits of the binary `word` names that lie from `bit_pos` on: the bit
/// length its header word holds, less the position.
fn bits_from(b: &mut FunctionBuilder<'_>, word: ir::Value, bit_pos: ir::Value) -> ir::Value {
    let header = header_word(b, word);
    let bit_len = bit_len_of_header(b, header);
    b.ins().isub(bit_len, bit_pos)
}

/// Whether a ref word is not `false` and not `nil`: every word of another kind
/// is, and an atom is unless it is one of those two.
fn truthy(b: &mut FunctionBuilder<'_>, word: ir::Value) -> ir::Value {
    let kind = kind_field(b, word);
    let is_atom = b.ins().icmp_imm_s(IntCC::Equal, kind, i64::from(ValueKind::ATOM.tag()));
    let id = address_field(b, word);
    let is_false = b.ins().icmp_imm_s(IntCC::Equal, id, i64::from(FALSE_ATOM_ID));
    let is_nil = b.ins().icmp_imm_s(IntCC::Equal, id, i64::from(NIL_ATOM_ID));
    let falsy_id = b.ins().bor(is_false, is_nil);
    let falsy = b.ins().band(is_atom, falsy_id);
    b.ins().bxor_imm_u(falsy, 1)
}

/// Whether `word` is a ref of `kind` whose raw payload is `raw`. Only an atom and an integer have instructions: an atom's payload
/// is its address field, an integer's is the word that address names. The
/// integer is read only after its kind is known, because a word of another
/// kind has an address field that is not an address.
fn word_is_scalar(b: &mut FunctionBuilder<'_>, word: ir::Value, kind: ValueKind, raw: ir::Value) -> Option<ir::Value> {
    let same_kind = {
        let found = kind_field(b, word);
        b.ins().icmp_imm_s(IntCC::Equal, found, i64::from(kind.tag()))
    };
    let answer = match kind {
        ValueKind::ATOM => {
            let id = address_field(b, word);
            let same_id = b.ins().icmp(IntCC::Equal, id, raw);
            b.ins().band(same_kind, same_id)
        }
        ValueKind::INT => same_kind_then(b, same_kind, |b| {
            let address = address_field(b, word);
            let stored = b.ins().load(types::I64, MemFlagsData::trusted(), address, 0);
            b.ins().icmp(IntCC::Equal, stored, raw)
        }),
        _ => return None,
    };
    Some(answer)
}

/// `emit`'s `I8` answer when `condition` holds, and `0` without running `emit`
/// when it does not.
fn same_kind_then(
    b: &mut FunctionBuilder<'_>,
    condition: ir::Value,
    emit: impl FnOnce(&mut FunctionBuilder<'_>) -> ir::Value,
) -> ir::Value {
    let guarded = b.create_block();
    let join = b.create_block();
    b.append_block_param(join, types::I8);
    let no = b.ins().iconst(types::I8, 0);
    b.ins().brif(condition, guarded, &[], join, &[BlockArg::Value(no)]);
    b.switch_to_block(guarded);
    b.seal_block(guarded);
    let answer = emit(b);
    b.ins().jump(join, &[BlockArg::Value(answer)]);
    b.switch_to_block(join);
    b.seal_block(join);
    b.block_params(join)[0]
}

/// The function whose address `value` is, when a `func_addr` made it.
pub(super) fn function_of(b: &FunctionBuilder<'_>, value: ir::Value) -> Option<FuncId> {
    let ValueDef::Result(inst, _) = b.func.dfg.value_def(value) else {
        return None;
    };
    let InstructionData::FuncAddr { func_ref, .. } = b.func.dfg.insts[inst] else {
        return None;
    };
    let ir::ExternalName::User(name) = &b.func.dfg.ext_funcs[func_ref].name else {
        return None;
    };
    Some(FuncId::from_u32(b.func.params.user_named_funcs()[*name].index))
}

/// The integer `value` was made from, when an `iconst` made it.
/// Whether both kind words are the constant kind of an atom, so the stored
/// words beside them are atom ids.
pub(super) fn both_atoms(b: &FunctionBuilder<'_>, left_kind: ir::Value, right_kind: ir::Value) -> bool {
    let atom = i64::from(ValueKind::ATOM.tag());
    constant_of(b, left_kind) == Some(atom) && constant_of(b, right_kind) == Some(atom)
}

pub(super) fn constant_of(b: &FunctionBuilder<'_>, value: ir::Value) -> Option<i64> {
    let ValueDef::Result(inst, _) = b.func.dfg.value_def(value) else {
        return None;
    };
    match b.func.dfg.insts[inst] {
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => Some(imm.bits()),
        _ => None,
    }
}

#[cfg(test)]
#[path = "recipe_test.rs"]
pub(super) mod recipe_test;
