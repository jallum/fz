//! What the code generator knows about the processor it emits for.
//!
//! [`CodeTarget`] is the one interface: the CLIF that reads a ref word's kind
//! and tags a fresh object's address, the frame-pointer setting, how C returns
//! a pair and places variadic arguments, and how many lanes of a tuple travel
//! field by field. Each processor implements it in its own file, on the type
//! the runtime's own `Target` names for it, so the term-word layout is one
//! fact the code generator and the runtime share. The host's implementation is
//! [`Host`]; the runtime chooses it.
//!
//! Nothing outside this tree and the runtime's asks which processor it is.

mod aarch64;
mod x86_64;

use crate::fz_ir::ExternTy;
use crate::ir_codegen::CodegenError;
use cranelift_codegen::ir;
use cranelift_frontend::FunctionBuilder;
pub(crate) use fz_runtime::target::{Aarch64, Host, Target, X86_64};
use target_lexicon::Triple;

/// A processor's answers to the questions the code generator asks of it.
pub(crate) trait CodeTarget: Target {
    /// The most lanes a tuple travels in field by field: the processor's
    /// integer argument registers, past which a lane is a stack slot.
    const TUPLE_LANE_BUDGET: usize;

    /// Whether every function saves the frame pointer, even one that makes no
    /// call that returns to it.
    const FRAME_RECORD_IN_EVERY_FUNCTION: bool;

    /// The kind of a ref word, in the low bits of an `I64`: the kind field
    /// with the literal bit dropped.
    fn kind_field(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value;

    /// The address of a freshly placed object under the kind word `tag_word`,
    /// as a ref word.
    fn tag_fresh_address(b: &mut FunctionBuilder<'_>, address: ir::Value, tag_word: i64) -> ir::Value;

    /// The lanes a C function returns the two scalar fields of a pair in, on
    /// `triple`, or why this target does not return a pair.
    fn c_pair_return_types(triple: &Triple, fields: [ExternTy; 2]) -> Result<[ir::Type; 2], CodegenError>;

    /// How many integer parameters have to follow a variadic call's fixed
    /// prefix, as padding, so the variadic values land where `triple` expects
    /// to find them.
    fn variadic_integer_padding(triple: &Triple, fixed: &[(ir::Value, ir::Type)]) -> usize;
}

#[cfg(test)]
#[path = "target_test.rs"]
mod target_test;

#[cfg(test)]
#[path = "pinned_register_test.rs"]
mod pinned_register_test;
