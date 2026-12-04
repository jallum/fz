//! What the code generator knows about the processor it emits for.
//!
//! [`CodeTarget`] is the one interface: the CLIF that turns a ref word into a
//! pointer to read through, the frame-pointer setting, how C returns a pair
//! and places variadic arguments, and how many lanes of a tuple travel field
//! by field. Each processor implements it in its own file, on the type the
//! runtime's own `Target` names for it. A ref word is laid out the same on
//! every processor, so reading its kind and its address is one sequence in
//! `native_codegen::clif`, not a question for the target. The host's
//! implementation is [`Host`]; the runtime chooses it.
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

    /// The pointer a `load` or `store` reads or writes through, for a ref
    /// word: the word itself where the hardware ignores its kind and literal
    /// bit (the top byte), the address alone where it faults on them. Its only uses are as
    /// the base of a load or store, possibly plus an offset within the object.
    fn access_pointer(b: &mut FunctionBuilder<'_>, ref_word: ir::Value) -> ir::Value;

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
