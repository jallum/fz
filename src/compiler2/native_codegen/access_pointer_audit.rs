//! A check, built into test builds only, that a pointer made by
//! `access_pointer` is only ever dereferenced.
//!
//! `access_pointer` marks the value it returns with a value label, which a
//! function keeps for itself. When a function is finished, every marked value
//! and every value derived from one by adding to it or passing it to a block
//! must be used only as the address of a load or a store. Any other use reads
//! the pointer as a number, which is `address_value`'s.

use crate::fast_hash::HashSet;
use cranelift_codegen::ir::{self, InstBuilder, InstructionData, Opcode, ValueLabel, ValueLabelAssignments};
use cranelift_frontend::FunctionBuilder;

const POINTER_LABEL: u32 = 0xACCE55;

/// Marks `pointer`, the answer to `access_pointer` of `ref_word`, and answers
/// the value to dereference. A target whose hardware loads through a ref word
/// as it is answers the word itself, which the function also uses as a number;
/// the audit follows a value of its own, an add of nothing that the optimizer
/// removes.
pub(super) fn mark(b: &mut FunctionBuilder<'_>, ref_word: ir::Value, pointer: ir::Value) -> ir::Value {
    let pointer = if pointer == ref_word {
        b.ins().iadd_imm_s(pointer, 0)
    } else {
        pointer
    };
    b.func.dfg.collect_debug_info();
    b.set_val_label(pointer, ValueLabel::from_u32(POINTER_LABEL));
    pointer
}

/// Panics, naming each instruction, if `func` uses a marked pointer as
/// anything but the address of a load or store.
pub(super) fn assert_only_dereferenced(func: &ir::Function) {
    let misuses = misuses(func);
    assert!(
        misuses.is_empty(),
        "an `access_pointer` result is used as a number in `{}`; that use takes `address_value`:\n{}",
        func.name,
        misuses.join("\n")
    );
}

fn marked(func: &ir::Function) -> HashSet<ir::Value> {
    let Some(labels) = &func.dfg.values_labels else {
        return HashSet::default();
    };
    labels
        .iter()
        .filter(|(_, assignment)| {
            matches!(assignment, ValueLabelAssignments::Starts(starts)
                if starts.iter().any(|start| start.label.as_u32() == POINTER_LABEL))
        })
        .map(|(value, _)| *value)
        .collect()
}

/// The instructions that use a pointer, or a value derived from one, as
/// something other than the address of a load or a store.
pub(super) fn misuses(func: &ir::Function) -> Vec<String> {
    let mut pointers = marked(func);
    loop {
        let known = pointers.len();
        let mut misuses = Vec::new();
        for block in func.layout.blocks() {
            for inst in func.layout.block_insts(block) {
                pointers.extend(uses_of(func, inst, &pointers, &mut misuses));
            }
        }
        if pointers.len() == known {
            return misuses;
        }
    }
}

/// The values `inst` makes of the pointers it uses by adding to them or
/// passing them to a block, and a line in `misuses` for each use that is not
/// a dereference.
fn uses_of(
    func: &ir::Function,
    inst: ir::Inst,
    pointers: &HashSet<ir::Value>,
    misuses: &mut Vec<String>,
) -> Vec<ir::Value> {
    let dfg = &func.dfg;
    let is_pointer = |value: &ir::Value| pointers.contains(value);
    match &dfg.insts[inst] {
        InstructionData::Load { .. } => Vec::new(),
        InstructionData::Store { args: [stored, _], .. } => {
            if is_pointer(stored) {
                misuses.push(dfg.display_inst(inst).to_string());
            }
            Vec::new()
        }
        InstructionData::Binary {
            opcode: Opcode::Iadd,
            args,
        } if args.iter().any(is_pointer) => dfg.inst_results(inst).to_vec(),
        data => {
            if dfg.inst_args(inst).iter().any(is_pointer) {
                misuses.push(dfg.display_inst(inst).to_string());
            }
            passed_to_blocks(dfg, data, &is_pointer)
        }
    }
}

/// The parameters of the blocks `data` branches to that receive a pointer.
fn passed_to_blocks(
    dfg: &ir::DataFlowGraph,
    data: &InstructionData,
    is_pointer: &impl Fn(&ir::Value) -> bool,
) -> Vec<ir::Value> {
    let mut received = Vec::new();
    for call in data.branch_destination(&dfg.jump_tables, &dfg.exception_tables) {
        let params = dfg.block_params(call.block(&dfg.value_lists));
        for (at, arg) in call.args(&dfg.value_lists).enumerate() {
            if matches!(arg, ir::BlockArg::Value(value) if is_pointer(&value)) {
                received.push(params[at]);
            }
        }
    }
    received
}

#[cfg(test)]
#[path = "access_pointer_audit_test.rs"]
mod access_pointer_audit_test;
