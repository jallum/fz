//! Entry-block harness: bind entry params and load closure captures.

use super::*;
use crate::compiler2::NativeEntryAbi;
use crate::fast_hash::HashMap;
use crate::fz_ir::FnIr;
use cranelift_codegen::ir;
use cranelift_module::Module as ClModule;
use fz_runtime::any_value::Stored;
use std::rc::Rc;

pub(crate) struct EntryHarnessOut {
    pub(super) var_env: HashMap<u32, CodegenValue>,
    /// The caller's continuation: the signature's trailing i64, or for a
    /// continuation fn the outer continuation read from its frame. A machine
    /// function has none: it returns to its caller.
    pub(super) cont_param: Option<ir::Value>,
    /// A continuation fn's own closure (the frame it runs in).
    pub(super) self_ref: Option<ir::Value>,
    /// The shape of the body frame a continuation runs in, when it runs in one.
    pub(super) frame_shape: Option<Rc<FrameShape>>,
    /// A receive matcher's roots buffer.
    pub(super) receive_roots: Option<ir::Value>,
}

pub(crate) fn build_entry_harness<M: ClModule>(
    body: &mut CodegenFn<'_, '_, M>,
    env: &CodegenEnv<'_>,
    f: &FnIr,
    this_spec_id: u32,
    is_cont_fn: bool,
    entry_cl: ir::Block,
) -> EntryHarnessOut {
    let param_reprs = env.param_reprs;
    let entry_blk = f.block(f.entry);
    let mut var_env: HashMap<u32, CodegenValue> = HashMap::default();
    let params: Vec<ir::Value> = body.b.block_params(entry_cl).to_vec();
    let my_param_reprs = &param_reprs[this_spec_id as usize];
    if env.body_native(this_spec_id).entry_abi == NativeEntryAbi::Matcher {
        let receive_roots = harness_matcher(body, entry_blk, &params, my_param_reprs, &mut var_env);
        return EntryHarnessOut {
            var_env,
            cont_param: None,
            self_ref: None,
            frame_shape: None,
            receive_roots: Some(receive_roots),
        };
    }
    let mut self_ref = None;
    let mut frame_shape = None;
    let cont_param = if is_cont_fn {
        let continuation_extra_count = continuation_entry_extra_count(env.body_native(this_spec_id));
        let in_frame = env.body_native(this_spec_id).frame.is_some();
        let shape = Rc::new(env.resume_frame_shape(this_spec_id));
        let (outer, own) = harness_cont_fn(
            body,
            entry_blk,
            &params,
            my_param_reprs,
            continuation_extra_count,
            &shape,
            in_frame,
            &mut var_env,
        );
        self_ref = Some(own);
        frame_shape = in_frame.then_some(shape);
        Some(outer)
    } else {
        harness_plain_native(entry_blk, &params, my_param_reprs, &mut var_env)
    };
    EntryHarnessOut {
        var_env,
        cont_param,
        self_ref,
        frame_shape,
        receive_roots: None,
    }
}

/// Receive matcher entry harness, for `fz_runtime::park::MatcherFn`:
///   params[0], params[1] = the message's word and kind -> fz_param[0]
///   params[2]            = the pinned values, as stored pairs
///   params[3]            = the roots buffer, which is returned
/// Pinned value `i` becomes fz_param[1 + i], converted to the form its type
/// travels in.
fn harness_matcher<M: ClModule>(
    body: &mut CodegenFn<'_, '_, M>,
    entry_blk: &crate::fz_ir::Block,
    params: &[ir::Value],
    my_param_reprs: &[ArgRepr],
    var_env: &mut HashMap<u32, CodegenValue>,
) -> ir::Value {
    let (message, pinned) = entry_blk.params.split_first().expect("a matcher takes the message");
    var_env.insert(
        message.0,
        CodegenValue::Stored {
            word: params[0],
            kind: params[1],
        },
    );
    for (index, pin) in pinned.iter().enumerate() {
        let offset = (index * size_of::<Stored>()) as i32;
        let value = body.load_pair(params[2], offset, my_param_reprs[1 + index]);
        var_env.insert(pin.0, value);
    }
    params[3]
}

/// Cont fn entry harness:
///   params[0..N] = extras     -> fz_param[0..N]
///   params[N]    = self       -> closure ptr (the frame; given back after the reads)
/// The frame holds the outer continuation as slot 0 and the captures as slots
/// 1.., each read once as `shape` holds it:
///   self+8  : code_ptr
///   self+16 : refs, then stored pairs, then raw words
///
/// extras_count defaults to 1 (single-input call continuation), unless the
/// settled continuation entry ABI says otherwise.
/// Cont sig matches my_param_reprs[i]'s Cranelift type directly;
/// producer's Term::Return uses the same sig, so no coerce at
/// entry.
///
/// Tuple-field delivered continuations publish one entry block param per field,
/// not one synthetic tuple param. If the semantic program wants a tuple value,
/// native lowering reconstructs it explicitly in the body with `Prim::MakeTuple`.
///
/// Every slot is read into a register first, then the frame is released (see
/// `release_resumed_frame`), unless the frame is a body frame (`in_frame`):
/// other continuations of the body still read it, so it is never released at a
/// resume. Returns the outer continuation, which is the fn's `cont_param`, and
/// the frame the fn runs in.
fn harness_cont_fn<M: ClModule>(
    body: &mut CodegenFn<'_, '_, M>,
    entry_blk: &crate::fz_ir::Block,
    params: &[ir::Value],
    my_param_reprs: &[ArgRepr],
    extras_count: usize,
    shape: &FrameShape,
    in_frame: bool,
    var_env: &mut HashMap<u32, CodegenValue>,
) -> (ir::Value, ir::Value) {
    let mut param_cursor = 0;
    for (i, p) in entry_blk.params.iter().take(extras_count).enumerate() {
        let repr = my_param_reprs[i];
        var_env.insert(p.0, take_param_binding(params, &mut param_cursor, repr));
    }
    let self_val = params[param_cursor];
    let address = address_field(body.b, self_val);
    for (i, p) in entry_blk.params.iter().enumerate().skip(extras_count) {
        let slot = 1 + i - extras_count;
        let binding = body.load_slot(shape, address, slot, my_param_reprs[i]);
        var_env.insert(p.0, binding);
    }
    let read_outer = |body: &mut CodegenFn<'_, '_, M>| body.load_slot(shape, address, 0, ArgRepr::ValueRef).value();
    if in_frame {
        return (read_outer(body), self_val);
    }
    if outer_cont_read_after_release() {
        release_resumed_frame(body, self_val, shape);
        return (read_outer(body), self_val);
    }
    let outer_cont = read_outer(body);
    release_resumed_frame(body, self_val, shape);
    (outer_cont, self_val)
}

/// Plain native fn entry harness.
/// Cranelift sig: `(args..., cont) tail`.
/// All entry block params map 1:1 to leading Cranelift params via
/// each ArgRepr's abi_arity; the trailing slot carries the cont SSA.
///
/// Returns the trailing cont SSA value, which a machine function, returning
/// to its caller, does not have.
fn harness_plain_native(
    entry_blk: &crate::fz_ir::Block,
    params: &[ir::Value],
    my_param_reprs: &[ArgRepr],
    var_env: &mut HashMap<u32, CodegenValue>,
) -> Option<ir::Value> {
    let mut param_cursor = 0;
    for (i, p) in entry_blk.params.iter().enumerate() {
        let repr = my_param_reprs[i];
        var_env.insert(p.0, take_param_binding(params, &mut param_cursor, repr));
    }
    params.get(param_cursor).copied()
}

#[cfg(test)]
#[path = "entry_test.rs"]
mod entry_test;
