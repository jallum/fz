use super::binop::stored_words;
use super::*;
use crate::compiler2::LoweredExtern;
use crate::compiler2::native_codegen::{ExternLane, emit_fn_body, emit_variadic_c_call, jit_builder};
use crate::dispatch_matrix::pattern::GuardExtern;
use crate::fast_hash::HashMap;
use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
use cranelift_codegen::ir::{self, AbiParam, InstBuilder, MemFlagsData, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{Linkage, Module};
use fz_runtime::any_value::Stored;
use fz_runtime::extern_binary::{fz_binary_as_cstring, fz_binary_as_ptr};
use fz_runtime::symbol_lookup::fz_extern_symbol_addr;
use std::ffi::CString;
#[cfg(not(unix))]
use std::ffi::c_void;
use std::mem::transmute;
#[cfg(not(unix))]
use std::ptr::null_mut;
#[cfg(test)]
use std::sync::Mutex;
#[cfg(test)]
use std::sync::atomic::Ordering;

/// `fz_abi` selects what a declared parameter type MEANS, exactly as it does in
/// the backend: a C function taking `binary` wants a `*const u8` into the
/// bytes, an fz runtime helper wants the tagged value ref it works in.
fn marshal_arg(proc: *mut Process, value: AnyValue, ty: ExternTy, fz_abi: bool) -> Result<ArgWord, String> {
    Ok(match ty {
        ExternTy::I64 => ArgWord::Int(value.as_i64().ok_or_else(|| {
            "internal error: an integer extern parameter received a non-integer after entry dispatch".to_string()
        })? as u64),
        ExternTy::Opaque(kind) => match value {
            AnyValue::Opaque(held, word) if held == kind => ArgWord::Int(word),
            _ => {
                return Err(
                    "internal error: a pid or reference extern parameter received another kind after entry dispatch"
                        .to_string(),
                );
            }
        },
        // A C `int` parameter is the low half of the fz integer. The word is
        // still handed over whole -- a callee reading an `int` reads the low
        // 32 bits of the register -- so narrowing here is what makes the
        // variadic tail, which promotes the same word back, agree.
        ExternTy::I32 => ArgWord::Int(value.as_i64().ok_or_else(|| {
            "internal error: an integer extern parameter received a non-integer after entry dispatch".to_string()
        })? as i32 as i64 as u64),
        ExternTy::F64 => ArgWord::Float(value.as_float().ok_or_else(|| {
            "internal error: a float extern parameter received a non-float after entry dispatch".to_string()
        })?),
        ExternTy::Bool => ArgWord::Int(match value {
            AnyValue::Atom(id) if id == fz_runtime::any_value::FALSE_ATOM_ID => 0,
            AnyValue::Atom(id) if id == fz_runtime::any_value::TRUE_ATOM_ID => 1,
            _ => {
                return Err(
                    "internal error: a boolean extern parameter received a non-boolean after entry dispatch"
                        .to_string(),
                );
            }
        }),
        ExternTy::BinaryCursor => {
            return Err(
                "`binary_cursor` is two arguments, the binary and its position, before it is marshalled".to_string(),
            );
        }
        ExternTy::StoredValue => {
            return Err("`stored_value` is two words, marshalled by `stored_words`".to_string());
        }
        ExternTy::Binary | ExternTy::CString if fz_abi => ArgWord::Int(value.extern_arg_ref_word(proc)?),
        ExternTy::Binary => ArgWord::Int((unsafe { fz_binary_as_ptr(value.extern_arg_ref_word(proc)?) }) as u64),
        ExternTy::CString => {
            ArgWord::Int((unsafe { fz_binary_as_cstring(proc, value.extern_arg_ref_word(proc)?) }) as u64)
        }
        ExternTy::Any => ArgWord::Int(value.extern_arg_ref_word(proc)?),
        ExternTy::Unit | ExternTy::Never => {
            return Err(format!("{:?} is not a valid extern argument marshal class", ty));
        }
    })
}

#[derive(Debug)]
pub(super) enum ExternCallValue {
    Scalar(AnyValue),
    /// A checked extern reported that its operation has no result.
    CheckedFailure(crate::dispatch_matrix::pattern::LastResort),
    /// A `never` extern returned having failed the current process, as
    /// `fz_panic` does: the process ends here.
    /// A `never`-returning extern came back: the process failed, or a raise
    /// is waiting for the interpreter's handler frame.
    ProcessFailed,
}

/// The parts of a fixed-arity extern a call reads, borrowed from whichever
/// declaration holds them.
#[derive(Clone, Copy)]
pub(super) struct FixedExtern<'a> {
    pub(super) abi: ExternAbi,
    pub(super) symbol: &'a str,
    pub(super) params: &'a [ExternTy],
    pub(super) ret: &'a ExternReturn,
}

impl<'a> From<&'a GuardExtern> for FixedExtern<'a> {
    fn from(guard: &'a GuardExtern) -> Self {
        Self {
            abi: guard.abi,
            symbol: &guard.symbol,
            params: &guard.params,
            ret: &guard.ret,
        }
    }
}

pub(super) fn call_lowered_extern(
    runtime: &mut IrInterpRuntime,
    signature: &LoweredExtern,
    marshals: Option<&[ExternTy]>,
    args: &[AnyValue],
) -> Result<ExternCallValue, String> {
    if signature.variadic {
        return call_variadic_extern(runtime, signature, marshals, args);
    }
    call_fixed_extern(
        runtime,
        FixedExtern {
            abi: signature.abi,
            symbol: &signature.symbol,
            params: &signature.params,
            ret: &signature.ret,
        },
        args,
    )
}

pub(super) fn call_fixed_extern(
    runtime: &mut IrInterpRuntime,
    signature: FixedExtern<'_>,
    args: &[AnyValue],
) -> Result<ExternCallValue, String> {
    // Arity is enforced where the call is lowered; this guards the transmute
    // below against a caller that bypassed lowering, where `zip` would
    // silently truncate.
    let arguments: usize = signature.params.iter().map(|ty| ty.wire().count()).sum();
    if args.len() != arguments {
        return Err(format!(
            "extern `{}` declares {} argument(s) but was called with {}",
            signature.symbol,
            arguments,
            args.len()
        ));
    }
    let fp = resolve_symbol(signature.symbol)?;
    // An `extern "fz"` helper receives the current process as an implicit first
    // argument, declared rather than matched by name.
    let fz_abi = signature.abi.takes_process();
    let mut raw_args: Vec<ArgWord> = Vec::with_capacity(args.len() + 1);
    if fz_abi {
        raw_args.push(ArgWord::Int(runtime.cur_proc() as u64));
    }
    let mut values = args.iter().copied();
    for ty in signature.params.iter().copied() {
        for wire in ty.wire() {
            let value = values
                .next()
                .expect("argument words were counted against the parameters");
            if wire == ExternTy::StoredValue {
                raw_args.extend(stored_words(runtime.cur_proc(), value)?.map(ArgWord::Int));
            } else {
                raw_args.push(marshal_arg(runtime.cur_proc(), value, wire, fz_abi)?);
            }
        }
    }
    // `dispatch_fn_*` transmute to a concrete fn type, so the interpreter has a
    // ceiling the backend does not. Reported here, where the declaration is
    // still in hand, rather than panicking inside the dispatch:
    // the process word spends one of the slots, so an `extern "fz"` reaches the
    // ceiling one declared parameter sooner and the count alone would mislead.
    if raw_args.len() > MAX_INTERP_EXTERN_ARGS {
        return Err(format!(
            "extern `{}` passes {} argument(s){} to the interpreter, which supports at most {}",
            signature.symbol,
            raw_args.len(),
            if fz_abi { " including the implicit process" } else { "" },
            MAX_INTERP_EXTERN_ARGS,
        ));
    }
    let result = unsafe { call_declared_return(fp, &raw_args, signature.ret) };
    // A helper that reports through the execution context leaves its error
    // pending; that error is the answer whatever lane the call came back in.
    // A macro's fault sink reports a failure this way, so a failure during
    // expansion is a compile error.
    if let Some(error) = runtime.take_callback_error() {
        return Err(error);
    }
    match result? {
        ExternCallValue::ProcessFailed if !unsafe { &*runtime.cur_proc() }.diverged() => {
            Err(format!("extern `{}` declared Never returned", signature.symbol))
        }
        value => Ok(value),
    }
}

/// A C variadic call, made through a generated trampoline.
///
/// The interpreter has no linker, so it resolves the foreign address by name
/// and then needs a machine that can call it. That machine is one small JIT'd
/// function per call shape, which reads the marshalled argument words out of
/// an array and reaches `emit_variadic_c_call` — the same lowering compiled
/// code uses, so both doors make the identical machine call. Handing the words
/// over through a pointer keeps the trampoline at two parameters, so the
/// argument ceiling the fixed-arity path lives under never applies here.
fn call_variadic_extern(
    runtime: &mut IrInterpRuntime,
    signature: &LoweredExtern,
    marshals: Option<&[ExternTy]>,
    args: &[AnyValue],
) -> Result<ExternCallValue, String> {
    let arg_tys = marshals.ok_or_else(|| {
        format!(
            "variadic extern `{}` has unresolved marshal metadata in backend execution",
            signature.symbol
        )
    })?;
    if arg_tys.len() != args.len() {
        return Err(format!(
            "variadic extern `{}` expected {} marshal classes but saw {} args",
            signature.symbol,
            arg_tys.len(),
            args.len()
        ));
    }
    let ret_ty = signature
        .ret
        .scalar_ty()
        .ok_or_else(|| format!("variadic extern `{}` cannot return an aggregate", signature.symbol))?;
    if ret_ty == ExternTy::F64 {
        return Err(format!(
            "variadic extern `{}` returns a float, which the generated variadic call does not carry",
            signature.symbol
        ));
    }
    if ret_ty == ExternTy::StoredValue {
        return Err(format!(
            "variadic extern `{}` returns `stored_value`, two words, which the generated variadic call does not carry",
            signature.symbol
        ));
    }
    let cname = CString::new(signature.symbol.as_str()).map_err(|e| format!("bad symbol name: {e}"))?;
    let callee = unsafe { fz_extern_symbol_addr(cname.as_ptr()) };
    if callee == 0 {
        return Err(format!("dlsym: symbol `{}` not found", signature.symbol));
    }

    // Each argument is one machine word in the array the trampoline reads. A
    // fixed float parameter travels in the float bank, and the trampoline
    // loads its slot as an `f64` to put it there.
    let words: Vec<u64> = args
        .iter()
        .zip(arg_tys.iter().copied())
        .map(|(value, ty)| marshal_arg(runtime.cur_proc(), *value, ty, false).map(ArgWord::bits))
        .collect::<Result<_, _>>()?;

    let fixed_count = signature.params.len();
    let shape = VariadicShape {
        // A parameter that carries no value has no lane; `marshal_arg` refuses
        // one above, so the word it would occupy is never reached.
        fixed: arg_tys[..fixed_count]
            .iter()
            .map(|ty| ty.lane().unwrap_or(types::I64))
            .collect(),
        variadic: arg_tys.len() - fixed_count,
        ret: ret_ty.lane(),
    };
    let trampoline = runtime.variadic_trampolines().get_or_generate(&shape)?;
    let ret = unsafe { trampoline(callee, words.as_ptr()) };

    // The trampoline sign extends a `c_int` result before returning it, so
    // every integer-lane answer arrives here as a full 64-bit word.
    match ret_ty {
        ExternTy::I64 | ExternTy::I32 => Ok(ExternCallValue::Scalar(AnyValue::Int(ret as i64))),
        ExternTy::Opaque(kind) => Ok(ExternCallValue::Scalar(AnyValue::Opaque(kind, ret))),
        ExternTy::Bool => Ok(ExternCallValue::Scalar(decode_bool_word(ret))),
        ExternTy::Any | ExternTy::Binary | ExternTy::CString => {
            interp_value_from_extern_ref_word(ret).map(ExternCallValue::Scalar)
        }
        ExternTy::Unit => Ok(ExternCallValue::Scalar(interp_nil_value())),
        ExternTy::Never => Err(format!("extern `{}` declared Never returned", signature.symbol)),
        ExternTy::F64 => unreachable!("a float-returning variadic extern is refused above"),
        ExternTy::BinaryCursor => Err(format!(
            "extern `{}` returns `binary_cursor`, a parameter-only type",
            signature.symbol
        )),
        ExternTy::StoredValue => unreachable!("a `stored_value`-returning variadic extern is refused above"),
    }
}

/// Everything about a variadic call that decides the trampoline's code, and
/// nothing about the particular call: the fixed parameters' register lanes,
/// how many variadic words follow them, and the result lane.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct VariadicShape {
    fixed: Vec<ir::Type>,
    variadic: usize,
    ret: Option<ir::Type>,
}

/// `extern "C" fn(callee: usize, words: *const u64) -> u64`. A call with no
/// result answers zero.
type VariadicTrampoline = unsafe extern "C" fn(usize, *const u64) -> u64;

/// The generated variadic trampolines, and the JIT module holding their code.
///
/// The module owns the machine code its finalized pointers name, so the two
/// live together and the interpreter that hands out a pointer is the owner of
/// the module it points into.
pub(super) struct VariadicTrampolines {
    module: JITModule,
    fbctx: FunctionBuilderContext,
    generated: HashMap<VariadicShape, VariadicTrampoline>,
}

impl VariadicTrampolines {
    pub(super) fn new() -> Self {
        Self {
            module: JITModule::new(jit_builder()),
            fbctx: FunctionBuilderContext::new(),
            generated: HashMap::default(),
        }
    }

    fn get_or_generate(&mut self, shape: &VariadicShape) -> Result<VariadicTrampoline, String> {
        if let Some(&trampoline) = self.generated.get(shape) {
            return Ok(trampoline);
        }
        let trampoline = self.generate(shape)?;
        self.generated.insert(shape.clone(), trampoline);
        Ok(trampoline)
    }

    fn generate(&mut self, shape: &VariadicShape) -> Result<VariadicTrampoline, String> {
        let mut sig = self.module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::I64));
        let name = format!("fz_variadic_trampoline_{}", self.generated.len());
        let func_id = self
            .module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|error| format!("declare {name}: {error}"))?;
        emit_fn_body(&mut self.module, &mut self.fbctx, sig, func_id, |module, b| {
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let callee = b.block_params(entry)[0];
            let words = b.block_params(entry)[1];
            let fixed: Vec<(ir::Value, ir::Type)> = shape
                .fixed
                .iter()
                .enumerate()
                .map(|(index, &lane)| (load_word(b, words, index, lane), lane))
                .collect();
            let variadic: Vec<ir::Value> = (0..shape.variadic)
                .map(|index| load_word(b, words, shape.fixed.len() + index, types::I64))
                .collect();
            let result = emit_variadic_c_call(b, module.isa(), callee, &fixed, &variadic, shape.ret);
            // The trampoline hands one 64-bit word back, so a half-width C
            // result is widened here rather than by every caller.
            let answer = match result {
                Some(value) if shape.ret == Some(types::I32) => b.ins().sextend(types::I64, value),
                Some(value) => value,
                None => b.ins().iconst(types::I64, 0),
            };
            b.ins().return_(&[answer]);
        })
        .map_err(|error| format!("define {name}: {error}"))?;
        self.module
            .finalize_definitions()
            .map_err(|error| format!("finalize {name}: {error}"))?;
        let code = self.module.get_finalized_function(func_id);
        // Safety: the body just emitted has exactly this signature, and the
        // module that owns its code outlives this cache entry.
        Ok(unsafe { transmute::<*const u8, VariadicTrampoline>(code) })
    }
}

/// One argument word out of the array, in the register lane it travels in.
fn load_word(b: &mut FunctionBuilder<'_>, words: ir::Value, index: usize, lane: ir::Type) -> ir::Value {
    b.ins().load(lane, MemFlagsData::trusted(), words, (index * 8) as i32)
}

/// The declared RETURN picks the lane the answer comes back in. A float is
/// returned in the float bank, so reading the integer return register gave
/// back whatever happened to be there -- for `libc::sqrt` that was the
/// argument's own bits, which looked exactly like a plausible answer.
///
/// # Safety
/// `fp` must be a function whose parameters travel in the banks `raw_args`
/// names, in order, and whose return matches `ret`.
unsafe fn call_declared_return(
    fp: *const (),
    raw_args: &[ArgWord],
    ret: &ExternReturn,
) -> Result<ExternCallValue, String> {
    match ret {
        ExternReturn::Scalar(ExternTy::F64) => {
            let value = unsafe { dispatch_fn_returning_float(fp, raw_args) };
            Ok(ExternCallValue::Scalar(AnyValue::Float(value)))
        }
        ExternReturn::Scalar(ExternTy::Unit) => {
            unsafe { dispatch_fn_void(fp, raw_args) };
            Ok(ExternCallValue::Scalar(interp_nil_value()))
        }
        ExternReturn::Scalar(ExternTy::Never) => {
            unsafe { dispatch_fn_void(fp, raw_args) };
            Ok(ExternCallValue::ProcessFailed)
        }
        ExternReturn::Scalar(ExternTy::I64) => {
            let value = unsafe { dispatch_fn_returning_int(fp, raw_args) };
            Ok(ExternCallValue::Scalar(AnyValue::Int(value as i64)))
        }
        ExternReturn::Scalar(ExternTy::Opaque(kind)) => {
            let value = unsafe { dispatch_fn_returning_int(fp, raw_args) };
            Ok(ExternCallValue::Scalar(AnyValue::Opaque(*kind, value)))
        }
        // A C `int` result occupies only the low half of the return register.
        // Reading the whole register is how `open`'s -1 becomes 4294967295 on
        // a platform whose libc leaves the upper half zero.
        ExternReturn::Scalar(ExternTy::I32) => {
            let value = unsafe { dispatch_fn_returning_c_int(fp, raw_args) };
            Ok(ExternCallValue::Scalar(AnyValue::Int(value as i64)))
        }
        ExternReturn::Scalar(ExternTy::Bool) => {
            let value = unsafe { dispatch_fn_returning_int(fp, raw_args) };
            Ok(ExternCallValue::Scalar(decode_bool_word(value)))
        }
        ExternReturn::Scalar(ExternTy::Any | ExternTy::Binary | ExternTy::CString) => {
            let value = unsafe { dispatch_fn_returning_int(fp, raw_args) };
            interp_value_from_extern_ref_word(value).map(ExternCallValue::Scalar)
        }
        ExternReturn::Scalar(ExternTy::StoredValue) => {
            let stored = unsafe { dispatch_fn_returning_stored(fp, raw_args) };
            interp_value_from_stored(stored, "stored_value extern result").map(ExternCallValue::Scalar)
        }
        ExternReturn::Scalar(ExternTy::BinaryCursor) => {
            Err("`binary_cursor` stands only as a parameter, never as a result".to_string())
        }
        ExternReturn::Checked(lane, failure) => {
            let fields = [*lane, ExternTy::Bool];
            let [value, failed] = unsafe { dispatch_fn_returning_pair(fp, raw_args, fields) }?;
            Ok(
                if matches!(failed, AnyValue::Atom(id) if id == fz_runtime::any_value::TRUE_ATOM_ID) {
                    ExternCallValue::CheckedFailure(failure.clone())
                } else {
                    ExternCallValue::Scalar(value)
                },
            )
        }
    }
}

fn decode_bool_word(word: u64) -> AnyValue {
    interp_bool_value(word != 0)
}

/// How many machine words the `dispatch_fn_*` family can forward: as many as
/// SysV x86-64 passes in integer registers, so none spills to the stack. An
/// `extern "fz"` spends one on the implicit process word.
const MAX_INTERP_EXTERN_ARGS: usize = 6;

/// The address to call for a declared extern symbol.
///
/// One resolver answers for every symbol: `fz_extern_symbol_addr` searches the
/// loaded image, then the standard C libraries. The declaration is the
/// authority on how that address is called -- its ABI, parameter lanes and
/// result lane are what the caller transmutes to.
pub(super) fn resolve_symbol(name: &str) -> Result<*const (), String> {
    #[cfg(test)]
    if let Some(fp) = tests_support::lookup_test_symbol(name) {
        return Ok(fp);
    }

    let cname = CString::new(name).map_err(|e| format!("bad symbol name: {}", e))?;
    let addr = unsafe { fz_extern_symbol_addr(cname.as_ptr()) };
    if addr == 0 {
        return Err(format!("dlsym: symbol `{}` not found", name));
    }
    Ok(addr as *const ())
}

/// One extern argument, in the register bank the C ABI passes it in.
///
/// Integers and floats travel in DIFFERENT banks, so the fn type the address is
/// transmuted to has to name each parameter's bank exactly. Handing an `f64`'s
/// bits across as a `u64` puts them in the integer bank, where a callee reading
/// `xmm0`/`d0` never looks -- which is why `libc::sqrt(9.0)` used to answer
/// `9.0`: the argument never arrived, and the caller read its own bits back out
/// of the integer return register.
#[derive(Clone, Copy, Debug)]
enum ArgWord {
    Int(u64),
    Float(f64),
}

impl ArgWord {
    /// The argument's bits as one word, whichever bank it travels in.
    fn bits(self) -> u64 {
        match self {
            Self::Int(word) => word,
            Self::Float(value) => value.to_bits(),
        }
    }
}

/// The integer-bank words of `args` in order, then the float-bank words in
/// order, each bank padded to `MAX_INTERP_EXTERN_ARGS`.
fn register_banks(args: &[ArgWord]) -> ([u64; MAX_INTERP_EXTERN_ARGS], [f64; MAX_INTERP_EXTERN_ARGS]) {
    let mut ints = [0; MAX_INTERP_EXTERN_ARGS];
    let mut floats = [0.0; MAX_INTERP_EXTERN_ARGS];
    let (mut next_int, mut next_float) = (0, 0);
    for arg in args {
        match *arg {
            ArgWord::Int(word) => {
                ints[next_int] = word;
                next_int += 1;
            }
            ArgWord::Float(value) => {
                floats[next_float] = value;
                next_float += 1;
            }
        }
    }
    (ints, floats)
}

/// Call `fp` with `args` and read the result as `$ret`.
///
/// The C ABIs the interpreter runs under (SysV x86-64 and AAPCS64) give a
/// scalar argument the next free register of its own bank, integer or float,
/// whatever the other bank holds. So every arrangement of up to
/// `MAX_INTERP_EXTERN_ARGS` arguments is one call: the integer words in the
/// integer registers in order, and the float words in the float registers in
/// order. A callee reads the registers its parameters name and never the
/// padding after them.
macro_rules! dispatch_shapes {
    ($fp:expr, $args:expr, $ret:ty) => {{
        assert!(
            $args.len() <= MAX_INTERP_EXTERN_ARGS,
            "arity {} is refused before dispatch (max {MAX_INTERP_EXTERN_ARGS})",
            $args.len()
        );
        let ([i0, i1, i2, i3, i4, i5], [f0, f1, f2, f3, f4, f5]) = register_banks($args);
        let call: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64, f64, f64, f64, f64, f64, f64) -> $ret =
            unsafe { transmute($fp) };
        unsafe { call(i0, i1, i2, i3, i4, i5, f0, f1, f2, f3, f4, f5) }
    }};
}

#[cfg(not(all(unix, any(target_arch = "x86_64", target_arch = "aarch64"))))]
compile_error!(
    "the interpreter's extern call assigns integer and float registers independently, as SysV x86-64 and AAPCS64 do"
);

unsafe fn dispatch_fn_returning_int(fp: *const (), args: &[ArgWord]) -> u64 {
    dispatch_shapes!(fp, args, u64)
}

unsafe fn dispatch_fn_returning_c_int(fp: *const (), args: &[ArgWord]) -> i32 {
    dispatch_shapes!(fp, args, i32)
}

/// A `stored_value` result: a value's word and kind, which a C callee returns
/// in two integer registers.
unsafe fn dispatch_fn_returning_stored(fp: *const (), args: &[ArgWord]) -> Stored {
    dispatch_shapes!(fp, args, Stored)
}

unsafe fn dispatch_fn_returning_float(fp: *const (), args: &[ArgWord]) -> f64 {
    dispatch_shapes!(fp, args, f64)
}

#[repr(C)]
struct PairII {
    first: u64,
    second: u64,
}

#[repr(C)]
struct PairIF {
    first: u64,
    second: f64,
}

#[repr(C)]
struct PairFI {
    first: f64,
    second: u64,
}

#[repr(C)]
struct PairFF {
    first: f64,
    second: f64,
}

#[cfg(test)]
#[path = "extern_call_test.rs"]
mod extern_call_test;

unsafe fn dispatch_fn_returning_pair(
    fp: *const (),
    args: &[ArgWord],
    fields: [ExternTy; 2],
) -> Result<[AnyValue; 2], String> {
    fn int_field(word: u64, ty: ExternTy) -> Result<AnyValue, String> {
        match ty {
            ExternTy::I64 => Ok(AnyValue::Int(word as i64)),
            ExternTy::Bool => Ok(decode_bool_word(word)),
            _ => Err(format!("foreign integer return register cannot decode {ty:?}")),
        }
    }
    match fields {
        [ExternTy::F64, ExternTy::F64] => {
            let pair = dispatch_shapes!(fp, args, PairFF);
            Ok([AnyValue::Float(pair.first), AnyValue::Float(pair.second)])
        }
        [ExternTy::F64, second] => {
            let pair = dispatch_shapes!(fp, args, PairFI);
            Ok([AnyValue::Float(pair.first), int_field(pair.second, second)?])
        }
        [first, ExternTy::F64] => {
            let pair = dispatch_shapes!(fp, args, PairIF);
            Ok([int_field(pair.first, first)?, AnyValue::Float(pair.second)])
        }
        [first, second] => {
            let pair = dispatch_shapes!(fp, args, PairII);
            Ok([int_field(pair.first, first)?, int_field(pair.second, second)?])
        }
    }
}

unsafe fn dispatch_fn_void(fp: *const (), args: &[ArgWord]) {
    dispatch_shapes!(fp, args, ())
}

// ===== Test-only symbol registry (fz-swt.7) ================================

/// fz-swt.10 — expose the test counter dtor's raw address so JIT-leg
/// fixture tests can register it with the `JITBuilder`. Lives in this
/// module to share the `DTOR_FIRED` / `DTOR_LAST_PAYLOAD` statics with
/// the interp-leg tests below.
#[cfg(test)]
pub(crate) fn tests_support_test_dtor_addr() -> *const u8 {
    tests_support::_resource_test_dtor as *const u8
}

#[cfg(test)]
pub(crate) fn tests_support_resolved_symbol_addr(name: &str) -> Result<*const (), String> {
    resolve_symbol(name)
}

/// fz-swt.10 — accessors for the test dtor counters, used by both the
/// interp-leg tests in this file and native backend tests.
#[cfg(test)]
pub(crate) fn tests_support_dtor_reset() {
    tests_support::DTOR_FIRED.store(0, Ordering::Relaxed);
    tests_support::DTOR_LAST_PAYLOAD.store(0, Ordering::Relaxed);
}

#[cfg(test)]
pub(crate) fn tests_support_dtor_fired() -> usize {
    tests_support::DTOR_FIRED.load(Ordering::Relaxed)
}

#[cfg(test)]
pub(crate) fn tests_support_dtor_last_payload() -> u64 {
    tests_support::DTOR_LAST_PAYLOAD.load(Ordering::Relaxed)
}

/// The test symbols answering `stored_value`, each with its address.
#[cfg(test)]
pub(crate) fn tests_support_stored_symbols() -> impl Iterator<Item = (&'static str, *const u8)> {
    tests_support::STORED_SYMBOLS.into_iter().map(|name| {
        let address = tests_support::lookup_test_symbol(name).expect("a stored test symbol is registered");
        (name, address as *const u8)
    })
}

/// fz-swt.10 — shared lock so JIT-leg and interp-leg resource tests
/// don't race on the static `DTOR_*` counters.
#[cfg(test)]
pub(crate) fn tests_support_lock() -> &'static Mutex<()> {
    static LOCK: Mutex<()> = Mutex::new(());
    &LOCK
}

#[cfg(test)]
pub(crate) mod tests_support {
    use fz_runtime::any_value::{Stored, TRUE_ATOM_ID, ValueKind};
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    pub static DTOR_FIRED: AtomicUsize = AtomicUsize::new(0);
    pub static DTOR_LAST_PAYLOAD: AtomicU64 = AtomicU64::new(0);

    pub unsafe extern "C" fn _test_never_returns() {}

    /// The answers of a callee declared `:: stored_value`: a value's word and
    /// kind in two registers. Each takes the word to answer with.
    pub extern "C" fn _test_stored_int(word: u64) -> Stored {
        Stored::of_parts(word, ValueKind::INT)
    }

    pub extern "C" fn _test_stored_float(word: u64) -> Stored {
        Stored::of_parts((word as f64).to_bits(), ValueKind::FLOAT)
    }

    pub extern "C" fn _test_stored_atom(_word: u64) -> Stored {
        Stored::of_parts(u64::from(TRUE_ATOM_ID), ValueKind::ATOM)
    }

    pub extern "C" fn _test_stored_pid(word: u64) -> Stored {
        Stored::of_parts(word, ValueKind::PID)
    }

    /// A callee taking a tuple as a stored pair and a field index, answering
    /// the index as an integer.
    pub extern "C" fn _test_stored_field(_tuple_word: u64, _tuple_kind: u64, index: u64) -> Stored {
        Stored::of_parts(index, ValueKind::INT)
    }

    /// The symbols above, by name, for the JIT's symbol table.
    pub const STORED_SYMBOLS: [&str; 5] = [
        "_test_stored_int",
        "_test_stored_float",
        "_test_stored_atom",
        "_test_stored_pid",
        "_test_stored_field",
    ];

    /// Counter-bumping dtor. Used by the fz-side test as the
    /// `&_resource_test_dtor/1` wrapped extern: bumps a global counter
    /// and records the payload it received. Verifies that the BIF stored
    /// the right C-ABI fn ptr and that off-heap sweep invoked it on the right
    /// payload.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn _resource_test_dtor(payload: u64) {
        DTOR_FIRED.fetch_add(1, Ordering::Relaxed);
        DTOR_LAST_PAYLOAD.store(payload, Ordering::Relaxed);
    }

    pub fn lookup_test_symbol(name: &str) -> Option<*const ()> {
        match name {
            "_resource_test_dtor" => Some(_resource_test_dtor as *const ()),
            "_test_never_returns" => Some(_test_never_returns as *const ()),
            "_test_stored_int" => Some(_test_stored_int as *const ()),
            "_test_stored_float" => Some(_test_stored_float as *const ()),
            "_test_stored_atom" => Some(_test_stored_atom as *const ()),
            "_test_stored_pid" => Some(_test_stored_pid as *const ()),
            "_test_stored_field" => Some(_test_stored_field as *const ()),
            _ => None,
        }
    }
}
