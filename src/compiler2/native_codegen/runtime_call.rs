//! Calling a runtime helper by its Rust function item.
//!
//! A helper the code generator emits a call to is an ordinary `extern "C"`
//! function in `fz_runtime`, and that item is the whole story: its type is
//! the wire signature, and `stringify!` of its name is the linker symbol.
//! `runtime_call!` reads both off the item, so a call cannot disagree with
//! the function it reaches — the lanes come from the Rust parameter types,
//! and a parameter type with no lane is a compile error.
//!
//! A helper is declared on first use in the body that calls it, memoized per
//! body, the way a source-visible extern declares itself.
//!
//! A helper reached only from a cold block may be a cold entry
//! (`fz_runtime::cold_entry`): `cold_entry_call!` declares it as clobbering
//! no register, so the body saves nothing on its common path for it.
//!
//! A helper that has a row in the inline recipe table (`recipe.rs`) is not
//! called: the row's instructions are emitted and no symbol is declared.

use super::recipe::{Emitted, emit_with_runtime};
use super::*;
use crate::fast_hash::HashMap;
use cranelift_codegen::ir::{self, AbiParam, InstBuilder, Signature, condcodes::IntCC};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId, Linkage, Module};
use fz_runtime::any_value::Stored;
use fz_runtime::construction::Appended;

/// The register lane a C scalar travels in. Integers and floats ride
/// different banks, so a parameter's Rust type decides its bank.
pub(crate) trait CLane {
    const LANE: ir::Type;
}

macro_rules! impl_c_lane {
    ($lane:expr; $($ty:ty),+ $(,)?) => {
        $(impl CLane for $ty {
            const LANE: ir::Type = $lane;
        })+
    };
}

impl_c_lane!(ir::types::I64; i64, u64, usize);
impl_c_lane!(ir::types::I32; i32, u32);
impl_c_lane!(ir::types::I8; i8, u8, bool);
impl_c_lane!(ir::types::F64; f64);

impl<T> CLane for *mut T {
    const LANE: ir::Type = ir::types::I64;
}

impl<T> CLane for *const T {
    const LANE: ir::Type = ir::types::I64;
}

/// The result lanes of a helper: none for a helper that returns nothing, two
/// for one that returns a pair of words.
pub(crate) trait CRet {
    const LANES: &'static [ir::Type];
}

impl CRet for () {
    const LANES: &'static [ir::Type] = &[];
}

impl<T: CLane> CRet for T {
    const LANES: &'static [ir::Type] = &[T::LANE];
}

impl CRet for Appended {
    const LANES: &'static [ir::Type] = &[ir::types::I64, ir::types::I64];
}

impl CRet for Stored {
    const LANES: &'static [ir::Type] = &[ir::types::I64, ir::types::I64];
}

/// A runtime helper's Cranelift signature, read off its Rust function type.
pub(crate) trait RuntimeFn {
    /// In the module's default calling convention: a runtime export is a
    /// plain C function, so the target names the convention.
    fn signature<M: Module>(module: &mut M) -> Signature;
}

macro_rules! impl_runtime_fn {
    ($($param:ident),*) => {
        impl<$($param: CLane,)* R: CRet> RuntimeFn for unsafe extern "C" fn($($param),*) -> R {
            fn signature<M: Module>(module: &mut M) -> Signature {
                let mut sig = module.make_signature();
                $(sig.params.push(AbiParam::new($param::LANE));)*
                sig.returns.extend(R::LANES.iter().map(|&lane| AbiParam::new(lane)));
                sig
            }
        }
    };
}

impl_runtime_fn!();
impl_runtime_fn!(A);
impl_runtime_fn!(A, B);
impl_runtime_fn!(A, B, C);
impl_runtime_fn!(A, B, C, D);
impl_runtime_fn!(A, B, C, D, E);
impl_runtime_fn!(A, B, C, D, E, F);
impl_runtime_fn!(A, B, C, D, E, F, G);
impl_runtime_fn!(A, B, C, D, E, F, G, H);
impl_runtime_fn!(A, B, C, D, E, F, G, H, I);
impl_runtime_fn!(A, B, C, D, E, F, G, H, I, J);

/// Declare a runtime helper in `module`. Declaration is by name and is
/// idempotent, so every body that calls a helper reaches the same symbol.
pub(crate) fn declare_runtime_fn<M: Module, F: RuntimeFn>(module: &mut M, name: &str, _item: F) -> FuncId {
    let sig = F::signature(module);
    module
        .declare_function(name, Linkage::Import, &sig)
        .unwrap_or_else(|error| panic!("declare runtime helper `{name}`: {error}"))
}

/// The reference `func` calls runtime helper `name` through, declared on first
/// use and memoized in `refs` by its linker name.
pub(crate) fn runtime_call_ref<M: Module, F: RuntimeFn>(
    module: &mut M,
    func: &mut ir::Function,
    refs: &mut HashMap<&'static str, ir::FuncRef>,
    name: &'static str,
    item: F,
) -> ir::FuncRef {
    if let Some(&callee) = refs.get(name) {
        return callee;
    }
    let id = declare_runtime_fn(module, name, item);
    let callee = import_call_ref(module, id, func);
    refs.insert(name, callee);
    callee
}

/// The reference `func` calls the cold entry `name` through. A cold entry
/// (`fz_runtime::cold_entry`) clobbers no register and returns nothing, so
/// its signature is the item's under the convention that says so.
pub(crate) fn cold_entry_ref<M: Module, F: RuntimeFn>(
    module: &mut M,
    func: &mut ir::Function,
    refs: &mut HashMap<&'static str, ir::FuncRef>,
    name: &'static str,
    _item: F,
) -> ir::FuncRef {
    if let Some(&callee) = refs.get(name) {
        return callee;
    }
    let mut sig = F::signature(module);
    assert!(sig.returns.is_empty(), "cold entry `{name}` returns nothing");
    sig.call_conv = CallConv::PreserveAll;
    let id = module
        .declare_function(name, Linkage::Import, &sig)
        .unwrap_or_else(|error| panic!("declare cold entry `{name}`: {error}"));
    let callee = import_call_ref(module, id, func);
    refs.insert(name, callee);
    callee
}

/// A body under construction that can call runtime helpers: it holds the
/// module that declares the symbol and the builder that emits the call.
pub(crate) trait RuntimeCaller {
    /// The function-local reference to a helper, declared on first use and
    /// memoized by its linker name.
    fn runtime_func_ref<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F) -> ir::FuncRef;

    /// Run `emit` against the body's builder.
    fn with_builder<R>(&mut self, emit: impl FnOnce(&mut FunctionBuilder<'_>) -> R) -> R;

    fn emit_call(&mut self, callee: ir::FuncRef, args: &[ir::Value]) -> ir::Inst {
        self.with_builder(|b| b.ins().call(callee, args))
    }

    fn sole_result(&mut self, call: ir::Inst) -> ir::Value {
        self.with_builder(|b| b.inst_results(call)[0])
    }

    /// Emit a call to a runtime helper. The returned `Inst` carries the
    /// results, if the helper has any. The inline recipe table is not asked:
    /// a recipe stands for a helper's answer, and this call is for one whose
    /// results are not read as a value.
    fn call_runtime<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F, args: &[ir::Value]) -> ir::Inst {
        let callee = self.runtime_func_ref(name, item);
        self.emit_call(callee, args)
    }

    /// A runtime helper's single result: the instructions of its inline
    /// recipe when the table has one for this call, else the call's result.
    fn call_runtime1<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F, args: &[ir::Value]) -> ir::Value
    where
        Self: Sized,
    {
        match emit_with_runtime(self, name, args) {
            Some(Emitted::Value(value)) => value,
            Some(other) => panic!("`{name}` answers {other:?}, not a value; ask for it by its shape"),
            None => {
                let call = self.call_runtime(name, item, args);
                self.sole_result(call)
            }
        }
    }

    /// A runtime helper's truth as an `I8` condition: the instructions of its
    /// inline recipe when the table has one for this call, else the call's
    /// result compared with zero.
    fn call_runtime_condition<F: RuntimeFn + Copy>(
        &mut self,
        name: &'static str,
        item: F,
        args: &[ir::Value],
    ) -> ir::Value
    where
        Self: Sized,
    {
        match emit_with_runtime(self, name, args) {
            Some(Emitted::Condition(condition)) => condition,
            Some(other) => panic!("`{name}` answers {other:?}, not a condition; ask for it by its shape"),
            None => {
                let call = self.call_runtime(name, item, args);
                let word = self.sole_result(call);
                self.with_builder(|b| b.ins().icmp_imm_s(IntCC::NotEqual, word, 0))
            }
        }
    }
}

impl<M: Module> RuntimeCaller for CodegenFn<'_, '_, M> {
    fn runtime_func_ref<F: RuntimeFn + Copy>(&mut self, name: &'static str, item: F) -> ir::FuncRef {
        runtime_call_ref(self.jmod, self.b.func, &mut self.cache.runtime_funcs, name, item)
    }

    fn with_builder<R>(&mut self, emit: impl FnOnce(&mut FunctionBuilder<'_>) -> R) -> R {
        emit(self.b)
    }
}

/// Call a runtime helper named by its Rust function item:
/// `runtime_call!(body, fz_share_list_spine, [cell])`. The item
/// must be in scope at the call site.
macro_rules! runtime_call {
    ($body:expr, $item:ident, [$($arg:expr),* $(,)?]) => {{
        let args: &[cranelift_codegen::ir::Value] = &[$($arg),*];
        let item: unsafe extern "C" fn($(runtime_call!(@lane $arg)),*) -> _ = $item;
        $body.call_runtime(stringify!($item), item, args)
    }};
    (@lane $arg:expr) => {
        _
    };
}

/// Call a cold entry named by its Rust function item, from a cold block:
/// `cold_entry_call!(body, fz_heap_room, [process, bytes])`, yielding the
/// function's one-word answer. No register is clobbered and nothing is
/// returned: the entry leaves the answer in the process's `cold_answer`,
/// read here straight after the call. The process is the first argument.
macro_rules! cold_entry_call {
    ($body:expr, $item:ident, [$($arg:expr),* $(,)?]) => {{
        let args: &[cranelift_codegen::ir::Value] = &[$($arg),*];
        let item: unsafe extern "C" fn($(runtime_call!(@lane $arg)),*) = $item;
        let callee = $crate::compiler2::native_codegen::runtime_call::cold_entry_ref(
            $body.jmod,
            $body.b.func,
            &mut $body.cache.runtime_funcs,
            stringify!($item),
            item,
        );
        $body.b.ins().call(callee, args);
        $body.b.ins().load(
            cranelift_codegen::ir::types::I64,
            cranelift_codegen::ir::MemFlagsData::trusted(),
            args[0],
            fz_runtime::process_abi::PROCESS_COLD_ANSWER_OFFSET,
        )
    }};
}

/// `runtime_call!` for a helper whose answer is a truth: an `I8` condition.
macro_rules! runtime_condition {
    ($body:expr, $item:ident, [$($arg:expr),* $(,)?]) => {{
        let args: &[cranelift_codegen::ir::Value] = &[$($arg),*];
        let item: unsafe extern "C" fn($(runtime_call!(@lane $arg)),*) -> _ = $item;
        $body.call_runtime_condition(stringify!($item), item, args)
    }};
}

/// `runtime_call!` for a helper with one result, yielding that result.
macro_rules! runtime_call1 {
    ($body:expr, $item:ident, [$($arg:expr),* $(,)?]) => {{
        let args: &[cranelift_codegen::ir::Value] = &[$($arg),*];
        let item: unsafe extern "C" fn($(runtime_call!(@lane $arg)),*) -> _ = $item;
        $body.call_runtime1(stringify!($item), item, args)
    }};
}

/// The function-local reference to a runtime helper, for a site that needs
/// the reference itself rather than a call. The parentheses hold one `_` per
/// parameter: `runtime_func_ref!(body, fz_type_of(_))`.
#[cfg(test)]
macro_rules! runtime_func_ref {
    ($body:expr, $item:ident($($lane:tt),* $(,)?)) => {{
        let item: unsafe extern "C" fn($($lane),*) -> _ = $item;
        $body.runtime_func_ref(stringify!($item), item)
    }};
}

/// The module-level `FuncId` of a runtime helper, for a site that needs the
/// symbol itself rather than a call — a relocation into static data, say.
/// The parentheses hold one `_` per parameter:
/// `runtime_fn_id!(jmod, shared_bin_destructor_noop(_))`.
macro_rules! runtime_fn_id {
    ($module:expr, $item:ident($($lane:tt),* $(,)?)) => {{
        let item: unsafe extern "C" fn($($lane),*) -> _ = $item;
        $crate::compiler2::native_codegen::runtime_call::declare_runtime_fn($module, stringify!($item), item)
    }};
}

#[cfg(test)]
pub(crate) use runtime_func_ref;
pub(crate) use {cold_entry_call, runtime_call, runtime_call1, runtime_condition, runtime_fn_id};
