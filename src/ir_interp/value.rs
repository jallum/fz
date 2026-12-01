use super::*;
use crate::ast::BitType;
use crate::fast_hash::HashMap;
use crate::fz_ir::{FnId, Module};
use crate::runtime_type_predicate::RuntimeTypePredicate;
use fz_runtime::any_value::debug::render_value;
use fz_runtime::any_value::{
    AnyValue as RuntimeAnyValue, AnyValueRef, FALSE_ATOM_ID, NIL_ATOM_ID, Stored, TRUE_ATOM_ID, ValueKind,
};
use fz_runtime::ir_runtime::{
    fz_box_float_for_any, fz_box_int_for_any, fz_bs_read_binary_ref, fz_bs_read_float_ref, fz_bs_read_int_ref,
    fz_map_read, read_as,
};
use fz_runtime::process::Process;

#[derive(Clone, Copy, Debug)]
/// Interpreter/REPL convenience view only. Keep runtime ABI, heap storage,
/// mailbox/scheduler state, and generated JIT/AOT code on opaque tagged words
/// rather than letting this become another runtime value representation.
pub(crate) enum AnyValue {
    Null,
    Int(i64),
    /// A pid or a reference: its kind and its word. An open field a callee
    /// fills is one too, of kind `DESTINATION`.
    Opaque(ValueKind, u64),
    Float(f64),
    Atom(u32),
    EmptyList,
    /// A thin function reference: the function and its arity. Arity is part of
    /// a function reference's identity (Elixir writes one as `&f/1`), and it is
    /// what a rendered fun reports, so it travels with the reference rather
    /// than being reconstructed at the heap boundary (fz-gk4).
    FnRef(FnId, u16, fz_runtime::any_value::ClosureDenotationId),
    Ref(HeapRef),
}

/// A ref to a heap object. `HeapRef::new` refuses a scalar or the empty list,
/// so a scalar always has exactly one form in `AnyValue`, the inline one that
/// `is_truthy`, `is_false` and `is_nil` read.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HeapRef(AnyValueRef);

impl HeapRef {
    pub(crate) fn new(value: AnyValueRef) -> Result<Self, String> {
        if value.is_empty_list() {
            return Err(format!(
                "expected a heap object, got the empty list ({:#x})",
                value.raw_word()
            ));
        }
        if !value.tag().is_heap() {
            return Err(format!(
                "expected a heap object, got {:?} ({:#x})",
                value.tag(),
                value.raw_word()
            ));
        }
        Ok(Self(value))
    }

    pub(crate) fn raw(self) -> AnyValueRef {
        self.0
    }

    fn raw_mut(&mut self) -> &mut AnyValueRef {
        &mut self.0
    }
}

impl AnyValue {
    fn materialize_fn_ref(
        proc: *mut Process,
        fn_id: FnId,
        arity: u16,
        denotation: fz_runtime::any_value::ClosureDenotationId,
    ) -> Result<RuntimeAnyValue, String> {
        let node = &unsafe { &*proc }.node;
        let word = node.static_closure(denotation, arity, fn_id.0 as u64);
        Ok(RuntimeAnyValue::HeapRef(word))
    }

    /// The heap ref this value holds, if it holds one. A collection forwards
    /// it in place.
    pub(super) fn heap_ref_mut(&mut self) -> Option<&mut AnyValueRef> {
        match self {
            AnyValue::Ref(value) => Some(value.raw_mut()),
            _ => None,
        }
    }

    /// The destination word this value holds, if it holds one. A collection
    /// moves its cell and rebases it in place.
    pub(super) fn destination_mut(&mut self) -> Option<&mut u64> {
        match self {
            AnyValue::Opaque(ValueKind::DESTINATION, word) => Some(word),
            _ => None,
        }
    }

    pub(super) fn value(self, proc: *mut Process) -> Result<RuntimeAnyValue, String> {
        Ok(match self {
            AnyValue::Null => RuntimeAnyValue::null(),
            AnyValue::Int(value) => RuntimeAnyValue::int(value),
            AnyValue::Opaque(kind, word) => RuntimeAnyValue::Opaque(kind, word),
            AnyValue::Float(value) => RuntimeAnyValue::float(value),
            AnyValue::Atom(value) => RuntimeAnyValue::atom(value),
            AnyValue::EmptyList => RuntimeAnyValue::empty_list(),
            AnyValue::FnRef(fn_id, arity, denotation) => Self::materialize_fn_ref(proc, fn_id, arity, denotation)?,
            AnyValue::Ref(value) => RuntimeAnyValue::from_ref(value.raw())
                .map_err(|err| format!("interpreter ref storage view: {err:?}"))?,
        })
    }

    pub(super) fn extern_arg_ref_word(self, proc: *mut Process) -> Result<u64, String> {
        self.as_ref_word(proc)
    }

    /// The normaliser every path that turns a runtime word into an `AnyValue`
    /// must go through: a boxed scalar becomes its inline form here, so `Ref`
    /// only ever reaches its callers holding a heap object.
    pub(crate) fn from_any_value_ref(value: AnyValueRef) -> Result<Self, String> {
        interp_value_from_ref(value, "interpreter tagged mailbox value")
    }

    /// The value a stored word and kind spell, with no box made for a number.
    pub(crate) fn from_stored(stored: Stored, context: &str) -> Result<Self, String> {
        interp_value_from_stored(stored, context)
    }

    /// The word and kind this value is stored under, with no box made for a
    /// number. `proc` must be the running process: a function reference
    /// becomes a closure on its heap.
    pub(crate) fn stored(self, proc: *mut Process) -> Result<Stored, String> {
        self.value(proc).map(Stored::of)
    }

    /// Box this value into a heap ref word. The Int and Float arms allocate a
    /// ScalarBox on `proc`'s heap (`proc` must be the running process);
    /// Atom/Ref/EmptyList/Null arms are allocation-free and ignore it.
    pub(super) fn as_ref_word(self, proc: *mut Process) -> Result<u64, String> {
        match self {
            AnyValue::Null => Ok(AnyValueRef::null().raw_word()),
            AnyValue::Int(value) => Ok(fz_box_int_for_any(proc, value)),
            AnyValue::Opaque(kind, word) => Ok(fz_runtime::ir_runtime::fz_box_opaque_for_any(
                proc,
                word,
                kind.tag() as u64,
            )),
            AnyValue::Float(value) => Ok(fz_box_float_for_any(proc, value)),
            AnyValue::Atom(value) => Ok(AnyValueRef::atom(value).raw_word()),
            AnyValue::EmptyList => Ok(AnyValueRef::empty_list().raw_word()),
            AnyValue::FnRef(fn_id, arity, denotation) => Ok(Self::materialize_fn_ref(proc, fn_id, arity, denotation)?
                .ref_word()
                .raw_word()),
            AnyValue::Ref(value) => Ok(value.raw().raw_word()),
        }
    }

    /// Every `AnyValue` shape has a heap-object form: `Ref` already has one,
    /// and every scalar shape boxes onto `proc`'s heap the same way
    /// `as_ref_word` does. A caller that needs a ref word rather than a
    /// tagged `AnyValueRef`, such as an extern argument slot, still goes
    /// through `as_ref_word` directly.
    pub(crate) fn as_any_value_ref(self, proc: *mut Process) -> Result<AnyValueRef, String> {
        match self {
            AnyValue::Null => Ok(AnyValueRef::null()),
            AnyValue::EmptyList => Ok(AnyValueRef::empty_list()),
            AnyValue::Ref(value) => Ok(value.raw()),
            AnyValue::Int(_) | AnyValue::Opaque(..) | AnyValue::Float(_) | AnyValue::Atom(_) | AnyValue::FnRef(..) => {
                let ref_word = self.as_ref_word(proc)?;
                AnyValueRef::from_raw_word(ref_word)
                    .map_err(|err| format!("interpreter value ref word {ref_word:#x}: {err:?}"))
            }
        }
    }

    pub(super) fn as_float(self) -> Option<f64> {
        match self {
            AnyValue::Int(value) => Some(value as f64),
            AnyValue::Float(value) => Some(value),
            _ => None,
        }
    }

    pub(crate) fn as_i64(self) -> Option<i64> {
        match self {
            AnyValue::Int(value) => Some(value),
            _ => None,
        }
    }

    /// The IEEE 754 bits of the number as an f64, an integer being converted
    /// first: the raw word a float bitstring field is written from.
    pub(crate) fn as_float_word(self) -> Option<i64> {
        match self {
            AnyValue::Float(value) => Some(value.to_bits() as i64),
            AnyValue::Int(value) => Some((value as f64).to_bits() as i64),
            _ => None,
        }
    }

    pub(super) fn is_empty_list(self) -> bool {
        matches!(self, AnyValue::EmptyList)
    }

    pub(super) fn is_truthy(self) -> bool {
        match self {
            AnyValue::Atom(value) => !matches!(value, FALSE_ATOM_ID | NIL_ATOM_ID),
            _ => true,
        }
    }

    pub(crate) fn is_nil(self) -> bool {
        matches!(self, AnyValue::Atom(NIL_ATOM_ID))
    }

    pub(super) fn is_false(self) -> bool {
        matches!(self, AnyValue::Atom(FALSE_ATOM_ID))
    }

    pub(super) fn is_atom_id(self, atom_id: u32) -> bool {
        matches!(self, AnyValue::Atom(value) if value == atom_id)
    }

    pub(crate) fn render(self, proc: *mut Process) -> String {
        match self {
            AnyValue::Null => "null".to_string(),
            AnyValue::Int(value) => value.to_string(),
            AnyValue::Opaque(kind, word) => fz_runtime::any_value::debug::render_opaque_word(kind, word),
            AnyValue::Float(value) => value.to_string(),
            AnyValue::Atom(value) => render_value(proc, RuntimeAnyValue::atom(value)),
            AnyValue::EmptyList => render_value(proc, RuntimeAnyValue::empty_list()),
            AnyValue::FnRef(_, arity, denotation) if proc.is_null() => {
                fz_runtime::any_value::debug::closure_identity(denotation, arity)
            }
            AnyValue::FnRef(..) => render_value(
                proc,
                self.value(proc).expect("a fn ref materializes as a static closure"),
            ),
            AnyValue::Ref(value) => render_value(
                proc,
                RuntimeAnyValue::from_ref(value.raw()).unwrap_or(RuntimeAnyValue::null()),
            ),
        }
    }
}

/// fz-ul4.35 — get-or-register a heap schema for a tuple of `arity`,
/// matching the JIT codegen layout in src/ir_codegen.rs (Tuple{N}, N*8
/// payload bytes, N RuntimeAnyValue fields at offsets 0, 8, 16, ...).
pub(super) fn interp_tuple_schema_id(runtime: &mut IrInterpRuntime, arity: usize) -> u32 {
    runtime.tuple_schema_id(arity)
}

pub(super) fn interp_runtime_type_predicate_schema_ids(
    runtime: &mut IrInterpRuntime,
    predicate: &RuntimeTypePredicate,
) -> (HashMap<usize, u32>, HashMap<fz_runtime::module_name::ModuleName, u32>) {
    // Every arity the test can ask about, NESTED ONES INCLUDED: a nested tuple
    // position is only answerable where the runtime has a schema to name, and
    // an unregistered one leaves that position blind (fz-kdt.119).
    let tuple_schema_ids = predicate
        .tuple_arities_at_every_depth()
        .into_iter()
        .map(|arity| (arity, interp_tuple_schema_id(runtime, arity)))
        .collect();
    // Copying the table of named structs is only worth doing for a test that
    // actually reads it. `RuntimeValueReader` consults it from two places and
    // both are guarded by the same question this asks.
    let named_schema_ids = if predicate.reads_named_schemas() {
        runtime.named_schema_ids().clone()
    } else {
        HashMap::default()
    };
    (tuple_schema_ids, named_schema_ids)
}

pub(super) fn interp_list_ptr(value: RuntimeAnyValue) -> Option<*mut u8> {
    if value.kind() == ValueKind::LIST {
        return (value.raw() != 0)
            .then(|| value.heap_addr())
            .flatten()
            .filter(|p| !p.is_null());
    }
    None
}

/// The value of a binary literal. A literal short enough to live inline is the
/// node's one read-only object for those bytes, so naming it allocates
/// nothing; a longer one is built on the process heap.
pub(super) fn binary_literal_value(proc: *mut Process, bytes: &[u8]) -> Result<AnyValue, String> {
    let bit_len = (bytes.len() * 8) as u64;
    if bytes.len() <= fz_runtime::heap::SHARED_BIN_THRESHOLD_BYTES {
        let literal = unsafe { &*proc }.node.static_bitstring(bytes, bit_len);
        return interp_value_from_ref(literal, "binary literal");
    }
    let ref_word =
        fz_runtime::ir_runtime::fz_alloc_bitstring_const(proc, bytes.as_ptr() as u64, bytes.len() as u64, bit_len);
    interp_value_from_ref_word(ref_word, "binary literal")
}

pub(super) fn interp_value_from_ref_word(ref_word: u64, context: &str) -> Result<AnyValue, String> {
    let value = AnyValueRef::from_raw_word(ref_word)
        .map_err(|err| format!("{context}: invalid any value ref {ref_word:#x}: {err:?}"))?;
    interp_value_from_ref(value, context)
}

/// The value a stored word and kind spell, with no box made for a number.
pub(super) fn interp_value_from_stored(stored: Stored, context: &str) -> Result<AnyValue, String> {
    Ok(match stored.value(context) {
        RuntimeAnyValue::Null => AnyValue::Null,
        RuntimeAnyValue::EmptyList => AnyValue::EmptyList,
        RuntimeAnyValue::Int(value) => AnyValue::Int(value),
        RuntimeAnyValue::Float(bits) => AnyValue::Float(f64::from_bits(bits)),
        RuntimeAnyValue::Atom(id) => AnyValue::Atom(id),
        RuntimeAnyValue::Opaque(kind, word) => AnyValue::Opaque(kind, word),
        RuntimeAnyValue::HeapRef(value) => {
            AnyValue::Ref(HeapRef::new(value).map_err(|err| format!("{context}: {err}"))?)
        }
    })
}

pub(super) fn interp_value_from_ref(value: AnyValueRef, context: &str) -> Result<AnyValue, String> {
    if value.is_empty_list() {
        return Ok(AnyValue::EmptyList);
    }
    Ok(match value.tag() {
        ValueKind::NULL => AnyValue::Null,
        ValueKind::INT => AnyValue::Int(
            value
                .load_int()
                .map_err(|err| format!("{context}: invalid int ref {:#x}: {err:?}", value.raw_word()))?,
        ),
        kind if kind.is_opaque_word() => AnyValue::Opaque(
            kind,
            value
                .load_opaque_word(kind)
                .map_err(|err| format!("{context}: invalid opaque word ref {:#x}: {err:?}", value.raw_word()))?,
        ),
        ValueKind::FLOAT => AnyValue::Float(
            value
                .load_float()
                .map_err(|err| format!("{context}: invalid float ref {:#x}: {err:?}", value.raw_word()))?,
        ),
        ValueKind::ATOM => AnyValue::Atom(
            value
                .load_atom()
                .map_err(|err| format!("{context}: invalid atom ref {:#x}: {err:?}", value.raw_word()))?
                as u32,
        ),
        // Every remaining tag is a heap kind (list, map, struct, closure,
        // bitstring, binview, resource) — `HeapRef::new` is the one place
        // that knows the boundary, so it draws it here too rather than a
        // second enumeration of the same tags.
        _ => AnyValue::Ref(HeapRef::new(value).map_err(|err| format!("{context}: {err}"))?),
    })
}

/// The field at byte `offset` of the struct or tuple that `struct_ref_word`
/// names, as the word and kind the struct stores for it.
pub(super) fn interp_struct_field_stored(
    proc: *mut Process,
    struct_ref_word: u64,
    offset: u32,
    context: &str,
) -> Result<Stored, String> {
    let object = AnyValueRef::from_raw_word(struct_ref_word)
        .map_err(|err| format!("{context}: invalid any value ref {struct_ref_word:#x}: {err:?}"))?;
    unsafe { &*proc }
        .heap
        .read_struct_field_stored(object, offset)
        .map_err(|err| format!("{context}: {err:?}"))
}

/// The field at byte `offset` of the struct or tuple `object`.
pub(super) fn interp_struct_field(
    proc: *mut Process,
    object: AnyValue,
    offset: u32,
    context: &str,
) -> Result<AnyValue, String> {
    with_value_ref(proc, object, context, |object_ref| {
        interp_struct_field_stored(proc, object_ref, offset, context)
    })?
    .and_then(|field| interp_value_from_stored(field, context))
}

pub(super) fn with_value_ref<T>(
    proc: *mut Process,
    value: AnyValue,
    context: &str,
    f: impl FnOnce(u64) -> T,
) -> Result<T, String> {
    let value_ref = value
        .as_ref_word(proc)
        .map_err(|err| format!("{context}: cannot create any value ref: {err}"))?;
    Ok(f(value_ref))
}

/// The value of the bitstring field at bit `pos` of the binary `source_ref`.
/// The caller has proved the field fits, so there is no miss to report.
pub(super) fn interp_read_bit_field(
    proc: *mut Process,
    source_ref: u64,
    pos: u64,
    field_spec: u64,
    size_value: u32,
    ty: BitType,
) -> Result<AnyValue, String> {
    if ty.reads_as_integer() {
        return Ok(AnyValue::Int(fz_bs_read_int_ref(
            source_ref, pos, field_spec, size_value,
        )));
    }
    if ty == BitType::Float {
        return Ok(AnyValue::Float(fz_bs_read_float_ref(
            source_ref, pos, field_spec, size_value,
        )));
    }
    let value = fz_bs_read_binary_ref(proc, source_ref, pos, field_spec, size_value);
    interp_value_from_ref_word(value, "bitstring field")
}

pub(super) fn interp_is_list_cons(value: RuntimeAnyValue) -> bool {
    interp_list_ptr(value).is_some()
}

pub(super) fn interp_bool_value(b: bool) -> AnyValue {
    AnyValue::Atom(if b { TRUE_ATOM_ID } else { FALSE_ATOM_ID })
}

pub(super) fn interp_nil_value() -> AnyValue {
    AnyValue::Atom(NIL_ATOM_ID)
}

pub(super) fn interp_empty_list_value() -> AnyValue {
    AnyValue::EmptyList
}

pub(super) fn interp_value_from_extern_ref_word(ref_word: u64) -> Result<AnyValue, String> {
    interp_value_from_ref_word(ref_word, "extern any return")
}

/// Field `field` of a map in either layout, or the one field of a resource.
pub(super) fn interp_named_field(
    proc: *mut Process,
    module: &Module,
    value: AnyValue,
    field: &str,
) -> Result<AnyValue, String> {
    let slot = value.value(proc)?;
    if slot.kind() != ValueKind::RESOURCE && !is_map_value(proc, slot) {
        return Err("StructField: subject is not a map or Struct".to_string());
    }
    let atom_id = module
        .atoms
        .id_of(field)
        .ok_or_else(|| format!("field atom `{field}` not interned"))?;
    interp_map_read(
        proc,
        value,
        Stored::of_parts(atom_id as u64, ValueKind::ATOM),
        read_as::FIELD,
        "named field",
    )
}

/// The runtime's single-key read of `subject`, as an interpreter value.
pub(super) fn interp_map_read(
    proc: *mut Process,
    subject: AnyValue,
    key: Stored,
    read_as: u64,
    context: &str,
) -> Result<AnyValue, String> {
    let found = with_value_ref(proc, subject, context, |subject_ref| {
        fz_map_read(proc, subject_ref, key.word, key.kind, read_as)
    })?;
    interp_value_from_stored(found, context)
}

/// Whether `val` is a map, in either layout.
pub(super) fn is_map_value(proc: *mut Process, val: RuntimeAnyValue) -> bool {
    matches!(val, RuntimeAnyValue::HeapRef(value_ref) if unsafe { &*proc }.heap.map_layout(value_ref).is_some())
}
