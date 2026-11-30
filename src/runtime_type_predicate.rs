//! First-class runtime-observable membership predicates.
//!
//! Semantic types remain richer than what the runtime can inspect directly.
//! Backends and the interpreter therefore answer runtime-membership questions
//! by projecting semantic types into this explicit predicate layer.

use crate::fast_hash::HashMap;
use crate::finite_set::FiniteSet;
use crate::fz_ir::Module;
use crate::modules::identity::ModuleName;
#[cfg(test)]
use crate::types::ClosureTarget;
use fz_runtime::any_value::{
    AnyValue as RuntimeAnyValue, StructName, ValueKind, closure_arity, closure_fn_ptr, struct_is_named,
    struct_schema_id,
};
use fz_runtime::heap::NamedSchema;
pub(crate) use fz_types::predicate::*;

/// Which CONSTRUCTION a runtime code word denotes.
///
/// The word a closure carries at `+8` is the backend's, not the type lattice's:
/// one callable can be minted through several code paths, and a backend is free
/// to name them however it likes. The backend that minted them is therefore the
/// authority on reading them back, and it answers here with the construction's
/// shape -- the function, and the projected capture types it closed over.
/// `None` is a code word the program never described, which no finite callable
/// set can name.
pub(crate) type CallableIdentities<'a> = dyn Fn(u64) -> Option<CallableShape> + 'a;

/// Read field `index` out of a tuple value.
///
/// Mirrors [`CallableIdentities`]: the side that owns the representation
/// answers. `None` is a field the reader could not produce, which no
/// sub-predicate can be asked about.
pub(crate) type TupleFieldReader<'a> = dyn Fn(RuntimeAnyValue, usize) -> Option<RuntimeAnyValue> + 'a;

/// Read the first element out of a cons cell.
///
/// Mirrors [`TupleFieldReader`]: the side that owns the representation
/// answers. `None` is a head the reader could not produce, which no head
/// question can be asked about.
pub(crate) type ListHeadReader<'a> = dyn Fn(RuntimeAnyValue) -> Option<RuntimeAnyValue> + 'a;

/// Read the rest of a cons cell.
///
/// Mirrors [`ListHeadReader`]: the side that owns the representation answers.
/// `None` is a tail the reader could not produce, which ends a spine walk --
/// what the representation declines to show, this layer does not judge.
pub(crate) type ListTailReader<'a> = dyn Fn(RuntimeAnyValue) -> Option<RuntimeAnyValue> + 'a;

/// The struct schema of the module a map in the entries layout names.
///
/// The heap owns both the map's entries and the schema registry, so it is the
/// side that answers.
pub(crate) type MapModuleReader<'a> = dyn Fn(RuntimeAnyValue) -> NamedSchema + 'a;

/// Everything the interpreter's matcher needs to read a value back.
///
/// The schema maps are the runtime's own numbering, so they are handed in
/// rather than derived here; the function slots are the representation's
/// owners answering questions only they can.
pub(crate) struct RuntimeValueReader<'a> {
    pub(crate) module: &'a Module,
    pub(crate) tuple_schema_ids: &'a HashMap<usize, u32>,
    pub(crate) named_schema_ids: &'a HashMap<ModuleName, u32>,
    pub(crate) callables: &'a CallableIdentities<'a>,
    pub(crate) captures: &'a TupleFieldReader<'a>,
    pub(crate) fields: &'a TupleFieldReader<'a>,
    pub(crate) list_head: &'a ListHeadReader<'a>,
    pub(crate) list_tail: &'a ListTailReader<'a>,
    pub(crate) map_module: &'a MapModuleReader<'a>,
}

impl RuntimeValueReader<'_> {
    /// Whether the struct of `schema` and `name` is an UNNAMED struct whose
    /// arity `arities` admits.
    ///
    /// The one schema-space reading of an arity set. A tuple is a struct the
    /// module never named, so a cofinite set is "not a named struct, and not
    /// one of the excluded arities' schemas" while a finite one is exactly the
    /// schemas of the arities it lists. An arity the runtime registered no
    /// schema for names no value and drops out of either reading.
    ///
    /// Both struct axes that ask about arities ask through here, so the tuple
    /// axis and the other-structs axis cannot disagree about which schema a
    /// set of arities covers. The native emitter's `emit_arity_set_membership`
    /// renders the same three cases into Cranelift.
    fn unnamed_struct_of_arity(&self, (schema, name): (u32, StructName), arities: &FiniteSet<usize>) -> bool {
        let of_arities = arities
            .values
            .iter()
            .any(|arity| self.tuple_schema_ids.get(arity) == Some(&schema));
        if !arities.cofinite {
            return of_arities;
        }
        name == StructName::Anonymous && !of_arities
    }

    fn tuple_arity_of(&self, schema: u32) -> Option<usize> {
        self.tuple_schema_ids
            .iter()
            .find(|(_, id)| **id == schema)
            .map(|(arity, _)| *arity)
    }
}

pub(crate) fn matches_runtime_type_predicate(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
) -> bool {
    RuntimeTestAxis::of_value(value)
        .iter()
        .any(|axis| axis_admits(predicate, reader, value, *axis, PositionScope::Lowered))
}

/// Whether `axis` admits `value`.
///
/// Only ever asked of the axes [`RuntimeTestAxis::of_value`] names, so the kind
/// is already known to fit; each arm still states the kind it reads, because a
/// test that answers about the wrong kind is worse than one that costs a
/// comparison.
fn axis_admits(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
    axis: RuntimeTestAxis,
    scope: PositionScope,
) -> bool {
    match axis {
        RuntimeTestAxis::Ints => matches!(value, RuntimeAnyValue::Int(int) if predicate.ints.contains(&int)),
        RuntimeTestAxis::Floats => matches!(value, RuntimeAnyValue::Float(bits) if predicate.floats.contains(&bits)),
        RuntimeTestAxis::Atoms => match value {
            RuntimeAnyValue::Atom(atom_id) => mapped_membership(&predicate.atoms, atom_id, |name| {
                reader
                    .module
                    .atoms
                    .id_of(name.as_str())
                    .unwrap_or_else(|| panic!("the atom table lacks :{name}, which a type test names"))
            }),
            _ => false,
        },
        RuntimeTestAxis::Lists => match list_shape_of(value) {
            Some(ListShape::Empty) => predicate.lists.shapes().contains(&ListShape::Empty),
            Some(ListShape::NonEmpty) => {
                predicate.lists.shapes().contains(&ListShape::NonEmpty)
                    && matches_list_elements(&predicate.lists, reader, value, scope)
            }
            None => false,
        },
        RuntimeTestAxis::Maps => {
            predicate.maps && has_kind(value, ValueKind::MAP) && (reader.map_module)(value) == NamedSchema::None
        }
        RuntimeTestAxis::Binaries => is_admitted_bitstring(predicate.bitstrings, value),
        RuntimeTestAxis::Resources => predicate.resources && has_kind(value, ValueKind::RESOURCE),
        RuntimeTestAxis::Opaques => match value {
            RuntimeAnyValue::Opaque(kind, _) => {
                opaque_of_kind(kind).is_some_and(|opaque| predicate.opaques.contains(&opaque))
            }
            _ => false,
        },
        RuntimeTestAxis::Callables => {
            has_kind(value, ValueKind::CLOSURE) && matches_runtime_callable(predicate, value, reader, scope)
        }
        RuntimeTestAxis::Tuples => matches_tuple_axis(predicate, reader, value, scope),
        RuntimeTestAxis::NamedStructs => matches_named_struct_axis(predicate, reader, value),
        RuntimeTestAxis::OtherStructs => matches_other_struct_axis(predicate, reader, value),
    }
}

/// The builtin opaque a runtime kind holds.
pub(crate) fn opaque_of_kind(kind: ValueKind) -> Option<crate::types::BuiltinOpaque> {
    match kind {
        ValueKind::PID => Some(crate::types::BuiltinOpaque::Pid),
        ValueKind::REF => Some(crate::types::BuiltinOpaque::Ref),
        _ => None,
    }
}

/// The runtime kind a builtin opaque is held in, where it has its own.
pub(crate) fn kind_of_opaque(opaque: crate::types::BuiltinOpaque) -> Option<ValueKind> {
    match opaque {
        crate::types::BuiltinOpaque::Pid => Some(ValueKind::PID),
        crate::types::BuiltinOpaque::Ref => Some(ValueKind::REF),
        crate::types::BuiltinOpaque::CPointer | crate::types::BuiltinOpaque::Destination => None,
    }
}

fn has_kind(value: RuntimeAnyValue, kind: ValueKind) -> bool {
    matches!(value, RuntimeAnyValue::HeapRef(value_ref) if value_ref.tag() == kind)
}

/// A bitstring in either of its representations (see
/// `ValueKind::BINARY_REPRS`) whose length the test admits.
fn is_admitted_bitstring(admitted: BitstringAlignment, value: RuntimeAnyValue) -> bool {
    let RuntimeAnyValue::HeapRef(value_ref) = value else {
        return false;
    };
    if !value_ref.tag().is_binary_repr() {
        return false;
    }
    if !admitted.asks_length() {
        return !admitted.is_none();
    }
    let bit_len = unsafe { fz_runtime::bits::Bin::of_binary(value_ref.raw_word()) }.bit_len();
    admitted.admits(bit_len)
}

/// The schema id of a struct value and whether its header says the schema is a
/// named struct's.
fn struct_read(value: RuntimeAnyValue) -> Option<(u32, StructName)> {
    if !has_kind(value, ValueKind::STRUCT) {
        return None;
    }
    let ptr = value.heap_addr()?.cast_const();
    let name = if unsafe { struct_is_named(ptr) } {
        StructName::Named
    } else {
        StructName::Anonymous
    };
    Some((unsafe { struct_schema_id(ptr) }, name))
}

/// Read a closure value's arity and CONSTRUCTION and ask the predicate about
/// them, and about the values it holds where the construction alone does not
/// settle the answer.
///
/// A cofinite callable set names every callable but the ones it lists, so a
/// code word the backend cannot place is in it: the value is a callable, and
/// none of the excluded ones.
fn matches_runtime_callable(
    predicate: &RuntimeTypePredicate,
    value: RuntimeAnyValue,
    reader: &RuntimeValueReader<'_>,
    scope: PositionScope,
) -> bool {
    if predicate.callables.is_none() {
        return false;
    }
    if predicate.callables.is_any() {
        return true;
    }
    let Some(addr) = value.heap_addr() else {
        return false;
    };
    let arity = usize::from(unsafe { closure_arity(addr.cast_const()) });
    if !predicate.callables.arities().contains(&arity) {
        return false;
    }
    if predicate.callables.targets().is_any() {
        return true;
    }
    match (reader.callables)(unsafe { closure_fn_ptr(addr.cast_const()) }) {
        Some(shape) => predicate.callables.admits(&shape, |index, asked| {
            (reader.captures)(value, index).is_some_and(|capture| held_value_admitted(asked, reader, capture, scope))
        }),
        None => predicate.callables.targets().cofinite,
    }
}

/// Whether a value a composite holds (a tuple field, a captured value)
/// answers the question its container asks of it.
fn held_value_admitted(
    question: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    held: RuntimeAnyValue,
    scope: PositionScope,
) -> bool {
    RuntimeTestAxis::of_value(held)
        .iter()
        .any(|axis| axis_admits(question, reader, held, *axis, scope))
}

fn mapped_membership<T, U: PartialEq>(set: &FiniteSet<T>, actual: U, map: impl FnMut(&T) -> U) -> bool {
    set.values.iter().map(map).any(|mapped| mapped == actual) != set.cofinite
}

/// "Is this an admitted tuple, of an admitted shape?"
///
/// The arity half is the schema-id membership question
/// [`RuntimeValueReader::unnamed_struct_of_arity`] answers; the shape half asks
/// each position its own question, and is skipped where the axis is inexact,
/// which is the arity-only reading this layer had before fz-kdt.119.
fn matches_tuple_axis(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
    scope: PositionScope,
) -> bool {
    let Some(read) = struct_read(value) else {
        return false;
    };
    reader.unnamed_struct_of_arity(read, predicate.tuples.arities())
        && matches_tuple_shape(predicate, reader, value, read.0, scope)
}

/// Whether some shape the test names matches the tuple's fields.
///
/// The tuple's own arity chooses the candidate shapes; a shape matches when
/// every position answers yes. Both scopes ask every position -- fz-kdt.138
/// retired the last position any lowering declined -- so this function and the
/// emitted code answer alike by construction. The `scope` is threaded through
/// because a position's own value can be a LIST, and there the two readings do
/// differ: see [`matches_list_elements`].
fn matches_tuple_shape(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
    schema: u32,
    scope: PositionScope,
) -> bool {
    let Some(arity) = reader.tuple_arity_of(schema) else {
        // A tuple whose arity this test never named: the arity half above
        // already decided it, and there is no shape to ask.
        return true;
    };
    let shapes = match predicate.tuple_positions(arity) {
        TuplePositions::Never => return false,
        TuplePositions::Always => return true,
        TuplePositions::AnyOf(shapes) => shapes,
    };
    shapes.into_iter().any(|shape| {
        shape.iter().enumerate().all(|(index, position)| {
            (reader.fields)(value, index).is_some_and(|field| held_value_admitted(position, reader, field, scope))
        })
    })
}

/// Which list shape a runtime value is, or `None` where it is not a list.
///
/// The ONE cons-cell reading in this layer: the list axis answers with it and
/// the element walk stops where it says anything but `NonEmpty`. `[]` reaches
/// here as its own variant -- `AnyValue::from_ref` normalizes an empty-list ref
/// before it ever tags one -- so the `is_empty_list` arm states that invariant
/// rather than adding a second reading of it.
fn list_shape_of(value: RuntimeAnyValue) -> Option<ListShape> {
    match value {
        RuntimeAnyValue::EmptyList => Some(ListShape::Empty),
        RuntimeAnyValue::HeapRef(value_ref) if value_ref.tag() == ValueKind::LIST => {
            Some(if value_ref.is_empty_list() {
                ListShape::Empty
            } else {
                ListShape::NonEmpty
            })
        }
        _ => None,
    }
}

/// Whether some clause's element question admits this cons cell, and how far
/// the `scope` looks to decide it.
///
/// The shape half above has already decided that a cons cell is admitted at
/// all; this is the ELEMENT half, and it is skipped where the axis asks the
/// head nothing -- the shape-only reading this layer had before fz-kdt.107
/// step 3, and the one fz-kdt.146's degrade rule still falls back to. Such an
/// axis has no `Full` content to give, so it is honestly inert under both
/// scopes rather than dishonestly silent under one.
///
/// - Under [`PositionScope::Lowered`] exactly ONE head is loaded and put to the
///   disjunction of the clauses' head questions. The emitted native test is the
///   same disjunction under the same cons guard, so this function and the
///   compiled code answer alike.
/// - Under [`PositionScope::Full`] the reading is what the TYPE says rather
///   than what a test can afford: a list clause is homogeneous by construction
///   (`ListSig` carries one element type for the whole list), so lying inside
///   the surface means SOME ONE clause's element question admits EVERY element.
///   Each element is asked under `Full` in turn, so a list inside a list, or a
///   list inside a tuple position, walks too.
///
/// The gap between the two readings is the one-sided filter's acceptance
/// residue -- the head is exact on rejection and erasing on acceptance, and the
/// tail is what no emitted test reads. That gap is what the
/// [`surface_membership`] tripwire measures.
///
/// COST. The `Lowered` reading is one load and one disjunction. The `Full`
/// reading is O(clauses x length) element questions on a flat list, and
/// O(clauses x outer x inner) one level of nesting down, which is why it is
/// asked only behind the tripwire's env gate and never on the production
/// answer.
fn matches_list_elements(
    lists: &ListShapes,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
    scope: PositionScope,
) -> bool {
    if !lists.asks_the_head() {
        return true;
    }
    match scope {
        PositionScope::Lowered => {
            let Some(head) = (reader.list_head)(value) else {
                // A head the representation's owner could not produce is a head
                // no question can be asked about, so the shape half stands
                // alone.
                return true;
            };
            lists
                .heads()
                .iter()
                .any(|question| admits_element(question, reader, head, scope))
        }
        PositionScope::Full => lists
            .heads()
            .iter()
            .any(|question| first_refused_element(question, reader, value).is_none()),
    }
}

/// Whether `question` admits `element` on any axis the element's kind reaches.
fn admits_element(
    question: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    element: RuntimeAnyValue,
    scope: PositionScope,
) -> bool {
    RuntimeTestAxis::of_value(element)
        .iter()
        .any(|axis| axis_admits(question, reader, element, *axis, scope))
}

/// The first element of this list `question` refuses, and where it sits.
///
/// `None` is NO refusal this walk can name, which is always read as admitted:
/// the question answered every element, or the spine ended, or the reader
/// declined to open a cell, or the walk hit its limit. What the representation
/// will not show, this layer does not judge.
///
/// The walk stops at anything that is not a cons cell -- the empty list and an
/// improper tail alike -- because neither is an element. It terminates on two
/// counts: a cons cell's tail is built before the cell is, so a spine the
/// runtime builds cannot be cyclic, and [`ELEMENT_WALK_LIMIT`] bounds it
/// anyway, because termination inside a dispatch test should be a fact of the
/// code rather than a property of the heap it reads.
fn first_refused_element(
    question: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    list: RuntimeAnyValue,
) -> Option<(usize, RuntimeAnyValue)> {
    let mut cursor = list;
    let mut index = 0;
    while list_shape_of(cursor) == Some(ListShape::NonEmpty) {
        if index == ELEMENT_WALK_LIMIT {
            eprintln!(
                "surface-membership walk limit: a spine longer than {ELEMENT_WALK_LIMIT} elements is not \
                 judged, so this list counts as inside the question it was asked"
            );
            return None;
        }
        let head = (reader.list_head)(cursor)?;
        if !admits_element(question, reader, head, PositionScope::Full) {
            return Some((index, head));
        }
        cursor = (reader.list_tail)(cursor)?;
        index += 1;
    }
    None
}

/// The longest spine the `Full` reading walks. A list past it is not judged and
/// says so on stderr, which only the tripwire's env gate can reach.
const ELEMENT_WALK_LIMIT: usize = 1 << 16;

fn matches_named_struct_axis(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
) -> bool {
    let names = &predicate.named_structs;
    if names.is_none() {
        return false;
    }
    match named_schema_of(reader, value) {
        NamedSchema::None => false,
        NamedSchema::Undeclared => names.cofinite,
        NamedSchema::Schema(actual) => {
            let listed = names
                .values
                .iter()
                .any(|name| reader.named_schema_ids.get(name) == Some(&actual));
            listed != names.cofinite
        }
    }
}

/// The struct schema of the module `value` names: a struct's own where the
/// module declares it, and for a map in the entries layout the one the atom
/// under its `__struct__` key names.
fn named_schema_of(reader: &RuntimeValueReader<'_>, value: RuntimeAnyValue) -> NamedSchema {
    if has_kind(value, ValueKind::MAP) {
        return (reader.map_module)(value);
    }
    match struct_read(value) {
        Some((schema, StructName::Named)) => NamedSchema::Schema(schema),
        _ => NamedSchema::None,
    }
}

/// "Is this an unnamed struct the tuple axis does not speak for?"
///
/// Which arities those are is [`RuntimeTypePredicate::other_struct_arities`]'s
/// to say, and turning arities into schema ids is the same reading the tuple
/// axis uses, so the two axes divide the unnamed structs between them without
/// gap or overlap.
fn matches_other_struct_axis(
    predicate: &RuntimeTypePredicate,
    reader: &RuntimeValueReader<'_>,
    value: RuntimeAnyValue,
) -> bool {
    let Some(read) = struct_read(value) else {
        return false;
    };
    reader.unnamed_struct_of_arity(read, &predicate.other_struct_arities())
}

/// The dynamic surface-membership tripwire (fz-kdt.135, fz-kdt.144).
///
/// A test is a projection, so a value can pass every question an arm asks and
/// still lie outside the surface that arm's body was compiled for. The static
/// gates reason about that hazard on hand-picked pairs; this measures it, on
/// the production path, over whatever the corpus actually runs.
///
/// The production answer is [`PositionScope::Lowered`], which is what the three
/// lowerings can afford. The tripwire re-asks the same value's own axes under
/// [`PositionScope::Full`], which is what the surface names. A value admitted
/// by the first reading and refused by the second passed a test no shape of the
/// arm's surface names -- exactly the blind routing this class of defect is made
/// of.
///
/// What the two readings disagree about is the LIST SPINE: a head load is exact
/// on rejection and erasing on acceptance, so the tail is the one thing no
/// emitted test reads. Tuple positions are asked identically by both scopes
/// (fz-kdt.138) and scalar and content-blind axes coincide, so a finding here is
/// always a list whose later elements leave the clause its head answered.
///
/// It is off unless `FZ_STRESS_ASSERT_SURFACE_MEMBERSHIP` is set; `abort` makes
/// each finding fatal, anything else counts them and reports each on stderr,
/// which is what a corpus census reads. The report carries the offending
/// element and its index, because a list escape is untriageable from the value's
/// kind and the test text alone.
///
/// INTERPRETER ONLY, and that is the whole instrument rather than half of one:
/// every door answers the same `Lowered` question over the same dispatch plans,
/// so the escaping POPULATION is door-independent by construction. What differs
/// between the doors is the HARM -- interp survives on dynamic tags where the
/// native doors read the element through a grounded accessor -- and harm is what
/// the three-door behaviour sweep measures.
///
/// The measured population is
/// `compiler2_no_value_reaches_a_construction_member_that_never_named_it`'s
/// table, and the corpus recipe is in `.agent/docs/dispatch-matrix.md`.
pub(crate) mod surface_membership {
    use super::{
        ListShape, PositionScope, RuntimeTestAxis, RuntimeTypePredicate, RuntimeValueReader, axis_admits,
        first_refused_element, list_shape_of,
    };
    use fz_runtime::any_value::AnyValue as RuntimeAnyValue;
    use std::cell::Cell;

    pub(crate) const ASSERT_SURFACE_MEMBERSHIP_ENV: &str = "FZ_STRESS_ASSERT_SURFACE_MEMBERSHIP";

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum Mode {
        /// The environment has not been read on this thread yet. Never
        /// observed by `observe`: `mode` resolves it on first ask.
        Unread,
        /// Not installed: nothing is checked and nothing is paid.
        Off,
        /// Report every finding on stderr and carry on. A corpus census is
        /// `FZ_STRESS_ASSERT_SURFACE_MEMBERSHIP=1 fz2 interp <fixture> 2>&1 |
        /// grep -c 'surface-membership escape'`.
        Report,
        /// Make every finding fatal, for bisecting one fixture down to the
        /// dispatch that routes blind.
        Abort,
    }

    thread_local! {
        static MODE: Cell<Mode> = const { Cell::new(Mode::Unread) };
        static ESCAPES: Cell<usize> = const { Cell::new(0) };
        /// The DENOMINATOR of [`ESCAPES`]: how many admitted values this
        /// tripwire has looked at. A zero escape count says nothing until this
        /// says something was looked at (fz-kdt.187).
        static OBSERVATIONS: Cell<usize> = const { Cell::new(0) };
    }

    /// What this thread does with a finding. A process-wide default comes from
    /// the environment, which is how a fixture is swept through the real `fz2`
    /// binary; an in-process driver installs [`SurfaceMembershipCensus`]
    /// instead. What keeps one census from counting a neighbour's escapes is
    /// NOT thread ownership -- under `--test-threads=1` libtest runs every
    /// case serially on the main thread, so the thread-local persists between
    /// cases -- it is [`SurfaceMembershipCensus`]'s RAII save/restore: install
    /// saves both cells and `Drop` restores them (the `dispatch_stress`
    /// shape, for the same reason).
    pub(crate) fn mode() -> Mode {
        MODE.with(|mode| match mode.get() {
            Mode::Unread => {
                let read = mode_from_env();
                mode.set(read);
                read
            }
            settled => settled,
        })
    }

    fn mode_from_env() -> Mode {
        match std::env::var(ASSERT_SURFACE_MEMBERSHIP_ENV) {
            Err(_) => Mode::Off,
            Ok(value) if value == "abort" => Mode::Abort,
            Ok(_) => Mode::Report,
        }
    }

    /// Check one admitted value against the surface the test was projected
    /// from, and report it where it is not in there.
    pub(crate) fn observe(predicate: &RuntimeTypePredicate, reader: &RuntimeValueReader<'_>, value: RuntimeAnyValue) {
        let mode = mode();
        if mode == Mode::Off {
            return;
        }
        OBSERVATIONS.with(|observations| observations.set(observations.get() + 1));
        let Some(witness) = escaped(predicate, reader, value) else {
            return;
        };
        let report = format!(
            "surface-membership escape: a value the test admits lies outside every shape it names \
             ({witness}, test {predicate})",
        );
        ESCAPES.with(|escapes| escapes.set(escapes.get() + 1));
        match mode {
            Mode::Abort => panic!("{report}"),
            _ => eprintln!("{report}"),
        }
    }

    /// Reports every finding on this thread and counts them, for as long as it
    /// lives, then puts the previous setting and tallies back.
    ///
    /// The census the shell recipe reads off stderr, available to an
    /// in-process driver as two numbers: the findings, and how many values were
    /// looked at to find them.
    #[cfg(test)]
    pub(crate) struct SurfaceMembershipCensus {
        mode: Mode,
        escapes: usize,
        observations: usize,
    }

    #[cfg(test)]
    impl SurfaceMembershipCensus {
        pub(crate) fn install() -> Self {
            Self {
                mode: MODE.with(|mode| mode.replace(Mode::Report)),
                escapes: ESCAPES.with(|escapes| escapes.replace(0)),
                observations: OBSERVATIONS.with(|observations| observations.replace(0)),
            }
        }

        /// How many values have reached a body whose surface never named them
        /// since this census was installed.
        pub(crate) fn escapes(&self) -> usize {
            ESCAPES.with(Cell::get)
        }

        /// How many admitted values the tripwire has looked at since this
        /// census was installed -- the denominator [`Self::escapes`] speaks
        /// for. A census that observes nothing reports no escape for the same
        /// reason an empty room is quiet (fz-kdt.187).
        pub(crate) fn observations(&self) -> usize {
            OBSERVATIONS.with(Cell::get)
        }
    }

    #[cfg(test)]
    impl Drop for SurfaceMembershipCensus {
        fn drop(&mut self) {
            MODE.with(|mode| mode.set(self.mode));
            ESCAPES.with(|escapes| escapes.set(self.escapes));
            OBSERVATIONS.with(|observations| observations.set(self.observations));
        }
    }

    /// Admitted by the reading the lowerings share, refused by the reading the
    /// surface names -- asked on the value's OWN axes, which is the same
    /// disjunction [`super::matches_runtime_type_predicate`] answers, so the
    /// first half of this is literally the production answer.
    ///
    /// `Some` is the witness a triage reads: what the value is, and where the
    /// surface first refuses it.
    fn escaped(
        predicate: &RuntimeTypePredicate,
        reader: &RuntimeValueReader<'_>,
        value: RuntimeAnyValue,
    ) -> Option<String> {
        let axes = RuntimeTestAxis::of_value(value);
        let admits = |scope| {
            axes.iter()
                .any(|axis| axis_admits(predicate, reader, value, *axis, scope))
        };
        if !admits(PositionScope::Lowered) || admits(PositionScope::Full) {
            return None;
        }
        let value_text = format!("value {}", render(reader, value, RENDER_DEPTH));
        Some(match refused_element(predicate, reader, value) {
            Some(refusal) => format!("{value_text}, {refusal}"),
            None => value_text,
        })
    }

    /// Which element broke the clause that got furthest along a list subject.
    ///
    /// A spine escape means EVERY clause refuses some element, so the single
    /// most useful fact is where the most tolerant of them gave up: that is the
    /// element the arm's surface does not name and the body behind it will read
    /// anyway. A value that is not a cons cell has no such element -- its
    /// rendering already shows the nested list that broke it.
    fn refused_element(
        predicate: &RuntimeTypePredicate,
        reader: &RuntimeValueReader<'_>,
        value: RuntimeAnyValue,
    ) -> Option<String> {
        if list_shape_of(value) != Some(ListShape::NonEmpty) {
            return None;
        }
        let (index, element) = predicate
            .lists
            .heads()
            .iter()
            .filter_map(|question| first_refused_element(question, reader, value))
            .max_by_key(|(index, _)| *index)?;
        Some(format!(
            "element {index} = {} is outside every clause the surface names",
            render(reader, element, RENDER_DEPTH),
        ))
    }

    /// How many levels down, and how many items across, a witness is rendered.
    ///
    /// Bounded on both axes because a report able to print an unbounded value is
    /// a report able to hang the program it instruments.
    const RENDER_DEPTH: usize = 3;
    const RENDER_WIDTH: usize = 8;

    /// A value as the reader can show it.
    ///
    /// Only the representation's owner can read a heap value, so this asks the
    /// same closures the matcher does and nothing else; what the reader declines
    /// to produce prints as the kind it is.
    fn render(reader: &RuntimeValueReader<'_>, value: RuntimeAnyValue, depth: usize) -> String {
        match value {
            RuntimeAnyValue::Null => "null".to_string(),
            RuntimeAnyValue::Int(int) => int.to_string(),
            RuntimeAnyValue::Opaque(kind, word) => fz_runtime::any_value::debug::render_opaque_word(kind, word),
            RuntimeAnyValue::Float(bits) => f64::from_bits(bits).to_string(),
            RuntimeAnyValue::Atom(atom_id) => match reader.module.atoms.name(atom_id) {
                Some(name) => format!(":{name}"),
                None => format!(":<atom {atom_id}>"),
            },
            RuntimeAnyValue::EmptyList => "[]".to_string(),
            RuntimeAnyValue::HeapRef(_) => match list_shape_of(value) {
                Some(_) => render_spine(reader, value, depth),
                None => match super::struct_read(value).and_then(|(schema, _)| reader.tuple_arity_of(schema)) {
                    Some(arity) => render_tuple(reader, value, arity, depth),
                    None => format!("<{:?}>", value.kind()),
                },
            },
        }
    }

    fn render_spine(reader: &RuntimeValueReader<'_>, list: RuntimeAnyValue, depth: usize) -> String {
        if depth == 0 {
            return "[...]".to_string();
        }
        let mut elements = Vec::new();
        let mut cursor = list;
        while list_shape_of(cursor) == Some(ListShape::NonEmpty) {
            if elements.len() == RENDER_WIDTH {
                elements.push("...".to_string());
                return format!("[{}]", elements.join(", "));
            }
            let Some(head) = (reader.list_head)(cursor) else {
                elements.push("?".to_string());
                break;
            };
            elements.push(render(reader, head, depth - 1));
            let Some(tail) = (reader.list_tail)(cursor) else {
                elements.push("?".to_string());
                break;
            };
            cursor = tail;
        }
        match list_shape_of(cursor) {
            Some(_) => format!("[{}]", elements.join(", ")),
            // An improper tail is not an element, and saying so is the point.
            None => format!("[{} | {}]", elements.join(", "), render(reader, cursor, depth - 1)),
        }
    }

    fn render_tuple(reader: &RuntimeValueReader<'_>, value: RuntimeAnyValue, arity: usize, depth: usize) -> String {
        if depth == 0 {
            return "{...}".to_string();
        }
        let fields = (0..arity.min(RENDER_WIDTH))
            .map(|index| match (reader.fields)(value, index) {
                Some(field) => render(reader, field, depth - 1),
                None => "?".to_string(),
            })
            .chain((arity > RENDER_WIDTH).then(|| "...".to_string()))
            .collect::<Vec<_>>();
        format!("{{{}}}", fields.join(", "))
    }
}

/// What one TEST says about one VALUE, over a fake reader, through the
/// production tripwire (fz-kdt.144).
///
/// The lattice tests above ask what two tests say about EACH OTHER. These ask
/// the other half of the one-sided-filter law: a head is exact on rejection and
/// erasing on acceptance, so the tail is what only [`PositionScope::Full`]
/// reads, and the gap between the two readings is what
/// [`surface_membership::observe`] must report -- no more and no less.
///
/// The reader is exactly the shape `TypeTest::whole_value_matches` builds, and the
/// predicate is asked through `matches_runtime_type_predicate` and `observe`
/// rather than through the walk directly, so a case that passes here is a case
/// the interpreter answers the same way.
#[cfg(test)]
#[path = "runtime_type_predicate_test.rs"]
mod runtime_type_predicate_test;
