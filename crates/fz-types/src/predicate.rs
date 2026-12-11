//! First-class runtime-observable membership predicates.
//!
//! Semantic types remain richer than what the runtime can inspect directly.
//! Backends and the interpreter therefore answer runtime-membership questions
//! by projecting semantic types into this explicit predicate layer.

use crate::finite_set::FiniteSet;
use crate::types::ClosureTarget;
use fz_runtime::any_value::{AnyValue as RuntimeAnyValue, ValueKind};
use fz_runtime::module_name::ModuleName;
use std::collections::BTreeSet;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ListShape {
    Empty,
    NonEmpty,
}

/// Every axis a runtime type test can decide.
///
/// A predicate is a union over these axes and nothing else: a value reaches
/// exactly the axes [`RuntimeTestAxis::of_value`] names for it, so a test is
/// the OR of its axes' answers, containment is the AND of them, and two tests
/// overlap when they overlap on some axis.
///
/// This enum is the ONE table the layer is written against (fz-kdt.119 item
/// 6). [`RuntimeTypePredicate::overlaps_on_an_erasing_axis`] reads
/// [`RuntimeTestAxis::precision`] to decide which axes a dispatch seat may
/// treat as separation, and each of the three lowerings decides the axes by
/// matching on this enum:
///
/// - `ir_interp::dispatch_exec::TypeTest::whole_value_matches` through
///   `matches_runtime_type_predicate`;
/// - `compiler2::native_codegen::prim::lower_runtime_type_predicate` and
///   `compiler2::native_codegen::receive::emit_runtime_type_predicate_region_test`,
///   which share one emitter in `compiler2::native_codegen::runtime_test`.
///
/// All three matches are exhaustive, so an axis cannot join the lattice
/// without every lowering refusing to compile until it is taught to test it.
/// `the_axis_table_names_every_axis_a_predicate_carries` closes the other
/// direction: it rebuilds `any()` out of the table alone, so a field that no
/// axis names cannot hide in the struct either.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuntimeTestAxis {
    Ints,
    Floats,
    Atoms,
    Lists,
    Tuples,
    NamedStructs,
    OtherStructs,
    Maps,
    Binaries,
    Callables,
    Resources,
    /// A pid or a reference: an opaque word whose kind says which it is.
    Opaques,
}

/// How much a decided axis tells a dispatch SEAT.
///
/// A test is a projection, and what it drops is what a body may still read. An
/// axis whose test admits values it cannot tell apart is where a seat can hand
/// a value to a body that never named it (fz-kdt.131), so seating across it
/// needs the surface-coverage check; an axis that separates does not.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AxisPrecision {
    /// Passing this axis' test pins the value down far enough that no body
    /// admitted by it can misread the value.
    Separating,
    /// The test admits values it cannot distinguish, and what it erases is
    /// what a body reads: list elements, struct/map/binary/resource contents.
    Erasing,
    /// Separating exactly as far as the per-position sub-tests separate. A
    /// tuple test carries one sub-predicate per position per shape, so it
    /// separates `{:cont, int}` from `{:halt, int}` and erases the payload of
    /// `{:cont, [int]}` against `{:cont, [:ok]}` (fz-kdt.119). A list test
    /// carries one sub-predicate per cons-admitting clause -- its HEAD -- so
    /// it separates `[:ok]` from `[int]` and erases `[int]` against
    /// `[int | :ok]` (fz-kdt.107 step 3).
    PerPosition,
}

impl RuntimeTestAxis {
    pub const ALL: [Self; 12] = [
        Self::Ints,
        Self::Floats,
        Self::Atoms,
        Self::Lists,
        Self::Tuples,
        Self::NamedStructs,
        Self::OtherStructs,
        Self::Maps,
        Self::Binaries,
        Self::Callables,
        Self::Resources,
        Self::Opaques,
    ];

    /// What deciding this axis is worth to a seat.
    pub const fn precision(self) -> AxisPrecision {
        match self {
            // Atom membership is VALUE membership: an atom id IS the value,
            // so passing the test is being one of the named values, which the
            // arm's surface names.
            Self::Atoms => AxisPrecision::Separating,
            // Callable membership is CONSTRUCTION membership: the heap word
            // at `+8` names the construction a closure was minted from, and a
            // construction is a function together with the capture types it
            // closed over (fz-kdt.127). A test admits a value when the
            // value's construction shape lies INSIDE a shape the test names,
            // or, where it only overlaps, when the closure's held values
            // answer that shape's capture questions, so the axis separates
            // exactly as far as
            // the capture sub-questions do -- `#66 over int` and `#66 over
            // float` are two tests, `#66 over [int]` and `#66 over
            // [int | :ok]` erase the tail exactly as the list axis does.
            Self::Callables => AxisPrecision::PerPosition,
            // Numbers are PRESENCE BITS here, never value sets: the projection
            // records "INT is present" and drops literals and brands alike
            // (`Types::runtime_type_predicate`, which never reads the brand
            // slot -- a refinement narrows WHICH ints a type admits, and this
            // axis only asks whether an int arrives). So the reason this axis is
            // safe to seat across is NOT that the surface names the value --
            // two arms whose surfaces are `brand X of int` and `brand Y of
            // int` put the SAME question and hold incomparable surfaces. It is
            // that every value the axis admits has ONE representation: brands
            // are runtime-erased by construction (fz-bsx), so no body admitted
            // here can misread what arrives. Restoring numeric singletons to
            // the lattice would populate `ints.values`/`floats.values` and
            // this row would have to be re-derived with them (fz-kdt.131).
            Self::Ints | Self::Floats | Self::Opaques => AxisPrecision::Separating,
            // A list test decides empty-or-cons and, where the projection
            // could name the element type, the first element's own question --
            // and, where the type names the tail exactly, the tail's.
            // A list type's cells all lie in one element type (`ListSig`'s
            // `elem`), so a head OUTSIDE the element question proves the value
            // outside the surface -- exact on rejection -- while a head INSIDE
            // it proves nothing about the tail the test never reads. So the axis separates exactly where
            // two head questions are DISJOINT and erases wherever they are
            // not: `[:ok]` against `[int]` is a real separation, `[int]`
            // against `[int | :ok]` is one and the same question about a
            // value's first element (fz-kdt.107 step 3).
            Self::Lists => AxisPrecision::PerPosition,
            Self::Tuples => AxisPrecision::PerPosition,
            // A binary test admits exactly the values of one representation:
            // a bitstring test reads the byte-alignment of the length, so
            // passing it IS being a whole-byte string (or not), and brands such
            // as utf8 are runtime-erased (fz-bsx) -- a body admitted here
            // cannot misread what arrives, by the same argument as `Ints`.
            Self::Binaries => AxisPrecision::Separating,
            // A schema id names the struct, never its fields; a map test is a
            // kind check; a resource test likewise.
            Self::NamedStructs | Self::OtherStructs | Self::Maps | Self::Resources => AxisPrecision::Erasing,
        }
    }

    /// The axes a runtime value can be admitted by.
    ///
    /// A value's kind chooses its axes, which is why the axes are independent
    /// and a test is their OR. A heap struct is a tuple, a named struct, or
    /// neither, and its schema id is what says which. A map in the entries
    /// layout is a named struct where it names a module, and a map otherwise.
    pub fn of_value(value: RuntimeAnyValue) -> &'static [Self] {
        match value {
            RuntimeAnyValue::Null => &[],
            RuntimeAnyValue::EmptyList => &[Self::Lists],
            RuntimeAnyValue::Int(_) => &[Self::Ints],
            RuntimeAnyValue::Opaque(..) => &[Self::Opaques],
            RuntimeAnyValue::Float(_) => &[Self::Floats],
            RuntimeAnyValue::Atom(_) => &[Self::Atoms],
            RuntimeAnyValue::HeapRef(value_ref) => match value_ref.tag() {
                ValueKind::LIST => &[Self::Lists],
                ValueKind::MAP => &[Self::Maps, Self::NamedStructs],
                kind if kind.is_binary_repr() => &[Self::Binaries],
                ValueKind::CLOSURE => &[Self::Callables],
                ValueKind::RESOURCE => &[Self::Resources],
                ValueKind::STRUCT => &[Self::Tuples, Self::NamedStructs, Self::OtherStructs],
                _ => &[],
            },
        }
    }
}

/// Which bitstrings the binaries axis admits, by the length they were built
/// with: a whole number of bytes (a binary) and/or not (`bitstring and not
/// binary`). A test that admits both reads only the tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BitstringAlignment {
    pub whole_bytes: bool,
    pub partial_byte: bool,
}

impl BitstringAlignment {
    pub const NONE: Self = Self {
        whole_bytes: false,
        partial_byte: false,
    };
    #[cfg(any(test, feature = "test-support"))]
    pub const WHOLE_BYTES: Self = Self {
        whole_bytes: true,
        partial_byte: false,
    };
    #[cfg(any(test, feature = "test-support"))]
    pub const PARTIAL_BYTE: Self = Self {
        whole_bytes: false,
        partial_byte: true,
    };
    pub const ANY: Self = Self {
        whole_bytes: true,
        partial_byte: true,
    };

    pub fn is_none(self) -> bool {
        self == Self::NONE
    }

    /// Whether the test asks the bit length at all.
    pub fn asks_length(self) -> bool {
        self.whole_bytes != self.partial_byte
    }

    pub fn contains_all(self, other: Self) -> bool {
        (self.whole_bytes || !other.whole_bytes) && (self.partial_byte || !other.partial_byte)
    }

    pub fn overlaps(self, other: Self) -> bool {
        (self.whole_bytes && other.whole_bytes) || (self.partial_byte && other.partial_byte)
    }

    /// Whether a bitstring of `bit_len` bits passes.
    pub fn admits(self, bit_len: u64) -> bool {
        if bit_len.is_multiple_of(8) {
            self.whole_bytes
        } else {
            self.partial_byte
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeTypePredicate {
    pub ints: FiniteSet<i64>,
    pub floats: FiniteSet<u64>,
    pub atoms: FiniteSet<String>,
    /// The whole list axis: which shapes, and -- where the projection could
    /// name the element type -- what a cons cell's HEAD asks. See
    /// [`ListShapes`].
    pub lists: ListShapes,
    /// The whole tuple axis: which arities, and -- where the projection could
    /// shape them -- what each position of each shape asks. See
    /// [`TupleShapes`].
    pub tuples: TupleShapes,
    pub named_structs: FiniteSet<ModuleName>,
    pub allow_other_structs: bool,
    pub maps: bool,
    pub bitstrings: BitstringAlignment,
    /// The whole callable axis: WHICH construction, not merely "a callable".
    /// A closure value's heap word at `+8` names the construction it was
    /// minted from -- the code AND the capture types that construction closed
    /// over -- so the callable a value is is runtime-observable at the same
    /// grain the lattice's closure literal names it. See [`CallableShapes`].
    pub callables: CallableShapes,
    pub resources: bool,
    /// Which opaque word kinds pass: pid, reference.
    pub opaques: FiniteSet<crate::types::BuiltinOpaque>,
}

impl RuntimeTypePredicate {
    /// Every atom name this test, at any depth, compares a value's atom to.
    /// A test resolves each name to an id in the program's atom table, so the
    /// table must hold every name this reports -- an excluded atom of a
    /// cofinite set included.
    pub fn each_atom_name(&self, f: &mut impl FnMut(&str)) {
        self.atoms.values.iter().for_each(|name| f(name));
        let nested = self
            .lists
            .cells
            .iter()
            .flat_map(|cell| std::iter::once(&cell.head).chain(&cell.tail))
            .chain(self.tuples.shapes.iter().flatten())
            .chain(self.callables.shapes.iter().flat_map(|shape| &shape.captures));
        for predicate in nested {
            predicate.each_atom_name(f);
        }
    }

    pub fn none() -> Self {
        Self {
            ints: FiniteSet::none(),
            floats: FiniteSet::none(),
            atoms: FiniteSet::none(),
            lists: ListShapes::none(),
            tuples: TupleShapes::exact(Vec::new()),
            named_structs: FiniteSet::none(),
            allow_other_structs: false,
            maps: false,
            bitstrings: BitstringAlignment::NONE,
            callables: CallableShapes::none(),
            resources: false,
            opaques: FiniteSet::none(),
        }
    }

    /// The test every value passes. It is what a list clause that admits every
    /// element asks its head.
    pub fn any() -> Self {
        Self {
            ints: FiniteSet::any(),
            floats: FiniteSet::any(),
            atoms: FiniteSet::any(),
            lists: ListShapes::any(),
            tuples: TupleShapes::any(),
            named_structs: FiniteSet::any(),
            allow_other_structs: true,
            maps: true,
            bitstrings: BitstringAlignment::ANY,
            callables: CallableShapes::any(),
            resources: true,
            opaques: FiniteSet::any(),
        }
    }

    /// A test that asks a tuple's arity and nothing else.
    pub fn tuple_arity(arity: usize) -> Self {
        let mut predicate = Self::none();
        predicate.tuples = TupleShapes::arity_only(FiniteSet::lit(arity));
        predicate
    }

    /// A test that asks how many arguments a callable takes and nothing else.
    pub fn callable_arity(arity: usize) -> Self {
        let mut predicate = Self::none();
        predicate.callables = CallableShapes::of_arities(FiniteSet::lit(arity));
        predicate
    }

    /// The test every map passes, whether or not it names a module.
    pub fn map_kind() -> Self {
        let mut predicate = Self::none();
        predicate.maps = true;
        predicate.named_structs = FiniteSet::any();
        predicate
    }

    /// Which arities of UNNAMED struct the other-structs axis admits.
    ///
    /// The axis is the remainder the tuple axis leaves: every unnamed struct
    /// whose arity the tuple axis does not NAME. So the answer is the
    /// complement of the arities the tuple axis lists -- cofinite, because an
    /// arity nobody mentioned is one nobody excluded -- and it is empty for a
    /// test that does not carry the axis at all.
    ///
    /// Naming is not admission: a cofinite tuple axis EXCLUDES the arities it
    /// lists, and those are exactly the ones this axis then declines too, so
    /// such a test refuses them on both axes. That is what the axis has always
    /// meant; stating it once keeps the interpreter's matcher, the whole-value
    /// reading in [`Self::tuple_positions`] and the native emitter from each
    /// deciding for themselves which arities are spoken for.
    pub fn other_struct_arities(&self) -> FiniteSet<usize> {
        if self.allow_other_structs {
            FiniteSet::cofinite(self.tuples.arities().values.iter().copied())
        } else {
            FiniteSet::none()
        }
    }

    /// What this test asks of a value that is an unnamed tuple of `arity`.
    ///
    /// The whole-value answer, not one axis of it: a struct value is offered to
    /// three axes at once, and the other-structs axis admits every struct whose
    /// arity the tuple axis does not name, so a test carrying it cannot refuse
    /// such a tuple on its shape. What is left is the tuple axis' own reading:
    /// an inexact axis is the arity-only one and asks nothing further, and an
    /// exact one names the shapes of that arity.
    ///
    /// The named-structs axis takes no part: it admits only a schema the module
    /// registered under a name, which an unnamed tuple never carries.
    ///
    /// Every door asks through here -- the boxed matcher, the boxed emitter,
    /// and the two lowerings that hold the fields rather than a value -- so
    /// they cannot decompose a tuple test differently.
    pub fn tuple_positions(&self, arity: usize) -> TuplePositions<'_> {
        if self.other_struct_arities().contains(&arity) {
            return TuplePositions::Always;
        }
        if !self.tuples.arities().contains(&arity) {
            return TuplePositions::Never;
        }
        if !self.tuples.is_exact() {
            return TuplePositions::Always;
        }
        let shapes = self.tuples.of_arity(arity).collect::<Vec<_>>();
        debug_assert!(
            !shapes.is_empty(),
            "an exact axis derives its arities from its shapes' lengths, so an admitted arity has a shape"
        );
        TuplePositions::AnyOf(shapes)
    }

    /// Every tuple arity this test can put a question to, at any depth.
    ///
    /// A nested position is only testable where the runtime can name the
    /// schema behind it, so both the interpreter and the native driver
    /// register a schema per arity this reports, not merely per top-level
    /// arity (fz-kdt.119 item 1).
    pub fn tuple_arities_at_every_depth(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        self.collect_tuple_arities(&mut out);
        out
    }

    /// Whether answering this test needs to know which schemas the module
    /// NAMED.
    ///
    /// Three readings consult that table, and a test that asks none of them at
    /// any depth can be answered without building it at all. The named-structs
    /// axis asks it outright. Either struct axis asks it whenever its arity set
    /// is COFINITE, because "every arity but these" means "every UNNAMED struct
    /// but these", and only the module's table says which structs were named --
    /// and the other-structs axis' set is cofinite exactly when the test
    /// carries that axis.
    ///
    /// The same walk as [`Self::tuple_arities_at_every_depth`], for the same
    /// reason: a nested position is answered through the same reader, so a
    /// question asked at depth needs what the whole test needs.
    pub fn reads_named_schemas(&self) -> bool {
        self.asks_a_named_schema_question() || self.sub_predicates().any(Self::reads_named_schemas)
    }

    fn asks_a_named_schema_question(&self) -> bool {
        !self.named_structs.is_none() || self.tuples.arities().cofinite || self.allow_other_structs
    }

    fn collect_tuple_arities(&self, out: &mut BTreeSet<usize>) {
        out.extend(self.tuples.arities().values.iter().copied());
        for sub in self.sub_predicates() {
            sub.collect_tuple_arities(out);
        }
    }

    /// Every question this test puts to something INSIDE the value: a tuple
    /// position, a cons cell's head, and whatever the next nested axis adds.
    ///
    /// One walk, gathered through the ONE axis table, because the walk is what
    /// [`Self::tuple_arities_at_every_depth`] reports and an arity a walk
    /// misses is an arity no lowering registers a schema for -- which leaves
    /// that sub-test blind in the interpreter while the native doors, which
    /// register from the same walk, still ask it. That is a three-path parity
    /// break, and it is exactly what a head-blind walk produced while
    /// fz-kdt.107 step 3 was in prototype. The match below is exhaustive over
    /// the axis table, so an axis that grows a sub-predicate cannot join the
    /// lattice without answering here (fz-kdt.145).
    fn sub_predicates(&self) -> impl Iterator<Item = &Self> {
        RuntimeTestAxis::ALL
            .into_iter()
            .flat_map(|axis| self.sub_predicates_on(axis))
    }

    fn sub_predicates_on(&self, axis: RuntimeTestAxis) -> Vec<&Self> {
        match axis {
            RuntimeTestAxis::Tuples => self.tuples.shapes().iter().flatten().collect(),
            RuntimeTestAxis::Lists => self
                .lists
                .cells()
                .iter()
                .flat_map(|cell| std::iter::once(&cell.head).chain(&cell.tail))
                .collect(),
            // A callable test asks its capture questions of the values a
            // closure holds, so a tuple nested in a capture is a question
            // about a value and needs its schema registered.
            RuntimeTestAxis::Callables => self.callables.shapes.iter().flat_map(|shape| &shape.captures).collect(),
            //
            // A scalar axis decides a value outright, and a struct, map,
            // binary or resource test reads a schema id or a kind -- never
            // anything the value CONTAINS.
            RuntimeTestAxis::Ints
            | RuntimeTestAxis::Floats
            | RuntimeTestAxis::Atoms
            | RuntimeTestAxis::NamedStructs
            | RuntimeTestAxis::OtherStructs
            | RuntimeTestAxis::Maps
            | RuntimeTestAxis::Binaries
            | RuntimeTestAxis::Resources
            | RuntimeTestAxis::Opaques => Vec::new(),
        }
    }

    /// Whether this test says nothing at all on `axis`.
    fn is_none_on(&self, axis: RuntimeTestAxis) -> bool {
        match axis {
            RuntimeTestAxis::Ints => self.ints.is_none(),
            RuntimeTestAxis::Floats => self.floats.is_none(),
            RuntimeTestAxis::Atoms => self.atoms.is_none(),
            RuntimeTestAxis::Lists => self.lists.shapes().is_none(),
            RuntimeTestAxis::Tuples => self.tuples.arities().is_none(),
            RuntimeTestAxis::NamedStructs => self.named_structs.is_none(),
            RuntimeTestAxis::OtherStructs => !self.allow_other_structs,
            RuntimeTestAxis::Maps => !self.maps,
            RuntimeTestAxis::Binaries => self.bitstrings.is_none(),
            RuntimeTestAxis::Callables => self.callables.is_none(),
            RuntimeTestAxis::Resources => !self.resources,
            RuntimeTestAxis::Opaques => self.opaques.is_none(),
        }
    }

    /// Whether the test admits any list.
    pub fn admits_a_list(&self) -> bool {
        !self.is_none_on(RuntimeTestAxis::Lists)
    }

    /// What this test answers for every value held unboxed in the scalar lane
    /// `kind`, when that is the same answer for all of them: `Some(true)` where
    /// the axis the lane reaches admits every value, `Some(false)` where it
    /// admits none. `None` where only a membership check on the value can say,
    /// and for a kind no scalar lane holds.
    pub fn settled_for_scalar_lane(&self, kind: ValueKind) -> Option<bool> {
        let (is_any, is_none) = match kind {
            ValueKind::INT => (self.ints.is_any(), self.ints.is_none()),
            ValueKind::FLOAT => (self.floats.is_any(), self.floats.is_none()),
            ValueKind::ATOM => (self.atoms.is_any(), self.atoms.is_none()),
            _ => return None,
        };
        (is_any || is_none).then_some(is_any)
    }

    /// The axes this test says anything at all on, in table order.
    ///
    /// The native emitters walk this: an axis a predicate is silent on emits
    /// no code, which is what keeps a one-axis test one comparison.
    pub fn axes(&self) -> impl Iterator<Item = RuntimeTestAxis> + '_ {
        RuntimeTestAxis::ALL.into_iter().filter(|axis| !self.is_none_on(*axis))
    }

    /// Whether every value this predicate's test admits on `axis`, `other`'s
    /// admits too.
    fn axis_contained_in(&self, other: &Self, axis: RuntimeTestAxis) -> bool {
        match axis {
            RuntimeTestAxis::Ints => other.ints.contains_all(&self.ints),
            RuntimeTestAxis::Floats => other.floats.contains_all(&self.floats),
            RuntimeTestAxis::Atoms => other.atoms.contains_all(&self.atoms),
            RuntimeTestAxis::Lists => other.lists.contains_all(&self.lists),
            RuntimeTestAxis::Tuples => other.tuples.contains_all(&self.tuples),
            RuntimeTestAxis::NamedStructs => other.named_structs.contains_all(&self.named_structs),
            RuntimeTestAxis::OtherStructs => other.allow_other_structs || !self.allow_other_structs,
            RuntimeTestAxis::Maps => other.maps || !self.maps,
            RuntimeTestAxis::Binaries => other.bitstrings.contains_all(self.bitstrings),
            RuntimeTestAxis::Callables => other.callables.contains_all(&self.callables),
            RuntimeTestAxis::Resources => other.resources || !self.resources,
            RuntimeTestAxis::Opaques => other.opaques.contains_all(&self.opaques),
        }
    }

    /// Whether one value could pass both tests on `axis`.
    fn axis_overlaps(&self, other: &Self, axis: RuntimeTestAxis) -> bool {
        match axis {
            RuntimeTestAxis::Ints => self.ints.overlaps(&other.ints),
            RuntimeTestAxis::Floats => self.floats.overlaps(&other.floats),
            RuntimeTestAxis::Atoms => self.atoms.overlaps(&other.atoms),
            RuntimeTestAxis::Lists => self.lists.overlaps(&other.lists),
            RuntimeTestAxis::Tuples => self.tuples.overlaps(&other.tuples),
            RuntimeTestAxis::NamedStructs => self.named_structs.overlaps(&other.named_structs),
            RuntimeTestAxis::OtherStructs => self.allow_other_structs && other.allow_other_structs,
            RuntimeTestAxis::Maps => self.maps && other.maps,
            RuntimeTestAxis::Binaries => self.bitstrings.overlaps(other.bitstrings),
            RuntimeTestAxis::Callables => self.callables.overlaps(&other.callables),
            RuntimeTestAxis::Resources => self.resources && other.resources,
            RuntimeTestAxis::Opaques => self.opaques.overlaps(&other.opaques),
        }
    }

    /// Whether one value could pass both tests on `axis` WITHOUT either test
    /// having looked at what the bodies behind them read.
    fn axis_erases(&self, other: &Self, axis: RuntimeTestAxis) -> bool {
        match axis.precision() {
            AxisPrecision::Separating => false,
            AxisPrecision::Erasing => self.axis_overlaps(other, axis),
            AxisPrecision::PerPosition => match axis {
                RuntimeTestAxis::Tuples => self.tuples.erasing_overlap(&other.tuples),
                RuntimeTestAxis::Lists => self.lists.erasing_overlap(&other.lists),
                RuntimeTestAxis::Callables => self.callables.erasing_overlap(&other.callables),
                // A further per-position axis must name its own store here --
                // answering about tuples for it would silently break the seat.
                _ => unreachable!("per-position precision with no per-position store: {axis:?}"),
            },
        }
    }

    /// Whether every value this predicate's test admits, `other`'s admits too.
    ///
    /// Axis by axis, because the axes are independent: a value reaches exactly
    /// the axes its kind names, so a test that admits more on every axis
    /// admits more, full stop. This is CONTAINMENT OF TESTS, not of the
    /// semantic types the tests were projected from -- `{:halt, :false}` and
    /// `{:cont, :true} | {:halt, :false}` are two types and (on the atom
    /// position) two tests, while `{:halt, [int]}` and `{:halt, [int | :ok]}`
    /// are two types and one test.
    ///
    /// It is what the runtime ASKS, and that is exactly why it does not settle
    /// a dispatch's arm order on its own. A test is a projection and it drops
    /// what the body reads: a list head says nothing about the tail, and a
    /// tuple position erases whatever its own sub-test erases. So a value can
    /// satisfy every question an arm asks and still lie outside the surface
    /// that arm's body was compiled for, and seating on this relation alone
    /// hands it to a body that never named it (fz-kdt.131).
    /// `callsite_dispatch::seating` is the relation that makes a seat sound;
    /// this is one half of its coverage answer.
    pub fn contained_in(&self, other: &Self) -> bool {
        RuntimeTestAxis::ALL
            .into_iter()
            .all(|axis| self.axis_contained_in(other, axis))
    }

    /// Whether the two tests can both admit a value on an axis whose
    /// projection ERASES something a body reads.
    ///
    /// On such an axis "the tests differ" is not separation -- tuple arities
    /// {2} and {2,3} both admit a 2-tuple, and `[int]` and `[int | :ok]` both
    /// admit a cons cell whose head is an int -- so a dispatch seat may not
    /// skip the surface-coverage check there. [`RuntimeTestAxis::precision`]
    /// is the table that says which axes those are, and it is the same table
    /// the three lowerings are written against: an axis may only be called
    /// separating here because all three actually decide it.
    ///
    /// NEITHER STRUCTURAL AXIS is wholly one or the other; each is as
    /// separating as the questions it puts to what the value contains.
    ///
    /// The tuple axis carries one sub-predicate per position per shape, so two
    /// shapes that overlap are erasing only where some position they overlap
    /// at is itself erasing: `{:cont, int}` and `{:halt, int}` separate on an
    /// atom, while `{:ok, [int]}` and `{:ok, [int | :ok]}` are one and the
    /// same question.
    ///
    /// The list axis carries one cell question per cons-admitting clause -- a
    /// head, and a tail where the clause names it exactly -- and its law is
    /// one-sided: rejection is exact and acceptance is not, so DISJOINT heads
    /// or DISJOINT exact tails separate and any other overlap erases. See
    /// `ListShapes::erasing_overlap`, which states it in full.
    pub fn overlaps_on_an_erasing_axis(&self, other: &Self) -> bool {
        RuntimeTestAxis::ALL
            .into_iter()
            .any(|axis| self.axis_erases(other, axis))
    }

    /// Whether ONE value could pass both tests.
    ///
    /// Axis by axis, because a value reaches exactly the axes its kind names:
    /// two tests can both admit a value only where some axis admits one to
    /// both. It is the SEPARATION question `callsite_dispatch::seating` asks
    /// first of a pair of arms, one subject at a time -- a plan row is a
    /// conjunction over its subjects, so one subject that admits nothing to
    /// both keeps the two arms apart outright, whatever the others say
    /// (fz-kdt.186).
    ///
    /// It OVER-ESTIMATES, axis by axis, and that is the direction a seat needs:
    /// every axis answers yes wherever it cannot rule a shared value out -- two
    /// cofinite sets, a head neither side asks, an inexact tuple or callable
    /// store -- so a `false` here is a claim no value passes both tests, and
    /// never merely that this layer could not tell.
    ///
    /// The bridge from SURFACES to tests is the other half, and it holds
    /// wherever the projection is a coarsening of the surface it came from:
    /// two surfaces that share a value then project to two tests that overlap.
    /// `callsite_dispatch::tests::a_separated_pair_of_tests_is_a_disjoint_pair_of_surfaces`
    /// holds every axis of a wide battery to it. It is not universal, and the
    /// gap is a projection defect rather than a fact about this relation: a
    /// tuple clause with a SUBTRACTED signature loses that whole arity in
    /// `runtime_type_predicate_tuple_arities`, so `{any, any} & not({int,
    /// int})` -- a surface holding every pair that is not two ints -- projects
    /// to a test that admits nothing and does not overlap ITSELF. No seat and
    /// no drop may turn on that: `callsite_dispatch::seating` treats a position
    /// where the two arms ask the IDENTICAL question as no separation at all,
    /// so an unrealizable test can only ever describe an arm the plan's own
    /// emitted test already refuses.
    pub fn overlaps(&self, other: &Self) -> bool {
        RuntimeTestAxis::ALL
            .into_iter()
            .any(|axis| self.axis_overlaps(other, axis))
    }
}

/// The list shapes a test admits, plus the question a cons cell's HEAD is put.
///
/// This is the list axis' answer to [`TupleShapes`], and its shape follows what
/// the type lattice actually says about a list: every cell of a list type lies
/// in one element type, so a list holds no cell outside it. That is what makes
/// a single head load worth reading.
///
/// `cells` holds one entry per list CLAUSE that admits a cons cell, which is
/// what keeps the clauses correlated -- the same reason [`TupleShapes`] keeps
/// one shape per clause. `exact` records whether every such clause could be
/// projected; an inexact axis is the shape-only reading this layer had before
/// fz-kdt.107 step 3, and is a sound over-approximation of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListShapes {
    shapes: FiniteSet<ListShape>,
    cells: Vec<ConsQuestion>,
    exact: bool,
}

/// What one list clause asks of a cons cell: its head, and -- where the clause
/// names exactly what follows the first cell -- its tail.
///
/// A clause whose tail is exact is a list of a known length, or a known
/// prefix: `[int | []]` is one cell and `[int | [int]]` is two or more. Two
/// such clauses can agree on every head and still share no value, and a body
/// built for one reads cells the other does not have, so the tail is asked
/// wherever the type states it. A tail is one load, as a head is, and it is
/// asked only as deep as the type's own exact cells go.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsQuestion {
    pub head: RuntimeTypePredicate,
    pub tail: Option<RuntimeTypePredicate>,
}

impl ConsQuestion {
    /// A clause that states nothing about what follows its first cell.
    pub fn head_only(head: RuntimeTypePredicate) -> Self {
        Self { head, tail: None }
    }

    /// Whether one cons cell could pass both questions. A tail neither asks,
    /// or only one asks, separates nothing.
    fn overlaps(&self, other: &Self) -> bool {
        self.head.overlaps(&other.head)
            && match (&self.tail, &other.tail) {
                (Some(ours), Some(theirs)) => ours.overlaps(theirs),
                _ => true,
            }
    }

    /// Whether every cell `self` admits, `other` admits too.
    fn contained_in(&self, other: &Self) -> bool {
        self.head.contained_in(&other.head)
            && match (&self.tail, &other.tail) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(ours), Some(theirs)) => ours.contained_in(theirs),
            }
    }
}

impl ListShapes {
    pub fn none() -> Self {
        Self {
            shapes: FiniteSet::none(),
            cells: Vec::new(),
            exact: true,
        }
    }

    /// The coarse reading: these shapes, and nothing about the elements.
    pub fn shape_only(shapes: FiniteSet<ListShape>) -> Self {
        Self {
            shapes,
            cells: Vec::new(),
            exact: false,
        }
    }

    /// These shapes, with one cell question per cons-admitting clause.
    ///
    /// INVARIANT: an axis that admits `NonEmpty` carries at least one cell.
    /// A cons-admitting axis with nothing to ask is the shape-only reading and
    /// must be built as one, or it would claim to CONTAIN sharper axes while
    /// asking strictly less than they do.
    pub fn exact(shapes: FiniteSet<ListShape>, cells: Vec<ConsQuestion>) -> Self {
        debug_assert!(
            !shapes.contains(&ListShape::NonEmpty) || !cells.is_empty(),
            "an exact list axis that admits a cons cell must ask its head something",
        );
        Self {
            shapes,
            cells,
            exact: true,
        }
    }

    /// Every list, of every element type.
    pub fn any() -> Self {
        Self::shape_only(FiniteSet::any())
    }

    /// Which shapes the test admits. Always answerable, and the only thing this
    /// axis said before fz-kdt.107 step 3 -- `jobs::transport` still reads it
    /// alone.
    pub fn shapes(&self) -> &FiniteSet<ListShape> {
        &self.shapes
    }

    pub fn cells(&self) -> &[ConsQuestion] {
        &self.cells
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn is_exact(&self) -> bool {
        self.exact
    }

    /// Whether the test asks a cons cell's head anything at all.
    ///
    /// The three lowerings read this, so a head-blind axis emits and answers
    /// exactly what it did before this axis learned to look. By [`Self::exact`]'s
    /// invariant this is `exact && admits a cons cell`; the head check is
    /// stated anyway because the answer must not depend on the invariant
    /// holding.
    pub fn asks_the_head(&self) -> bool {
        self.exact && !self.cells.is_empty() && self.shapes.contains(&ListShape::NonEmpty)
    }

    /// Whether one cons cell could pass both cell questions.
    ///
    /// An axis that asks the head nothing admits every cell, so it overlaps
    /// with anything: what a test declines to ask is never a separation.
    fn cells_overlap(&self, other: &Self) -> bool {
        if !self.asks_the_head() || !other.asks_the_head() {
            return true;
        }
        self.cells
            .iter()
            .any(|left| other.cells.iter().any(|right| left.overlaps(right)))
    }

    /// Whether every list `other` admits, this axis admits too.
    ///
    /// An inexact axis is the shape-only reading, which admits every element,
    /// so it contains anything; and nothing exact contains it.
    fn contains_all(&self, other: &Self) -> bool {
        if !self.shapes.contains_all(&other.shapes) {
            return false;
        }
        if !self.exact {
            return true;
        }
        if !other.exact {
            return false;
        }
        other
            .cells
            .iter()
            .all(|theirs| self.cells.iter().any(|ours| theirs.contained_in(ours)))
    }

    /// Whether one list could pass both tests.
    ///
    /// `[]` is a shape, not a head: two tests that both admit the empty list
    /// overlap there whatever their heads say.
    fn overlaps(&self, other: &Self) -> bool {
        if !self.shapes.overlaps(&other.shapes) {
            return false;
        }
        if self.shapes.contains(&ListShape::Empty) && other.shapes.contains(&ListShape::Empty) {
            return true;
        }
        self.cells_overlap(other)
    }

    /// Whether one list could pass both tests through what NEITHER test reads.
    ///
    /// THE ONE-SIDED-FILTER LAW (fz-kdt.107 step 3; the rule this replaced was
    /// refuted by measurement, so read this one as written). A head load is
    ///
    /// - EXACT ON REJECTION: every cell of a list type lies in its element type,
    ///   so a head outside the element question proves the whole value lies
    ///   outside the surface;
    /// - ERASING ON ACCEPTANCE: a head inside it proves nothing about the tail,
    ///   which no test reads unless the clause names it exactly.
    ///
    /// So DISJOINT heads are one claimable separation, and DISJOINT exact
    /// tails are the other: a tail both clauses state is read, and two tails
    /// no value passes together keep the cells apart whatever their heads say.
    /// Two `NonEmpty` tests whose cells overlap AT ALL erase -- `[int]` and `[int | :ok]`
    /// disagree only about a tail, and seating the narrow one first hands
    /// `[1, :ok]` to a body that reads every element as an int. Claiming
    /// otherwise is precisely what re-created the abort this axis exists to
    /// kill.
    ///
    /// THE `[]` EXCEPTION: two tests meeting only at the empty list do not
    /// erase. `[]` is a single value carrying nothing, so no body admitted
    /// through it can misread what arrives -- the same reason the atom axis
    /// separates.
    ///
    /// An inexact axis, or one that asks no head, erases wherever it admits a
    /// cons cell: what the projection could not name, the seat may not claim.
    fn erasing_overlap(&self, other: &Self) -> bool {
        if !self.shapes.contains(&ListShape::NonEmpty) || !other.shapes.contains(&ListShape::NonEmpty) {
            return false;
        }
        self.cells_overlap(other)
    }
}

/// The fixed-arity tuple shapes a test admits, one sub-predicate per position.
///
/// `shapes` holds one entry per tuple CLAUSE of the descriptor it was
/// projected from, which is what keeps cross-position correlation: `{:cont,
/// int} | {:halt, atom}` is two shapes, and re-joining them into "position 0 is
/// `:cont | :halt`, position 1 is `int | atom`" would admit `{:cont, atom}`,
/// which neither clause names (fz-kdt.126 -- never re-join what the lattice
/// kept apart).
///
/// `exact` records whether EVERY clause could be shaped. A clause with several
/// positive signatures is an intersection and one with negations is a
/// difference; neither is a list of positions, so an inexact axis falls back to
/// the arity-only reading, which is what this layer asked before fz-kdt.119 and
/// is a sound over-approximation of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TupleShapes {
    /// Which arities the test admits. Always answerable, and the only thing
    /// this axis said before fz-kdt.119 -- four callers still read it alone
    /// (`jobs::transport`, `jobs::runtime_demand`, the interpreter's schema
    /// registration and the native driver's).
    arities: FiniteSet<usize>,
    /// One entry per tuple clause, when every clause could be shaped; empty
    /// otherwise, and then `exact` is false.
    shapes: Vec<Vec<RuntimeTypePredicate>>,
    exact: bool,
}

/// What a test asks of a value already known to be an unnamed tuple of one
/// arity.
///
/// A door holding a boxed value reads the arity off a schema id and then asks
/// each field its own question. A door holding the fields themselves has no
/// schema to read, so it asks this instead: the arity is a fact it already
/// knows, and what is left is either settled or a set of shapes to try.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TuplePositions<'a> {
    /// No tuple of that arity is admitted.
    Never,
    /// Every tuple of that arity is admitted, whatever its fields hold.
    Always,
    /// Admitted by any one of these shapes, each a question per position.
    AnyOf(Vec<&'a [RuntimeTypePredicate]>),
}

/// How much of a value a reading looks at.
///
/// The gap between the two readings is the LIST SPINE, and nothing else. Every
/// tuple position a shape carries is one all three lowerings decide
/// (fz-kdt.138), so the two scopes agree there; a cons cell's head is one load
/// the lowerings can afford, and so is a tail the type names exactly, but the
/// rest of the spine is not, so they part company on the list axis alone. That is what makes the difference measurable: subtracting
/// one reading from the other is exactly the one-sided filter's acceptance
/// residue, which is what the `surface_membership` tripwire counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PositionScope {
    /// What the three lowerings decide: every tuple position, and one head --
    /// with its exact tail, where the clause names one -- per cons-admitting
    /// list clause.
    Lowered,
    /// What the surface names: every tuple position, and every ELEMENT of a
    /// list, under one clause's element question. The gap between this and
    /// `Lowered` IS the population of values a test admits into a body that
    /// never named them.
    Full,
}

/// Whether one shape's positions could all be satisfied by one tuple.
///
/// A position is a full predicate, so this is the ordinary overlap question
/// asked position-wise. Every position is asked: a tuple position that holds
/// a LIST used to be excluded here and from all three lowerings alike, which
/// made it count as overlapping whatever it met (fz-kdt.119's Scope-A
/// carve-out, retired by fz-kdt.138).
fn shapes_overlap(left: &[RuntimeTypePredicate], right: &[RuntimeTypePredicate]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(l, r)| l.overlaps(r))
}

impl TupleShapes {
    /// One shape per clause, and the arities they name.
    ///
    /// The arity set is DERIVED, never stated twice: an exact axis' arities
    /// are its shapes' lengths, so the two readings cannot drift apart.
    pub fn exact(shapes: Vec<Vec<RuntimeTypePredicate>>) -> Self {
        Self {
            arities: FiniteSet::finite(shapes.iter().map(Vec::len)),
            shapes,
            exact: true,
        }
    }

    /// The coarse reading: these arities, and nothing about the payloads.
    pub fn arity_only(arities: FiniteSet<usize>) -> Self {
        Self {
            arities,
            shapes: Vec::new(),
            exact: false,
        }
    }

    /// Every tuple, of every arity.
    pub fn any() -> Self {
        Self::arity_only(FiniteSet::any())
    }

    pub fn arities(&self) -> &FiniteSet<usize> {
        &self.arities
    }

    pub fn shapes(&self) -> &[Vec<RuntimeTypePredicate>] {
        &self.shapes
    }

    pub fn is_exact(&self) -> bool {
        self.exact
    }

    /// The shapes of one arity -- the ones a value of that arity could match.
    fn of_arity(&self, arity: usize) -> impl Iterator<Item = &[RuntimeTypePredicate]> {
        self.shapes
            .iter()
            .map(Vec::as_slice)
            .filter(move |shape| shape.len() == arity)
    }

    /// Whether every shape `other` admits, some shape of this axis admits too.
    ///
    /// An inexact axis is the arity-only reading, which admits every payload,
    /// so it contains anything; and nothing exact contains it.
    fn contains_all(&self, other: &Self) -> bool {
        if !self.arities.contains_all(&other.arities) {
            return false;
        }
        if !self.exact {
            return true;
        }
        if !other.exact {
            return false;
        }
        other.shapes.iter().all(|theirs| {
            self.shapes.iter().any(|ours| {
                ours.len() == theirs.len() && ours.iter().zip(theirs).all(|(ours, theirs)| theirs.contained_in(ours))
            })
        })
    }

    /// Whether one tuple could pass both tests.
    fn overlaps(&self, other: &Self) -> bool {
        if !self.arities.overlaps(&other.arities) {
            return false;
        }
        if !self.exact || !other.exact {
            return true;
        }
        self.shapes
            .iter()
            .any(|left| other.shapes.iter().any(|right| shapes_overlap(left, right)))
    }

    /// Whether one tuple could pass both tests through a position NEITHER test
    /// can see past. A shape pair that overlaps only through positions whose
    /// own questions separate is a real separation, and a seat may skip the
    /// surface check for it.
    fn erasing_overlap(&self, other: &Self) -> bool {
        if !self.arities.overlaps(&other.arities) {
            return false;
        }
        if !self.exact || !other.exact {
            return true;
        }
        self.shapes.iter().any(|left| {
            other.shapes.iter().any(|right| {
                shapes_overlap(left, right) && left.iter().zip(right).any(|(l, r)| l.overlaps_on_an_erasing_axis(r))
            })
        })
    }
}

/// One callable CONSTRUCTION as a runtime test sees it: the code a value was
/// minted from and, per capture position, the question that capture answers.
///
/// This is the lattice's closure literal `closure[L](captures)` projected the
/// way a tuple clause is projected into a [`TupleShapes`] shape -- the
/// identity stays, and every capture becomes its own [`RuntimeTypePredicate`].
/// Both doors stamp exactly this onto a value at mint time, because a
/// construction wrapper is one function at one capture layout, so it is the
/// grain the runtime can answer at (fz-kdt.127).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableShape {
    pub target: ClosureTarget,
    pub captures: Vec<RuntimeTypePredicate>,
}

impl CallableShape {
    /// Whether every value minted through this construction is one `other`
    /// names: the same code, and every capture's question inside `other`'s.
    ///
    /// A construction's capture types are the ANNOTATION the mint stamped, so
    /// this is the containment of one annotation in another -- capture by
    /// capture, [`RuntimeTypePredicate::contained_in`], which is containment of
    /// the projected TESTS and not of the semantic types they came from -- and
    /// not the overlap of two tests. Only containment settles admission with
    /// no read: a construction over `int | float` may hold a float where a body
    /// compiled for an `int` capture reads an int, so a mere overlap is
    /// settled by asking the held value instead ([`Listing::ByCaptures`]).
    fn inside(&self, other: &Self) -> bool {
        self.target == other.target
            && self.captures.len() == other.captures.len()
            && self
                .captures
                .iter()
                .zip(&other.captures)
                .all(|(ours, theirs)| ours.contained_in(theirs))
    }

    /// Whether one construction could satisfy both shapes' capture questions.
    fn overlaps(&self, other: &Self) -> bool {
        self.target == other.target
            && self.captures.len() == other.captures.len()
            && self.captures.iter().zip(&other.captures).all(|(l, r)| l.overlaps(r))
    }

    /// The questions `other` asks of the captures this construction's
    /// annotation does not settle: the positions whose annotation is not
    /// inside `other`'s.
    fn unsettled_captures(&self, other: &Self) -> CaptureQuestions {
        self.captures
            .iter()
            .zip(&other.captures)
            .enumerate()
            .filter(|(_, (ours, asked))| !ours.contained_in(asked))
            .map(|(index, (_, asked))| (index, asked.clone()))
            .collect()
    }

    /// Whether the two shapes meet at a capture position NEITHER can see past.
    fn erasing_overlap(&self, other: &Self) -> bool {
        self.overlaps(other)
            && self
                .captures
                .iter()
                .zip(&other.captures)
                .any(|(l, r)| l.overlaps_on_an_erasing_axis(r))
    }
}

/// What a callable test asks of the values one closure holds: each captured
/// position paired with the question that position must answer.
pub type CaptureQuestions = Vec<(usize, RuntimeTypePredicate)>;

/// How a callable test lists the closures of one construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Listing {
    /// Every closure of the construction: its annotation lies inside a shape
    /// of the test, so the code word settles it.
    Listed,
    /// No closure of the construction.
    Unlisted,
    /// The closures whose held values answer the questions of at least one
    /// alternative -- one per shape of the test the construction overlaps
    /// without lying inside. The code word names the construction and the
    /// held values settle the rest.
    ByCaptures(Vec<CaptureQuestions>),
}

/// The callable constructions a test admits, one shape per closure literal.
///
/// This is the callable axis' answer to [`TupleShapes`] and it follows the
/// same discipline: `shapes` holds one entry per positive closure-literal
/// clause of the descriptor it was projected from. An interned clause has one
/// literal identity, so every non-top callable axis is exact. The target set
/// is derived from the shapes when the axis is exact, never stated twice, so
/// the two readings cannot drift apart.
///
/// ADMISSION of a value is [`Self::admits`]: a construction inside a shape
/// named here admits all its closures; one that only overlaps admits the
/// closures whose held values answer that shape's capture questions
/// ([`Listing::ByCaptures`]). The two-test
/// relations a dispatch SEAT reads -- `Self::contains_all`,
/// `Self::overlaps`, `Self::erasing_overlap` -- are the ordinary ones,
/// exactly as for tuples.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableShapes {
    targets: FiniteSet<ClosureTarget>,
    shapes: Vec<CallableShape>,
    exact: bool,
    /// How many arguments an admitted callable takes. A function type states
    /// it in its arrows and a closure carries it in its header, so it is the
    /// one thing a test can ask of a callable it cannot name. A named
    /// construction has the arity of its function, so an exact axis leaves
    /// this open.
    arities: FiniteSet<usize>,
}

impl CallableShapes {
    /// No callable at all: the exact reading of no clauses, which is what
    /// projecting a callable-free type produces.
    pub fn none() -> Self {
        Self::exact(Vec::new())
    }

    /// Every callable, of every construction.
    pub fn any() -> Self {
        Self::of_arities(FiniteSet::any())
    }

    /// Every callable that takes one of `arities` arguments, of every
    /// construction.
    pub fn of_arities(arities: FiniteSet<usize>) -> Self {
        Self {
            targets: FiniteSet::any(),
            shapes: Vec::new(),
            exact: false,
            arities,
        }
    }

    /// One shape per clause, and the targets they name.
    pub fn exact(shapes: Vec<CallableShape>) -> Self {
        Self {
            targets: FiniteSet::finite(shapes.iter().map(|shape| shape.target)),
            shapes,
            exact: true,
            arities: FiniteSet::any(),
        }
    }

    /// The argument counts the test admits.
    pub fn arities(&self) -> &FiniteSet<usize> {
        &self.arities
    }

    /// Which functions the test admits values minted from. Always answerable,
    /// and what the native emitter reads to apply the cofinite complement.
    pub fn targets(&self) -> &FiniteSet<ClosureTarget> {
        &self.targets
    }

    pub fn is_none(&self) -> bool {
        self.targets.is_none() || self.arities.is_none()
    }

    pub fn is_any(&self) -> bool {
        self.targets.is_any() && self.arities.is_any()
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn is_exact(&self) -> bool {
        self.exact
    }

    /// How this test lists the closures of the construction `shape`, before
    /// the cofinite complement is applied. The emitters read this to pick the
    /// addresses they compare against and the captures they read, and apply
    /// the complement themselves.
    pub fn listing(&self, shape: &CallableShape) -> Listing {
        if !self.exact {
            return if self.targets.values.contains(&shape.target) {
                Listing::Listed
            } else {
                Listing::Unlisted
            };
        }
        let mut alternatives = Vec::new();
        for ours in &self.shapes {
            if shape.inside(ours) {
                return Listing::Listed;
            }
            if shape.overlaps(ours) {
                alternatives.push(shape.unsettled_captures(ours));
            }
        }
        if alternatives.is_empty() {
            Listing::Unlisted
        } else {
            Listing::ByCaptures(alternatives)
        }
    }

    /// Whether this test admits a closure of the construction `shape`.
    /// `capture_matches` asks one captured value of that closure one question;
    /// it is called only when the construction's annotation does not settle
    /// the answer.
    pub fn admits(
        &self,
        shape: &CallableShape,
        mut capture_matches: impl FnMut(usize, &RuntimeTypePredicate) -> bool,
    ) -> bool {
        let listed = match self.listing(shape) {
            Listing::Listed => true,
            Listing::Unlisted => false,
            Listing::ByCaptures(alternatives) => alternatives
                .iter()
                .any(|questions| questions.iter().all(|(index, asked)| capture_matches(*index, asked))),
        };
        listed != self.targets.cofinite
    }

    /// Whether every construction `other` admits, this axis admits too.
    ///
    /// An inexact axis is the target-only reading, which admits every capture
    /// layout of its targets, so it contains anything of them; and nothing
    /// exact contains it.
    fn contains_all(&self, other: &Self) -> bool {
        if !self.targets.contains_all(&other.targets) || !self.arities.contains_all(&other.arities) {
            return false;
        }
        if !self.exact {
            return true;
        }
        if !other.exact {
            return false;
        }
        other
            .shapes
            .iter()
            .all(|theirs| self.shapes.iter().any(|ours| theirs.inside(ours)))
    }

    /// Whether one construction could pass both tests.
    fn overlaps(&self, other: &Self) -> bool {
        if !self.targets.overlaps(&other.targets) || !self.arities.overlaps(&other.arities) {
            return false;
        }
        if !self.exact || !other.exact {
            return true;
        }
        self.shapes
            .iter()
            .any(|left| other.shapes.iter().any(|right| left.overlaps(right)))
    }

    /// Whether one construction could pass both tests through a capture
    /// position NEITHER test can see past. Two shapes that meet only through
    /// captures whose own questions separate are a real separation, and a seat
    /// may skip the surface check for them.
    fn erasing_overlap(&self, other: &Self) -> bool {
        if !self.targets.overlaps(&other.targets) || !self.arities.overlaps(&other.arities) {
            return false;
        }
        if !self.exact || !other.exact {
            return true;
        }
        self.shapes
            .iter()
            .any(|left| other.shapes.iter().any(|right| left.erasing_overlap(right)))
    }
}

impl Default for RuntimeTypePredicate {
    fn default() -> Self {
        Self::none()
    }
}

impl fmt::Display for RuntimeTypePredicate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[cfg(test)]
#[path = "predicate_test.rs"]
mod predicate_test;
