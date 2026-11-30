//! Shared transport descriptor vocabulary.
//!
//! This module owns immutable descriptor interners and root-independent symbols.
//! Position-owned products retain these descriptors in each executable's ABI.
//! Positions may mention semantic body evidence, but descriptor keys must not.

use crate::fast_hash::HashMap;
use std::hash::Hash;
use std::marker::PhantomData;
use std::ops::Range;
use std::rc::Rc;

use super::body::{CallSiteId, ControlEntryId, ValueId};
use super::identity::{ExecutableKey, ExecutableNeed, FunctionId, cmp_activation_entry};
use super::types::{LaneVariant, Ty, Types};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use fz_engine::SemanticOrd;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShapeId(u32);

impl ShapeId {
    pub fn as_u32(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TransportCarrier {
    Absent,
    ValueRef(LaneId),
}

impl TransportCarrier {
    pub const fn is_value_ref(self) -> bool {
        matches!(self, Self::ValueRef(_))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TransportLayout {
    pub structural: ShapeId,
    pub carrier: TransportCarrier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalLane {
    pub structural: ShapeId,
    pub lane: LaneId,
    pub source: PhysicalLaneSource,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhysicalLaneSource {
    Structural,
    Carrier,
}

impl TransportLayout {
    pub const fn structural(structural: ShapeId) -> Self {
        Self {
            structural,
            carrier: TransportCarrier::Absent,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LaneId(u32);

impl LaneId {
    pub fn as_u32(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallableId(u32);

impl CallableId {
    pub fn as_u32(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryId(u32);

impl BoundaryId {
    pub fn as_u32(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(raw: u32) -> Self {
        Self(raw)
    }
}

trait InternedId: Copy {
    fn from_u32(raw: u32) -> Self;
    fn as_usize(self) -> usize;
}

impl InternedId for ShapeId {
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    fn as_usize(self) -> usize {
        self.0 as usize
    }
}

impl InternedId for LaneId {
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    fn as_usize(self) -> usize {
        self.0 as usize
    }
}

impl InternedId for CallableId {
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    fn as_usize(self) -> usize {
        self.0 as usize
    }
}

impl InternedId for BoundaryId {
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    fn as_usize(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ShapeDescr {
    Nothing,
    Lane(LaneId),
    Tuple(Box<[TransportLayout]>),
    /// A union of tagged tuples and bare atoms, laid out as a tuple of its
    /// widest member: field 0 is the tag, field `i` the `i`th field of the
    /// member held, and a filler of the lane's physical kind where that member
    /// is shorter. The variants say which tag has which arity, so a reader
    /// tests the tag before it reads any field past it.
    Union {
        fields: Box<[TransportLayout]>,
        variants: Rc<[LaneVariant]>,
    },
    Callable(CallableId),
    /// A binary that is only taken apart: the binary it is read from and the
    /// bit position its remaining bytes start at. The first lane is a binary
    /// the collector traces; the second is a raw count it never reads.
    Cursor {
        source: LaneId,
        position: LaneId,
    },
}

impl ShapeDescr {
    /// The fields a value of this shape travels in, in order: a tuple's, or a
    /// union's with the tag first. `None` for every other shape.
    pub fn lane_fields(&self) -> Option<&[TransportLayout]> {
        match self {
            Self::Tuple(fields) | Self::Union { fields, .. } => Some(fields),
            Self::Nothing | Self::Lane(_) | Self::Callable(_) | Self::Cursor { .. } => None,
        }
    }

    /// Semantic absence excludes callable and tuple structures, even when
    /// their complete physical representation has zero lanes.
    pub fn is_semantically_absent(&self) -> bool {
        matches!(self, Self::Nothing)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransportValue<Lane> {
    Absent,
    Runtime(Lane),
    Transport { shape: ShapeId, lanes: Vec<Lane> },
}

impl<Lane: Copy> TransportValue<Lane> {
    pub fn runtime_lane(&self) -> Option<Lane> {
        match self {
            Self::Runtime(lane) => Some(*lane),
            Self::Absent | Self::Transport { .. } => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TransportClass {
    Value,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LaneDescr {
    pub ty: Ty,
    pub class: TransportClass,
}

/// An activation named by its function and arrow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ActivationSymbol {
    pub function: FunctionId,
    pub arrow: Ty,
    pub entry: Option<(FunctionId, Ty)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExecutableSymbol {
    pub activation: ActivationSymbol,
    pub need: ExecutableNeed,
}

impl ExecutableSymbol {
    pub fn new(key: &ExecutableKey) -> Self {
        Self {
            activation: ActivationSymbol {
                function: key.activation.function,
                arrow: key.activation.arrow,
                entry: key.activation.entry,
            },
            need: key.need,
        }
    }
}

impl SemanticOrd<Types> for ExecutableSymbol {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        types
            .cmp_function(self.activation.function.into(), other.activation.function.into())
            .then_with(|| types.cmp_activation_ty(self.activation.arrow, other.activation.arrow))
            .then_with(|| cmp_activation_entry(types, self.activation.entry, other.activation.entry))
            .then_with(|| self.need.cmp(&other.need))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
/// Physical callable shape. Construction annotations live on its captures,
/// independently of this shared layout identity.
pub struct CallableDescr {
    pub function: Option<FunctionId>,
    /// The callable's user-visible parameter count — what a rendered fun
    /// reports (`#fn<id/arity>`, Elixir's `#Function<.../arity>`). It is fixed
    /// by the source, unlike the physical capture layouts below, which demand
    /// may elide to nothing. Functionally determined by `function`, so it
    /// never splits an interner pool (fz-gk4).
    pub arity: u16,
    pub capture_layouts: Box<[TransportLayout]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableFacts {
    pub resolutions: Box<[ExecutableSymbol]>,
    pub direct_surfaces: Box<[Box<[ShapeId]>]>,
    pub direct_edges: Box<[CallableDirectEdge]>,
    pub boundary_ids: Box<[BoundaryId]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableConstructionFact {
    pub callable: CallableId,
    pub producer: TransportPosition,
    pub captures: Box<[CallableConstructionCapture]>,
    pub members: Box<[CallableConstructionMember]>,
    pub(crate) selection: Option<Rc<PatternDispatchPlan<Ty>>>,
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq)]
pub struct CallableConstructionOwner {
    pub layout: TransportLayout,
    pub construction: Option<CallableConstructionFact>,
    pub callable_facts: HashMap<CallableId, CallableFacts>,
    pub boundary_facts: HashMap<BoundaryId, BoundaryFacts>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableConstructionCapture {
    pub source: TransportPosition,
    /// Source annotation retained by this construction, not its invocation ABI.
    pub ty: Ty,
    pub layout: TransportLayout,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableConstructionMember {
    pub boundary: BoundaryId,
    pub surface_inputs: Box<[Ty]>,
    pub surface_arg_shapes: Box<[ShapeId]>,
    pub resolution: ExecutableSymbol,
    pub capture_semantic_inputs: Box<[usize]>,
    pub surface_semantic_inputs: Box<[usize]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableDirectEdge {
    pub surface_inputs: Box<[Ty]>,
    pub surface_arg_shapes: Box<[ShapeId]>,
    pub resolution: ExecutableSymbol,
    pub capture_semantic_inputs: Box<[usize]>,
    pub surface_semantic_inputs: Box<[usize]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BoundaryDescr {
    pub callable: CallableId,
    pub surface_arg_layouts: Box<[TransportLayout]>,
    pub published_value_lane: LaneId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryFacts {
    pub publications: Box<[TransportPosition]>,
    pub resolutions: Box<[ExecutableSymbol]>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TransportPosition {
    ExecutableInput {
        executable: ExecutableSymbol,
        semantic_index: usize,
    },
    ExecutableReturn {
        executable: ExecutableSymbol,
    },
    ResumePayload {
        executable: ExecutableSymbol,
        entry: ControlEntryId,
    },
    ReturnPayload {
        executable: ExecutableSymbol,
        callsite: CallSiteId,
    },
    CallArg {
        executable: ExecutableSymbol,
        callsite: CallSiteId,
        semantic_index: usize,
    },
    EntryCapture {
        executable: ExecutableSymbol,
        entry: ControlEntryId,
        capture_index: usize,
    },
    Value {
        executable: ExecutableSymbol,
        value: ValueId,
    },
}

impl TransportPosition {
    /// The executable that owns this position.
    pub fn executable(&self) -> &ExecutableSymbol {
        match self {
            Self::ExecutableInput { executable, .. }
            | Self::ExecutableReturn { executable }
            | Self::ResumePayload { executable, .. }
            | Self::ReturnPayload { executable, .. }
            | Self::CallArg { executable, .. }
            | Self::EntryCapture { executable, .. }
            | Self::Value { executable, .. } => executable,
        }
    }
}

impl SemanticOrd<Types> for TransportPosition {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        transport_position_rank(self)
            .cmp(&transport_position_rank(other))
            .then_with(|| self.executable().semantic_cmp(other.executable(), types))
            .then_with(|| match (self, other) {
                (
                    Self::ExecutableInput {
                        semantic_index: left, ..
                    },
                    Self::ExecutableInput {
                        semantic_index: right, ..
                    },
                ) => left.cmp(right),
                (Self::ResumePayload { entry: left, .. }, Self::ResumePayload { entry: right, .. }) => {
                    left.as_u32().cmp(&right.as_u32())
                }
                (Self::ReturnPayload { callsite: left, .. }, Self::ReturnPayload { callsite: right, .. }) => {
                    left.cmp(right)
                }
                (
                    Self::CallArg {
                        callsite: left_callsite,
                        semantic_index: left_index,
                        ..
                    },
                    Self::CallArg {
                        callsite: right_callsite,
                        semantic_index: right_index,
                        ..
                    },
                ) => left_callsite
                    .cmp(right_callsite)
                    .then_with(|| left_index.cmp(right_index)),
                (
                    Self::EntryCapture {
                        entry: left_entry,
                        capture_index: left_index,
                        ..
                    },
                    Self::EntryCapture {
                        entry: right_entry,
                        capture_index: right_index,
                        ..
                    },
                ) => left_entry
                    .as_u32()
                    .cmp(&right_entry.as_u32())
                    .then_with(|| left_index.cmp(right_index)),
                (Self::Value { value: left, .. }, Self::Value { value: right, .. }) => left.cmp(right),
                _ => std::cmp::Ordering::Equal,
            })
    }
}

fn transport_position_rank(position: &TransportPosition) -> u8 {
    match position {
        TransportPosition::CallArg { .. } => 0,
        TransportPosition::EntryCapture { .. } => 1,
        TransportPosition::ExecutableInput { .. } => 2,
        TransportPosition::ExecutableReturn { .. } => 3,
        TransportPosition::ResumePayload { .. } => 4,
        TransportPosition::ReturnPayload { .. } => 5,
        TransportPosition::Value { .. } => 6,
    }
}

/// A value in the form the door executing it holds: one runtime word, the
/// lanes of a transport shape, or nothing at all.
///
/// `W` is the door's word -- a native SSA variable, or an interpreter value.
/// Both doors hold values the same three ways, so they hold them in this one
/// enum.
///
/// An explicit `Absent` binding records an omitted semantic value. It is not an
/// environment miss: missing lane-free inputs can authorize an exact direct
/// closure target, while `Absent` cannot be called. A `Transport` tuple or
/// callable retains its structure even when `lanes` is empty.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum BoundValue<W> {
    Absent,
    Runtime(W),
    Transport { shape: ShapeId, lanes: Vec<W> },
}

impl<W: Copy> BoundValue<W> {
    /// The single runtime word this value is, if it is one.
    pub(crate) fn runtime_word(&self) -> Option<W> {
        match self {
            Self::Runtime(word) => Some(*word),
            Self::Absent | Self::Transport { .. } => None,
        }
    }
}

#[derive(Debug)]
pub struct TransportStore {
    interners: TransportInterners,
    binary_cursor: ShapeId,
}

impl TransportStore {
    /// A store that already holds the shape of a binary taken apart, so a
    /// reader of a finished store, which cannot intern, still has it.
    pub fn new(types: &mut Types) -> Self {
        let mut interners = TransportInterners::default();
        let binary = types.str_t();
        let binary_cursor = interners.intern_cursor(types, binary);
        Self {
            interners,
            binary_cursor,
        }
    }

    /// The shape of a matched binary rest held as a source and a bit position:
    /// the cursor of the type every binary field reads as.
    pub fn binary_cursor(&self) -> ShapeId {
        self.binary_cursor
    }

    pub fn interners(&self) -> &TransportInterners {
        &self.interners
    }

    pub fn interners_mut(&mut self) -> &mut TransportInterners {
        &mut self.interners
    }
}

#[derive(Debug, Default)]
pub struct TransportInterners {
    shapes: Interner<ShapeDescr, ShapeId>,
    lanes: Interner<LaneDescr, LaneId>,
    callables: Interner<CallableDescr, CallableId>,
    boundaries: Interner<BoundaryDescr, BoundaryId>,
}

impl TransportInterners {
    pub fn intern_shape(&mut self, descr: ShapeDescr) -> ShapeId {
        self.shapes.intern(descr)
    }

    pub fn shape(&self, id: ShapeId) -> &ShapeDescr {
        self.shapes.get(id)
    }

    pub fn shape_contains_callable(&self, shape: ShapeId) -> bool {
        match self.shape(shape) {
            ShapeDescr::Callable(_) => true,
            ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => fields
                .iter()
                .any(|field| self.shape_contains_callable(field.structural)),
            ShapeDescr::Nothing | ShapeDescr::Lane(_) | ShapeDescr::Cursor { .. } => false,
        }
    }

    pub fn shape_width(&self, shape: ShapeId) -> usize {
        match self.shape(shape) {
            ShapeDescr::Nothing => 0,
            ShapeDescr::Lane(_) => 1,
            ShapeDescr::Cursor { .. } => 2,
            ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => {
                fields.iter().copied().map(|field| self.layout_width(field)).sum()
            }
            ShapeDescr::Callable(callable) => self
                .callable(*callable)
                .capture_layouts
                .iter()
                .copied()
                .map(|capture| self.layout_width(capture))
                .sum(),
        }
    }

    pub fn layout_width(&self, layout: TransportLayout) -> usize {
        match layout.carrier {
            TransportCarrier::Absent => self.shape_width(layout.structural),
            TransportCarrier::ValueRef(_) => 1,
        }
    }

    pub fn shape_lane_ids(&self, shape: ShapeId) -> Vec<LaneId> {
        self.shape_physical_lanes(shape)
            .into_iter()
            .map(|physical| physical.lane)
            .collect()
    }

    pub fn layout_lane_ids(&self, layout: TransportLayout) -> Vec<LaneId> {
        self.layout_physical_lanes(layout)
            .into_iter()
            .map(|physical| physical.lane)
            .collect()
    }

    pub fn shape_physical_lanes(&self, shape: ShapeId) -> Vec<PhysicalLane> {
        let mut lanes = Vec::new();
        self.push_shape_physical_lanes(shape, &mut lanes);
        lanes
    }

    pub fn layout_physical_lanes(&self, layout: TransportLayout) -> Vec<PhysicalLane> {
        let mut lanes = Vec::new();
        self.push_layout_physical_lanes(layout, &mut lanes);
        lanes
    }

    fn push_shape_physical_lanes(&self, shape: ShapeId, lanes: &mut Vec<PhysicalLane>) {
        match self.shape(shape) {
            ShapeDescr::Nothing => {}
            ShapeDescr::Lane(lane) => lanes.push(PhysicalLane {
                structural: shape,
                lane: *lane,
                source: PhysicalLaneSource::Structural,
            }),
            ShapeDescr::Cursor { source, position } => {
                for lane in [*source, *position] {
                    lanes.push(PhysicalLane {
                        structural: shape,
                        lane,
                        source: PhysicalLaneSource::Structural,
                    });
                }
            }
            ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => {
                for field in fields.iter().copied() {
                    self.push_layout_physical_lanes(field, lanes);
                }
            }
            ShapeDescr::Callable(callable) => {
                for capture in self.callable(*callable).capture_layouts.iter().copied() {
                    self.push_layout_physical_lanes(capture, lanes);
                }
            }
        }
    }

    fn push_layout_physical_lanes(&self, layout: TransportLayout, lanes: &mut Vec<PhysicalLane>) {
        match layout.carrier {
            TransportCarrier::Absent => self.push_shape_physical_lanes(layout.structural, lanes),
            TransportCarrier::ValueRef(lane) => lanes.push(PhysicalLane {
                structural: layout.structural,
                lane,
                source: PhysicalLaneSource::Carrier,
            }),
        }
    }

    /// The fields a composite shape is a sequence of, or `None` for a shape
    /// that has no fields.
    ///
    /// Tuple fields and callable captures are the same sequence by two names,
    /// so both are read here. Whether a callable's captures may stand in for a
    /// tuple's fields is the caller's question, and `tuple_arity` is where it
    /// is asked.
    pub fn field_layouts(&self, shape: ShapeId) -> Option<&[TransportLayout]> {
        match self.shape(shape) {
            ShapeDescr::Callable(callable) => Some(&self.callable(*callable).capture_layouts),
            other => other.lane_fields(),
        }
    }

    /// The lane span each of those fields occupies, in order.
    ///
    /// Fields are laid out end to end, so a span starts where the previous one
    /// finished. Callers that walk the fields once take the iterator as it
    /// comes; only a caller that reads the table more than once, or that needs
    /// the borrow released, collects it.
    pub fn field_spans(&self, shape: ShapeId) -> Option<impl Iterator<Item = (TransportLayout, Range<usize>)> + '_> {
        let fields = self.field_layouts(shape)?;
        let mut offset = 0_usize;
        Some(fields.iter().copied().map(move |layout| {
            let end = offset
                .checked_add(self.layout_width(layout))
                .expect("transport layout lane span overflow");
            let span = offset..end;
            offset = end;
            (layout, span)
        }))
    }

    /// How many fields a tuple shape has; `None` for every other shape.
    pub fn tuple_arity(&self, shape: ShapeId) -> Option<usize> {
        match self.shape(shape) {
            ShapeDescr::Tuple(fields) => Some(fields.len()),
            ShapeDescr::Nothing
            | ShapeDescr::Lane(_)
            | ShapeDescr::Union { .. }
            | ShapeDescr::Callable(_)
            | ShapeDescr::Cursor { .. } => None,
        }
    }

    /// The members of a union shape, or `None` for every other shape.
    pub fn union_variants(&self, shape: ShapeId) -> Option<Rc<[LaneVariant]>> {
        match self.shape(shape) {
            ShapeDescr::Union { variants, .. } => Some(Rc::clone(variants)),
            ShapeDescr::Nothing
            | ShapeDescr::Lane(_)
            | ShapeDescr::Tuple(_)
            | ShapeDescr::Callable(_)
            | ShapeDescr::Cursor { .. } => None,
        }
    }

    pub fn shape_count(&self) -> usize {
        self.shapes.len()
    }

    pub fn intern_lane(&mut self, descr: LaneDescr) -> LaneId {
        self.lanes.intern(descr)
    }

    /// The one-word lane a value of `ty` travels in.
    pub fn intern_value_lane(&mut self, types: &mut Types, ty: Ty) -> LaneId {
        let ty = types.value_lane_repr(ty);
        self.intern_lane(LaneDescr {
            ty,
            class: TransportClass::Value,
        })
    }

    /// A binary taken apart travels as its source and the bit position its
    /// rest starts at.
    pub fn intern_cursor(&mut self, types: &mut Types, source_ty: Ty) -> ShapeId {
        let source = self.intern_value_lane(types, source_ty);
        let int = types.int();
        let position = self.intern_value_lane(types, int);
        self.intern_shape(ShapeDescr::Cursor { source, position })
    }

    pub fn lane(&self, id: LaneId) -> &LaneDescr {
        self.lanes.get(id)
    }

    pub fn lane_count(&self) -> usize {
        self.lanes.len()
    }

    pub fn intern_callable(&mut self, descr: CallableDescr) -> CallableId {
        self.callables.intern(descr)
    }

    pub fn callable(&self, id: CallableId) -> &CallableDescr {
        self.callables.get(id)
    }

    pub fn callable_count(&self) -> usize {
        self.callables.len()
    }

    pub fn intern_boundary(&mut self, descr: BoundaryDescr) -> BoundaryId {
        self.boundaries.intern(descr)
    }

    pub fn boundary(&self, id: BoundaryId) -> &BoundaryDescr {
        self.boundaries.get(id)
    }

    pub fn boundary_count(&self) -> usize {
        self.boundaries.len()
    }

    pub fn shapes(&self) -> impl Iterator<Item = (ShapeId, &ShapeDescr)> + '_ {
        self.shapes.iter()
    }

    pub fn lanes(&self) -> impl Iterator<Item = (LaneId, &LaneDescr)> + '_ {
        self.lanes.iter()
    }

    pub fn callables(&self) -> impl Iterator<Item = (CallableId, &CallableDescr)> + '_ {
        self.callables.iter()
    }

    pub fn boundaries(&self) -> impl Iterator<Item = (BoundaryId, &BoundaryDescr)> + '_ {
        self.boundaries.iter()
    }
}

#[derive(Debug)]
struct Interner<D, I> {
    arena: Vec<D>,
    index: HashMap<D, I>,
    id: PhantomData<I>,
}

impl<D, I> Default for Interner<D, I> {
    fn default() -> Self {
        Self {
            arena: Vec::new(),
            index: HashMap::default(),
            id: PhantomData,
        }
    }
}

impl<D, I> Interner<D, I>
where
    D: Clone + Eq + Hash,
    I: InternedId + Eq + Hash,
{
    fn intern(&mut self, descr: D) -> I {
        if let Some(id) = self.index.get(&descr) {
            return *id;
        }
        let raw = self.arena.len();
        assert!(u32::try_from(raw).is_ok(), "transport interner exhausted ids");
        let id = I::from_u32(raw as u32);
        self.arena.push(descr.clone());
        self.index.insert(descr, id);
        id
    }

    fn get(&self, id: I) -> &D {
        self.arena
            .get(id.as_usize())
            .unwrap_or_else(|| panic!("unknown transport descriptor id {}", id.as_usize()))
    }

    fn len(&self) -> usize {
        self.arena.len()
    }

    fn iter(&self) -> impl Iterator<Item = (I, &D)> + '_ {
        self.arena
            .iter()
            .enumerate()
            .map(|(index, descr)| (I::from_u32(index as u32), descr))
    }
}
