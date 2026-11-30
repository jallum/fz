//! How a continuation frame holds each of its slots.
//!
//! A frame stores every value as the code holds it: a ref word whole, a
//! value's word and kind as a pair, a raw scalar bare. No kind byte names what
//! a slot holds, so the code that builds a frame and the code that resumes in
//! it agree on one [`FrameShape`], and the frame's header records its counts for
//! the collector:
//!
//! ```text
//! [header, code] [ref words...] [word, kind, word, kind, ...] [raw words...]
//! ```
//!
//! A shape lists the frame's slots in the order the code names them (slot 0 is
//! the continuation a resume returns to, then the captures); the words are laid
//! out by class, each class keeping that order.

use super::*;
use crate::compiler2::artifact::BodyFrame;
use crate::fz_ir::FrameLane;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, types};
use cranelift_module::Module;
use fz_runtime::any_value::{AnyValueRef, CLOSURE_CAPTURES_OFFSET, ContinuationShape, NIL_ATOM_ID, ValueKind};

/// How a slot holds its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Held {
    /// A whole ref word, which the collector forwards as a root.
    Ref,
    /// The value's word, then its kind as a full word.
    Pair,
    /// A scalar the collector never reads.
    Raw,
}

impl Held {
    pub(crate) fn of_repr(repr: ArgRepr) -> Self {
        match repr {
            ArgRepr::ValueRef => Held::Ref,
            ArgRepr::RawInt | ArgRepr::RawF64 | ArgRepr::RawAtom => Held::Raw,
            // A destination names a cell the collector moves, so it is held with its kind.
            ArgRepr::Stored | ArgRepr::Destination => Held::Pair,
            ArgRepr::Condition => unreachable!("a condition is never held in a frame"),
        }
    }

    pub(crate) fn of_lane(lane: FrameLane) -> Self {
        Self::of_repr(lane_repr(lane))
    }
}

pub(crate) fn lane_repr(lane: FrameLane) -> ArgRepr {
    match lane {
        FrameLane::Ref => ArgRepr::ValueRef,
        FrameLane::Int => ArgRepr::RawInt,
        FrameLane::Float => ArgRepr::RawF64,
        FrameLane::Atom => ArgRepr::RawAtom,
        FrameLane::Stored => ArgRepr::Stored,
        FrameLane::Destination => ArgRepr::Destination,
    }
}

impl ClosureCapture {
    fn held(self) -> Held {
        match self {
            ClosureCapture::RefWord(_) => Held::Ref,
            ClosureCapture::Stored { .. } | ClosureCapture::Destination(_) => Held::Pair,
            ClosureCapture::RawInt(_) | ClosureCapture::RawF64(_) | ClosureCapture::RawAtom(_) => Held::Raw,
        }
    }
}

/// The slots of one continuation frame and where each lies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FrameShape {
    held: Vec<Held>,
    /// The word each slot starts at, counted from the first capture word.
    word_of: Vec<usize>,
    counts: ContinuationShape,
}

impl FrameShape {
    /// The counts a frame of these slots gives its closure header.
    pub(crate) fn counts_of(held: &[Held]) -> ContinuationShape {
        let refs = held.iter().filter(|h| **h == Held::Ref).count();
        let pairs = held.iter().filter(|h| **h == Held::Pair).count();
        let raws = held.len() - refs - pairs;
        ContinuationShape {
            words: refs + 2 * pairs + raws,
            refs,
            pairs,
        }
    }

    /// The counts of a body frame whose slot 0 is a ref and whose other slots
    /// take `lanes`.
    pub(crate) fn counts_of_lanes(lanes: &[FrameLane]) -> ContinuationShape {
        Self::counts_of(&Self::held_of_lanes(lanes))
    }

    fn held_of_lanes(lanes: &[FrameLane]) -> Vec<Held> {
        std::iter::once(Held::Ref)
            .chain(lanes.iter().copied().map(Held::of_lane))
            .collect()
    }

    pub(crate) fn new(held: Vec<Held>) -> Self {
        let counts = Self::counts_of(&held);
        let (refs, pairs) = (counts.refs, counts.pairs);
        let (mut next_ref, mut next_pair, mut next_raw) = (0, refs, refs + 2 * pairs);
        let word_of = held
            .iter()
            .map(|held| {
                let (cursor, width) = match held {
                    Held::Ref => (&mut next_ref, 1),
                    Held::Pair => (&mut next_pair, 2),
                    Held::Raw => (&mut next_raw, 1),
                };
                let word = *cursor;
                *cursor += width;
                word
            })
            .collect();
        assert!(
            counts.fits(),
            "a frame of {counts:?} exceeds what a closure header counts"
        );
        Self { held, word_of, counts }
    }

    /// The shape of a frame whose slot 0 is the outer continuation and whose
    /// other slots are held as `reprs` say.
    pub(crate) fn resume(reprs: impl IntoIterator<Item = ArgRepr>) -> Self {
        Self::new(
            std::iter::once(Held::Ref)
                .chain(reprs.into_iter().map(Held::of_repr))
                .collect(),
        )
    }

    /// The shape of a mid-flight yield frame: one slot per argument, held as
    /// the argument is.
    pub(crate) fn of_mid_flight(args: &[MidFlightArgShape]) -> Self {
        Self::new(args.iter().map(|arg| Held::of_repr(arg.held_repr())).collect())
    }

    /// The shape of the frame a body runs in: slot 0 and the lanes placed after it.
    pub(crate) fn of_body_frame(frame: &BodyFrame) -> Self {
        Self::new(Self::held_of_lanes(&frame.lanes))
    }

    pub(crate) fn counts(&self) -> ContinuationShape {
        self.counts
    }

    pub(crate) fn size(&self) -> usize {
        self.counts.size()
    }

    pub(crate) fn header_word(&self) -> u64 {
        self.counts.header_word(0)
    }

    pub(crate) fn slots(&self) -> usize {
        self.held.len()
    }

    pub(crate) fn held(&self, slot: usize) -> Held {
        self.held[slot]
    }

    pub(super) fn offset(&self, slot: usize) -> i32 {
        CLOSURE_CAPTURES_OFFSET + (self.word_of[slot] * 8) as i32
    }
}

impl<M: Module> CodegenFn<'_, '_, M> {
    /// Store `capture` into `slot` of the frame at `address`: one store for a
    /// ref or raw word, two for a pair. The capture is held as the slot holds it.
    pub(super) fn store_slot(&mut self, shape: &FrameShape, address: ir::Value, slot: usize, capture: ClosureCapture) {
        assert_eq!(
            capture.held(),
            shape.held(slot),
            "slot {slot} is held as {:?}, but the code stores it as {:?}",
            shape.held(slot),
            capture.held()
        );
        let flags = MemFlagsData::trusted();
        let offset = shape.offset(slot);
        match capture {
            ClosureCapture::RefWord(word) | ClosureCapture::RawInt(word) | ClosureCapture::RawAtom(word) => {
                self.b.ins().store(flags, word, address, offset);
            }
            ClosureCapture::Destination(word) => {
                let kind = self.b.ins().iconst(types::I64, i64::from(ValueKind::DESTINATION.tag()));
                self.b.ins().store(flags, word, address, offset);
                self.b.ins().store(flags, kind, address, offset + 8);
            }
            ClosureCapture::RawF64(float) => {
                self.b.ins().store(flags, float, address, offset);
            }
            ClosureCapture::Stored { word, kind } => {
                self.b.ins().store(flags, word, address, offset);
                self.b.ins().store(flags, kind, address, offset + 8);
            }
        }
    }

    /// Store nil into `slot`, in the form the slot holds a value: a frame's
    /// slots start nil, so a collection finds a value in every one.
    pub(super) fn store_nil_slot(&mut self, shape: &FrameShape, address: ir::Value, slot: usize) {
        let flags = MemFlagsData::trusted();
        let offset = shape.offset(slot);
        match shape.held(slot) {
            Held::Ref => {
                let nil = self
                    .b
                    .ins()
                    .iconst(types::I64, AnyValueRef::atom(NIL_ATOM_ID).raw_word() as i64);
                self.b.ins().store(flags, nil, address, offset);
            }
            Held::Pair => {
                let nil = self.b.ins().iconst(types::I64, i64::from(NIL_ATOM_ID));
                let kind = self.b.ins().iconst(types::I64, i64::from(ValueKind::ATOM.tag()));
                self.b.ins().store(flags, nil, address, offset);
                self.b.ins().store(flags, kind, address, offset + 8);
            }
            Held::Raw => {
                let nil = self.b.ins().iconst(types::I64, i64::from(NIL_ATOM_ID));
                self.b.ins().store(flags, nil, address, offset);
            }
        }
    }

    /// Read `slot` of the frame at `address` as a value of `repr`: one load for
    /// a ref or raw word, two for a pair. A pair read as another repr is
    /// converted, as a value the runtime stored is.
    pub(super) fn load_slot(
        &mut self,
        shape: &FrameShape,
        address: ir::Value,
        slot: usize,
        repr: ArgRepr,
    ) -> CodegenValue {
        let flags = MemFlagsData::trusted();
        let offset = shape.offset(slot);
        match (shape.held(slot), repr) {
            (Held::Ref, ArgRepr::ValueRef) => {
                CodegenValue::any_ref(self.b.ins().load(types::I64, flags, address, offset))
            }
            (Held::Pair, ArgRepr::Destination) => {
                let word = self.b.ins().load(types::I64, flags, address, offset);
                CodegenValue::from_abi_values(&[word], repr)
            }
            (Held::Pair, _) => self.load_pair(address, offset, repr),
            (Held::Raw, ArgRepr::RawF64) => CodegenValue::RawF64(self.b.ins().load(types::F64, flags, address, offset)),
            (Held::Raw, ArgRepr::RawInt | ArgRepr::RawAtom) => {
                let word = self.b.ins().load(types::I64, flags, address, offset);
                CodegenValue::from_abi_values(&[word], repr)
            }
            (held, repr) => panic!("slot {slot} is held as {held:?} and cannot be read as {repr:?}"),
        }
    }

    /// Read the stored pair at `offset` from `address` as a value of `repr`.
    pub(super) fn load_pair(&mut self, address: ir::Value, offset: i32, repr: ArgRepr) -> CodegenValue {
        let flags = MemFlagsData::trusted();
        let word = self.b.ins().load(types::I64, flags, address, offset);
        let kind = self.b.ins().load(types::I64, flags, address, offset + 8);
        let stored = CodegenValue::Stored { word, kind };
        match repr {
            ArgRepr::Stored => stored,
            ArgRepr::ValueRef => CodegenValue::any_ref(self.value_as_any_ref(stored)),
            raw => {
                let value = self.coerce_binding_to(stored, raw);
                CodegenValue::from_abi_values(&[value], raw)
            }
        }
    }
}
