//! Compiler2's function-local lowered body vocabulary.
//!
//! A lowered body keeps clause shape, stable local value ids, callsite ids,
//! pattern/destructure steps, and compiler-generated lambda definitions, but
//! it stops above old-world CPS IR and planner concerns.

use crate::compiler2::ValueMap;
use crate::fast_hash::{HashMap, HashSet};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ast::{BinOp, BitSizeKnowledge, BitType, Endian, TypeExprBody, UnOp};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
use crate::ground_value::GroundValue;
use crate::literal_term::LiteralTerm;
use crate::source::Span;

use super::identity::{FieldRecipe, FunctionId, ModuleId};
use super::types::Ty;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(test), derive(PartialOrd, Ord))]
pub struct ValueId(u32);

#[cfg(test)]
thread_local! {
    static VALUE_ID_COMPARISONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn value_id_comparisons() -> u64 {
    VALUE_ID_COMPARISONS.get()
}

#[cfg(test)]
impl PartialOrd for ValueId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
impl Ord for ValueId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        VALUE_ID_COMPARISONS.set(value_id_comparisons() + 1);
        self.0.cmp(&other.0)
    }
}

/// Hashing a value id is the cost the dense per-body tables avoid, so tests
/// count it.
impl std::hash::Hash for ValueId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        #[cfg(test)]
        value_id_hashes::record();
        self.0.hash(state);
    }
}

#[cfg(test)]
pub(crate) mod value_id_hashes {
    use std::cell::Cell;

    thread_local! {
        static COUNT: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record() {
        COUNT.with(|count| count.set(count.get() + 1));
    }

    /// How many value ids this thread has hashed so far.
    pub(crate) fn so_far() -> u64 {
        COUNT.with(Cell::get)
    }
}

impl ValueId {
    pub fn from_u32(value: u32) -> Self {
        Self(value)
    }

    pub fn as_u32(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd, Ord, Eq, Hash)]
pub struct CallSiteId {
    raw: u32,
    span: Span,
}

impl CallSiteId {
    pub fn new(raw: u32, span: Span) -> Self {
        Self { raw, span }
    }

    pub fn from_u32(value: u32) -> Self {
        Self::new(value, Span::DUMMY)
    }

    pub fn as_u32(self) -> u32 {
        self.raw
    }

    pub fn span(self) -> Span {
        self.span
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ControlEntryId(u32);

impl ControlEntryId {
    pub fn from_u32(value: u32) -> Self {
        Self(value)
    }

    pub fn as_u32(self) -> u32 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CallArg {
    pub value: ValueId,
    pub span: Span,
    pub ascription: Option<TypeExprBody>,
    pub ownership: crate::fz_ir::OwnershipMode,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredExtern {
    pub abi: ExternAbi,
    pub symbol: String,
    pub params: Vec<ExternTy>,
    pub variadic: bool,
    pub ret: ExternReturn,
    /// The atom of the exception module an `fz` extern raises from the
    /// runtime, which words the message itself. A `C` extern's failure is in
    /// `ret` instead.
    pub raises: Option<String>,
    /// The one property of its argument the extern reads, when it declares
    /// `projects:`.
    pub projects: Option<crate::dispatch_matrix::ProjectedProperty>,
    /// Whether what the extern is given comes back at most in its result. When
    /// not, it may reach a caller the compiler cannot see.
    pub borrows: bool,
}

/// The size a construction field writes. Only a pattern sizes a field by the
/// binary a pinned name holds, so a construction has no such size.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweredBitSize {
    Literal(u32),
    Value(ValueId),
}

impl LoweredBitSize {
    /// The value this size reads, when it reads one.
    pub fn read_value(&self) -> Option<ValueId> {
        match self {
            LoweredBitSize::Literal(_) => None,
            LoweredBitSize::Value(value) => Some(*value),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBitFieldSpec {
    pub ty: BitType,
    pub size: Option<LoweredBitSize>,
    pub endian: Endian,
    pub signed: bool,
    pub unit: Option<u32>,
}

impl LoweredBitFieldSpec {
    /// The bits a construction segment adds beyond the whole bytes it adds
    /// (`crate::ast::bit_remainder`). `source_is_binary` says whether the value
    /// written into an unsized `bits` segment is a binary.
    pub fn bit_remainder(&self, source_is_binary: bool) -> Option<u64> {
        let size = match &self.size {
            None => BitSizeKnowledge::Absent,
            Some(LoweredBitSize::Literal(size)) => BitSizeKnowledge::Literal(*size),
            Some(LoweredBitSize::Value(_)) => BitSizeKnowledge::Runtime,
        };
        crate::ast::bit_remainder(self.ty, size, self.unit, source_is_binary)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBitField {
    pub value: ValueId,
    pub spec: LoweredBitFieldSpec,
    /// The bytes of the field when its source is a binary literal, so every
    /// reader of the construction knows them without finding where `value`
    /// was bound.
    pub literal: Option<Vec<u8>>,
}

pub(crate) fn step_defined_values(step: &LoweredStep) -> impl Iterator<Item = ValueId> {
    let values = match step {
        LoweredStep::Const { value, .. }
        | LoweredStep::Tuple { value, .. }
        | LoweredStep::List { value, .. }
        | LoweredStep::Map { value, .. }
        | LoweredStep::Struct { value, .. }
        | LoweredStep::Bitstring { value, .. }
        | LoweredStep::FunctionRef { value, .. }
        | LoweredStep::Lambda { value, .. }
        | LoweredStep::BinaryOp { value, .. }
        | LoweredStep::UnaryOp { value, .. }
        | LoweredStep::MapIndex { value, .. }
        | LoweredStep::FieldAccess { value, .. } => [Some(*value), None, None],
        LoweredStep::MapUpdate { value, ok, .. } => [Some(*value), Some(*ok), None],
        LoweredStep::Open { value, dest, .. } => [Some(*value), Some(*dest), None],
        LoweredStep::PopHandler | LoweredStep::Fill { .. } => [None; 3],
    };
    values.into_iter().flatten()
}

pub(crate) fn step_used_values(step: &LoweredStep, mut used: impl FnMut(ValueId)) {
    match step {
        LoweredStep::Const { .. } | LoweredStep::FunctionRef { .. } | LoweredStep::PopHandler => {}
        LoweredStep::Tuple { items, .. } => items.iter().for_each(|item| used(item.value)),
        LoweredStep::List { items, tail, .. } => {
            items.iter().copied().for_each(&mut used);
            if let Some(tail) = tail {
                used(*tail);
            }
        }
        LoweredStep::Map { entries, .. } => {
            for (key, value) in entries {
                used(key.value);
                used(*value);
            }
        }
        LoweredStep::MapUpdate { base, entries, .. } => {
            used(*base);
            for (key, value) in entries {
                used(key.value);
                used(*value);
            }
        }
        LoweredStep::Struct { fields, .. } => fields.iter().for_each(|(_, value)| used(*value)),
        LoweredStep::Bitstring { fields, .. } => {
            for field in fields {
                used(field.value);
                field
                    .spec
                    .size
                    .as_ref()
                    .and_then(LoweredBitSize::read_value)
                    .into_iter()
                    .for_each(&mut used);
            }
        }
        LoweredStep::Lambda { captures, .. } => captures.iter().copied().for_each(used),
        LoweredStep::BinaryOp { left, right, .. } => {
            used(*left);
            used(*right);
        }
        LoweredStep::UnaryOp { input, .. } => {
            used(*input);
        }
        LoweredStep::MapIndex { base, key, .. } => {
            used(*base);
            used(key.value);
        }
        LoweredStep::FieldAccess { base, .. } => {
            used(*base);
        }
        LoweredStep::Open { constructor, .. } => constructor.operands().into_iter().for_each(used),
        LoweredStep::Fill { dest, value, .. } => {
            used(*dest);
            used(*value);
        }
    }
}

pub(crate) fn tail_used_values(tail: &LoweredTail, out: &mut Vec<ValueId>) {
    match tail {
        LoweredTail::Value { value, .. } => {
            out.push(*value);
        }
        LoweredTail::DirectCall { callee, args, .. } => {
            out.extend(callee.module_value());
            for arg in args {
                out.push(arg.value);
            }
        }
        LoweredTail::ClosureCall { callee, args, .. } => {
            out.push(*callee);
            for arg in args {
                out.push(arg.value);
            }
        }
        LoweredTail::If { cond, .. } => {
            out.push(*cond);
        }
        LoweredTail::Dispatch { inputs, bindings, .. } => {
            out.extend(inputs.iter().copied());
            out.extend(bindings.pinned.iter().copied());
            out.extend(bindings.prepared.iter().copied());
        }
        LoweredTail::Receive(receive) => {
            let bindings = &receive.bindings;
            let after = &receive.after;
            out.extend(bindings.pinned.iter().copied());
            out.extend(bindings.prepared.iter().copied());
            if let Some(after) = after {
                out.push(after.timeout);
            }
        }
        LoweredTail::Try { .. } | LoweredTail::Unreachable => {}
    }
}

/// Where one step sits in a lowered body: the control entry holding it and its
/// position in that entry's steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StepSite {
    entry: ControlEntryId,
    index: u32,
}

/// What one run of steps defines, uses and retains.
///
/// `used` and `retained` carry the position of the step that asks for the
/// value, so a query can start at any step; a tail's uses sit at the step
/// count, past every step, which is where a reader starting mid-run still
/// meets them.
#[derive(Debug, Clone, Default)]
struct StepUses {
    defined: Vec<(u32, ValueId)>,
    used: Vec<(u32, ValueId)>,
    retained: Vec<(u32, ValueId)>,
}

impl StepUses {
    fn of(steps: &[LoweredStep], tail: Option<&LoweredTail>) -> Self {
        let mut table = Self::default();
        let mut operands = Vec::new();
        for (index, step) in steps.iter().enumerate() {
            table
                .defined
                .extend(step_defined_values(step).map(|value| (index as u32, value)));
            step_used_values(step, |value| table.used.push((index as u32, value)));
            if let LoweredStep::List {
                retention: Some(retention),
                ..
            } = step
            {
                table.retained.push((index as u32, retention.source));
            }
        }
        if let Some(tail) = tail {
            operands.clear();
            tail_used_values(tail, &mut operands);
            table
                .used
                .extend(operands.iter().map(|value| (steps.len() as u32, *value)));
        }
        table
    }

    fn used_from(&self, first_step: u32) -> impl Iterator<Item = ValueId> + '_ {
        positions_from(&self.used, first_step)
    }

    fn retained_from(&self, first_step: u32) -> impl Iterator<Item = ValueId> + '_ {
        positions_from(&self.retained, first_step)
    }
}

fn positions_from(positions: &[(u32, ValueId)], first_step: u32) -> impl Iterator<Item = ValueId> + '_ {
    let start = positions.partition_point(|(step, _)| *step < first_step);
    positions[start..].iter().map(|(_, value)| *value)
}

/// A body's definition and use tables, recorded as its steps join the
/// body.
///
/// Ownership construction asks the same two questions over and over -- where
/// is this value defined, and does any later step use it -- and answering
/// either by searching the body makes the passes cubic in the constructions
/// they analyse. The tables answer both in constant or output-proportional
/// time.
///
/// `LoweredBody::clauses` is the only way to build a clause body, so no body
/// exists without tables that agree with its steps, and nothing downstream
/// rebuilds them. Later edits to a step change its ownership modes or its list
/// retention, never which values it defines or names as operands; retention is
/// the one edit that adds a use, and `LoweredBody::retain_list_source` writes
/// the step and the table together.
///
/// The tables are a function of the clauses and entries alone, which is why
/// two bodies with equal steps are equal bodies -- comparing tables would only
/// re-ask a question the steps have already answered.
#[derive(Debug, Clone)]
pub struct BodyTables {
    definitions: ValueMap<StepSite>,
    entries: Vec<StepUses>,
    callsite_entries: Vec<Option<ControlEntryId>>,
    ways_in: Vec<WaysIn>,
}

/// The ways control reaches one entry: the tails that deliver a value to it
/// (the continuation of a call, or of a value tail) and the branch edges that
/// enter it (an `if` arm, a dispatch outcome or miss, a receive outcome or
/// `after`, a `try` body or handler).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct WaysIn {
    pub(crate) deliveries: u32,
    pub(crate) branches: u32,
}

impl WaysIn {
    pub(crate) fn total(self) -> u32 {
        self.deliveries + self.branches
    }
}

impl PartialEq for BodyTables {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl BodyTables {
    fn of(entries: &[LoweredEntry], value_count: usize) -> Self {
        let entry_uses = entries
            .iter()
            .map(|entry| StepUses::of(&entry.steps, Some(&entry.tail)))
            .collect::<Vec<_>>();
        let mut definitions = ValueMap::for_values(value_count);
        for (entry, table) in entry_uses.iter().enumerate() {
            for (index, value) in &table.defined {
                definitions.entry(*value).or_insert(StepSite {
                    entry: ControlEntryId::from_u32(entry as u32),
                    index: *index,
                });
            }
        }
        Self {
            definitions,
            entries: entry_uses,
            callsite_entries: callsite_entries(entries),
            ways_in: count_ways_in(entries),
        }
    }

    /// How control reaches `entry`.
    pub(crate) fn ways_in(&self, entry: ControlEntryId) -> WaysIn {
        self.ways_in[entry.as_u32() as usize]
    }

    /// The values this entry's steps at or after `first_step`, and its tail,
    /// name as operands. Duplicates ride along; a caller that pays per value
    /// dedups.
    pub(crate) fn entry_uses_from(&self, entry: ControlEntryId, first_step: u32) -> impl Iterator<Item = ValueId> + '_ {
        self.entries[entry.as_u32() as usize].used_from(first_step)
    }

    /// The entry and step that define `value`, when an entry step does.
    pub(crate) fn entry_definition_site(&self, value: ValueId) -> Option<(ControlEntryId, u32)> {
        let site = self.definitions.get(&value)?;
        Some((site.entry, site.index))
    }

    /// Every `(step, value)` operand position of this entry, tail included.
    pub(crate) fn entry_use_sites(&self, entry: ControlEntryId) -> &[(u32, ValueId)] {
        &self.entries[entry.as_u32() as usize].used
    }

    /// The sources whose ownership this entry's list steps at or after
    /// `first_step` retain.
    pub(crate) fn entry_retentions_from(
        &self,
        entry: ControlEntryId,
        first_step: u32,
    ) -> impl Iterator<Item = ValueId> + '_ {
        self.entries[entry.as_u32() as usize].retained_from(first_step)
    }

    pub(crate) fn entry_defines(&self, entry: ControlEntryId) -> impl Iterator<Item = ValueId> + '_ {
        self.entries[entry.as_u32() as usize]
            .defined
            .iter()
            .map(|(_, value)| *value)
    }
}

/// How control reaches each entry, counted over every tail of the body.
pub(crate) fn count_ways_in(entries: &[LoweredEntry]) -> Vec<WaysIn> {
    let mut table = vec![WaysIn::default(); entries.len()];
    for entry in entries {
        if let LoweredTail::Value { dest, .. }
        | LoweredTail::DirectCall { dest, .. }
        | LoweredTail::ClosureCall { dest, .. } = &entry.tail
            && let ControlDestination::Deliver(target) = dest
        {
            table[target.as_u32() as usize].deliveries += 1;
        }
        let mut index = 0;
        while let Some(target) = entry.tail.branch(index) {
            table[target.as_u32() as usize].branches += 1;
            index += 1;
        }
    }
    table
}

/// The entry whose `DirectCall` or `ClosureCall` tail makes each call, indexed
/// by call-site number.
///
/// No call site is named by two entries: lowering mints each call site once.
/// It numbers a function's call sites densely, and a call proved unreachable
/// leaves a hole, so the index is as long as the largest number left and a hole
/// answers `None`.
fn callsite_entries(entries: &[LoweredEntry]) -> Vec<Option<ControlEntryId>> {
    let mut table = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if let LoweredTail::DirectCall { callsite, .. } | LoweredTail::ClosureCall { callsite, .. } = &entry.tail {
            let slot = callsite.as_u32() as usize;
            if table.len() <= slot {
                table.resize(slot + 1, None);
            }
            assert!(table[slot].is_none(), "call site {slot} is named by two entries");
            table[slot] = Some(ControlEntryId::from_u32(index as u32));
        }
    }
    table
}

/// The plan of a function's entry, shared with the `EntryDispatch` fact it is
/// read from.
#[derive(Debug, Clone, PartialEq)]
pub struct EntryPlan(Rc<PatternDispatchPlan<Ty>>);

impl EntryPlan {
    pub(crate) fn plan(&self) -> &PatternDispatchPlan<Ty> {
        &self.0
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum LoweredBody {
    Clauses {
        clauses: Vec<LoweredClause>,
        entries: Vec<LoweredEntry>,
        generated: Vec<FunctionId>,
        tables: BodyTables,
        handlers: Vec<LocalHandler>,
        /// One past the largest value id the function's lowering allocated.
        value_count: usize,
        /// The function's entry plan: the decision that hands each clause the
        /// values its pattern binds. A body with no clause has none.
        entry_plan: Option<EntryPlan>,
    },
}

impl LoweredBody {
    /// Adopt the plan each `case` an activation reached is left with by that
    /// activation's types. A `case` it never reached keeps its plan.
    pub(crate) fn adopt_trimmed_plans(&mut self, plans: &BTreeMap<ControlEntryId, Rc<PatternDispatchPlan<Ty>>>) {
        let Self::Clauses { entries, .. } = self;
        for (entry, plan) in plans {
            let LoweredTail::Dispatch { dispatch, .. } = &mut entries[entry.as_u32() as usize].tail else {
                unreachable!("a trimmed case plan belongs to a dispatch entry");
            };
            dispatch.adopt_trimmed(plan.clone());
        }
    }

    /// Keep the entry so a shared dispatch can still name it. Only the call
    /// itself is unreachable; already-lowered work before it stays in place.
    pub(crate) fn adopt_unreachable_call_tails(&mut self, tails: &[ControlEntryId]) {
        if tails.is_empty() {
            return;
        }
        let Self::Clauses {
            entries,
            tables,
            value_count,
            ..
        } = self;
        for &entry_id in tails {
            let entry = &mut entries[entry_id.as_u32() as usize];
            assert!(
                matches!(
                    entry.tail,
                    LoweredTail::DirectCall {
                        dest: ControlDestination::Return,
                        ..
                    }
                ),
                "an unreachable-call proof names a direct tail call"
            );
            entry.tail = LoweredTail::Unreachable;
        }
        *tables = BodyTables::of(entries, *value_count);
    }

    /// The one way to build a clause body: the tables are recorded here, from
    /// the steps themselves, so they cannot disagree with what they index.
    /// `value_count` is how many values the body mints; its ids are below it.
    pub(crate) fn clauses(
        clauses: Vec<LoweredClause>,
        entries: Vec<LoweredEntry>,
        generated: Vec<FunctionId>,
        value_count: usize,
    ) -> Self {
        let tables = BodyTables::of(&entries, value_count);
        Self::Clauses {
            clauses,
            entries,
            generated,
            tables,
            handlers: Vec::new(),
            value_count,
            entry_plan: None,
        }
    }

    /// The body of a function whose clauses the plan selects among and feeds.
    pub(crate) fn with_entry_plan(mut self, plan: Rc<PatternDispatchPlan<Ty>>) -> Self {
        let Self::Clauses { entry_plan, .. } = &mut self;
        *entry_plan = Some(EntryPlan(plan));
        self
    }

    /// How control reaches `entry`: its deliveries and its branch edges.
    pub(crate) fn ways_in(&self, entry: ControlEntryId) -> WaysIn {
        let Self::Clauses { tables, .. } = self;
        tables.ways_in(entry)
    }

    /// The tail of the entry that makes the call at `callsite`.
    pub(crate) fn callsite_tail(&self, callsite: CallSiteId) -> Option<&LoweredTail> {
        let Self::Clauses { entries, tables, .. } = self;
        let entry = (*tables.callsite_entries.get(callsite.as_u32() as usize)?)?;
        Some(&entries[entry.as_u32() as usize].tail)
    }

    /// How the call at `callsite` maps its args onto the callee's inputs.
    pub(crate) fn call_input_mode(&self, callsite: CallSiteId) -> Option<CallInputMode> {
        match self.callsite_tail(callsite)? {
            LoweredTail::DirectCall { .. } => Some(CallInputMode::Direct),
            LoweredTail::ClosureCall { .. } => Some(CallInputMode::Closure),
            _ => None,
        }
    }

    /// The positional args of the call at `callsite`, or `None` when no entry
    /// of this body makes that call.
    pub(crate) fn call_args(&self, callsite: CallSiteId) -> Option<&[CallArg]> {
        match self.callsite_tail(callsite)? {
            LoweredTail::DirectCall { args, .. } | LoweredTail::ClosureCall { args, .. } => Some(args),
            _ => None,
        }
    }

    /// The value the call at `callsite` binds its result to, or `None` when no
    /// entry of this body makes that call.
    pub(crate) fn call_result(&self, callsite: CallSiteId) -> Option<ValueId> {
        match self.callsite_tail(callsite)? {
            LoweredTail::DirectCall { value, .. } | LoweredTail::ClosureCall { value, .. } => Some(*value),
            _ => None,
        }
    }

    /// Literal operands keep their own type across recursive iterations. Captures
    /// precede a closure call's arguments and have no operand at this site.
    pub(super) fn literal_call_inputs(
        &self,
        site: CallSiteId,
        callee: FunctionId,
        arity: usize,
    ) -> smallvec::SmallVec<[usize; 2]> {
        let (mode, args) = match self.callsite_tail(site) {
            Some(LoweredTail::DirectCall {
                callee: target, args, ..
            }) if target.function() == Some(callee) => (CallInputMode::Direct, args),
            Some(LoweredTail::ClosureCall { args, .. }) => (CallInputMode::Closure, args),
            _ => return smallvec::SmallVec::new(),
        };
        args.iter()
            .enumerate()
            .filter_map(|(index, arg)| {
                matches!(self.value_definition(arg.value), Some(LoweredStep::Const { .. }))
                    .then(|| mode.semantic_index(arity, args.len(), index))
                    .flatten()
            })
            .collect()
    }

    /// The module value the call at `callsite` reads to choose its target,
    /// when it is a call on a module value.
    pub(crate) fn call_module_value(&self, callsite: CallSiteId) -> Option<ValueId> {
        match self.callsite_tail(callsite)? {
            LoweredTail::DirectCall { callee, .. } => callee.module_value(),
            _ => None,
        }
    }

    /// Every call in the body with its positional args.
    pub(crate) fn calls(&self) -> impl Iterator<Item = (CallSiteId, &[CallArg])> {
        let Self::Clauses { entries, .. } = self;
        entries.iter().filter_map(|entry| match &entry.tail {
            LoweredTail::DirectCall { callsite, args, .. } | LoweredTail::ClosureCall { callsite, args, .. } => {
                Some((*callsite, args.as_slice()))
            }
            _ => None,
        })
    }

    /// The body after its steps, tails or parameters were edited: the tables
    /// are read from the steps again and `value_count` counts the values the
    /// edit minted.
    pub(crate) fn edited(mut self, value_count: usize) -> Self {
        let Self::Clauses {
            entries,
            tables,
            value_count: count,
            ..
        } = &mut self;
        *tables = BodyTables::of(entries, value_count);
        *count = value_count;
        self
    }

    pub(crate) fn value_count(&self) -> usize {
        let Self::Clauses { value_count, .. } = self;
        *value_count
    }

    /// The step that defines `value`, or `None` when the value arrives as a
    /// clause parameter, an entry parameter or a dispatch outcome argument.
    pub(crate) fn value_definition(&self, value: ValueId) -> Option<&LoweredStep> {
        let Self::Clauses { entries, tables, .. } = self;
        let site = tables.definitions.get(&value)?;
        Some(&entries[site.entry.as_u32() as usize].steps[site.index as usize])
    }

    /// Record that a list step rebuilds `source`, taking a share of its
    /// ownership. The step and the use table move together because the
    /// retention is a use of `source` that the step did not carry when it
    /// joined the body.
    pub(crate) fn retain_list_source(
        &mut self,
        entry: ControlEntryId,
        step: usize,
        source: ValueId,
        permission: crate::fz_ir::RewritePermission,
    ) {
        let Self::Clauses { entries, tables, .. } = self;
        let LoweredStep::List { retention, .. } = &mut entries[entry.as_u32() as usize].steps[step] else {
            panic!("a retention belongs to a list construction")
        };
        *retention = Some(crate::fz_ir::ListRetention { source, permission });
        let retained = &mut tables.entries[entry.as_u32() as usize].retained;
        let position = retained.partition_point(|(recorded, _)| *recorded < step as u32);
        retained.insert(position, (step as u32, source));
    }

    /// Narrow or widen what a construction may do with the source it
    /// rebuilds: a list step's recorded retention, or an update's base. The
    /// source is unchanged, so the tables stand.
    pub(crate) fn set_rewrite_permission(
        &mut self,
        entry: ControlEntryId,
        step: usize,
        permission: crate::fz_ir::RewritePermission,
    ) {
        let Self::Clauses { entries, .. } = self;
        match &mut entries[entry.as_u32() as usize].steps[step] {
            LoweredStep::List {
                retention: Some(retention),
                ..
            } => retention.permission = permission,
            LoweredStep::MapUpdate { rewrite, .. } => *rewrite = permission,
            _ => panic!("a permission belongs to a recorded retention or an update"),
        }
    }

    /// Record that the module the call ending `entry` is made on is the
    /// `__struct__` of its argument at `argument`. Values are unchanged, so
    /// the tables stand.
    pub(crate) fn set_struct_argument(&mut self, entry: ControlEntryId, argument: usize) {
        let Self::Clauses { entries, .. } = self;
        let LoweredTail::DirectCall {
            callee: DirectCallee::ModuleValue { struct_argument, .. },
            ..
        } = &mut entries[entry.as_u32() as usize].tail
        else {
            panic!("a struct argument belongs to a call on a module value")
        };
        *struct_argument = Some(argument);
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LoweredClause {
    pub span: Span,
    pub params: Vec<ValueId>,
    /// The subject each parameter of `entry` is handed when the function's
    /// entry plan selects this clause, as an arm's outcome edge hands them.
    pub(crate) arguments: Box<[OutcomeArgument]>,
    pub entry: ControlEntryId,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LoweredEntry {
    pub span: Span,
    pub origin: ControlEntryOrigin,
    pub params: Vec<ValueId>,
    pub captures: Vec<EntryCapture>,
    pub physical_captures: Vec<ValueId>,
    pub physical_params: Vec<ValueId>,
    pub steps: Vec<LoweredStep>,
    pub tail: LoweredTail,
}

/// The capture where a value first joined the chain of entries that pass it
/// along: an entry reached from exactly one other entry holds the same value
/// at the same layout as that entry does, so both name the first holder. An
/// entry that first holds a value owns its capture itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CaptureOwner {
    pub entry: ControlEntryId,
    pub index: usize,
}

/// A live value and the first slot on its chain that determines its layout.
/// Keeping both ids together avoids padding a nested owner beside the value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryCapture {
    value: ValueId,
    owner_entry: ControlEntryId,
    owner_index: usize,
}

impl EntryCapture {
    pub fn value(self) -> ValueId {
        self.value
    }
    pub fn owner(self) -> CaptureOwner {
        CaptureOwner {
            entry: self.owner_entry,
            index: self.owner_index,
        }
    }
    pub(crate) fn resolve(entry: ControlEntryId, values: &[ValueId], parent: &[Self]) -> Vec<Self> {
        values
            .iter()
            .copied()
            .enumerate()
            .map(
                |(index, value)| match parent.binary_search_by_key(&value.as_u32(), |c| c.value.as_u32()) {
                    Ok(at) => parent[at],
                    Err(_) => Self {
                        value,
                        owner_entry: entry,
                        owner_index: index,
                    },
                },
            )
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum ControlEntryOrigin {
    Clause,
    Branch,
    ReceiveOutcome,
    /// Entered by a raise under its `try`, with the raise's kind, value and
    /// exception name as params.
    Handler,
    DeliveredResume {
        value: ValueId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum DeliveredValueSource {
    LocalValue(ValueId),
    CallsiteReturn(CallSiteId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DeliveredValueJoin {
    pub sources: Vec<DeliveredValueSource>,
}

impl ControlEntryOrigin {
    /// Whether whoever enters this entry hands it its parameters as whole
    /// values: the runtime matcher hands a receive outcome its bindings, and a
    /// raise hands a handler its kind, value and name. A decision's arm is
    /// laid out by its own demand.
    pub fn is_handed_parameters(&self) -> bool {
        matches!(self, Self::ReceiveOutcome | Self::Handler)
    }

    pub fn input_value(&self) -> Option<ValueId> {
        match self {
            Self::Clause | Self::Branch | Self::ReceiveOutcome | Self::Handler => None,
            Self::DeliveredResume { value } => Some(*value),
        }
    }
}

/// The entries a reader consults, with their ids: every entry, or only those
/// an analysis proved reachable.
pub(crate) fn consulted_entries<'a>(
    entries: &'a [LoweredEntry],
    reachable: Option<&'a HashSet<ControlEntryId>>,
) -> impl Iterator<Item = (ControlEntryId, &'a LoweredEntry)> {
    entries
        .iter()
        .enumerate()
        .map(|(index, entry)| (ControlEntryId::from_u32(index as u32), entry))
        .filter(move |(id, _)| reachable.is_none_or(|reachable| reachable.contains(id)))
}

/// What each delivered value joins, found by the value. A call's result is
/// one fresh value and the one resume entry that receives it, so no two
/// entries deliver the same value.
///
/// `reachable` limits the entries consulted to those an analysis proved
/// reachable; `None` consults every entry.
pub(crate) fn delivered_value_joins(
    body: &LoweredBody,
    reachable: Option<&HashSet<ControlEntryId>>,
) -> ValueMap<DeliveredValueJoin> {
    let LoweredBody::Clauses { entries, .. } = body;
    let mut delivered_values = HashMap::default();
    for (entry_id, entry) in consulted_entries(entries, reachable) {
        if let ControlEntryOrigin::DeliveredResume { value } = entry.origin {
            delivered_values.insert(entry_id, value);
        }
    }
    let mut sources = HashMap::<ControlEntryId, Vec<DeliveredValueSource>>::default();
    for (_, entry) in consulted_entries(entries, reachable) {
        collect_tail_deliveries(&entry.tail, &delivered_values, &mut sources);
    }
    let mut joins = ValueMap::for_values(body.value_count());
    for (entry, mut sources) in sources {
        let value = delivered_values[&entry];
        sources.sort_by_key(delivered_value_source_sort_key);
        sources.dedup();
        let earlier = joins.insert(value, DeliveredValueJoin { sources });
        assert!(earlier.is_none(), "{value:?} is delivered to two entries");
    }
    joins
}

fn collect_tail_deliveries(
    tail: &LoweredTail,
    delivered_values: &HashMap<ControlEntryId, ValueId>,
    out: &mut HashMap<ControlEntryId, Vec<DeliveredValueSource>>,
) {
    match tail {
        LoweredTail::Value {
            value,
            dest: ControlDestination::Deliver(entry),
        } if delivered_values.contains_key(entry) => {
            out.entry(*entry)
                .or_default()
                .push(DeliveredValueSource::LocalValue(*value));
        }
        LoweredTail::DirectCall {
            callsite,
            dest: ControlDestination::Deliver(entry),
            ..
        }
        | LoweredTail::ClosureCall {
            callsite,
            dest: ControlDestination::Deliver(entry),
            ..
        } if delivered_values.contains_key(entry) => {
            out.entry(*entry)
                .or_default()
                .push(DeliveredValueSource::CallsiteReturn(*callsite));
        }
        _ => {}
    }
}

fn delivered_value_source_sort_key(source: &DeliveredValueSource) -> String {
    format!("{source:?}")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ControlDestination {
    Return,
    Deliver(ControlEntryId),
}

impl ControlDestination {
    /// The entry the value is delivered to, when it does not leave the body.
    pub(crate) fn delivered(&self) -> Option<ControlEntryId> {
        match self {
            Self::Return => None,
            Self::Deliver(entry) => Some(*entry),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct DispatchBindings<V = ValueId> {
    pub pinned: Vec<V>,
    pub prepared: Vec<V>,
}

impl<V> Default for DispatchBindings<V> {
    fn default() -> Self {
        Self {
            pinned: Vec::new(),
            prepared: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ControlDispatch {
    pub(crate) plan: Rc<PatternDispatchPlan<Ty>>,
    /// One slot per plan outcome, in the plan's order. An outcome the plan
    /// cannot win has no edge: nothing runs it, so it names no entry and
    /// binds no subject.
    outcomes: Vec<Option<OutcomeEdge>>,
    /// Where a subject that no outcome claims goes. Absent when the plan
    /// raises its last resort instead, or when the trimmed plan it adopted
    /// has no decision that ends with no outcome.
    pub(crate) miss_entry: Option<ControlEntryId>,
    /// Present when this dispatch asks whether the base of a map update or a
    /// field read is a map: the site it belongs to, judged by what the base
    /// entered as.
    pub(crate) map_base: Option<MapBaseSite>,
    /// For each input the body built as a tuple literal for this dispatch (a
    /// `case` on `{a, b}`), the values it was built from, in input order. An
    /// arm narrows them as it narrows the input.
    input_items: Vec<Box<[BuiltItem]>>,
}

/// A value a tuple literal was built from, with the values it was built from
/// in turn when it is itself a tuple literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BuiltItem {
    pub(crate) value: ValueId,
    pub(crate) items: Box<[BuiltItem]>,
}

/// The map update or field read whose base a dispatch tests for a map.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MapBaseSite {
    pub(crate) span: Span,
    /// The base's variable, when the base is one; otherwise the error names
    /// only the base's type.
    pub(crate) base: Option<String>,
    pub(crate) access: MapAccess,
}

/// What the site does with its base once it is a map.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum MapAccess {
    Update,
    FieldRead { field: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OutcomeEdge {
    pub(crate) target: ControlEntryId,
    pub(crate) arguments: Box<[OutcomeArgument]>,
}

/// The subjects any of `edges` binds into its target.
pub(crate) fn outcome_argument_subjects<'a>(
    edges: impl IntoIterator<Item = &'a OutcomeEdge, IntoIter: 'a>,
) -> impl Iterator<Item = crate::dispatch_matrix::SubjectId> + 'a {
    edges
        .into_iter()
        .flat_map(|edge| edge.arguments.iter().map(|argument| argument.subject))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OutcomeArgument {
    pub(crate) subject: crate::dispatch_matrix::SubjectId,
    pub(crate) parameter: ValueId,
    pub(crate) role: ValueRole,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ValueRole {
    Semantic,
    Physical,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum SubjectOriginRoot {
    Value(ValueId),
    MailboxMessage(ControlEntryId),
}

impl ControlDispatch {
    pub(crate) fn new(
        plan: Rc<PatternDispatchPlan<Ty>>,
        outcomes: Vec<OutcomeEdge>,
        miss_entry: Option<ControlEntryId>,
    ) -> Self {
        assert_eq!(
            outcomes.len(),
            plan.outcomes.len(),
            "an inline dispatch owns one target slot per plan outcome"
        );
        assert_ne!(
            miss_entry.is_some(),
            plan.last_resort.is_some(),
            "a miss either raises the plan's last resort or goes to the dispatch's miss entry, never both"
        );
        Self {
            plan,
            outcomes: outcomes.into_iter().map(Some).collect(),
            miss_entry,
            map_base: None,
            input_items: Vec::new(),
        }
    }

    pub(crate) fn narrowing_the_items_of_its_inputs(mut self, input_items: Vec<Box<[BuiltItem]>>) -> Self {
        self.input_items = input_items;
        self
    }

    /// The values the body built input `input` from, empty when it did not
    /// build it as a tuple literal for this dispatch.
    pub(crate) fn input_items(&self, input: usize) -> &[BuiltItem] {
        self.input_items.get(input).map_or(&[], |items| items)
    }

    /// The edge of every outcome the plan can win, in the plan's order.
    pub(crate) fn edges(&self) -> impl Iterator<Item = &OutcomeEdge> + '_ {
        self.outcomes.iter().flatten()
    }

    /// Each edge with the position of the outcome it answers.
    pub(crate) fn numbered_edges(&self) -> impl Iterator<Item = (usize, &OutcomeEdge)> + '_ {
        self.outcomes
            .iter()
            .enumerate()
            .filter_map(|(outcome, edge)| edge.as_ref().map(|edge| (outcome, edge)))
    }

    pub(crate) fn edges_mut(&mut self) -> impl Iterator<Item = &mut OutcomeEdge> + '_ {
        self.outcomes.iter_mut().flatten()
    }

    pub(crate) fn testing_a_map_base(mut self, map_base: Option<MapBaseSite>) -> Self {
        self.map_base = map_base;
        self
    }

    /// Every entry this dispatch can hand control to: the entry of each
    /// outcome the plan can win, then the miss when some decision wins none.
    /// Every walk of a body follows these edges.
    pub(crate) fn targets(&self) -> impl Iterator<Item = ControlEntryId> + '_ {
        self.edges().map(|edge| edge.target).chain(self.miss_entry)
    }

    /// Adopt the plan an activation's types leave. An outcome or a miss that
    /// plan cannot take is no longer named, so no body keeps an entry for it.
    pub(crate) fn adopt_trimmed(&mut self, plan: Rc<PatternDispatchPlan<Ty>>) {
        for (outcome, edge) in self.outcomes.iter_mut().enumerate() {
            if !plan.can_win(crate::dispatch_matrix::OutcomeId(outcome as u32)) {
                *edge = None;
            }
        }
        self.miss_entry = self.miss_entry.filter(|_| plan.can_fail());
        self.plan = plan;
    }

    /// The subjects some outcome of this dispatch binds into its target.
    pub(crate) fn argument_subjects(&self) -> impl Iterator<Item = crate::dispatch_matrix::SubjectId> + '_ {
        outcome_argument_subjects(self.edges())
    }

    pub(crate) fn outcome(&self, outcome: crate::dispatch_matrix::OutcomeId) -> &OutcomeEdge {
        self.outcomes
            .get(outcome.0 as usize)
            .and_then(Option::as_ref)
            .expect("every winning outcome has one target edge")
    }
}

impl LoweredTail {
    /// The `index`th entry a branching tail enters: an `if`'s then and else;
    /// a dispatch's outcomes, then its miss; a receive's outcomes, then its
    /// `after`; a `try`'s body, then its handler. `None` past the last, and
    /// for a tail that does not branch.
    pub(crate) fn branch(&self, index: usize) -> Option<ControlEntryId> {
        match self {
            Self::If {
                then_entry, else_entry, ..
            } => [*then_entry, *else_entry].get(index).copied(),
            Self::Dispatch { dispatch, .. } => dispatch.targets().nth(index),
            Self::Receive(receive) => match receive.outcomes.get(index) {
                Some(edge) => Some(edge.target),
                None if index == receive.outcomes.len() => receive.after.as_ref().map(|after| after.entry),
                None => None,
            },
            Self::Try { body, handler, .. } => [*body, *handler].get(index).copied(),
            Self::Value { .. } | Self::DirectCall { .. } | Self::ClosureCall { .. } | Self::Unreachable => None,
        }
    }

    pub(crate) fn outcome_edges(&self) -> impl Iterator<Item = &OutcomeEdge> + '_ {
        let (dispatch, receive) = match self {
            Self::Dispatch { dispatch, .. } => (Some(&**dispatch), None),
            Self::Receive(receive) => (None, Some(receive)),
            _ => (None, None),
        };
        dispatch
            .into_iter()
            .flat_map(ControlDispatch::edges)
            .chain(receive.into_iter().flat_map(|receive| receive.outcomes.iter()))
    }

    /// The edges of a `case` decision, whose arms are handed their subjects
    /// laid out by the arm's own demand.
    pub(crate) fn dispatch_outcome_edges(&self) -> impl Iterator<Item = &OutcomeEdge> + '_ {
        match self {
            Self::Dispatch { dispatch, .. } => Some(dispatch.edges()),
            _ => None,
        }
        .into_iter()
        .flatten()
    }

    pub(crate) fn outcome_edges_mut(&mut self) -> impl Iterator<Item = &mut OutcomeEdge> + '_ {
        let (dispatch, receive) = match self {
            Self::Dispatch { dispatch, .. } => (Some(&mut **dispatch), None),
            Self::Receive(receive) => (None, Some(receive)),
            _ => (None, None),
        };
        dispatch
            .into_iter()
            .flat_map(ControlDispatch::edges_mut)
            .chain(receive.into_iter().flat_map(|receive| receive.outcomes.iter_mut()))
    }

    pub(crate) fn dispatch_plan(&self) -> &PatternDispatchPlan<Ty> {
        match self {
            Self::Dispatch { dispatch, .. } => &dispatch.plan,
            Self::Receive(receive) => &receive.dispatch,
            _ => panic!("a subject borrows its owning dispatch"),
        }
    }
}

/// The projections from a dispatch input down to one of its subjects, outermost
/// first. Patterns nest a few levels at most, so the path lives on the stack.
pub(crate) type SubjectPath<'a> = smallvec::SmallVec<[&'a crate::dispatch_matrix::ProjectionKind; 4]>;

/// The decision that hands a subject to the parameter of an entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum SubjectOwner {
    /// A `case`, a handler or a receive: the tail of this entry.
    Entry(ControlEntryId),
    /// The function's entry plan, handing the clause at this index the values
    /// its pattern binds.
    Clause(u32),
}

impl LoweredBody {
    /// The plan a decision asks its questions with, and the arguments it hands.
    pub(crate) fn decision_plan(&self, owner: SubjectOwner) -> &PatternDispatchPlan<Ty> {
        let Self::Clauses {
            entries, entry_plan, ..
        } = self;
        match owner {
            SubjectOwner::Entry(entry) => entries[entry.as_u32() as usize].tail.dispatch_plan(),
            SubjectOwner::Clause(_) => entry_plan
                .as_ref()
                .expect("a clause is fed by its function's entry plan")
                .plan(),
        }
    }

    /// The entry a decision hands `parameter` to, and the parameter of that
    /// entry that already carries `subject`, when one does.
    pub(crate) fn decision_edge_of(
        &self,
        owner: SubjectOwner,
        parameter: ValueId,
        subject: crate::dispatch_matrix::SubjectId,
    ) -> (ControlEntryId, Option<ValueId>) {
        let Self::Clauses { clauses, entries, .. } = self;
        let (target, arguments) = match owner {
            SubjectOwner::Entry(entry) => {
                let edge = entries[entry.as_u32() as usize]
                    .tail
                    .outcome_edges()
                    .find(|edge| edge.arguments.iter().any(|argument| argument.parameter == parameter))
                    .expect("a parameter has the edge that hands it");
                (edge.target, &edge.arguments)
            }
            SubjectOwner::Clause(clause) => {
                let clause = &clauses[clause as usize];
                (clause.entry, &clause.arguments)
            }
        };
        let existing = arguments
            .iter()
            .find(|argument| argument.subject == subject)
            .map(|argument| argument.parameter);
        (target, existing)
    }

    /// The edge a decision hands the entry `target`: the arguments it carries.
    pub(crate) fn decision_arguments_mut(
        &mut self,
        owner: SubjectOwner,
        target: ControlEntryId,
    ) -> &mut Box<[OutcomeArgument]> {
        let Self::Clauses { clauses, entries, .. } = self;
        match owner {
            SubjectOwner::Entry(entry) => {
                &mut entries[entry.as_u32() as usize]
                    .tail
                    .outcome_edges_mut()
                    .find(|edge| edge.target == target)
                    .expect("a decision hands the entries it targets")
                    .arguments
            }
            SubjectOwner::Clause(clause) => &mut clauses[clause as usize].arguments,
        }
    }

    pub(crate) fn dispatch_subject_origin(
        &self,
        owner: SubjectOwner,
        subject: crate::dispatch_matrix::SubjectId,
    ) -> (SubjectOriginRoot, SubjectPath<'_>) {
        let Self::Clauses { clauses, entries, .. } = self;
        let (ordinal, path) = plan_input_of(self.decision_plan(owner), subject);
        let root = match owner {
            SubjectOwner::Clause(clause) => SubjectOriginRoot::Value(clauses[clause as usize].params[ordinal]),
            SubjectOwner::Entry(entry) => match &entries[entry.as_u32() as usize].tail {
                LoweredTail::Dispatch { inputs, .. } => SubjectOriginRoot::Value(inputs[ordinal]),
                LoweredTail::Receive(_) => {
                    assert_eq!(ordinal, 0, "receive has one mailbox message input");
                    SubjectOriginRoot::MailboxMessage(entry)
                }
                _ => unreachable!(),
            },
        };
        (root, path)
    }
}

/// The input of `plan` that `subject` is a part of, and the path from that
/// input to it.
pub(crate) fn plan_input_of(
    plan: &PatternDispatchPlan<Ty>,
    mut subject: crate::dispatch_matrix::SubjectId,
) -> (usize, SubjectPath<'_>) {
    let mut path = SubjectPath::new();
    loop {
        match plan.subject(subject) {
            crate::dispatch_matrix::SubjectSource::Input { ordinal } => {
                path.reverse();
                return (*ordinal as usize, path);
            }
            crate::dispatch_matrix::SubjectSource::Projection(projection) => {
                path.push(&projection.kind);
                subject = projection.source;
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiveAfter {
    pub span: Span,
    pub timeout: ValueId,
    pub entry: ControlEntryId,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LoweredReceive {
    pub bindings: DispatchBindings,
    pub(crate) outcomes: Vec<OutcomeEdge>,
    pub after: Option<ReceiveAfter>,
    pub dest: ControlDestination,
    pub(crate) dispatch: Rc<PatternDispatchPlan<Ty>>,
}

/// Who a direct call names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DirectCallee {
    /// A function the source names.
    Function(FunctionId),
    /// The function `function` of the module the value `module` holds:
    /// `m.f(a)`. The module only chooses the target; it is not an argument.
    ModuleValue {
        module: ValueId,
        function: String,
        /// The argument whose `__struct__` `module` is, when the body binds it
        /// so (`%m{} = s` or `s.__struct__`): each module is handed only the
        /// values of that argument that name it.
        struct_argument: Option<usize>,
    },
}

impl DirectCallee {
    pub fn function(&self) -> Option<FunctionId> {
        match self {
            DirectCallee::Function(function) => Some(*function),
            DirectCallee::ModuleValue { .. } => None,
        }
    }

    /// The module value a call on a module reads to choose its target.
    pub fn module_value(&self) -> Option<ValueId> {
        match self {
            DirectCallee::Function(_) => None,
            DirectCallee::ModuleValue { module, .. } => Some(*module),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum LoweredTail {
    Value {
        value: ValueId,
        dest: ControlDestination,
    },
    DirectCall {
        value: ValueId,
        callsite: CallSiteId,
        callee: DirectCallee,
        args: Vec<CallArg>,
        dest: ControlDestination,
    },
    ClosureCall {
        value: ValueId,
        callsite: CallSiteId,
        callee: ValueId,
        args: Vec<CallArg>,
        dest: ControlDestination,
    },
    If {
        cond: ValueId,
        then_entry: ControlEntryId,
        else_entry: ControlEntryId,
    },
    Dispatch {
        inputs: Vec<ValueId>,
        bindings: DispatchBindings,
        dispatch: Box<ControlDispatch>,
    },
    Receive(Box<LoweredReceive>),
    /// Control that analysis proved no execution reaches. Reaching it anyway
    /// is a compiler fault, never a program's failure.
    Unreachable,
    /// Push `handler` as the process's innermost handler, then run `body`
    /// under it. Both deliver to the same destination.
    Try {
        body: ControlEntryId,
        handler: ControlEntryId,
        /// Whether the handler is the program's bottom handler: the `try` of
        /// the program's entry, which a process with none of its own is
        /// delivered.
        bottom: bool,
        /// The raised exceptions whose value a clause of the handler binds.
        binds: HandlerBinds,
    },
}

/// The raised exceptions whose value some clause of a handler binds. A bare
/// `rescue e` binds every exception; `rescue e in [A, B]` binds `A` and `B`;
/// `rescue A` binds none, and a `catch` clause binds the reason, never the
/// exception. An exception no clause binds passes through the handler without
/// its value being read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HandlerBinds {
    Every,
    Modules(Vec<ModuleId>),
}

impl HandlerBinds {
    pub fn binds(&self, module: ModuleId) -> bool {
        match self {
            Self::Every => true,
            Self::Modules(modules) => modules.contains(&module),
        }
    }
}

/// How a callsite's positional args map onto its callee's semantic input
/// space. A direct call's args ARE the callee's inputs, one-for-one; a
/// closure call's args follow a capture prefix supplied by the closure
/// itself, so they land at `callee_input_len - arg_count + arg_index`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallInputMode {
    Direct,
    Closure,
}

impl CallInputMode {
    /// The callee-side semantic input index fed by this callsite's
    /// `arg_index`'th argument, or `None` if the callsite is malformed for
    /// this mode (more closure args than the callee has inputs, or a direct
    /// arg beyond the callee's arity).
    pub fn semantic_index(self, callee_input_len: usize, arg_count: usize, arg_index: usize) -> Option<usize> {
        match self {
            CallInputMode::Direct => (arg_index < callee_input_len).then_some(arg_index),
            CallInputMode::Closure => callee_input_len
                .checked_sub(arg_count)
                .map(|capture_prefix| capture_prefix + arg_index),
        }
    }
}

/// A lowered map key position: the runtime value, plus the compile-time
/// constant when the source wrote a literal. Map keys are VALUES — the
/// carried literal is what lets analysis type the field precisely without
/// singleton numeric types in the lattice.
#[derive(Debug, Clone, PartialEq)]
pub struct LoweredMapKey {
    pub value: ValueId,
    pub literal: Option<GroundValue>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum LoweredStep {
    /// A value known where the source is read. The term holds no function.
    Const {
        value: ValueId,
        literal: LiteralTerm,
    },
    Tuple {
        value: ValueId,
        items: Vec<crate::fz_ir::OwnershipUse<ValueId>>,
    },
    List {
        value: ValueId,
        items: Vec<ValueId>,
        tail: Option<ValueId>,
        retention: Option<crate::fz_ir::ListRetention<ValueId>>,
    },
    Map {
        value: ValueId,
        entries: Vec<(LoweredMapKey, ValueId)>,
    },
    /// `%{base | k: v, ...}`. `value` is the updated map when `ok`, which is
    /// false when `base` lacks one of the keys. `rewrite` says whether the
    /// update may store into `base` itself when nothing else holds it.
    MapUpdate {
        value: ValueId,
        ok: ValueId,
        base: ValueId,
        entries: Vec<(LoweredMapKey, ValueId)>,
        rewrite: crate::fz_ir::RewritePermission,
    },
    Struct {
        value: ValueId,
        module: ModuleId,
        fields: Vec<(String, ValueId)>,
    },
    Bitstring {
        value: ValueId,
        fields: Vec<LoweredBitField>,
    },
    FunctionRef {
        value: ValueId,
        function: FunctionId,
    },
    Lambda {
        value: ValueId,
        function: FunctionId,
        captures: Vec<ValueId>,
    },
    BinaryOp {
        value: ValueId,
        op: BinOp,
        left: ValueId,
        right: ValueId,
    },
    UnaryOp {
        value: ValueId,
        op: UnOp,
        input: ValueId,
    },
    MapIndex {
        value: ValueId,
        base: ValueId,
        key: LoweredMapKey,
    },
    FieldAccess {
        value: ValueId,
        base: ValueId,
        field: String,
    },
    /// A constructor built with one field left open, and the destination that
    /// closes it. `value` is the constructor itself, so a later reader holds
    /// the cell before its field is written.
    Open {
        value: ValueId,
        dest: ValueId,
        constructor: OpenConstructor,
    },
    /// Close the open field `dest` names with `value`.
    Fill {
        dest: ValueId,
        value: ValueId,
        recipe: FieldRecipe,
        mode: crate::fz_ir::OwnershipMode,
    },
    /// The `try` body completed: its handler leaves the process's handler
    /// stack before the body's value travels on.
    PopHandler,
}

/// A constructor with the one field a call's result will fill left out.
#[derive(Debug, Clone, PartialEq)]
pub enum OpenConstructor {
    /// `[items... | open]`, rebuilding the cell of `retention`'s source when
    /// the head is its own.
    List {
        items: Vec<ValueId>,
        retention: Option<crate::fz_ir::ListRetention<ValueId>>,
    },
    /// A tuple whose open field is the `None`.
    Tuple {
        items: Vec<Option<crate::fz_ir::OwnershipUse<ValueId>>>,
    },
    /// A struct whose open field is the `None`.
    Struct {
        module: ModuleId,
        fields: Vec<(String, Option<ValueId>)>,
    },
}

impl OpenConstructor {
    /// The values the constructor is built from.
    pub fn operands(&self) -> Vec<ValueId> {
        match self {
            Self::List { items, retention } => items
                .iter()
                .copied()
                .chain(retention.map(|retention| retention.source))
                .collect(),
            Self::Tuple { items } => items.iter().flatten().map(|item| item.value).collect(),
            Self::Struct { fields, .. } => fields.iter().filter_map(|(_, field)| *field).collect(),
        }
    }
}

#[derive(Debug, Clone)]
pub enum BodyState {
    Placeholder,
    Lowered(Rc<LoweredBody>),
}

#[derive(Debug, Default)]
pub struct LoweredBodyMap {
    slots: Vec<BodyState>,
}

impl LoweredBodyMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn define(&mut self, id: FunctionId, body: LoweredBody) -> bool {
        self.ensure(id);
        let slot = &mut self.slots[id.as_u32() as usize];
        let next = BodyState::Lowered(Rc::new(body));
        let changed = !slot.same_state(&next);
        *slot = next;
        changed
    }

    pub fn get(&self, id: FunctionId) -> Option<&BodyState> {
        self.slots.get(id.as_u32() as usize)
    }

    fn ensure(&mut self, id: FunctionId) {
        let needed = id.as_u32() as usize + 1;
        if self.slots.len() < needed {
            self.slots.resize_with(needed, || BodyState::Placeholder);
        }
    }
}

impl BodyState {
    fn same_state(&self, other: &Self) -> bool {
        match (self, other) {
            (BodyState::Placeholder, BodyState::Placeholder) => true,
            (BodyState::Lowered(left), BodyState::Lowered(right)) => left == right,
            _ => false,
        }
    }
}

#[cfg(test)]
#[path = "body_test.rs"]
mod body_test;

/// Only calls lowered from the protected expression have a local handler.
/// Calls in else, rescue, catch and after are outside this interval.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalHandler {
    pub(crate) sites: std::ops::Range<u32>,
    pub(crate) rescue: HandlerBinds,
    pub(crate) reasons: Vec<Option<String>>,
}
