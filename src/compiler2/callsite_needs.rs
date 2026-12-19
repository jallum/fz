//! What each call of an executable asks its callee to return.
//!
//! A callee returns a value, or the fields of a tuple it builds, or it writes
//! its result into a field the caller left open. The walk below starts from
//! the need the executable itself is asked for and follows every value to the
//! call that produces it. Two shapes of call ask for the open field:
//!
//! * a call whose result is only placed in one field of a constructor that is
//!   then returned (`[h | f(t)]`), which builds that constructor with the
//!   field open and hands the callee its destination;
//! * a call that is the tail of an executable that was itself asked to write
//!   into a field, which hands the callee the destination it was given.

use crate::fast_hash::HashMap;
use std::collections::BTreeMap;

use super::body::{
    CallSiteId, ControlDestination, ControlEntryId, ControlEntryOrigin, LoweredBody, LoweredClause, LoweredEntry,
    LoweredStep, LoweredTail, OpenConstructor, ValueId,
};
use super::entry_walk::{EnterResult, Entered, EntryWalk, ResumeResult, Resumed, walk_entries};
use super::identity::{ExecutableKey, ExecutableNeed, FieldRecipe, FunctionId};
use super::semantic::{CallSiteSummary, TUPLE_LANE_BUDGET};
use super::types::Ty;
use super::world::World;
use crate::fz_ir::OwnershipMode;

/// The facts about callees the walk reads: nothing in a body says whether a
/// callee can be given a destination.
pub(super) struct NeedContext<'w> {
    world: &'w World,
    callsites: &'w HashMap<CallSiteId, CallSiteSummary>,
    /// The function whose calls are being asked.
    caller: FunctionId,
    /// The type every list is a subtype of.
    any_list: Ty,
    /// How many tails hand their value to each entry of the body, by entry.
    /// A resume entry that joins several deliveries is not the continuation
    /// of any one call.
    deliveries: Vec<u32>,
}

impl<'w> NeedContext<'w> {
    pub(super) fn new(
        world: &'w World,
        callsites: &'w HashMap<CallSiteId, CallSiteSummary>,
        caller: FunctionId,
        any_list: Ty,
        body: &LoweredBody,
    ) -> Self {
        let LoweredBody::Clauses { entries, .. } = body;
        let mut deliveries = vec![0; entries.len()];
        for entry in entries {
            if let LoweredTail::Value { dest, .. }
            | LoweredTail::DirectCall { dest, .. }
            | LoweredTail::ClosureCall { dest, .. } = &entry.tail
                && let ControlDestination::Deliver(target) = dest
            {
                deliveries[target.as_u32() as usize] += 1;
            }
        }
        Self {
            world,
            callsites,
            caller,
            any_list,
            deliveries,
        }
    }

    /// How many entries of the body were read to count their deliveries.
    fn entries_scanned(&self) -> u64 {
        self.deliveries.len() as u64
    }
    /// The functions called by the calls of `body` that the walk may ask to fill a
    /// field: a call whose result only fills a constructor's field, and, in an
    /// executable that itself fills a field, every direct tail call.
    pub(super) fn field_filling_callees(&self, body: &LoweredBody, _need: ExecutableNeed) -> Vec<FunctionId> {
        let LoweredBody::Clauses { entries, .. } = body;
        let mut callees = Vec::new();
        for entry in entries {
            let LoweredTail::DirectCall { callsite, dest, .. } = &entry.tail else {
                continue;
            };
            let fills = match dest {
                ControlDestination::Deliver(target) => self.field_site(entries, *target).is_some(),
                ControlDestination::Return => false,
            };
            if let (true, Some(summary)) = (fills, self.callsites.get(callsite)) {
                callees.extend(
                    summary
                        .targets
                        .iter()
                        .filter_map(|target| target.activation.as_ref().map(|activation| activation.function)),
                );
            }
        }
        callees
    }

    /// The callee executables whose facts decide whether a field-filling call that
    /// leaves the caller's cycle can write into its field: the `Value` executable
    /// of each target of such a call.
    pub(super) fn out_of_cycle_callees(&self, body: &LoweredBody) -> Vec<ExecutableKey> {
        let LoweredBody::Clauses { entries, .. } = body;
        let mut keys = Vec::new();
        for entry in entries {
            let LoweredTail::DirectCall { callsite, dest, .. } = &entry.tail else {
                continue;
            };
            let ControlDestination::Deliver(target) = dest else {
                continue;
            };
            if self.field_site(entries, *target).is_none() {
                continue;
            }
            if self.in_call_cycle(*callsite) {
                continue;
            }
            if let Some(summary) = self.callsites.get(callsite) {
                keys.extend(summary.targets.iter().filter_map(|target| {
                    target.activation.clone().map(|activation| ExecutableKey {
                        activation,
                        need: ExecutableNeed::Value,
                    })
                }));
            }
        }
        keys
    }

    /// Whether every callee of `callsite` already has an `Into(recipe)` executable
    /// because its own body opens that field around a call to itself.
    pub(super) fn callee_writes_into(&self, callsite: CallSiteId, recipe: FieldRecipe) -> bool {
        let Some(summary) = self.callsites.get(&callsite) else {
            return false;
        };
        !summary.targets.is_empty()
            && summary.targets.iter().all(|target| {
                let Some(activation) = &target.activation else {
                    return false;
                };
                let key = ExecutableKey {
                    activation: activation.clone(),
                    need: ExecutableNeed::Value,
                };
                self.world.executable_facts(&key).is_some_and(|facts| {
                    facts.callsite_needs().iter().any(|(site, need)| {
                        *need == ExecutableNeed::Into(recipe)
                            && facts.callsites().get(site).is_some_and(|summary| {
                                summary
                                    .targets
                                    .iter()
                                    .any(|t| t.activation.as_ref() == Some(activation))
                            })
                    })
                })
            })
    }

    /// Whether every callee of `callsite` can write its result into the field
    /// `recipe` names: the call names its callees, none is an extern or a
    /// provider boundary, and a list tail is only ever given a list.
    fn admits(&self, callsite: CallSiteId, direct: bool, recipe: FieldRecipe) -> bool {
        let Some(summary) = self.callsites.get(&callsite) else {
            return false;
        };
        let names_callees = !summary.targets.is_empty()
            && summary.targets.iter().all(|target| {
                target
                    .activation
                    .as_ref()
                    .is_some_and(|activation| !self.world.function_body_shape(activation.function).is_extern())
            });
        let returns_what_fits = match recipe {
            FieldRecipe::ListTail => summary
                .return_ty
                .is_some_and(|ty| self.world.types().is_subtype(&ty, &self.any_list)),
            FieldRecipe::TupleField { .. } | FieldRecipe::StructField { .. } => true,
        };
        direct && names_callees && returns_what_fits
    }

    /// Whether every callee of `callsite` is in the caller's own call cycle.
    pub(super) fn in_call_cycle(&self, callsite: CallSiteId) -> bool {
        self.callsites.get(&callsite).is_some_and(|summary| {
            summary.targets.iter().all(|target| {
                target
                    .activation
                    .as_ref()
                    .is_some_and(|activation| self.world.reach_returns_to(activation.function, self.caller))
            })
        })
    }

    fn struct_ordinal(&self, module: super::identity::ModuleId, field: &str) -> Option<u32> {
        let schema = self.world.struct_def_fields(module)?;
        schema
            .iter()
            .position(|name| name == field)
            .map(|ordinal| ordinal as u32)
    }

    /// The constructor `entry` builds around the result of the call that
    /// resumed it, when that is all it does: the entry holds one step, the
    /// constructor, and returns it.
    pub(super) fn field_site(&self, entries: &[LoweredEntry], target: ControlEntryId) -> Option<IntoSite> {
        let entry = &entries[target.as_u32() as usize];
        let ControlEntryOrigin::DeliveredResume { value: result } = entry.origin else {
            return None;
        };
        if self.deliveries[target.as_u32() as usize] != 1 {
            return None;
        }
        let [step] = entry.steps.as_slice() else {
            return None;
        };
        let LoweredTail::Value {
            value: returned,
            dest: ControlDestination::Return,
        } = entry.tail
        else {
            return None;
        };
        let site = match step {
            LoweredStep::List {
                value,
                items,
                tail: Some(tail),
                retention,
            } if *value == returned
                && *tail == result
                && !items.contains(&result)
                && retention.is_none_or(|retention| retention.source != result) =>
            {
                IntoSite {
                    result,
                    constructor: *value,
                    open: OpenConstructor::List {
                        items: items.clone(),
                        retention: *retention,
                    },
                    recipe: FieldRecipe::ListTail,
                    mode: OwnershipMode::Transfer,
                }
            }
            LoweredStep::Tuple { value, items } if *value == returned => {
                let mut holes = items.iter().enumerate().filter(|(_, item)| item.value == result);
                let (index, hole) = holes.next()?;
                if holes.next().is_some() {
                    return None;
                }
                IntoSite {
                    result,
                    constructor: *value,
                    open: OpenConstructor::Tuple {
                        items: items
                            .iter()
                            .enumerate()
                            .map(|(position, item)| (position != index).then_some(*item))
                            .collect(),
                    },
                    recipe: FieldRecipe::TupleField {
                        arity: items.len() as u32,
                        index: index as u32,
                    },
                    mode: hole.mode,
                }
            }
            LoweredStep::Struct { value, module, fields } if *value == returned => {
                let mut holes = fields.iter().filter(|(_, field)| *field == result);
                let (name, _) = holes.next()?;
                if holes.next().is_some() {
                    return None;
                }
                let schema = self.world.struct_def_fields(*module)?;
                if schema.len() != fields.len() {
                    return None;
                }
                IntoSite {
                    result,
                    constructor: *value,
                    open: OpenConstructor::Struct {
                        module: *module,
                        fields: fields
                            .iter()
                            .map(|(field, value)| (field.clone(), (field != name).then_some(*value)))
                            .collect(),
                    },
                    recipe: FieldRecipe::StructField {
                        module: *module,
                        ordinal: self.struct_ordinal(*module, name)?,
                    },
                    mode: OwnershipMode::Transfer,
                }
            }
            _ => return None,
        };
        site.recipe.fits().then_some(site)
    }
}

/// An entry that builds a constructor around a call's result and returns it.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct IntoSite {
    /// The call's result, which the constructor holds in its open field.
    pub result: ValueId,
    /// The constructor the entry returns.
    pub constructor: ValueId,
    /// The constructor without that field.
    pub open: OpenConstructor,
    pub recipe: FieldRecipe,
    /// How the field takes its value.
    pub mode: OwnershipMode,
}

/// One walk's memo: an entry reached again with the same outgoing need
/// answers with the same need of its input it already recorded, because that
/// answer is derived from nothing else. The first arrival walks and records
/// the answer (including its callsite need, via [`record_callsite_need`]); a
/// later arrival with an equal outgoing need reuses the stored answer and
/// walks nothing below it. The table lives for one [`callsite_needs`] call and
/// is never published.
#[derive(Default)]
struct CallsiteNeedWalkTable {
    answers: HashMap<(ControlEntryId, ExecutableNeed), Option<ExecutableNeed>>,
    /// How many entries this walk actually visited, as opposed to answered
    /// from the memo. [`emit_executable_facts_walk`] reports it.
    entries_walked: u64,
}

impl CallsiteNeedWalkTable {
    fn get(&self, key: &(ControlEntryId, ExecutableNeed)) -> Option<Option<ExecutableNeed>> {
        self.answers.get(key).copied()
    }

    fn record(&mut self, key: (ControlEntryId, ExecutableNeed), answer: Option<ExecutableNeed>) {
        self.answers.insert(key, answer);
        self.entries_walked += 1;
    }
}

/// How many distinct (entry, outgoing need) pairs this walk actually
/// visited. A join reached again with a need the walk table already answered
/// costs nothing further, so this count grows with the entries the body
/// contains rather than with the number of paths that reach them.
fn emit_executable_facts_walk(
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
    entries_walked: u64,
    entries_scanned: u64,
) {
    tel.dispatch(
        &["fz", "compiler2", "executable_facts", "walk"],
        &crate::measurements! { entries_walked: entries_walked, entries_scanned: entries_scanned },
        &crate::metadata! { function_id: u64::from(function.as_u32()) },
    );
}

pub(super) fn callsite_needs(
    context: &NeedContext<'_>,
    body: &LoweredBody,
    reachable_clauses: &[u32],
    executable_need: ExecutableNeed,
    tel: &impl crate::telemetry::Telemetry,
    function: FunctionId,
) -> HashMap<CallSiteId, ExecutableNeed> {
    let mut walk = Walk {
        context,
        entries: match body {
            LoweredBody::Clauses { entries, .. } => entries,
        },
        outgoing: executable_need,
        out: HashMap::default(),
        table: CallsiteNeedWalkTable::default(),
    };
    let LoweredBody::Clauses { clauses, .. } = body;
    for clause_id in reachable_clauses {
        let clause: &LoweredClause = &clauses[*clause_id as usize];
        walk_entries(&mut walk, clause.entry).unwrap_or_else(|never| match never {});
    }
    emit_executable_facts_walk(tel, function, walk.table.entries_walked, context.entries_scanned());
    walk.out
}

/// What each entry of one executable needs of the value it is entered with,
/// given `outgoing`, the need the executable's own return is asked for.
struct Walk<'a, 'w> {
    context: &'a NeedContext<'w>,
    entries: &'a [LoweredEntry],
    outgoing: ExecutableNeed,
    out: HashMap<CallSiteId, ExecutableNeed>,
    table: CallsiteNeedWalkTable,
}

/// An entry part-way through the needs walk.
struct NeedVisit {
    entry: ControlEntryId,
    /// What the entry's tail wants of the values it reads: only those values,
    /// never a slot for every value of the body.
    wanted: BTreeMap<ValueId, ExecutableNeed>,
    /// How many entries it has entered.
    entered: usize,
}

impl NeedVisit {
    fn enter(mut self, target: ControlEntryId) -> Resumed<Self, ControlEntryId, Option<ExecutableNeed>> {
        self.entered += 1;
        Resumed::Enter(self, target)
    }
}

/// What a call's value is wanted as: known from the call alone, or the need
/// of the entry it delivers to.
enum CallWanted {
    Known(Option<ExecutableNeed>),
    Delivered(ControlEntryId),
}

impl EntryWalk for Walk<'_, '_> {
    type Arg = ControlEntryId;
    type Answer = Option<ExecutableNeed>;
    type Visit = NeedVisit;
    type Stop = std::convert::Infallible;

    fn enter(&mut self, entry: ControlEntryId) -> EnterResult<Self> {
        // What this entry answers depends only on itself and the need flowing
        // out of it. A join reached again with the same outgoing need answers
        // with what it already recorded -- walking it again would record
        // nothing new (`record_callsite_need` joins by union).
        Ok(match self.table.get(&(entry, self.outgoing)) {
            Some(answer) => Entered::Answered(answer),
            None => Entered::Walking(NeedVisit {
                entry,
                wanted: BTreeMap::new(),
                entered: 0,
            }),
        })
    }

    fn resume(&mut self, mut visit: NeedVisit, answered: Option<Option<ExecutableNeed>>) -> ResumeResult<Self> {
        let entries = self.entries;
        let entry = &entries[visit.entry.as_u32() as usize];
        match &entry.tail {
            LoweredTail::Value { value, dest } => {
                let need = match (visit.entered, dest) {
                    (0, ControlDestination::Deliver(target)) => return Ok(visit.enter(*target)),
                    (0, ControlDestination::Return) => returned_need(self.outgoing),
                    _ => answered.flatten(),
                };
                if let Some(need) = need {
                    visit.wanted.insert(*value, need);
                }
            }
            LoweredTail::DirectCall {
                value, callsite, dest, ..
            }
            | LoweredTail::ClosureCall {
                value, callsite, dest, ..
            } => {
                let wanted = match visit.entered {
                    0 => match self.call_wanted(*callsite, dest) {
                        CallWanted::Known(wanted) => wanted,
                        CallWanted::Delivered(target) => return Ok(visit.enter(target)),
                    },
                    _ => answered.flatten(),
                };
                let direct = matches!(entry.tail, LoweredTail::DirectCall { .. });
                let need = self.admitted(*callsite, direct, wanted);
                record_callsite_need(&mut self.out, *callsite, need);
                if !matches!(need, ExecutableNeed::Value) {
                    visit.wanted.insert(*value, need);
                }
            }
            tail => {
                if let Some(target) = tail.branch(visit.entered) {
                    return Ok(visit.enter(target));
                }
                // A decision that cannot fail, and whose every outcome proves its
                // input to be an N-tuple, reads that input as N fields while N
                // fields fit the lane budget; a wider tuple arrives as one value.
                if let LoweredTail::Dispatch { inputs, dispatch, .. } = tail
                    && !dispatch.plan.can_fail()
                {
                    for (ordinal, input) in inputs.iter().enumerate() {
                        if let Some(arity) = dispatch.plan.proven_tuple_arity(ordinal)
                            && arity <= TUPLE_LANE_BUDGET
                        {
                            visit.wanted.insert(*input, ExecutableNeed::TupleFields(arity));
                        }
                    }
                }
            }
        }
        for step in entry.steps.iter().rev() {
            for defined in super::body::step_defined_values(step) {
                visit.wanted.remove(&defined);
            }
        }
        let answer = entry.origin.input_value().and_then(|value| visit.wanted.remove(&value));
        self.table.record((visit.entry, self.outgoing), answer);
        Ok(Resumed::Answered(answer))
    }
}

impl Walk<'_, '_> {
    /// What the call at `callsite`, which delivers to `dest`, is wanted as:
    /// into the field of the constructor its continuation returns, when the
    /// call can write there; otherwise what its destination wants.
    fn call_wanted(&self, callsite: CallSiteId, dest: &ControlDestination) -> CallWanted {
        match (dest, self.outgoing) {
            (ControlDestination::Return, ExecutableNeed::Into(recipe)) => {
                CallWanted::Known(Some(ExecutableNeed::Into(recipe)))
            }
            (ControlDestination::Deliver(target), ExecutableNeed::Value | ExecutableNeed::Into(_)) => {
                match self.context.field_site(self.entries, *target).filter(|site| {
                    self.context.in_call_cycle(callsite) || self.context.callee_writes_into(callsite, site.recipe)
                }) {
                    Some(site) => CallWanted::Known(Some(ExecutableNeed::Into(site.recipe))),
                    None => CallWanted::Delivered(*target),
                }
            }
            (ControlDestination::Return, outgoing) => CallWanted::Known(returned_need(outgoing)),
            (ControlDestination::Deliver(target), _) => CallWanted::Delivered(*target),
        }
    }

    /// What the call is asked for: what it is wanted as, when the callee can
    /// return that.
    fn admitted(&self, callsite: CallSiteId, direct: bool, wanted: Option<ExecutableNeed>) -> ExecutableNeed {
        match wanted {
            None => ExecutableNeed::Value,
            Some(ExecutableNeed::Into(recipe)) if !self.context.admits(callsite, direct, recipe) => {
                ExecutableNeed::Value
            }
            Some(need) => need,
        }
    }
}

/// What a value the executable returns is wanted as, given the need its
/// return is asked for.
fn returned_need(outgoing: ExecutableNeed) -> Option<ExecutableNeed> {
    match outgoing {
        ExecutableNeed::Value => None,
        need @ ExecutableNeed::TupleFields(_) => Some(need),
        // A value written into a field is not passed on as a value; the
        // executable fills it where it returns it.
        ExecutableNeed::Into(_) => None,
    }
}

fn record_callsite_need(out: &mut HashMap<CallSiteId, ExecutableNeed>, callsite: CallSiteId, observed: ExecutableNeed) {
    use std::collections::hash_map::Entry;
    match out.entry(callsite) {
        Entry::Vacant(entry) => {
            entry.insert(observed);
        }
        Entry::Occupied(mut entry) => match (*entry.get(), observed) {
            (_, ExecutableNeed::Value) => {}
            (ExecutableNeed::Value, asked) => {
                entry.insert(asked);
            }
            (existing, observed) => {
                assert_eq!(existing, observed, "one callsite cannot require two different returns");
            }
        },
    }
}

#[cfg(test)]
#[path = "callsite_needs_test.rs"]
mod callsite_needs_test;
