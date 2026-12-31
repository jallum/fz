//! The bodies of executables that build into an open field.
//!
//! An executable asked to return `Into` a field takes the field's destination
//! as one more input and writes into it instead of returning a value: every
//! place it returned `v` it fills the destination with `v`. And an executable
//! of any need whose call was asked to return `Into` builds the constructor
//! around that call's result first, with the field open, and gives the callee
//! the destination of that field.
//!
//! Both are the activation's own body with steps added, so the facts the
//! activation was analysed with still describe every value in it. The
//! destinations are new values; the call results that are no longer returned
//! are typed as nothing.

use crate::fast_hash::HashMap;

use super::body::{
    BodyTables, CallArg, CallSiteId, ControlDestination, ControlEntryId, ControlEntryOrigin, LoweredBody, LoweredEntry,
    LoweredStep, LoweredTail, ValueId,
};
use super::callsite_needs::NeedContext;
use super::identity::{ExecutableNeed, FieldRecipe};
use super::semantic::ActivationAnalysis;
use super::types::Ty;
use crate::fz_ir::OwnershipMode;

/// What the derivation needs to say about types: the type of a destination and
/// the type of a result nobody receives.
pub(super) struct DerivedTys {
    pub destination: Ty,
    pub nothing: Ty,
}

/// `body` with the destination steps its executable needs, or `body` itself
/// when it needs none.
pub(super) fn derive_into_body(
    context: &NeedContext<'_>,
    body: LoweredBody,
    analysis: &mut ActivationAnalysis,
    need: ExecutableNeed,
    callsite_needs: &HashMap<CallSiteId, ExecutableNeed>,
    tys: &DerivedTys,
) -> LoweredBody {
    let asks_callee_to_fill = callsite_needs
        .values()
        .any(|callee_need| matches!(callee_need, ExecutableNeed::Into(_)));
    if !asks_callee_to_fill && !matches!(need, ExecutableNeed::Into(_)) {
        return body;
    }
    let mut derivation = Derivation {
        next_value: body.value_count() as u32,
        own: None,
        tys,
    };
    if let ExecutableNeed::Into(recipe) = need {
        let dest = derivation.fresh(analysis, tys.destination);
        derivation.own = Some((dest, recipe));
    }
    let mut body = body;
    let LoweredBody::Clauses {
        clauses,
        entries,
        tables,
        ..
    } = &mut body;
    if let Some((dest, _)) = derivation.own {
        for clause in clauses.iter_mut() {
            clause.params.push(dest);
        }
    }
    let reachable = analysis.reachable_entries.clone();
    let mut dropped = Vec::new();
    for &entry_id in &reachable {
        derivation.call_tail(
            context,
            entries,
            tables,
            entry_id,
            callsite_needs,
            analysis,
            &mut dropped,
        );
    }
    if let Some((dest, recipe)) = derivation.own {
        for &entry_id in &reachable {
            if !dropped.contains(&entry_id) {
                fill_returned_value(&mut entries[entry_id.as_u32() as usize], dest, recipe);
            }
        }
        analysis.reachable_entries.retain(|entry| !dropped.contains(entry));
    }
    for entry in entries.iter_mut() {
        entry.captures.clear();
        entry.physical_captures.clear();
    }
    let value_count = derivation.next_value as usize;
    let mut body = body.edited(value_count);
    super::jobs::record_entry_captures_of(&mut body);
    body
}

struct Derivation<'a> {
    next_value: u32,
    /// The destination this executable was given, and the field it names.
    own: Option<(ValueId, FieldRecipe)>,
    tys: &'a DerivedTys,
}

impl Derivation<'_> {
    fn fresh(&mut self, analysis: &mut ActivationAnalysis, ty: Ty) -> ValueId {
        let value = ValueId::from_u32(self.next_value);
        self.next_value += 1;
        assert_eq!(
            analysis.value_types.push(ty),
            value,
            "an executable's analysis spans the body it derives"
        );
        value
    }

    /// Gives the call that ends `entry_id` the destination it is asked to fill,
    /// and opens the constructor around its result when it has one.
    fn call_tail(
        &mut self,
        context: &NeedContext<'_>,
        entries: &mut Vec<LoweredEntry>,
        tables: &BodyTables,
        entry_id: ControlEntryId,
        callsite_needs: &HashMap<CallSiteId, ExecutableNeed>,
        analysis: &mut ActivationAnalysis,
        dropped: &mut Vec<ControlEntryId>,
    ) {
        let index = entry_id.as_u32() as usize;
        let (value, callsite, dest) = match &entries[index].tail {
            LoweredTail::DirectCall {
                value, callsite, dest, ..
            }
            | LoweredTail::ClosureCall {
                value, callsite, dest, ..
            } => (*value, *callsite, dest.clone()),
            _ => return,
        };
        match callsite_needs.get(&callsite).copied().unwrap_or(ExecutableNeed::Value) {
            ExecutableNeed::Into(_) => {
                analysis.value_types.insert(value, self.tys.nothing);
                match site_of(context, entries, tables, &dest) {
                    Some(site) => self.open_around_call(entries, entry_id, &dest, site, analysis, dropped),
                    None => {
                        let (own, _) = self
                            .own
                            .expect("a call that passes its destination on belongs to an executable that has one");
                        push_destination_arg(&mut entries[index].tail, own);
                    }
                }
            }
            ExecutableNeed::Value | ExecutableNeed::TupleFields(_) => {
                if let (Some((own, recipe)), ControlDestination::Return) = (self.own, &dest) {
                    let resume = self.fill_after_call(entries, entry_id, value, own, recipe);
                    analysis.reachable_entries.push(resume);
                }
            }
        }
    }

    /// `[h | f(t)]` becomes: build the cell with its tail open, give `f` the
    /// destination of that tail, and either hand the cell to this executable's
    /// own destination or return it.
    fn open_around_call(
        &mut self,
        entries: &mut [LoweredEntry],
        entry_id: ControlEntryId,
        dest: &ControlDestination,
        site: super::callsite_needs::IntoSite,
        analysis: &mut ActivationAnalysis,
        dropped: &mut Vec<ControlEntryId>,
    ) {
        let ControlDestination::Deliver(resume) = dest else {
            unreachable!("a call whose result a constructor holds delivers it to an entry");
        };
        let hole = self.fresh(analysis, self.tys.destination);
        let entry = &mut entries[entry_id.as_u32() as usize];
        entry.steps.push(LoweredStep::Open {
            value: site.constructor,
            dest: hole,
            constructor: site.open,
        });
        push_destination_arg(&mut entry.tail, hole);
        match self.own {
            Some((own, recipe)) => {
                entry.steps.push(LoweredStep::Fill {
                    dest: own,
                    value: site.constructor,
                    recipe,
                    mode: OwnershipMode::Transfer,
                });
                set_call_destination(&mut entry.tail, ControlDestination::Return);
                dropped.push(*resume);
            }
            None => entries[resume.as_u32() as usize].steps.clear(),
        }
    }

    /// A call this executable cannot ask to fill: its result is returned, so
    /// the result is filled where it arrives.
    fn fill_after_call(
        &mut self,
        entries: &mut Vec<LoweredEntry>,
        entry_id: ControlEntryId,
        result: ValueId,
        own: ValueId,
        recipe: FieldRecipe,
    ) -> ControlEntryId {
        let span = entries[entry_id.as_u32() as usize].span;
        let resume = ControlEntryId::from_u32(entries.len() as u32);
        entries.push(LoweredEntry {
            span,
            origin: ControlEntryOrigin::DeliveredResume { value: result },
            params: Vec::new(),
            captures: Vec::new(),
            capture_owners: Vec::new(),
            physical_captures: Vec::new(),
            physical_params: Vec::new(),
            steps: vec![LoweredStep::Fill {
                dest: own,
                value: result,
                recipe,
                mode: OwnershipMode::Transfer,
            }],
            tail: LoweredTail::Value {
                value: result,
                dest: ControlDestination::Return,
            },
        });
        set_call_destination(
            &mut entries[entry_id.as_u32() as usize].tail,
            ControlDestination::Deliver(resume),
        );
        resume
    }
}

fn site_of(
    context: &NeedContext<'_>,
    entries: &[LoweredEntry],
    tables: &BodyTables,
    dest: &ControlDestination,
) -> Option<super::callsite_needs::IntoSite> {
    let ControlDestination::Deliver(resume) = dest else {
        return None;
    };
    context.field_site(entries, tables, *resume)
}

/// Where the executable returns `v`, it fills its destination with `v`.
fn fill_returned_value(entry: &mut LoweredEntry, dest: ValueId, recipe: FieldRecipe) {
    if let LoweredTail::Value {
        value,
        dest: ControlDestination::Return,
    } = entry.tail
    {
        entry.steps.push(LoweredStep::Fill {
            dest,
            value,
            recipe,
            mode: OwnershipMode::Transfer,
        });
    }
}

fn push_destination_arg(tail: &mut LoweredTail, destination: ValueId) {
    let (LoweredTail::DirectCall { args, .. } | LoweredTail::ClosureCall { args, .. }) = tail else {
        unreachable!("only a call is given a destination");
    };
    args.push(CallArg {
        value: destination,
        span: crate::source::Span::DUMMY,
        ascription: None,
        ownership: OwnershipMode::Transfer,
    });
}

fn set_call_destination(tail: &mut LoweredTail, destination: ControlDestination) {
    let (LoweredTail::DirectCall { dest, .. } | LoweredTail::ClosureCall { dest, .. }) = tail else {
        unreachable!("only a call delivers to a destination");
    };
    *dest = destination;
}
