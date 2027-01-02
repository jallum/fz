//! What a return nobody is still working on says to its readers.
//!
//! An activation whose return is open stores why, beside whatever value it has
//! so far. Most reasons speak for themselves: the walk never learned something.
//! One does not. A function that passes on what an open callee returns is open
//! too, and stores only that the callee is. When functions call each other in a
//! cycle, each is open because the next one is, and no answer of one alone can
//! say that nothing more comes. Such a cycle is settled here and nowhere else,
//! by looking at all of it at once: when none of the functions it reaches is
//! still being derived, and none is open for anything but another of them, their
//! answers can no longer change. No call into the cycle ever returns more than
//! it did.

use super::super::body::CallSiteId;
use super::super::semantic::{
    CallSiteSummary, CallTargetSummary, NoReturnWhy, PathResult, SettledCallSite, UnknownWhy,
};
use super::super::types::Ty;
use super::{ActivationKey, CallSiteKey, DependencyKey, Diagnostic, FactKey, HashSet, World};
use crate::diag::codes;
use crate::telemetry::{Telemetry, TelemetryExt as _};

/// The return of an activation nobody is still deriving.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConcludedReturn {
    /// Every call that returns gives a value of this type. Paths that end in a
    /// call cycle nobody can leave may stand beside the ones that gave it.
    Value(Ty),
    /// The activation proved that no call of it returns.
    NeverReturns(NoReturnWhy),
    /// Every path of the activation ends in a call cycle nobody can leave.
    /// This is a statement about every function of the cycle, so no activation
    /// stores it as its answer: it is drawn when it is asked for, and it is
    /// forgotten as soon as one of them is analysed again.
    NoBaseCase,
}

impl ConcludedReturn {
    /// The type of the value, when any call returns one.
    pub(crate) fn value(self) -> Option<Ty> {
        match self {
            ConcludedReturn::Value(ty) => Some(ty),
            ConcludedReturn::NeverReturns(_) | ConcludedReturn::NoBaseCase => None,
        }
    }
}

/// What keeps a return from being all there is to know.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Unanswered {
    /// The activation that holds the reason; `None` when the call that asked
    /// holds it itself.
    activation: Option<ActivationKey>,
    /// What stands there; `None` when it has not concluded.
    answer: Option<PathResult>,
}

impl World {
    /// The return of `key`, for a reader that found it concluded.
    pub(crate) fn conclude_return(
        &mut self,
        tel: &impl Telemetry,
        key: &ActivationKey,
    ) -> Result<ConcludedReturn, Unanswered> {
        let answer = self.project_activation_return(key);
        if let Some(PathResult::NeverReturns(why)) = answer {
            return Ok(ConcludedReturn::NeverReturns(why));
        }
        if answer.is_none_or(|answer| answer.open().is_some()) {
            let members = self.prove_open_paths_end(vec![key.clone()])?;
            self.keep_proof(tel, members);
        }
        let value = answer.and_then(PathResult::value_so_far);
        Ok(value.map_or(ConcludedReturn::NoBaseCase, ConcludedReturn::Value))
    }

    /// Proves that no open path of the `asked` ever answers more, by following
    /// the returns those paths pass on and looking for one that is open for a
    /// reason of its own. Finding none, every open path reached passes on only
    /// what others return, and ends at one that has said all it will or comes
    /// back around. The proof is about each activation alike, so it answers
    /// with all it newly covers.
    ///
    /// A value beside an open path changes nothing here. Whoever read that
    /// value has used it, and its own answer says what came of it; the open
    /// path may still hold another.
    fn prove_open_paths_end(&self, asked: Vec<ActivationKey>) -> Result<Vec<ActivationKey>, Unanswered> {
        let mut pending = asked;
        let mut seen = HashSet::default();
        let mut members = Vec::new();
        while let Some(key) = pending.pop() {
            if self.is_proven_closed(&key) || !seen.insert(key.clone()) {
                continue;
            }
            match self.settled_open_reason(&key)? {
                None => {}
                Some(UnknownWhy::PartnerRead) => {
                    pending.extend(self.open_callees_of(&key)?);
                    members.push(key);
                }
                Some(why) => {
                    return Err(Unanswered {
                        activation: Some(key),
                        answer: Some(PathResult::Unknown(why)),
                    });
                }
            }
        }
        Ok(members)
    }

    /// Why the return of `key` is open, `None` when nothing of it is. An
    /// activation still being derived, or never analysed, has not said.
    fn settled_open_reason(&self, key: &ActivationKey) -> Result<Option<UnknownWhy>, Unanswered> {
        self.activations
            .get(key)
            .filter(|slot| {
                slot.has_answered()
                    && self
                        .work_graph
                        .facts()
                        .is_locally_settled(&DependencyKey::Fact(FactKey::ReturnType(key.clone())))
            })
            .map(|slot| slot.return_open())
            .ok_or_else(|| Unanswered {
                activation: Some(key.clone()),
                answer: None,
            })
    }

    /// Whether an earlier proof covers `key`. A settled return is one nothing
    /// behind it can move any more, so no function the proof stands on is
    /// waiting to run again.
    fn is_proven_closed(&self, key: &ActivationKey) -> bool {
        self.activations.is_proven_closed(key) && self.fact_is_settled(&FactKey::ReturnType(key.clone()))
    }

    fn keep_proof(&mut self, tel: &impl Telemetry, members: Vec<ActivationKey>) {
        if members.is_empty() {
            return;
        }
        tel.raw_event1(&["fz", "compiler2", "return_type", "closed"], &members);
        self.activations.keep_proof(members);
    }

    /// The callees whose open returns left the return of `key` open, out of the
    /// calls its last analysis made.
    fn open_callees_of(&self, key: &ActivationKey) -> Result<Vec<ActivationKey>, Unanswered> {
        let callsites = self
            .activation_analysis(key)
            .into_iter()
            .flat_map(|analysis| &analysis.callsites)
            .filter_map(|&callsite| {
                self.callsite_summary(&CallSiteKey {
                    activation: key.clone(),
                    callsite,
                })
            });
        let callees: Vec<_> = callsites
            .flat_map(|summary| &summary.targets)
            .filter_map(CallTargetSummary::open_callee)
            .cloned()
            .collect();
        if callees.is_empty() {
            return Err(Unanswered {
                activation: Some(key.clone()),
                answer: Some(PathResult::Unknown(UnknownWhy::PartnerRead)),
            });
        }
        Ok(callees)
    }

    /// The callsite with every return it names known: a type, or `none` where
    /// it is proven that the call never returns.
    ///
    /// `summary` is of a callsite the caller's last analysis resolved. What such
    /// a call answers joins what each of its targets does, so when nothing of
    /// the answer is open, nothing of a target's return is either.
    pub(crate) fn settle_callsite(
        &mut self,
        tel: &impl Telemetry,
        summary: CallSiteSummary,
    ) -> Result<SettledCallSite, Unanswered> {
        let members = self.prove_answer_whole(summary.return_ty, &summary.targets)?;
        self.keep_proof(tel, members);
        let none = self.types.none();
        Ok(summary.settled(|answer| answer.value_so_far().unwrap_or(none)))
    }

    /// A field can use a recursive call's value only when the whole answer is known.
    pub(crate) fn proven_call_value(&self, summary: &CallSiteSummary) -> Option<Ty> {
        self.prove_answer_whole(summary.return_ty, &summary.targets).ok()?;
        summary.return_ty.value_so_far()
    }

    /// Proves that `answer`, which `targets` gave a call, is all that will be
    /// answered. What it newly proved of a call cycle on the way.
    fn prove_answer_whole<'a>(
        &self,
        answer: PathResult,
        targets: impl IntoIterator<Item = &'a CallTargetSummary>,
    ) -> Result<Vec<ActivationKey>, Unanswered> {
        let callees: Vec<_> = targets
            .into_iter()
            .filter_map(CallTargetSummary::open_callee)
            .cloned()
            .collect();
        match answer.open() {
            None => Ok(Vec::new()),
            Some(UnknownWhy::PartnerRead) if !callees.is_empty() => self.prove_open_paths_end(callees),
            Some(_) => Err(Unanswered::by_the_call(answer)),
        }
    }

    /// The return of `key` for a person to read.
    pub(crate) fn return_text(&mut self, key: &ActivationKey) -> String {
        let value = self.activation_return(key).and_then(PathResult::value_so_far);
        self.answered_text(value, self.prove_open_paths_end(vec![key.clone()]).err())
    }

    /// What `targets` answered a call, for a person to read.
    pub(crate) fn answer_text<'a>(
        &self,
        answer: PathResult,
        targets: impl IntoIterator<Item = &'a CallTargetSummary>,
    ) -> String {
        self.answered_text(answer.value_so_far(), self.prove_answer_whole(answer, targets).err())
    }

    /// `none` is a proven answer and a type alone is a whole one, so an answer
    /// that is open never prints as either.
    fn answered_text(&self, value: Option<Ty>, unanswered: Option<Unanswered>) -> String {
        let value = value.map(|ty| self.types.display(&ty));
        match (value, unanswered.map(|unanswered| unanswered.reason())) {
            (Some(value), None) => value,
            (None, None) => "none".to_string(),
            (Some(value), Some(reason)) => format!("{value} so far, the rest unknown ({reason})"),
            (None, Some(reason)) => format!("unknown ({reason})"),
        }
    }

    /// The error of compiling `caller` while the return of its call at
    /// `callsite` is open.
    pub(crate) fn unanswered_call(
        &self,
        caller: &ActivationKey,
        callsite: CallSiteId,
        unanswered: &Unanswered,
    ) -> Diagnostic {
        let holder = match &unanswered.activation {
            Some(callee) => format!("the return of {}", self.activation_label(callee)),
            None => "what this call returns".to_string(),
        };
        Diagnostic::error(
            codes::ARTIFACT_INCOMPLETE_SEMANTIC_PLAN,
            format!(
                "compiler2 cannot compile {}: {holder} is not known ({})",
                self.activation_label(caller),
                unanswered.reason(),
            ),
            callsite.span(),
        )
        .with_label("the compiler finished without learning what this call returns")
    }

    /// The error of compiling an activation whose own return is open.
    pub(crate) fn unanswered_return(&self, key: &ActivationKey, unanswered: &Unanswered) -> Diagnostic {
        let holder = unanswered.activation.as_ref().unwrap_or(key);
        Diagnostic::error(
            codes::ARTIFACT_INCOMPLETE_SEMANTIC_PLAN,
            format!(
                "compiler2 cannot compile {}: the return of {} is not known ({})",
                self.activation_label(key),
                self.activation_label(holder),
                unanswered.reason(),
            ),
            self.function_definition(key.function).1.name_span,
        )
    }

    /// An activation as a person reads it: its function and the types it was
    /// called with.
    fn activation_label(&self, key: &ActivationKey) -> String {
        let function = self.function_ref(key.function);
        let inputs: Vec<_> = self
            .types
            .arrow_params(&key.arrow)
            .iter()
            .map(|ty| self.types.display(ty))
            .collect();
        format!(
            "`{}/{}` called with ({})",
            function.display_name(),
            function.arity,
            inputs.join(", ")
        )
    }
}

impl Unanswered {
    /// The call that asked is open for a reason of its own.
    pub(crate) fn by_the_call(answer: PathResult) -> Self {
        Self {
            activation: None,
            answer: Some(answer),
        }
    }

    fn reason(&self) -> String {
        let Some(answer) = self.answer else {
            return "still being derived".to_string();
        };
        match answer.open().map_or(answer, PathResult::Unknown).kind() {
            (kind, "") => kind.to_string(),
            (kind, why) => format!("{kind}: {why}"),
        }
    }
}

#[cfg(test)]
#[path = "return_proof_test.rs"]
mod return_proof_test;
