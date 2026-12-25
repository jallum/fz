//! What a return nobody is still working on says to its readers.
//!
//! An activation that has no value for its return stores why. Most reasons
//! speak for themselves: a proof that it never returns, or something the walk
//! never learned. One does not. An activation that only passes on what a
//! callee returns stores that the callee had no value, and so does the callee
//! when the two call each other. Such a cycle is settled here, by looking at
//! all of it at once: when none of the functions it reaches is still being
//! derived, none has a value, and none is waiting for anything but another of
//! them, their answers can no longer change. No call into the cycle ever
//! returns.

use super::super::body::CallSiteId;
use super::super::semantic::{
    CallSiteSummary, CallTargetSummary, NoReturnWhy, PathResult, SettledCallSite, SettledTarget, UnknownWhy,
};
use super::super::types::Ty;
use super::{ActivationKey, DependencyKey, Diagnostic, FactKey, HashSet, Job, World};
use crate::diag::codes;
use crate::telemetry::{Telemetry, TelemetryExt as _};

/// The return of an activation nobody is still deriving.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConcludedReturn {
    Value(Ty),
    /// The activation proved that no call of it returns.
    NeverReturns(NoReturnWhy),
    /// Every path of the activation ends in a call cycle nobody can leave.
    /// This is a statement about every function of the cycle, so no activation
    /// stores it as its answer: it is drawn when it is asked for, and it is
    /// forgotten as soon as any activation is analysed again.
    NoBaseCase,
}

/// What keeps a missing return from being a proof that there is none.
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
        match self.project_activation_return(key) {
            Some(PathResult::Value(ty)) => Ok(ConcludedReturn::Value(ty)),
            Some(PathResult::NeverReturns(why)) => Ok(ConcludedReturn::NeverReturns(why)),
            Some(PathResult::Unknown(_) | PathResult::Awaited) | None => {
                let members = self.prove_no_base_case(vec![key.clone()])?;
                self.keep_proof(tel, members);
                Ok(ConcludedReturn::NoBaseCase)
            }
        }
    }

    /// Follows the returns `asked` pass on, looking for one that is open for a
    /// reason of its own. Finding none proves that nothing reached can ever
    /// answer a value: every activation reached passes on only what others
    /// return, and each of those paths ends at one that never returns or comes
    /// back around. The proof is about each of them alike, so it answers with
    /// all it newly covers.
    ///
    /// An activation with a value ends the search too. A reader of that value
    /// has already used it, and its own answer says what came of it.
    fn prove_no_base_case(&self, asked: Vec<ActivationKey>) -> Result<Vec<ActivationKey>, Unanswered> {
        let mut pending = asked;
        let mut seen = HashSet::default();
        let mut members = Vec::new();
        while let Some(key) = pending.pop() {
            if self.has_no_base_case(&key) || !seen.insert(key.clone()) {
                continue;
            }
            let concluded = self
                .work_graph
                .facts()
                .is_locally_settled(&DependencyKey::Fact(FactKey::ReturnType(key.clone())));
            if concluded && self.has_activation_return(&key) {
                continue;
            }
            let answer = concluded.then(|| self.activations.get(&key)?.why_no_value()).flatten();
            match answer {
                Some(PathResult::Value(_) | PathResult::NeverReturns(_)) => {}
                Some(PathResult::Unknown(UnknownWhy::PartnerRead)) => {
                    pending.extend(self.returns_read_by(&key));
                    members.push(key);
                }
                Some(PathResult::Unknown(_) | PathResult::Awaited) | None => {
                    return Err(Unanswered {
                        activation: Some(key),
                        answer,
                    });
                }
            }
        }
        Ok(members)
    }

    /// Whether an earlier proof covers `key`. A settled return is one nothing
    /// behind it can move any more, so no function the proof stands on is
    /// waiting to run again.
    fn has_no_base_case(&self, key: &ActivationKey) -> bool {
        self.activations.has_no_base_case(key) && self.fact_is_settled(&FactKey::ReturnType(key.clone()))
    }

    fn keep_proof(&mut self, tel: &impl Telemetry, members: Vec<ActivationKey>) {
        if members.is_empty() {
            return;
        }
        tel.raw_event1(&["fz", "compiler2", "return_type", "no_base_case"], &members);
        self.activations.keep_no_base_case(members);
    }

    /// The activations whose returns the last analysis of `key` read.
    fn returns_read_by(&self, key: &ActivationKey) -> Vec<ActivationKey> {
        self.work_graph
            .reads(&Job::AnalyzeActivation(key.clone()))
            .filter_map(|read| match read.fact().fact()? {
                FactKey::ReturnType(callee) => Some(callee.clone()),
                _ => None,
            })
            .collect()
    }

    /// The callsite with every return it names known: a type, or `none` where
    /// it is proven that the call never returns.
    pub(crate) fn settle_callsite(
        &mut self,
        tel: &impl Telemetry,
        summary: CallSiteSummary,
    ) -> Result<SettledCallSite, Unanswered> {
        let callees: Vec<_> = summary
            .targets
            .iter()
            .filter_map(|target| target.activation.clone())
            .collect();
        let return_ty = self.settle_answer(tel, summary.return_ty, &callees)?;
        let targets = summary
            .targets
            .into_iter()
            .map(|target| self.settle_target(tel, target))
            .collect::<Result<_, _>>()?;
        Ok(SettledCallSite {
            targets,
            return_ty,
            last_resort: summary.last_resort,
        })
    }

    fn settle_target(&mut self, tel: &impl Telemetry, target: CallTargetSummary) -> Result<SettledTarget, Unanswered> {
        let return_ty = self.settle_answer(tel, target.return_ty, target.activation.as_slice())?;
        Ok(target.with_return(return_ty))
    }

    /// The type of a settled answer that `callees` gave. An answer that only
    /// says its callees had none holds what they hold now.
    pub(crate) fn settle_answer(
        &mut self,
        tel: &impl Telemetry,
        answer: PathResult,
        callees: &[ActivationKey],
    ) -> Result<Ty, Unanswered> {
        if let PathResult::Value(ty) = answer {
            return Ok(ty);
        }
        let members = self.prove_never_returns(answer, callees)?;
        self.keep_proof(tel, members);
        Ok(self.types.none())
    }

    /// Proves that `answer`, which `callees` gave and which is no value, says
    /// that there is none. What it newly proved of a call cycle on the way.
    fn prove_never_returns(
        &self,
        answer: PathResult,
        callees: &[ActivationKey],
    ) -> Result<Vec<ActivationKey>, Unanswered> {
        match answer {
            PathResult::NeverReturns(_) => Ok(Vec::new()),
            PathResult::Unknown(UnknownWhy::PartnerRead) if !callees.is_empty() => {
                // A callee with a value is one this call was never told of.
                match callees.iter().find(|callee| self.has_activation_return(callee)) {
                    Some(callee) => Err(Unanswered {
                        activation: Some(callee.clone()),
                        answer: self.activation_return(callee),
                    }),
                    None => self.prove_no_base_case(callees.to_vec()),
                }
            }
            PathResult::Value(_) | PathResult::Unknown(_) | PathResult::Awaited => Err(Unanswered {
                activation: None,
                answer: Some(answer),
            }),
        }
    }

    /// The return of `key` for a person to read.
    pub(crate) fn return_text(&self, key: &ActivationKey) -> String {
        match self.activation_return(key) {
            Some(PathResult::Value(ty)) => self.types.display(&ty),
            _ => no_value_text(self.prove_no_base_case(vec![key.clone()]).err()),
        }
    }

    /// What `callees` answered a call, for a person to read.
    pub(crate) fn answer_text<'a>(
        &self,
        answer: PathResult,
        callees: impl IntoIterator<Item = &'a CallTargetSummary>,
    ) -> String {
        if let PathResult::Value(ty) = answer {
            return self.types.display(&ty);
        }
        let callees: Vec<_> = callees
            .into_iter()
            .filter_map(|target| target.activation.clone())
            .collect();
        no_value_text(self.prove_never_returns(answer, &callees).err())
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

/// `none` is a proven answer, so an answer nobody knows never prints as it.
fn no_value_text(unanswered: Option<Unanswered>) -> String {
    match unanswered {
        None => "none".to_string(),
        Some(unanswered) => format!("unknown ({})", unanswered.reason()),
    }
}

impl Unanswered {
    fn reason(&self) -> String {
        let Some(answer) = self.answer else {
            return "still being derived".to_string();
        };
        match answer.kind() {
            (kind, "") => kind.to_string(),
            (kind, why) => format!("{kind}: {why}"),
        }
    }
}

#[cfg(test)]
#[path = "return_proof_test.rs"]
mod return_proof_test;
