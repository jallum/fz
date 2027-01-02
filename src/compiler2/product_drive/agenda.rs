//! The drive owns runnable jobs and outstanding product traversals. A producer
//! yields an exact wait. Its cursor survives until that wait is answered.
use super::super::drive::DependencyKey;
use super::*;
use crate::telemetry::{RawSpanStop1, RawSpanTelemetry, TelemetryExt};
use fz_engine::UnresolvedWait;
use std::time::Duration;

pub(super) type Outcome = DriveOutcome<Job, DependencyKey>;

/// Why the agenda stopped. A product failure and a refusal are built only by
/// `leave`, which is how every such exit reports the refusals standing at it.
pub(super) enum Stop<E> {
    Product(exit::Sealed<E>),
    Dependency(ProductAddress, FatalError),
    Fatal(exit::Sealed<Job>),
    TimedOut {
        jobs_ran: u64,
        pending_jobs: usize,
    },
    Unresolved {
        waits: Vec<UnresolvedWait<Job, DependencyKey>>,
    },
}

impl<E> Stop<E> {
    /// The drive outcome this stop reports, or `None` for a product failure,
    /// which belongs to the request and not to the drive.
    pub(super) fn drive_outcome(&self) -> Option<Outcome> {
        match self {
            Stop::Product(_) => None,
            Stop::Dependency(address, _) => Some(Outcome::DependencyFailed {
                dependency: DependencyKey::Product(address.clone()),
            }),
            Stop::Fatal(job) => Some(Outcome::Fatal { job: job.get().clone() }),
            Stop::TimedOut { jobs_ran, pending_jobs } => Some(Outcome::TimedOut {
                jobs_ran: *jobs_ran,
                pending_jobs: *pending_jobs,
            }),
            Stop::Unresolved { waits } => Some(Outcome::Unresolved { waits: waits.clone() }),
        }
    }
}

/// How a drive failed, before `leave` decides what the failure ends as.
pub(super) enum Failure<E> {
    Product(E),
    Fatal(Job),
}

impl<E> Failure<E> {
    fn kind(&self) -> &'static str {
        match self {
            Failure::Product(_) => "product",
            Failure::Fatal(_) => "fatal",
        }
    }
}

/// Whether the standing refusals are this program's last word at an exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Settled {
    /// No queued work and no suspended request remain, so nothing can still
    /// withdraw a standing refusal.
    Final,
    /// Work or a suspended request remains; a refusal standing now may yet be
    /// withdrawn, so none is reported.
    Unsettled,
    /// Queued source edits are being reconciled before a request; the
    /// request's own drive reports.
    AnotherPrograms,
}

impl Settled {
    fn of_failure<T: RawSpanTelemetry>(
        context: &ExecutionContext<'_, T>,
        reconciling_before_request: bool,
        requests_suspended: bool,
    ) -> Self {
        if reconciling_before_request {
            Settled::AnotherPrograms
        } else if context.world.work_graph.pending_jobs() == 0 && !requests_suspended {
            Settled::Final
        } else {
            Settled::Unsettled
        }
    }

    fn at_quiescence(reconciling_before_request: bool) -> Self {
        if reconciling_before_request {
            Settled::AnotherPrograms
        } else {
            Settled::Final
        }
    }
}

/// Carried by `[fz, compiler2, drive, failed_unsettled]`: a failure left the
/// drive while work remained, so no standing refusal was reported.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct FailedUnsettled {
    pub(crate) failure: &'static str,
}

/// What a failure needs to know to leave through `leave`. It is taken at the
/// top of a turn of the agenda's loop: `step` and `run_job` are never handed
/// the suspended requests, so the count cannot change before either fails.
#[derive(Clone, Copy)]
struct Exit {
    scope: Option<ProductScope>,
    reconciling_before_request: bool,
    requests_suspended: bool,
}

impl Exit {
    fn failed<T: RawSpanTelemetry, E>(
        self,
        context: &mut ExecutionContext<'_, T>,
        failure: Failure<E>,
    ) -> Result<(), Stop<E>> {
        let settled = Settled::of_failure(context, self.reconciling_before_request, self.requests_suspended);
        let tel = context.telemetry;
        leave(context, tel, self.scope, settled, Some(failure))
    }

    /// Leaves on a failed job. Its own answer is unknown, so the refusals
    /// standing now are never the program's last word.
    fn job_failed<T: RawSpanTelemetry, E>(
        self,
        context: &mut ExecutionContext<'_, T>,
        failure: Failure<E>,
    ) -> Result<(), Stop<E>> {
        let settled = if self.reconciling_before_request {
            Settled::AnotherPrograms
        } else {
            Settled::Unsettled
        };
        let tel = context.telemetry;
        leave(context, tel, self.scope, settled, Some(failure))
    }
}

pub(super) use exit::leave;

/// The only way out of the agenda with a product failure or a refusal. At a
/// `Final` exit the standing refusals are reported and name the stop, ahead of
/// the failure whose own diagnostic was already emitted.
mod exit {
    use super::*;

    /// A value only `leave` can wrap: the field is private to this module, so
    /// no other code can name a `Stop::Product` or `Stop::Fatal`.
    pub(in super::super) struct Sealed<X>(X);

    impl<X> Sealed<X> {
        pub(in super::super) fn get(&self) -> &X {
            &self.0
        }

        pub(in super::super) fn into_inner(self) -> X {
            self.0
        }
    }

    pub(in super::super) fn leave<T: RawSpanTelemetry, E>(
        context: &mut ExecutionContext<'_, T>,
        tel: &T,
        scope: Option<ProductScope>,
        settled: Settled,
        failure: Option<Failure<E>>,
    ) -> Result<(), Stop<E>> {
        match settled {
            Settled::Final => {
                if let Some(job) = context.report_standing_refusals(scope) {
                    return Err(Stop::Fatal(Sealed(job)));
                }
            }
            Settled::Unsettled => {
                if let Some(failure) = &failure {
                    tel.raw_event1(
                        &["fz", "compiler2", "drive", "failed_unsettled"],
                        &FailedUnsettled {
                            failure: failure.kind(),
                        },
                    );
                }
            }
            Settled::AnotherPrograms => {}
        }
        match failure {
            None => Ok(()),
            Some(Failure::Product(error)) => Err(Stop::Product(Sealed(error))),
            Some(Failure::Fatal(job)) => Err(Stop::Fatal(Sealed(job))),
        }
    }
}

/// Reconcile queued source edits before reading a retained root, and finish
/// their queued effects before delivering the requested product.
#[derive(Default)]
pub(super) struct AgendaPolicy {
    pub before: bool,
    pub after: bool,
    pub timeout: Option<Duration>,
}

struct Requests<'t, T: crate::telemetry::Telemetry> {
    active: Option<(Traversal, ProductDriver<'t, T>)>,
    suspended: Vec<Traversal>,
}

impl<'t, T: RawSpanTelemetry> Requests<'t, T> {
    fn next(
        &mut self,
        context: &mut ExecutionContext<'_, T>,
        tel: &'t T,
        owner: Option<&mut ProductDriver<'_, T>>,
    ) -> bool {
        let Some(sessions) = context.product_sessions.as_deref_mut() else {
            return false;
        };
        let mut ready = self
            .suspended
            .iter()
            .position(|task| task.ready(context.world, tel, sessions))
            .map(|index| self.suspended.remove(index));
        while ready.is_none() {
            let Some(address) = sessions.next_request() else { break };
            if !self
                .suspended
                .iter()
                .any(|task| task.scope == address.scope && task.key == address.key)
            {
                ready = Some(Traversal::new(address.scope, address.key));
            }
        }
        let Some(task) = ready else {
            return false;
        };
        sessions.account_work(owner, context.world.work_ledger());
        let (session, _) = sessions.take(task.scope);
        self.active = Some((task, ProductDriver::with_shared_session(tel, session)));
        true
    }

    fn release(&mut self, context: &mut ExecutionContext<'_, T>, complete: bool) {
        let (mut task, mut active) = self.active.take().expect("selected request");
        if complete {
            task.finish(&mut active, context.world, context.telemetry);
        }
        let sessions = context.product_sessions.as_deref_mut().expect("retained product");
        sessions.account_work(Some(&mut active), context.world.work_ledger());
        sessions.restore(active.into_session());
        if !complete {
            self.suspended.push(task);
        }
    }

    /// Ends the suspended requests for a root's product that no job asks for
    /// any more: the source that used it changed. A program product is also
    /// asked for by other requests, so it stays.
    fn drop_unasked(&mut self, context: &mut ExecutionContext<'_, T>) {
        let Some(sessions) = context.product_sessions.as_deref() else {
            return;
        };
        let (asked, unasked): (Vec<_>, Vec<_>) = std::mem::take(&mut self.suspended)
            .into_iter()
            .partition(|task| task.scope == ProductScope::Program || sessions.is_requested(&task.address()));
        self.suspended = asked;
        for task in unasked {
            Self::close(context, task);
        }
    }

    fn cancel(&mut self, context: &mut ExecutionContext<'_, T>) {
        if self.active.is_some() {
            self.release(context, false);
        }
        for task in std::mem::take(&mut self.suspended) {
            let address = Self::close(context, task);
            let sessions = context.product_sessions.as_deref_mut().expect("retained product");
            sessions.retry_request(address);
        }
    }

    fn close(context: &mut ExecutionContext<'_, T>, mut task: Traversal) -> ProductAddress {
        let sessions = context.product_sessions.as_deref_mut().expect("retained product");
        let (session, _) = sessions.take(task.scope);
        let mut active = ProductDriver::with_shared_session(context.telemetry, session);
        task.finish(&mut active, context.world, context.telemetry);
        sessions.restore(active.into_session());
        task.address()
    }
}

enum Step {
    Continue,
    Blocked,
    Produced(ProductValue),
    Failed,
    Budget,
}

fn step<T: RawSpanTelemetry>(
    context: &mut ExecutionContext<'_, T>,
    task: &mut Traversal,
    driver: &mut ProductDriver<'_, T>,
    requests: &mut u64,
    budget: u64,
    pull: &mut impl FnMut(&mut World, &mut ProductDriver<'_, T>, &ProductKey) -> PullOutcome,
) -> Step {
    if let Some(sessions) = context.product_sessions.as_deref_mut() {
        sessions.drain_active_movements(task.scope, &mut driver.session_mut());
    }
    task.prepare(driver, context.world);
    if task.waiting_on().is_some() {
        return Step::Blocked;
    }
    let outcome = if let Some(key) = task.external() {
        let address = ProductAddress::in_session(ProductScope::Program, key.clone());
        let sessions = context
            .product_sessions
            .as_deref_mut()
            .expect("program product uses a retained session");
        sessions.observe(&address);
        driver.link_external(sessions.program_handle());
        let Some(value) = sessions.product(&address) else {
            return Step::Blocked;
        };
        Some(PullOutcome::Produced(value))
    } else if task
        .resumed_intermediate_owner()
        .is_some_and(|owner| driver.product_is_current(owner))
    {
        None
    } else {
        if *requests >= budget {
            return Step::Budget;
        }
        *requests += 1;
        Some(pull(context.world, driver, task.selected()))
    };
    if let Some(sessions) = context.product_sessions.as_deref_mut() {
        sessions.sync_subscriptions(task.scope, &mut driver.session_mut());
        let changes = sessions.take_product_changes(task.scope, context.world.types());
        context.apply_product_changes(changes);
    }
    if task.reconcile(driver, context.world) {
        return Step::Continue;
    }
    match outcome {
        Some(PullOutcome::Produced(value)) if task.selected() == &task.key => Step::Produced(value),
        None | Some(PullOutcome::Produced(_)) => {
            task.produced(driver, context.world);
            Step::Continue
        }
        Some(PullOutcome::Waiting(waits)) => {
            task.wait(driver, context.world, waits);
            Step::Continue
        }
        Some(PullOutcome::Failed) => Step::Failed,
    }
}

fn run_job<T: RawSpanTelemetry, E: ProductDriveError>(
    context: &mut ExecutionContext<'_, T>,
    (job, cause): (Job, super::super::work_start::JobStartCause),
    selection: Option<(&mut Traversal, &mut ProductDriver<'_, T>)>,
    child: bool,
    standalone: bool,
    fact_budget: u64,
    exit: Exit,
) -> Result<(), Stop<E>> {
    let tel = context.telemetry;
    let span = super::super::drive::start_job_span(tel, &job, &cause);
    let effects = match super::super::jobs::run(context, &job) {
        Ok(effects) => effects,
        Err(error) => {
            span.exception();
            context.world.work_graph.set_aside_failed((job.clone(), cause));
            if let Some((task, _)) = selection.as_ref() {
                if child {
                    return Err(Stop::Dependency(task.address(), error));
                }
                if let Some(fact) = task.waiting_on() {
                    let failure = E::job_failed(context.world, tel, task.scope, fact, &job, error);
                    return exit.job_failed(context, Failure::Product(failure));
                }
            }
            return exit.job_failed(context, Failure::Fatal(job));
        }
    };
    let completion = context.complete_job(job, effects);
    super::super::drive::stop_job_span(span);
    if let Some((task, driver)) = selection {
        if context.product_sessions.is_none() {
            driver.apply_fact_movements(&delivered_facts(&completion.step.movements));
        }
        if let Some(fact) = task.count_job(fact_budget) {
            if standalone {
                return Err(Stop::Dependency(task.address(), FatalError));
            }
            let failure = E::fact_wait_budget_exceeded(context.world, tel, driver.session().scope(), fact_budget, fact);
            return exit.failed(context, Failure::Product(failure));
        }
    }
    Ok(())
}

pub(super) fn run<'t, T: RawSpanTelemetry, E: ProductDriveError>(
    context: &mut ExecutionContext<'_, T>,
    tel: &'t T,
    mut target: Option<(Traversal, &mut ProductDriver<'t, T>)>,
    policy: AgendaPolicy,
    budget: u64,
    fact_budget: u64,
    mut pull: impl FnMut(&mut World, &mut ProductDriver<'_, T>, &ProductKey) -> PullOutcome,
) -> Result<Option<ProductValue>, Stop<E>> {
    let mut pending = Requests {
        active: None,
        suspended: Vec::new(),
    };
    let mut before = policy.before;
    let mut value = None;
    let mut requests = 0;
    let mut jobs_ran = 0;
    let spend = super::cpu_spend::DriveSpend::begin();
    let scope = target.as_ref().map(|(task, _)| task.scope);
    let standalone = target.is_none();
    let span = tel.raw_span0_1::<Outcome>(&["fz", "compiler2", "drive"]);
    context.world.clear_reported_warnings();
    let result = (|| loop {
        if policy.timeout.is_some_and(|limit| spend.reached(limit)) && context.world.work_graph.pending_jobs() > 0 {
            tel.raw_event1(&["fz", "compiler2", "drive", "timed_out"], &policy.timeout);
            return Err(Stop::TimedOut {
                jobs_ran,
                pending_jobs: context.world.work_graph.pending_jobs(),
            });
        }
        let child = pending.active.is_some();
        let primary = !before && value.is_none();
        let exit = Exit {
            scope,
            reconciling_before_request: before && !standalone,
            requests_suspended: !pending.suspended.is_empty(),
        };
        let mut selection = match pending.active.as_mut() {
            Some((task, driver)) => Some((task, driver)),
            None if primary => target.as_mut().map(|(task, driver)| (task, &mut **driver)),
            None => None,
        };
        if let Some((task, driver)) = selection.as_mut() {
            let outcome = step(context, task, driver, &mut requests, budget, &mut pull);
            match outcome {
                Step::Continue => continue,
                Step::Blocked => {}
                Step::Produced(product) => {
                    if child {
                        pending.release(context, true);
                    } else {
                        value = Some(product);
                        if !policy.after {
                            break Ok(());
                        }
                    }
                    continue;
                }
                Step::Failed if child => return Err(Stop::Dependency(task.address(), FatalError)),
                Step::Failed => {
                    let failure = E::product_failed(context.world, tel, task.scope, task.selected());
                    return exit.failed(context, Failure::Product(failure));
                }
                Step::Budget => {
                    let Some(scope) = scope else {
                        return Err(Stop::Dependency(task.address(), FatalError));
                    };
                    let failure = E::request_budget_exhausted(context.world, tel, scope, budget, task.last_wait());
                    return exit.failed(context, Failure::Product(failure));
                }
            }
        }

        let mut job = context.world.pop_runnable(tel);
        if child && job.is_none() {
            let (task, driver) = selection.as_mut().unwrap();
            task.demand(context.world, driver);
            job = context.world.pop_runnable(tel);
            if job.is_none() {
                pending.release(context, false);
                continue;
            }
        }
        if let Some((job, cause)) = job {
            run_job(context, (job, cause), selection, child, standalone, fact_budget, exit)?;
            jobs_ran += 1;
            continue;
        }
        if pending.next(context, tel, target.as_mut().map(|(_, driver)| &mut **driver)) {
            continue;
        }
        // A demand can park its producer on a gate without starting a job.
        // Let the drain see that gate before it declares the work stuck.
        if primary
            && let Some((task, driver)) = target.as_mut()
            && task.demand(context.world, driver) > 0
        {
            continue;
        }
        pending.drop_unasked(context);
        let task = target.as_ref().filter(|_| primary).map(|(task, _)| task);
        if standalone || task.is_some() || !pending.suspended.is_empty() {
            let questions = pending
                .suspended
                .iter()
                .chain(task)
                .flat_map(Traversal::settled_questions)
                .cloned()
                .collect::<Vec<_>>();
            if context.settle_waits(&questions) {
                continue;
            }
            let asked = pending
                .suspended
                .iter()
                .chain(task)
                .flat_map(Traversal::fact_questions)
                .map(FactUse::fact)
                .cloned()
                .collect::<Vec<_>>();
            if context.world.retry_failed(standalone, asked) > 0 {
                continue;
            }
        }
        let settled = Settled::at_quiescence(exit.reconciling_before_request);
        leave::<_, E>(context, tel, scope, settled, None)?;
        if let Some(stuck) = pending.suspended.first().or(task) {
            context.report_unresolved_waits_with(|scope| {
                pending
                    .suspended
                    .iter()
                    .chain(task)
                    .filter(|t| t.scope == *scope)
                    .flat_map(|t| t.fact_questions().cloned())
                    .collect()
            });
            if !pending.suspended.is_empty() {
                return Err(Stop::Dependency(stuck.address(), FatalError));
            }
            let fact = stuck.waiting_on().expect("no producer for the requested fact");
            return leave(
                context,
                tel,
                scope,
                settled,
                Some(Failure::Product(E::no_ready_producer(stuck.scope, fact))),
            );
        }
        if before {
            before = false;
            continue;
        }
        if standalone {
            context.world.work_graph.assert_every_blocked_job_is_waited();
            if context.world.work_graph.has_unresolved() {
                return Err(Stop::Unresolved {
                    waits: context.report_unresolved_waits(),
                });
            }
        }
        break Ok(());
    })();
    pending.cancel(context);
    if let Some(sessions) = context.product_sessions.as_deref_mut() {
        sessions.account_work(
            target.as_mut().map(|(_, driver)| &mut **driver),
            context.world.work_ledger(),
        );
    }
    if let Some((task, driver)) = target.as_mut() {
        task.finish(driver, context.world, tel);
        ProductDriveReport { requests, budget }.report(tel, &task.key);
    }
    let session = target.as_ref().map(|(_, driver)| driver.session());
    let backend = match (value.as_ref(), scope, session.as_ref()) {
        (Some(ProductValue::RootBackendProduct(program)), _, _) => Some(program.as_ref()),
        (Some(ProductValue::NativeProgram(_)), Some(ProductScope::Root(root)), Some(session)) => {
            match session.memo().get(&ProductKey::RootBackendProduct(root)) {
                Some(ProductValue::RootBackendProduct(program)) => Some(program.as_ref()),
                _ => None,
            }
        }
        _ => None,
    };
    context.flush_reported_warnings(scope, backend);
    let outcome = match &result {
        Ok(()) => Outcome::Resolved,
        Err(stop) => match stop.drive_outcome() {
            Some(outcome) => outcome,
            None => {
                span.exception();
                return result.map(|()| value);
            }
        },
    };
    tel.raw_event1(
        &["fz", "compiler2", "drive", "cpu"],
        &super::cpu_spend::DriveCpu(spend.cpu()),
    );
    span.stop1(&outcome);
    result.map(|()| value)
}
