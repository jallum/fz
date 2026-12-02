//! The drive owns runnable jobs and outstanding product traversals. A producer
//! yields an exact wait. Its cursor survives until that wait is answered.
use super::super::drive::DependencyKey;
use super::*;
use crate::telemetry::{RawSpanStop1, RawSpanTelemetry, TelemetryExt};
use std::time::{Duration, Instant};

pub(super) type Outcome = DriveOutcome<Job, DependencyKey>;
pub(super) enum Stop<E> {
    Product(E),
    Dependency(ProductAddress, FatalError),
    Agenda(Outcome),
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

    fn cancel(&mut self, context: &mut ExecutionContext<'_, T>) {
        if self.active.is_some() {
            self.release(context, false);
        }
        for mut task in self.suspended.drain(..) {
            let sessions = context.product_sessions.as_deref_mut().expect("retained product");
            let (session, _) = sessions.take(task.scope);
            let mut active = ProductDriver::with_shared_session(context.telemetry, session);
            task.finish(&mut active, context.world, context.telemetry);
            sessions.restore(active.into_session());
            sessions.retry_request(ProductAddress::in_session(task.scope, task.key));
        }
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
        PullOutcome::Produced(value)
    } else {
        if *requests >= budget {
            return Step::Budget;
        }
        *requests += 1;
        pull(context.world, driver, task.selected())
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
        PullOutcome::Produced(value) if task.selected() == &task.key => Step::Produced(value),
        PullOutcome::Produced(_) => {
            task.produced(driver, context.world);
            Step::Continue
        }
        PullOutcome::Waiting(waits) => {
            task.wait(driver, context.world, waits);
            Step::Continue
        }
        PullOutcome::Failed => Step::Failed,
    }
}

fn run_job<T: RawSpanTelemetry, E: ProductDriveError>(
    context: &mut ExecutionContext<'_, T>,
    (job, cause): (Job, super::super::work_start::JobStartCause),
    selection: Option<(&mut Traversal, &mut ProductDriver<'_, T>)>,
    child: bool,
    standalone: bool,
    fact_budget: u64,
) -> Result<(), Stop<E>> {
    let tel = context.telemetry;
    let span = super::super::drive::start_job_span(tel, &job, &cause);
    let effects = match super::super::jobs::run(context, &job) {
        Ok(effects) => effects,
        Err(error) => {
            span.exception();
            context.world.work_graph.return_failed_run((job.clone(), cause));
            if let Some((task, _)) = selection.as_ref() {
                if child {
                    return Err(Stop::Dependency(task.address(), error));
                }
                if let Some(fact) = task.waiting_on() {
                    return Err(Stop::Product(E::job_failed(
                        context.world,
                        tel,
                        task.scope,
                        fact,
                        &job,
                        error,
                    )));
                }
            }
            return Err(Stop::Agenda(Outcome::Fatal { job }));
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
            return Err(Stop::Product(E::fact_wait_budget_exceeded(
                context.world,
                tel,
                driver.session().scope(),
                fact_budget,
                fact,
            )));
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
    let deadline = policy.timeout.map(|duration| Instant::now() + duration);
    let scope = target.as_ref().map(|(task, _)| task.scope);
    let standalone = target.is_none();
    let span = tel.raw_span0_1::<Outcome>(&["fz", "compiler2", "drive"]);
    context.world.clear_reported_warnings();
    let result = (|| loop {
        if deadline.is_some_and(|d| Instant::now() >= d) && context.world.work_graph.pending_jobs() > 0 {
            tel.raw_event1(&["fz", "compiler2", "drive", "timed_out"], &policy.timeout);
            return Err(Stop::Agenda(Outcome::TimedOut {
                jobs_ran,
                pending_jobs: context.world.work_graph.pending_jobs(),
            }));
        }
        let child = pending.active.is_some();
        let primary = !before && value.is_none();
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
                    return Err(Stop::Product(E::product_failed(
                        context.world,
                        tel,
                        task.scope,
                        task.selected(),
                    )));
                }
                Step::Budget => {
                    let Some(scope) = scope else {
                        return Err(Stop::Dependency(task.address(), FatalError));
                    };
                    return Err(Stop::Product(E::request_budget_exhausted(
                        context.world,
                        tel,
                        scope,
                        budget,
                        task.last_wait(),
                    )));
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
            run_job(context, (job, cause), selection, child, standalone, fact_budget)?;
            jobs_ran += 1;
            continue;
        }
        if pending.next(context, tel, target.as_mut().map(|(_, driver)| &mut **driver)) {
            continue;
        }
        let task = if primary {
            target.as_ref().map(|(task, _)| task)
        } else {
            None
        };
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
        }
        if primary
            && let Some((task, driver)) = target.as_mut()
            && task.demand(context.world, driver) > 0
        {
            continue;
        }
        let task = target.as_ref().filter(|_| primary).map(|(task, _)| task);
        let reconciling_before_request = before && !standalone;
        if !reconciling_before_request && let Some(job) = context.report_standing_refusals(scope) {
            return Err(Stop::Agenda(Outcome::Fatal { job }));
        }
        if let Some(stuck) = pending.suspended.first().or(task) {
            context.report_unresolved_waits_with(|scope| {
                pending
                    .suspended
                    .iter()
                    .chain(task)
                    .filter(|t| t.scope == *scope)
                    .flat_map(|t| t.fact_questions().map(|usage| usage.fact().clone()))
                    .collect()
            });
            if !pending.suspended.is_empty() {
                return Err(Stop::Dependency(stuck.address(), FatalError));
            }
            let fact = stuck.waiting_on().expect("no producer for the requested fact");
            return Err(Stop::Product(E::no_ready_producer(stuck.scope, fact)));
        }
        if before {
            before = false;
            continue;
        }
        if standalone {
            context.world.work_graph.assert_every_blocked_job_is_waited();
            if context.world.work_graph.has_unresolved() {
                return Err(Stop::Agenda(Outcome::Unresolved {
                    waits: context.report_unresolved_waits(),
                }));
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
        Err(Stop::Agenda(outcome)) => outcome.clone(),
        Err(Stop::Dependency(address, _)) => Outcome::DependencyFailed {
            dependency: DependencyKey::Product(address.clone()),
        },
        Err(Stop::Product(_)) => {
            span.exception();
            return result.map(|()| value);
        }
        Ok(()) => Outcome::Resolved,
    };
    if !matches!(outcome, Outcome::Unresolved { .. }) {
        context.world.clear_unresolved_diagnostics();
    }
    span.stop1(&outcome);
    result.map(|()| value)
}
