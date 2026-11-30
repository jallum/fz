//! Entry points for driving the work graph and retained product requests.
mod agenda;
mod traversal;
use std::rc::Rc;
use traversal::Traversal;

use super::drive::{ExecutionContext, FactKey, ProductAddress};
use super::identity::RootId;
use super::pull::{
    ProductDriveReport, ProductDriver, ProductKey, ProductRequestId, ProductScope, ProductSessions, ProductValidation,
    ProductValue, PullOutcome, PullWait, WorldProductProducers,
};
use super::work_start::WorkStartReason;
use super::world::World;
use super::{BackendProgram, Job};
use crate::telemetry::RawSpanGuard as _;
use fz_engine::OrderedWorklist;
use fz_engine::SemanticOrd;
use fz_engine::{DriveOutcome, FatalError};
use fz_engine::{FactReadiness, FactUse};

/// Bounds producer pulls per build and jobs run for a single fact prerequisite.
pub(super) const PRODUCT_DRIVE_BUDGET: u64 = 50_000;

pub(super) fn drive_agenda<T: crate::telemetry::RawSpanTelemetry>(
    context: &mut ExecutionContext<'_, T>,
    timeout: Option<std::time::Duration>,
) -> agenda::Outcome {
    let tel = context.telemetry;
    match agenda::run::<_, FatalError>(
        context,
        tel,
        None,
        agenda::AgendaPolicy {
            timeout,
            ..Default::default()
        },
        PRODUCT_DRIVE_BUDGET,
        PRODUCT_DRIVE_BUDGET,
        |world, driver, key| driver.pull(&mut WorldProductProducers::new(world, tel), key),
    ) {
        Ok(_) => DriveOutcome::Resolved,
        Err(agenda::Stop::Agenda(outcome)) => outcome,
        Err(agenda::Stop::Dependency(address, _)) => DriveOutcome::DependencyFailed {
            dependency: super::DependencyKey::Product(address),
        },
        Err(agenda::Stop::Product(_)) => unreachable!("a standalone drive has no primary product"),
    }
}

fn delivered_facts(
    movements: &[fz_engine::FactMovement<super::drive::DependencyKey>],
) -> Vec<fz_engine::FactMovement<FactKey>> {
    movements
        .iter()
        .filter_map(|movement| {
            movement.key.fact().map(|fact| fz_engine::FactMovement {
                key: fact.clone(),
                state: movement.state,
            })
        })
        .collect()
}

/// Reports the ways a root-product pull-drive can fail.
///
/// Each method receives the settled `World` so an implementation can read
/// context (e.g. `World::unresolved_waits`) or emit a diagnostic; the loop
/// itself only ever constructs `Self` through these hooks, so the two
/// consumers keep their own error text/type without duplicating the loop
/// that discovers the failure.
pub(crate) trait ProductDriveError: Sized {
    /// A job the fact-wait ran to satisfy `fact` failed. `source` is the
    /// `FatalError` `jobs::run` returned (already diagnostic-bearing).
    fn job_failed<T: crate::telemetry::Telemetry>(
        world: &World,
        tel: &T,
        scope: ProductScope,
        fact: &FactUse<FactKey>,
        job: &Job,
        source: FatalError,
    ) -> Self;
    /// The fact-wait's agenda drained with no ready producer for `fact`.
    fn no_ready_producer(scope: ProductScope, fact: &FactUse<FactKey>) -> Self;
    /// The fact-wait for `fact` ran more jobs than `budget` allows; `fact` is
    /// the wait the budget ran out on.
    fn fact_wait_budget_exceeded<T: crate::telemetry::Telemetry>(
        world: &mut World,
        tel: &T,
        scope: ProductScope,
        budget: u64,
        fact: &FactUse<FactKey>,
    ) -> Self;
    /// The outer product-pull stack spent all `budget` requests before the
    /// requested product settled. `last_wait` is the last product key and waits
    /// observed, when any wait was ever recorded; it is whichever request
    /// happened to be the last, not a diagnosis.
    fn request_budget_exhausted<T: crate::telemetry::Telemetry>(
        world: &mut World,
        tel: &T,
        scope: ProductScope,
        budget: u64,
        last_wait: Option<(&ProductKey, &[PullWait])>,
    ) -> Self;
    /// `product` returned `PullOutcome::Failed`, which means the producer
    /// refused the program and emitted the diagnostic saying why. The failure
    /// travels; the explanation is already reported.
    fn product_failed<T: crate::telemetry::Telemetry>(
        world: &World,
        tel: &T,
        scope: ProductScope,
        product: &ProductKey,
    ) -> Self;
    fn dependency_failed<T: crate::telemetry::Telemetry>(
        world: &World,
        tel: &T,
        address: ProductAddress,
        source: FatalError,
    ) -> Self;
}

pub(crate) fn drive_retained_root_backend_product<T: crate::telemetry::RawSpanTelemetry>(
    world: &mut World,
    tel: &T,
    sessions: &mut ProductSessions,
    root: RootId,
    timeout: Option<std::time::Duration>,
) -> Result<Rc<BackendProgram>, String> {
    match retained_root_product(
        world,
        tel,
        sessions,
        root,
        ProductKey::RootBackendProduct(root),
        timeout,
    )? {
        ProductValue::RootBackendProduct(program) => Ok(program),
        value => panic!("root backend product produced {value:?}"),
    }
}

pub(crate) fn drive_retained_root_native_program<T: crate::telemetry::RawSpanTelemetry>(
    world: &mut World,
    tel: &T,
    sessions: &mut ProductSessions,
    root: RootId,
    timeout: Option<std::time::Duration>,
) -> Result<Rc<super::NativeProgram>, String> {
    match retained_root_product(world, tel, sessions, root, ProductKey::NativeProgram(root), timeout)? {
        ProductValue::NativeProgram(program) => Ok(program),
        value => panic!("native program produced {value:?}"),
    }
}

fn retained_root_product<T: crate::telemetry::RawSpanTelemetry>(
    world: &mut World,
    tel: &T,
    sessions: &mut ProductSessions,
    root: RootId,
    key: ProductKey,
    timeout: Option<std::time::Duration>,
) -> Result<ProductValue, String> {
    let scope = ProductScope::Root(root);
    with_retained_root_request(world, tel, sessions, scope, |world, tel, sessions, driver, retained| {
        let policy = agenda::AgendaPolicy {
            before: retained && world.work_graph.pending_jobs() > 0,
            after: true,
            timeout,
        };
        let mut context = ExecutionContext::with_product_sessions(world, tel, sessions);
        match agenda::run::<_, String>(
            &mut context,
            tel,
            Some((Traversal::new(scope, key), driver)),
            policy,
            PRODUCT_DRIVE_BUDGET,
            PRODUCT_DRIVE_BUDGET,
            |world, driver, key| driver.pull(&mut WorldProductProducers::new(world, tel), key),
        ) {
            Ok(value) => Ok(value.expect("completed root product")),
            Err(agenda::Stop::Dependency(address, error)) => Err(String::dependency_failed(world, tel, address, error)),
            Err(agenda::Stop::Product(error)) => Err(error),
            Err(agenda::Stop::Agenda(outcome)) => Err(request_failure(root, timeout, outcome)),
        }
    })
}

pub(crate) fn with_retained_root_request<'a, T, E, R>(
    world: &mut World,
    tel: &'a T,
    sessions: &mut ProductSessions,
    scope: ProductScope,
    run: impl FnOnce(&mut World, &'a T, &mut ProductSessions, &mut ProductDriver<'a, T>, bool) -> Result<R, E>,
) -> Result<R, E>
where
    T: crate::telemetry::RawSpanTelemetry,
{
    let (session, retained) = sessions.take(scope, world.work_ledger());
    let mut driver = ProductDriver::with_shared_session(tel, session);
    let result = run(world, tel, sessions, &mut driver, retained);
    sessions.finish_activation(scope, &mut driver.session_mut(), world.work_ledger());
    let session = driver.into_session();
    sessions.restore(session);
    result
}

/// One observed wait owns its original keys. Frames and the budget diagnostic
/// share it; selection borrows an indexed key rather than copying its input.
struct ProductWaitBatch {
    owner: ProductKey,
    waits: Vec<PullWait>,
}

impl ProductWaitBatch {
    fn product(&self, index: usize) -> &ProductKey {
        let PullWait::Product(product) = &self.waits[index] else {
            unreachable!("product suffix")
        };
        product
    }
}

enum SelectedProduct {
    Owned(ProductKey),
    Wait { batch: Rc<ProductWaitBatch>, index: usize },
    Owner(Rc<ProductWaitBatch>),
}

impl SelectedProduct {
    fn key(&self) -> &ProductKey {
        match self {
            Self::Owned(key) => key,
            Self::Wait { batch, index } => batch.product(*index),
            Self::Owner(batch) => &batch.owner,
        }
    }

    fn into_owner(self) -> ProductKey {
        match self {
            Self::Owned(key) => key,
            // A child that also waits owns an independent batch, never a
            // parent handle that would retain completed ancestor batches.
            Self::Wait { batch, index } => batch.product(index).clone(),
            Self::Owner(batch) => {
                Rc::try_unwrap(batch)
                    .ok()
                    .expect("a completed batch releases its diagnostic before owner transfer")
                    .owner
            }
        }
    }
}

enum FrameProduct {
    Observed(usize),
    Admitted(ProductKey),
}

impl FrameProduct {
    fn key<'a>(&'a self, batch: &'a ProductWaitBatch) -> &'a ProductKey {
        match self {
            Self::Observed(index) => batch.product(*index),
            Self::Admitted(key) => key,
        }
    }

    fn select(self, batch: &Rc<ProductWaitBatch>) -> SelectedProduct {
        match self {
            Self::Observed(index) => SelectedProduct::Wait {
                batch: Rc::clone(batch),
                index,
            },
            Self::Admitted(key) => SelectedProduct::Owned(key),
        }
    }
}

struct ProductWaitFrame {
    batch: Rc<ProductWaitBatch>,
    request: Option<ProductRequestId>,
    products: OrderedWorklist<FrameProduct>,
}

impl ProductWaitFrame {
    fn take_selection(
        current: &mut Option<SelectedProduct>,
        request: Option<ProductRequestId>,
        waits: Vec<PullWait>,
        fact_count: usize,
    ) -> Self {
        let owner = current
            .take()
            .expect("waiting selection transfers to its frame")
            .into_owner();
        let products = OrderedWorklist::from_sorted((fact_count..waits.len()).map(FrameProduct::Observed).collect());
        Self {
            batch: Rc::new(ProductWaitBatch { owner, waits }),
            request,
            products,
        }
    }
}

fn discard_wait_frames<T: crate::telemetry::Telemetry>(
    stack: &mut Vec<ProductWaitFrame>,
    driver: &mut ProductDriver<'_, T>,
    from: usize,
    current: Option<&ProductKey>,
    work: &mut ProductValidation,
) -> Option<SelectedProduct> {
    if let Some(current) = current {
        release_selected(stack, driver, current, work);
    }
    let mut boundary = None;
    while stack.len() > from {
        let position = stack.len() - 1;
        let frame = stack.pop().expect("discarded wait frame");
        if let Some(request) = frame.request {
            for wait in frame.products.into_values() {
                driver.release_wait_frame_product(&frame.batch.owner, request, wait.key(&frame.batch));
            }
            driver.collect_wait_frame_work(&frame.batch.owner, work);
            driver.unregister_wait_frame(&frame.batch.owner, request, position);
        }
        if stack.len() > from {
            release_selected(stack, driver, &frame.batch.owner, work);
        }
        boundary = Some(SelectedProduct::Owner(frame.batch));
    }
    boundary
}

fn release_selected<T: crate::telemetry::Telemetry>(
    stack: &[ProductWaitFrame],
    driver: &mut ProductDriver<'_, T>,
    current: &ProductKey,
    work: &mut ProductValidation,
) {
    if let Some(frame) = stack.last()
        && let Some(request) = frame.request
    {
        driver.release_wait_frame_product(&frame.batch.owner, request, current);
        driver.collect_wait_frame_work(&frame.batch.owner, work);
    }
}

fn reconcile_wait_frames<T: crate::telemetry::Telemetry>(
    stack: &mut Vec<ProductWaitFrame>,
    driver: &mut ProductDriver<'_, T>,
    types: &super::types::Types,
    current: Option<&ProductKey>,
    work: &mut ProductValidation,
) -> Option<SelectedProduct> {
    let (position, request) = driver.reconcile_wait_frames(types)?;
    let frame = stack
        .get(position)
        .expect("a canceled observation still has its registered frame");
    assert_eq!(
        frame.request,
        Some(request),
        "cancellation identifies the actual waiting attempt"
    );
    discard_wait_frames(stack, driver, position, current, work)
}

fn next_waiting_product<T: crate::telemetry::Telemetry>(
    stack: &mut Vec<ProductWaitFrame>,
    driver: &mut ProductDriver<'_, T>,
    types: &super::types::Types,
    work: &mut ProductValidation,
) -> Option<SelectedProduct> {
    while let Some((position, request, product)) = driver.next_wait_frame_admission(work) {
        let frame = stack
            .get_mut(position)
            .expect("a live admission names its registered frame");
        assert_eq!(frame.request, Some(request));
        frame.products.push(FrameProduct::Admitted(product), |left, right| {
            work.ordering_comparisons += 1;
            left.key(&frame.batch).semantic_cmp(right.key(&frame.batch), types)
        });
    }
    let frame = stack.last_mut()?;
    while let Some(wait) = frame.products.pop(|left, right| {
        work.ordering_comparisons += 1;
        left.key(&frame.batch).semantic_cmp(right.key(&frame.batch), types)
    }) {
        let product = wait.key(&frame.batch);
        if driver.product_is_current(product) {
            if let Some(request) = frame.request {
                driver.release_wait_frame_product(&frame.batch.owner, request, product);
                driver.collect_wait_frame_work(&frame.batch.owner, work);
            }
            continue;
        }
        return Some(wait.select(&frame.batch));
    }
    let position = stack.len() - 1;
    let frame = stack.pop().expect("completed wait frame");
    if let Some(request) = frame.request {
        driver.unregister_wait_frame(&frame.batch.owner, request, position);
    }
    Some(SelectedProduct::Owner(frame.batch))
}

/// Orders a product producer's unordered wait set before the stack consumes
/// it. Fact waits use the World's semantic type key because they can contain
/// activation arrows whose raw handles and display strings are not identities.
pub(super) fn sort_product_waits(types: &super::types::Types, waits: &mut [PullWait]) {
    waits.sort_by(|left, right| compare_product_waits(types, left, right));
}

fn compare_product_waits(types: &super::types::Types, left: &PullWait, right: &PullWait) -> std::cmp::Ordering {
    match (left, right) {
        (PullWait::Fact(left), PullWait::Fact(right)) => left.semantic_cmp(right, types),
        (PullWait::Product(left), PullWait::Product(right)) => left.semantic_cmp(right, types),
        (PullWait::Fact(_), PullWait::Product(_)) => std::cmp::Ordering::Less,
        (PullWait::Product(_), PullWait::Fact(_)) => std::cmp::Ordering::Greater,
    }
}

fn product_fact_wait_is_satisfied(world: &World, fact: &FactUse<FactKey>) -> bool {
    match fact.readiness() {
        FactReadiness::Current => world.fact_revision(fact.fact()).is_some(),
        FactReadiness::Concluded => world.fact_is_concluded(fact.fact()),
        FactReadiness::Settled => world.fact_is_settled(fact.fact()),
    }
}

fn request_failure(root: RootId, timeout: Option<std::time::Duration>, outcome: agenda::Outcome) -> String {
    match outcome {
        DriveOutcome::TimedOut { jobs_ran, pending_jobs } => format!(
            "compiler2 root {} exceeded {} ms drive limit after {jobs_ran} jobs with {pending_jobs} pending",
            root.as_u32(),
            timeout.expect("configured timeout").as_millis()
        ),
        DriveOutcome::Fatal { job } => format!(
            "compiler2 root {} failed while applying queued work at {job:?}",
            root.as_u32()
        ),
        other => unreachable!("root request stopped with {other:?}"),
    }
}

#[cfg(test)]
#[path = "product_drive_test.rs"]
mod product_drive_test;

#[cfg(test)]
mod test_support;
#[cfg(test)]
pub(crate) use test_support::{
    drive_active_root_backend_product, drive_retained_product, drive_root_backend_product,
    drive_root_backend_product_with_budgets, drive_root_product_with, drive_root_product_with_producers,
};
