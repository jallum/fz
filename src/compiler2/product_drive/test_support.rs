//! Helpers for exercising production product requests with custom producers and budgets.
use super::*;

pub(crate) fn drive_retained_product<T: crate::telemetry::RawSpanTelemetry>(
    world: &mut World,
    tel: &T,
    sessions: &mut ProductSessions,
    address: ProductAddress,
) -> Result<ProductValue, FatalError> {
    with_retained_root_request(
        world,
        tel,
        sessions,
        address.scope,
        |world, tel, sessions, driver, _| {
            drive_scope_product_with_driver(
                world,
                tel,
                address.scope,
                address.key,
                driver,
                Some(sessions),
                PRODUCT_DRIVE_BUDGET,
                PRODUCT_DRIVE_BUDGET,
            )
        },
    )
}

/// Test-only fresh-session drive used by the bounded failure-contract tests.
pub(crate) fn drive_root_backend_product<'a, T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &'a T,
    root: RootId,
) -> Result<(Rc<BackendProgram>, ProductDriver<'a, T>), E> {
    drive_root_backend_product_with_budgets(
        world,
        tel,
        &mut ProductSessions::default(),
        root,
        PRODUCT_DRIVE_BUDGET,
        PRODUCT_DRIVE_BUDGET,
    )
}

/// The loop `drive_root_backend_product` runs, parameterized on the outer
/// product-stack budget and the inner per-prerequisite job budget. This is a
/// test-only seam: `drive_root_backend_product` always passes
/// `PRODUCT_DRIVE_BUDGET` for both, so production behavior is byte-identical
/// to before the split. Tests pass a small budget to force
/// `request_budget_exhausted`/`fact_wait_budget_exceeded` on a genuine drive without
/// spending the real 50,000-job budget doing it. Production retains the same
/// loop's session through `drive_retained_root_backend_product`.
pub(crate) fn drive_root_backend_product_with_budgets<
    'a,
    T: crate::telemetry::RawSpanTelemetry,
    E: ProductDriveError,
>(
    world: &mut World,
    tel: &'a T,
    sessions: &mut ProductSessions,
    root: RootId,
    product_stack_budget: u64,
    fact_wait_budget: u64,
) -> Result<(Rc<BackendProgram>, ProductDriver<'a, T>), E> {
    let (session, _) = sessions.take(ProductScope::Root(root), world.work_ledger());
    let mut driver = ProductDriver::with_shared_session(tel, Rc::clone(&session));
    let result = drive_root_backend_product_with_driver(
        world,
        tel,
        root,
        &mut driver,
        Some(sessions),
        product_stack_budget,
        fact_wait_budget,
    );
    sessions.finish_activation(ProductScope::Root(root), &mut driver.session_mut(), world.work_ledger());
    sessions.restore(session);
    let program = result?;
    Ok((program, driver))
}

pub(crate) fn drive_active_root_backend_product<T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &T,
    sessions: &mut ProductSessions,
    root: RootId,
    driver: &mut ProductDriver<'_, T>,
) -> Result<Rc<BackendProgram>, E> {
    let program = drive_root_backend_product_with_driver(
        world,
        tel,
        root,
        driver,
        Some(sessions),
        PRODUCT_DRIVE_BUDGET,
        PRODUCT_DRIVE_BUDGET,
    )?;
    Ok(program)
}

fn drive_root_backend_product_with_driver<T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &T,
    root: RootId,
    driver: &mut ProductDriver<'_, T>,
    sessions: Option<&mut ProductSessions>,
    product_stack_budget: u64,
    fact_wait_budget: u64,
) -> Result<Rc<BackendProgram>, E> {
    let root_key = ProductKey::RootBackendProduct(root);
    let value = drive_scope_product_with_driver(
        world,
        tel,
        ProductScope::Root(root),
        root_key,
        driver,
        sessions,
        product_stack_budget,
        fact_wait_budget,
    )?;
    match value {
        ProductValue::RootBackendProduct(answer) => Ok(answer),
        value => panic!("backend root product produced unexpected value {value:?}"),
    }
}

fn drive_scope_product_with_driver<T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &T,
    scope: ProductScope,
    root_key: ProductKey,
    driver: &mut ProductDriver<'_, T>,
    sessions: Option<&mut ProductSessions>,
    product_stack_budget: u64,
    fact_wait_budget: u64,
) -> Result<ProductValue, E> {
    drive_root_product_with(
        world,
        tel,
        scope,
        root_key,
        driver,
        sessions,
        product_stack_budget,
        fact_wait_budget,
        |world, driver, current| {
            let mut producers = WorldProductProducers::new(world, tel);
            driver.pull(&mut producers, current)
        },
    )
}

pub(crate) fn drive_root_product_with_producers<T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &T,
    root: RootId,
    root_key: ProductKey,
    driver: &mut ProductDriver<'_, T>,
    sessions: Option<&mut ProductSessions>,
    producers: &mut impl crate::compiler2::pull::ProductProducers,
) -> Result<ProductValue, E> {
    drive_root_product_with(
        world,
        tel,
        ProductScope::Root(root),
        root_key,
        driver,
        sessions,
        PRODUCT_DRIVE_BUDGET,
        PRODUCT_DRIVE_BUDGET,
        |_, driver, current| driver.pull(producers, current),
    )
}

/// All pending products in this request keep their own traversal position. Only
/// this loop runs jobs, selects product work, and arbitrates settled facts.
pub(crate) fn drive_root_product_with<T: crate::telemetry::RawSpanTelemetry, E: ProductDriveError>(
    world: &mut World,
    tel: &T,
    scope: ProductScope,
    root_key: ProductKey,
    driver: &mut ProductDriver<'_, T>,
    sessions: Option<&mut ProductSessions>,
    product_stack_budget: u64,
    fact_wait_budget: u64,
    mut pull: impl FnMut(&mut World, &mut ProductDriver<'_, T>, &ProductKey) -> PullOutcome,
) -> Result<ProductValue, E> {
    let session_telemetry = driver.telemetry();
    let mut context = ExecutionContext::with_optional_product_sessions(world, tel, sessions);
    match agenda::run::<_, E>(
        &mut context,
        session_telemetry,
        Some((Traversal::new(scope, root_key), driver)),
        Default::default(),
        product_stack_budget,
        fact_wait_budget,
        |world, driver, key| {
            if driver.session().scope() == scope {
                pull(world, driver, key)
            } else {
                driver.pull(&mut WorldProductProducers::new(world, tel), key)
            }
        },
    ) {
        Ok(value) => Ok(value.expect("completed product")),
        Err(agenda::Stop::Dependency(address, error)) => Err(E::dependency_failed(world, tel, address, error)),
        Err(agenda::Stop::Product(error)) => Err(error),
        Err(agenda::Stop::Agenda(outcome)) => unreachable!("a product-only request stopped with {outcome:?}"),
    }
}
