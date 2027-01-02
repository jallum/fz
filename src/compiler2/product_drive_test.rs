//! Regression coverage for the shared root-product request and pull-drive
//! seam. Backend and native front doors retain one session lifecycle; the
//! stack loop reports failures through `ProductDriveError`, so production
//! `String` and scheduler `FatalError` surfaces remain distinct without
//! duplicating the loop.
//!
//! The first block of tests calls the trait implementations directly rather
//! than forcing a genuine product-pull stall through a fixture: the loop
//! control-flow itself is already exercised end-to-end by every other
//! compiler2 test that drives a root to a backend product (`compiler2_test`,
//! `transport_contract_test`, `drive_test`, ...), so the risk unique to this
//! seam is the `ProductDriveError` dispatch — that is what those tests pin.
//! Only `String`'s `fact_wait_budget_exceeded` and `request_budget_exhausted` keep a
//! direct-call test: their `*_end_to_end` counterparts below can only assert
//! a message prefix (the exact `fact`/`last_wait` suffix they format at
//! runtime bakes in incidental interned ids — `FunctionId`/`Ty` — that shift
//! with unrelated compiler changes), so the direct tests are the only place
//! the full plain-English fallback is pinned exactly. Every other
//! direct-call test (`no_ready_producer`, `job_failed`, and `FatalError`'s
//! `fact_wait_budget_exceeded`/`request_budget_exhausted`) is redundant and deleted:
//! `no_ready_producer` and `job_failed`'s end-to-end counterparts already
//! assert their full template exactly, and the `FatalError` variants of the
//! three genuine-stall hooks report through
//! `ExecutionContext::report_unresolved_waits`, which reads the whole
//! `World` frontier — there is nothing left for a hook-in-isolation call on
//! a bare, empty `World` to pin, because nothing in it is ever unresolved.
//!
//! The second block (`*_end_to_end` below) proves the wiring itself: that a
//! genuine failure inside the product drive reaches the hook with
//! the right `root`/`fact`/`job` arguments, not just that the hook formats
//! them correctly in isolation. `fact_wait_budget_exceeded` and
//! `request_budget_exhausted` go through `drive_root_backend_product_with_budgets`, a
//! test-only budget seam (`product_drive.rs`). The retained production drive
//! calls the same inner loop with the real 50,000-job budgets. Since that
//! seam trips its budget mid-progress rather than at a genuine dead end, the
//! `add1`-rooted cases below assert no shared diagnostic fires — same as a
//! genuinely unstuck push drive reports nothing either — while
//! `no_ready_producer`'s undefined-entry case is a genuine dead end and does
//! get the shared diagnostic, which both variants assert.

use super::super::World;
use super::super::drive::Job;
use super::super::drive::{DependencyKey, FactKey};
use super::super::drive_harness::module_name;
use super::super::dump::DumpStage;
use super::super::identity::{ExecutableNeed, RootId};
use super::super::product_drive::ProductDriveError;
use super::super::pull::{
    ProductKey, ProductProducers, ProductScope, ProductSettlement, ProductValue, PullOutcome, PullSession, PullWait,
    WorldProductProducers,
};
use super::super::{CodeSubmission, Compiler2, RootSubmission, RunFailure};
use crate::compiler2::{WorkStartReason, WorkStartTally};
use crate::diag::codes;
use crate::telemetry::{Capture, ConfiguredTelemetry};
use fz_engine::FactUse;
use fz_engine::{DriveOutcome, FatalError, WorkStart};

fn drive_retained_backend_fatal(
    world: &mut World,
    tel: &ConfiguredTelemetry,
    root: RootId,
) -> Result<std::rc::Rc<super::super::BackendProgram>, FatalError> {
    let mut sessions = super::super::pull::ProductSessions::default();
    super::super::product_drive::with_retained_root_request(
        world,
        tel,
        &mut sessions,
        ProductScope::Root(root),
        |world, tel, sessions, driver, _| {
            super::super::product_drive::drive_active_root_backend_product(world, tel, sessions, root, driver)
        },
    )
}

fn apply_world_fact_movements(
    driver: &mut super::super::pull::ProductDriver<'_, ConfiguredTelemetry>,
    movements: &[fz_engine::FactMovement<DependencyKey>],
) {
    let facts = movements
        .iter()
        .map(|movement| {
            let DependencyKey::Fact(key) = &movement.key else {
                panic!("this semantic completion must move only World facts");
            };
            fz_engine::FactMovement {
                key: key.clone(),
                state: movement.state,
            }
        })
        .collect::<Vec<_>>();
    driver.apply_fact_movements(&facts);
}

fn diagnostic_message(event: &crate::telemetry::capture::OwnedEvent) -> &str {
    event
        .diagnostic
        .as_ref()
        .map(|diagnostic| diagnostic.message.as_str())
        .expect("diagnostic event missing diagnostic payload")
}

fn diagnostic_code(event: &crate::telemetry::capture::OwnedEvent) -> &str {
    event
        .diagnostic
        .as_ref()
        .map(|diagnostic| diagnostic.code.0)
        .expect("diagnostic event missing diagnostic payload")
}

fn some_fact() -> FactUse<FactKey> {
    FactUse::settled(FactKey::RootEntry(RootId::for_test(7)))
}

struct FailingNativeProducers {
    types: super::super::Types,
    backend: std::rc::Rc<super::super::BackendProgram>,
    fail_once: bool,
}

impl ProductProducers for FailingNativeProducers {
    fn product_types(&self) -> &super::super::Types {
        &self.types
    }

    fn produce(&mut self, context: &mut super::super::pull::ProductReadContext<'_>, key: &ProductKey) -> PullOutcome {
        let telemetry = ConfiguredTelemetry::new();
        match key {
            ProductKey::RootBackendProduct(_) => {
                PullOutcome::Produced(ProductValue::RootBackendProduct(std::rc::Rc::clone(&self.backend)))
            }
            ProductKey::NativeProgram(root) => {
                let dependency = ProductKey::RootBackendProduct(*root);
                if context.read_product(&telemetry, &dependency, &self.types).is_none() {
                    return PullOutcome::wait_on_product(dependency);
                }
                if std::mem::take(&mut self.fail_once) {
                    PullOutcome::Failed
                } else {
                    PullOutcome::Produced(ProductValue::NativeProgram(std::rc::Rc::new(
                        super::super::NativeProgram {
                            entry: crate::fz_ir::FnId(0),
                            module: crate::fz_ir::Module::default(),
                            executable_entries: Vec::new(),
                            bodies: Vec::new(),
                            callable_boundaries: Vec::new(),
                        },
                    )))
                }
            }
            key => panic!("scripted native request reached unrelated product {key:?}"),
        }
    }
}

#[test]
fn failed_native_request_retains_backend_and_reuses_the_same_session_for_retry() {
    let root = RootId::for_test(0);
    let tel = ConfiguredTelemetry::new();
    let backend_requests = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed_backend_requests = std::rc::Rc::clone(&backend_requests);
    tel.attach_raw_event2::<ProductKey, super::super::pull::ProductRequestId, _>(
        &["fz", "compiler2", "pull", "product", "requested"],
        move |_, _, _, key, _| {
            if key == &ProductKey::RootBackendProduct(root) {
                observed_backend_requests.set(observed_backend_requests.get() + 1);
            }
        },
    );
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed_finished = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| observed_finished.borrow_mut().push(session.id()),
    );
    let mut world = World::new();
    let mut sessions = super::super::pull::ProductSessions::default();
    let backend = std::rc::Rc::new(super::super::BackendProgram::empty_for_test());
    let mut producers = FailingNativeProducers {
        types: super::super::Types::new(),
        backend: std::rc::Rc::clone(&backend),
        fail_once: true,
    };
    let failed = super::super::product_drive::with_retained_root_request(
        &mut world,
        &tel,
        &mut sessions,
        ProductScope::Root(root),
        |world, tel, sessions, driver, retained| {
            assert!(!retained);
            super::super::product_drive::drive_root_product_with_producers::<_, String>(
                world,
                tel,
                root,
                ProductKey::NativeProgram(root),
                driver,
                Some(sessions),
                &mut producers,
            )
            .map(|_| ())
        },
    );
    assert!(failed.is_err());
    assert_eq!(sessions.counts().0, 1);
    let session = sessions
        .get(ProductScope::Root(root))
        .expect("failed session must be restored");
    let session_id = session.id().expect("observed retained session identity");
    assert_eq!(finished.borrow().as_slice(), [Some(session_id)]);
    assert_eq!(session.memo().get(&ProductKey::NativeProgram(root)), None);
    let Some(ProductValue::RootBackendProduct(answer)) = session.memo().get(&ProductKey::RootBackendProduct(root))
    else {
        panic!("failed native production must retain its completed backend prerequisite");
    };
    assert!(std::rc::Rc::ptr_eq(answer, &backend));
    drop(session);

    let retry = super::super::product_drive::with_retained_root_request(
        &mut world,
        &tel,
        &mut sessions,
        ProductScope::Root(root),
        |world, tel, sessions, driver, retained| {
            assert!(retained);
            super::super::product_drive::drive_root_product_with_producers::<_, String>(
                world,
                tel,
                root,
                ProductKey::NativeProgram(root),
                driver,
                Some(sessions),
                &mut producers,
            )
            .map(|_| ())
        },
    );
    assert_eq!(retry, Ok(()));
    assert_eq!(sessions.counts().0, 1);
    assert_eq!(
        sessions.get(ProductScope::Root(root)).and_then(|session| session.id()),
        Some(session_id)
    );
    assert_eq!(finished.borrow().as_slice(), [Some(session_id), Some(session_id)]);
    assert_eq!(
        backend_requests.get(),
        1,
        "retry must not open a second backend request or cache hit",
    );
    assert_eq!(
        sessions
            .get(ProductScope::Root(root))
            .and_then(|session| session.memo().generation(&ProductKey::NativeProgram(root))),
        Some(1),
    );
}

#[test]
fn native_root_product_is_lowered_once_and_reused_by_exact_identity() {
    let tel = ConfiguredTelemetry::new();
    let evaluations = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(ProductKey, PullOutcome)>::new()));
    let observed_evaluations = std::rc::Rc::clone(&evaluations);
    tel.attach_raw_event3::<ProductKey, super::super::pull::ProductRequestId, PullOutcome, _>(
        &["fz", "compiler2", "pull", "product", "evaluated"],
        move |_, _, _, key, _, outcome| observed_evaluations.borrow_mut().push((key.clone(), outcome.clone())),
    );
    let materialized_roots = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&materialized_roots);
    tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, done| {
            if let Job::DeriveMaterializedExecutable(key) = &done.job {
                observed.borrow_mut().push(key.activation.root);
            }
        },
    );
    let cache_hits = std::rc::Rc::new(std::cell::RefCell::new(Vec::<ProductKey>::new()));
    let observed_cache_hits = std::rc::Rc::clone(&cache_hits);
    tel.attach_raw_event2::<ProductKey, Option<crate::compiler2::pull::PullSessionId>, _>(
        &["fz", "compiler2", "pull", "product", "cache_hit"],
        move |_, _, _, key, _| observed_cache_hits.borrow_mut().push(key.clone()),
    );
    let lowerings = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed_lowerings = std::rc::Rc::clone(&lowerings);
    tel.attach_raw_event2::<RootId, super::super::BackendProgram, _>(
        &["fz", "compiler2", "native_program", "list_retention"],
        move |_, _, _, _, _| observed_lowerings.set(observed_lowerings.get() + 1),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("native_product_cache.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    let before_cold_work = compiler.world().work_start_tally();
    compiler.compile_root_jit(root).expect("cold native product");
    let cold_work = compiler.world().work_start_tally().delta_since(before_cold_work);
    assert_eq!(
        cold_work,
        WorkStartTally::of(&[
            // A job's missing gates are demanded the moment it is recorded --
            // at `World::submit_root` (the root's own gate) and at each
            // completion that records a new wait or publishes an activation
            // (`World::demand_recorded_needs`) -- instead of waiting for a
            // drain-time sweep to discover them. The chain that used to
            // surface piecemeal across `root_frontier`, `activation_frontier`,
            // `gate_expansion` and `blocked_waiter_expansion` now starts as
            // soon as each link is named, so almost every hop lands as a
            // changed-revision wake off the previous hop's own completion.
            // `Scheduler::record_run_start` charges a job's reason once, at
            // the moment it is popped and committed to run, under whichever
            // reason its agenda entry carries then -- never the reason it
            // happened to be first demanded under, so a park-then-re-enqueue
            // cycle is never charged for the same eventual run twice. The
            // charge for `submit_code`'s own `IndexCode` of this fixture, and
            // for the `IndexCode` that reaches the kernel module through this
            // root's own gate chain, both land here rather than before
            // `before_cold_work`: `submit_code` and `submit_root` only
            // enqueue them, and this cold compile is the first drive that
            // pops either one to actually run it.
            // `main/0` takes no arguments, so it is self-keyed by
            // construction (R1): nothing ever asks for its `StaticCallees`,
            // `Recursive` or `InputDemand`. Removing those three job kinds
            // also changes which code path first discovers the root's own
            // activation, so its completions land as a `blocked_waiter_expansion`
            // wake rather than an `activation_published` one.
            (WorkStartReason::Ignition.into(), 1),
            // Lowering a function waits on its entry dispatch plan, so `main/0`
            // and its definition macro are lowered when their plans land, as
            // changed-revision wakes.
            // `main/0` and its definition macro each lay out a return and a
            // body; the macro, which takes an input, its inputs too. The
            // macro's body waits behind its own inputs and wakes when they land.
            // Each is materialized once, woken when its last layout lands.
            (WorkStart::ChangedRevisionWake, 16),
            // The product waits until the source's own declarations are
            // checked; `main/0` declares nothing, so that check is one
            // `CheckDeclarations` run, woken once the source is indexed.
            // A materialization names the layouts it needs as gates, so two
            // of them start as gate expansions rather than as the product's
            // blocked waits.
            (WorkStartReason::GateExpansion.into(), 10),
            (WorkStartReason::BlockedWaiterExpansion.into(), 3),
        ]),
        "cold native production must preserve its exact sanctioned work-start census without an artifact bridge job",
    );
    let native_key = ProductKey::NativeProgram(root);
    let cold = compiler.retained_native_program(root);
    let generation = compiler
        .retained_product_generation(root, &native_key)
        .expect("cold native generation");
    assert_eq!(lowerings.get(), 1);
    assert_eq!(
        evaluations.borrow().len(),
        20,
        "main and its definition macro consume backend products directly, and the macro's quote is constants, and body materialization and transport layouts are facts, so only 20 products are evaluated",
    );
    let materialized_roots = materialized_roots.take();
    assert_eq!(materialized_roots.len(), 2);
    assert!(materialized_roots.contains(&root));
    assert_ne!(materialized_roots[0], materialized_roots[1]);
    assert_eq!(
        evaluations
            .borrow()
            .iter()
            .filter(|(key, outcome)| {
                matches!(key, ProductKey::RootBackendProduct(owner) if *owner != root)
                    && matches!(outcome, PullOutcome::Produced(_))
            })
            .count(),
        1,
        "the definition macro produces its exact backend dependency once",
    );
    assert_eq!(
        evaluations
            .borrow()
            .iter()
            .filter(|(key, outcome)| *key == native_key && matches!(outcome, PullOutcome::Produced(_)))
            .count(),
        1,
        "cold native production must complete successfully once",
    );

    evaluations.borrow_mut().clear();
    cache_hits.borrow_mut().clear();
    lowerings.set(0);
    let before_work = compiler.world().work_start_tally();
    compiler.compile_root_jit(root).expect("retained native product");
    assert!(evaluations.borrow().is_empty());
    assert_eq!(cache_hits.borrow().as_slice(), std::slice::from_ref(&native_key));
    assert_eq!(lowerings.get(), 0);
    assert_eq!(compiler.world().work_start_tally(), before_work);
    assert!(std::rc::Rc::ptr_eq(&cold, &compiler.retained_native_program(root)));
    assert_eq!(
        compiler.retained_product_generation(root, &native_key),
        Some(generation)
    );

    let before_unreachable_work = compiler.world().work_start_tally();
    compiler.submit_code(CodeSubmission {
        name: Some("native_product_unreachable.fz".to_string()),
        text: "def unused(), do: 99\n".to_string(),
    });
    compiler.compile_root_jit(root).expect("native after unreachable edit");
    let unreachable_work = compiler.world().work_start_tally().delta_since(before_unreachable_work);
    assert_eq!(
        unreachable_work,
        WorkStartTally::of(&[(WorkStartReason::Ignition.into(), 2)]),
        "an unreachable edit starts only its two source-ingestion jobs",
    );
    assert!(evaluations.borrow().is_empty());
    assert_eq!(lowerings.get(), 0);
    assert!(std::rc::Rc::ptr_eq(&cold, &compiler.retained_native_program(root)));

    let before_reached_backend_work = compiler.world().work_start_tally();
    compiler.submit_code(CodeSubmission {
        name: Some("native_product_cache.fz".to_string()),
        text: "def main(), do: 8\n".to_string(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(8));
    let reached_backend_work = compiler
        .world()
        .work_start_tally()
        .delta_since(before_reached_backend_work);
    assert_eq!(
        reached_backend_work,
        WorkStartTally::of(&[
            (WorkStartReason::Ignition.into(), 2),
            // The re-scope publishes the replaced source itself, so the edit no
            // longer wakes a separate copy job on its way to the body.
            // `Scheduler::record_run_start` charges each reason once, at the
            // moment a job is actually popped to run, the same accounting as
            // the cold-compile census above: a park-then-re-enqueue never
            // pays for the same eventual run twice. `main/0` is self-keyed
            // (R1), so this re-run never wakes its `StaticCallees`,
            // `Recursive` or `InputDemand` either.
            (WorkStart::ChangedRevisionWake, 13),
            // The re-evaluated product waits until every submitted source's
            // declarations are checked: the edited source's, and the
            // unreachable source's, which nothing asked for while the retained
            // product stood.
            (WorkStartReason::BlockedWaiterExpansion.into(), 2),
        ]),
        "a reached edit starts source ingestion and only exact changed-revision readers",
    );
    evaluations.borrow_mut().clear();
    lowerings.set(0);
    let before_reached_native_work = compiler.world().work_start_tally();
    compiler
        .compile_root_jit(root)
        .expect("native after reached backend refresh");
    assert_eq!(
        compiler.world().work_start_tally(),
        before_reached_native_work,
        "refreshing a moved product dependency starts no scheduler work",
    );
    let evaluated_keys = evaluations
        .borrow()
        .iter()
        .map(|(key, _)| key.clone())
        .collect::<crate::fast_hash::HashSet<_>>();
    assert_eq!(
        evaluated_keys,
        crate::fast_hash::HashSet::from_iter([native_key.clone()]),
        "the interpreter already refreshed the backend; native evaluates only its recorded reader",
    );
    assert_eq!(
        evaluations.borrow().len(),
        1,
        "native consumes the already refreshed backend exactly once",
    );
    assert_eq!(lowerings.get(), 1);
    assert_eq!(
        evaluations
            .borrow()
            .iter()
            .filter(|(key, outcome)| *key == native_key && matches!(outcome, PullOutcome::Produced(_)))
            .count(),
        1,
    );
    let moved = compiler.retained_native_program(root);
    assert!(!std::rc::Rc::ptr_eq(&cold, &moved));
    assert_eq!(
        compiler.retained_product_generation(root, &native_key),
        Some(generation + 1)
    );

    let weak = std::rc::Rc::downgrade(&moved);
    drop(moved);
    drop(cold);
    evaluations.borrow_mut().clear();
    let entry = compiler.retained_backend_program(root).entry().clone();
    let materialized = std::rc::Rc::downgrade(compiler.world().materialized(&entry).unwrap());
    assert!(compiler.retire_root_products(root));
    assert!(
        weak.upgrade().is_none(),
        "retiring the root must release its native product"
    );
    assert!(
        materialized.upgrade().is_none(),
        "retiring a root releases its materialized body"
    );
    assert!(compiler.world().materialized(&entry).is_none());
    assert!(compiler.run_root_interp(root).is_ok());
    assert!(
        compiler.world().materialized(&entry).is_some(),
        "fresh demand reconstructs the body"
    );
}

#[test]
fn jit_and_aot_share_one_retained_native_product() {
    let tel = ConfiguredTelemetry::new();
    let lowerings = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = std::rc::Rc::clone(&lowerings);
    tel.attach_raw_event2::<RootId, super::super::BackendProgram, _>(
        &["fz", "compiler2", "native_program", "list_retention"],
        move |_, _, _, _, _| observed.set(observed.get() + 1),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("shared_native_front_doors.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    compiler.compile_root_jit(root).expect("JIT native product");
    compiler
        .compile_root_aot(root, "shared_native_front_doors")
        .expect("AOT native product");

    assert_eq!(lowerings.get(), 1);
    assert_eq!(
        compiler.retained_product_generation(root, &ProductKey::NativeProgram(root)),
        Some(1)
    );
}

#[test]
fn compiler_retains_exact_root_products_across_requests_and_releases_them_on_retirement() {
    let tel = ConfiguredTelemetry::new();
    let product_settlements = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(ProductKey, ProductSettlement)>::new()));
    let observed_product_settlements = std::rc::Rc::clone(&product_settlements);
    tel.attach_raw_event3::<ProductKey, super::super::pull::ProductValue, ProductSettlement, _>(
        &["fz", "compiler2", "pull", "product", "settled"],
        move |_, _, _, product, _, settlement| {
            observed_product_settlements
                .borrow_mut()
                .push((product.clone(), *settlement));
        },
    );
    let runtime_demand_runs = std::rc::Rc::new(std::cell::RefCell::new(Vec::<super::super::ExecutableKey>::new()));
    let observed_runtime_demand_runs = std::rc::Rc::clone(&runtime_demand_runs);
    let runtime_demand_wakes = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(
        super::super::ExecutableKey,
        FactUse<DependencyKey>,
    )>::new()));
    let observed_runtime_demand_wakes = std::rc::Rc::clone(&runtime_demand_wakes);
    tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            for wake in &completion.wakes {
                if let Job::DeriveRuntimeDemand(executable) = &wake.job {
                    observed_runtime_demand_wakes
                        .borrow_mut()
                        .push((executable.clone(), wake.cause.clone()));
                }
            }
            if let Job::DeriveRuntimeDemand(executable) = &completion.job {
                observed_runtime_demand_runs.borrow_mut().push(executable.clone());
            }
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_roots_initial.fz".to_string()),
        text: "def leaf(x), do: 1\n\
               def other(), do: leaf(3)\n\
               def main(), do: leaf(2)\n\
               def unused(), do: 0\n"
            .to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let other = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "other".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    assert_eq!(compiler.run_root_interp(main), Ok(1));
    let cold_main = compiler.retained_backend_program(main);
    let work_after_cold_main = compiler.world().work_start_tally();
    let (sessions, subscriptions) = compiler.retained_product_counts();
    assert!(
        sessions >= 1,
        "the requested root and any demanded macro roots are retained"
    );
    assert!(subscriptions > 0, "a settled root must retain exact fact subscriptions");
    runtime_demand_runs.borrow_mut().clear();
    runtime_demand_wakes.borrow_mut().clear();

    assert_eq!(compiler.run_root_interp(main), Ok(1));
    assert!(
        runtime_demand_runs.borrow().is_empty(),
        "an unchanged retained request must evaluate no RuntimeDemand formula",
    );
    assert!(runtime_demand_wakes.borrow().is_empty());
    assert!(
        std::rc::Rc::ptr_eq(&cold_main, &compiler.retained_backend_program(main)),
        "an unchanged request must return the memo-owned backend handle"
    );
    assert_eq!(
        compiler.world().work_start_tally().delta_since(work_after_cold_main),
        WorkStartTally::default(),
        "an unchanged retained request must start no job of any kind"
    );

    compiler.submit_code(CodeSubmission {
        name: Some("retained_roots_irrelevant.fz".to_string()),
        text: "def unused(), do: 99\n".to_string(),
    });
    // `submit_code` only enqueues the new file's `IndexCode` and `ScopeCode`;
    // it does not drive the scheduler, so neither has been popped to run yet
    // and the snapshot below is still untouched by them.
    let work_after_irrelevant_submit = compiler.world().work_start_tally();
    assert_eq!(compiler.run_root_interp(main), Ok(1));
    assert!(
        runtime_demand_runs.borrow().is_empty(),
        "an unreachable edit must evaluate no RuntimeDemand formula",
    );
    assert!(runtime_demand_wakes.borrow().is_empty());
    assert!(
        std::rc::Rc::ptr_eq(&cold_main, &compiler.retained_backend_program(main)),
        "an irrelevant queued edit must leave the retained answer standing"
    );
    assert_eq!(
        compiler
            .world()
            .work_start_tally()
            .delta_since(work_after_irrelevant_submit),
        // `main` is already settled, so this drive's only runnable work is
        // the new file's own two source-ingestion jobs, charged under
        // `Ignition` the moment they are popped to run -- the submission
        // that enqueued them is real, external work, it is only attributed
        // here, at the run, rather than at the earlier `submit_code` call.
        WorkStartTally::of(&[(WorkStartReason::Ignition.into(), 2)]),
        "re-running an unaffected retained request starts only the queued edit's own ingestion"
    );

    assert_eq!(compiler.run_root_interp(other), Ok(1));
    let cold_other = compiler.retained_backend_program(other);
    let cold_leafs = [main, other]
        .into_iter()
        .flat_map(|root| {
            compiler
                .retained_backend_program(root)
                .executables()
                .iter()
                .filter(|executable| {
                    compiler
                        .world()
                        .function_ref(executable.key.activation.function)
                        .is_named("leaf")
                })
                .map(|executable| executable.key.clone())
                .collect::<Vec<_>>()
        })
        .collect::<crate::fast_hash::HashSet<_>>();
    assert_eq!(cold_leafs.len(), 2);
    for leaf in &cold_leafs {
        let demand = compiler.world().runtime_demand(leaf).expect("cold leaf demand");
        assert!(demand.input_demands[0].is_ignore());
        let executable = [main, other]
            .into_iter()
            .find_map(|root| {
                compiler
                    .retained_backend_program(root)
                    .executables()
                    .iter()
                    .find(|executable| &executable.key == leaf)
                    .cloned()
            })
            .expect("cold leaf backend executable");
        assert!(executable.abi.param_reprs.is_empty());
    }
    runtime_demand_runs.borrow_mut().clear();
    runtime_demand_wakes.borrow_mut().clear();
    product_settlements.borrow_mut().clear();
    compiler.submit_code(CodeSubmission {
        name: Some("retained_roots_relevant.fz".to_string()),
        text: "def leaf(x), do: x\n".to_string(),
    });
    assert_eq!(compiler.run_root_interp(other), Ok(3));
    assert_eq!(compiler.run_root_interp(main), Ok(2));
    let observed_runtime_demand_readers = runtime_demand_runs
        .borrow()
        .iter()
        .cloned()
        .collect::<crate::fast_hash::HashSet<_>>();
    let mut exact_woken_reader_counts = crate::fast_hash::HashMap::default();
    for (executable, _) in runtime_demand_wakes.borrow().iter() {
        *exact_woken_reader_counts.entry(executable.clone()).or_insert(0) += 1;
    }
    for (executable, cause) in runtime_demand_wakes.borrow().iter() {
        let final_reads = compiler
            .world()
            .job_reads(&Job::DeriveRuntimeDemand(executable.clone()))
            .into_iter()
            .map(|read| match read {
                FactUse::Current(fact) => FactUse::current(DependencyKey::Fact(fact)),
                FactUse::Concluded(fact) => FactUse::concluded(DependencyKey::Fact(fact)),
                FactUse::Settled(fact) => FactUse::settled(DependencyKey::Fact(fact)),
            })
            .collect::<crate::fast_hash::HashSet<_>>();
        let same_fact_after_presence = match cause {
            FactUse::Settled(fact) => final_reads.contains(&FactUse::current(fact.clone())),
            FactUse::Current(_) | FactUse::Concluded(_) => false,
        };
        assert!(
            final_reads.contains(cause) || same_fact_after_presence,
            "each RuntimeDemand wake must name an exact final read or that same fact's one-way settled-to-current presence transition: {cause:?}",
        );
    }
    let reached_names = observed_runtime_demand_readers
        .iter()
        .map(|executable| compiler.world().function_ref(executable.activation.function).name())
        .collect::<crate::fast_hash::HashSet<_>>();
    assert_eq!(
        reached_names,
        crate::fast_hash::HashSet::from_iter(["leaf", "main", "other"]),
        "only the transitive exact reader closure should re-evaluate",
    );
    let mut reached_counts = crate::fast_hash::HashMap::<String, usize>::default();
    for executable in runtime_demand_runs.borrow().iter() {
        *reached_counts
            .entry(
                compiler
                    .world()
                    .function_ref(executable.activation.function)
                    .name()
                    .to_string(),
            )
            .or_default() += 1;
    }
    let mut observed_runtime_demand_counts = crate::fast_hash::HashMap::default();
    for executable in runtime_demand_runs.borrow().iter() {
        *observed_runtime_demand_counts.entry(executable.clone()).or_insert(0) += 1;
    }
    assert_eq!(
        observed_runtime_demand_counts
            .keys()
            .collect::<crate::fast_hash::HashSet<_>>(),
        exact_woken_reader_counts
            .keys()
            .collect::<crate::fast_hash::HashSet<_>>(),
        "a reached edit must evaluate only RuntimeDemand jobs reached through exact scheduler subscriptions",
    );
    assert!(
        observed_runtime_demand_counts
            .iter()
            .all(|(executable, runs)| *runs <= exact_woken_reader_counts[executable]),
        "already-pending wakes may save evaluations, but no evaluation may exist without a causal wake",
    );
    assert_eq!(
        reached_counts,
        crate::fast_hash::HashMap::from_iter([
            ("leaf".to_string(), 2),
            ("main".to_string(), 1),
            ("other".to_string(), 1),
        ]),
        "each root retains its own leaf; co-output finality lets both callers observe the changed input demand once",
    );
    assert!(
        observed_runtime_demand_counts.values().all(|runs| *runs == 1),
        "every distinct executable in the exact subscription closure evaluates once, including each root's leaf",
    );
    let moved_main = compiler.retained_backend_program(main);
    let moved_other = compiler.retained_backend_program(other);
    assert!(!std::rc::Rc::ptr_eq(&cold_main, &moved_main));
    assert!(!std::rc::Rc::ptr_eq(&cold_other, &moved_other));
    for leaf in &cold_leafs {
        let demand = compiler.world().runtime_demand(leaf).expect("moved leaf demand");
        assert_eq!(demand.input_demands[0].shape, super::super::ShapeDemand::Whole);
        let executable = [&moved_main, &moved_other]
            .into_iter()
            .find_map(|program| program.executables().iter().find(|executable| &executable.key == leaf))
            .expect("moved leaf backend executable");
        assert_eq!(executable.abi.param_reprs, vec![super::super::AbiValueRepr::RawInt]);
        for expected in [
            ProductKey::AbiExecutable(leaf.clone()),
            ProductKey::BackendExecutable(leaf.clone()),
        ] {
            assert!(
                product_settlements
                    .borrow()
                    .iter()
                    .any(|(product, settlement)| product == &expected
                        && settlement.changed
                        && settlement.generation > 1),
                "the exact Whole-dependent product must reproject at a later generation: {expected:?}",
            );
        }
    }

    runtime_demand_runs.borrow_mut().clear();
    runtime_demand_wakes.borrow_mut().clear();
    product_settlements.borrow_mut().clear();
    assert!(matches!(compiler.drive(), DriveOutcome::Resolved));
    assert!(runtime_demand_runs.borrow().is_empty());
    assert!(runtime_demand_wakes.borrow().is_empty());
    assert!(product_settlements.borrow().is_empty());
    assert!(std::rc::Rc::ptr_eq(
        &moved_main,
        &compiler.retained_backend_program(main)
    ));
    assert!(std::rc::Rc::ptr_eq(
        &moved_other,
        &compiler.retained_backend_program(other)
    ));

    runtime_demand_runs.borrow_mut().clear();
    runtime_demand_wakes.borrow_mut().clear();
    product_settlements.borrow_mut().clear();
    compiler.submit_code(CodeSubmission {
        name: Some("retained_roots_equal.fz".to_string()),
        text: "def unused(), do: 99\n".to_string(),
    });
    assert_eq!(compiler.run_root_interp(main), Ok(2));
    assert_eq!(compiler.run_root_interp(other), Ok(3));
    assert!(runtime_demand_runs.borrow().is_empty());
    assert!(runtime_demand_wakes.borrow().is_empty());
    assert!(product_settlements.borrow().is_empty());
    assert!(std::rc::Rc::ptr_eq(
        &moved_main,
        &compiler.retained_backend_program(main)
    ));
    assert!(std::rc::Rc::ptr_eq(
        &moved_other,
        &compiler.retained_backend_program(other)
    ));
    let retired_leaf_executables = compiler
        .product_executable_inventory(main)
        .expect("main inventory before replacing its reached callee")
        .iter()
        .filter(|executable| {
            compiler
                .world()
                .function_ref(executable.activation.function)
                .is_named("leaf")
        })
        .cloned()
        .collect::<Vec<_>>();
    assert!(!retired_leaf_executables.is_empty());

    compiler.submit_code(CodeSubmission {
        name: Some("retained_roots_replacement.fz".to_string()),
        text: "def replacement(), do: 3\ndef main(), do: replacement()\n".to_string(),
    });
    assert_eq!(compiler.run_root_interp(main), Ok(3));
    let inventory = compiler
        .product_executable_inventory(main)
        .expect("replacement root inventory");
    let names = inventory
        .iter()
        .map(|executable| compiler.world().function_ref(executable.activation.function).name())
        .collect::<crate::fast_hash::HashSet<_>>();
    assert!(names.contains("main") && names.contains("replacement"));
    assert!(
        !names.contains("leaf"),
        "the replaced callee must leave the root artifact"
    );
    for executable in retired_leaf_executables {
        assert!(
            compiler
                .world()
                .runtime_demand(&executable)
                .is_some_and(|demand| demand.return_demand.is_ignore()),
            "a formerly reached executable must return to bottom after its last owner retracts",
        );
        assert!(
            compiler.world().runtime_demand_input(&executable).is_none(),
            "a formerly reached executable must retract its last owner contribution",
        );
    }

    let (sessions_before_retirement, subscriptions_before_retirement) = compiler.retained_product_counts();
    assert!(compiler.retire_root_products(main));
    let (sessions, subscriptions_after_retirement) = compiler.retained_product_counts();
    assert_eq!(sessions + 1, sessions_before_retirement);
    assert!(subscriptions_after_retirement < subscriptions_before_retirement);
    assert!(!compiler.retire_root_products(main));
    assert_eq!(compiler.run_root_interp(main), Ok(3));
    assert_eq!(compiler.retained_product_counts().0, sessions_before_retirement);
    assert_eq!(
        compiler.retained_product_generation(main, &ProductKey::RootBackendProduct(main)),
        Some(1)
    );
}

#[test]
fn one_drive_partitions_every_work_ledger_counter_across_sessions() {
    let tel = ConfiguredTelemetry::new();
    let evaluated = std::rc::Rc::new(std::cell::RefCell::new(Vec::<ProductKey>::new()));
    let observed_evaluated = std::rc::Rc::clone(&evaluated);
    tel.attach_raw_event3::<ProductKey, super::super::pull::ProductRequestId, PullOutcome, _>(
        &["fz", "compiler2", "pull", "product", "evaluated"],
        move |_, _, _, key, _, _| observed_evaluated.borrow_mut().push(key.clone()),
    );
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| {
            observed
                .borrow_mut()
                .push((session.root(), session.producer_pokes(), session.work_ledger()));
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/00111_macro_quote_unquote.fz".to_string()),
        text: include_str!("../../fixtures/00111_macro_quote_unquote.fz").to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    compiler.run_root_interp(root).expect("nested macro request");
    let cold_sessions = finished.borrow().len();
    assert!(cold_sessions > 1, "the fixture must exercise nested retained roots");
    // The program session holds products no root owns; it is no macro root.
    let macro_roots = finished
        .borrow()
        .iter()
        .filter_map(|(candidate, _, _)| candidate.filter(|candidate| *candidate != root))
        .collect::<crate::fast_hash::HashSet<_>>();
    assert!(
        !macro_roots.is_empty(),
        "the fixture must open a retained macro-root session"
    );
    assert!(
        macro_roots.iter().all(|macro_root| evaluated
            .borrow()
            .iter()
            .any(|key| { key == &ProductKey::RootBackendProduct(*macro_root) })),
        "each nested macro root must evaluate its backend product",
    );
    assert!(
        evaluated
            .borrow()
            .iter()
            .all(|key| !matches!(key, ProductKey::NativeProgram(native_root) if macro_roots.contains(native_root))),
        "typed product telemetry must show that macro roots never evaluate NativeProgram",
    );
    let mut cold_work = crate::compiler2::work_start::WorkLedger::default();
    for (_, _, work) in finished.borrow().iter().copied() {
        cold_work.add(work);
    }
    assert_eq!(cold_work, compiler.world().work_ledger());

    compiler.run_root_interp(root).expect("unchanged nested-macro request");
    let finished = finished.borrow();
    let unchanged = &finished[cold_sessions..];
    assert!(!unchanged.is_empty());
    assert!(
        unchanged
            .iter()
            .all(|(_, pokes, work)| { *pokes == 0 && *work == crate::compiler2::work_start::WorkLedger::default() })
    );
}

#[test]
fn standalone_drive_work_is_not_charged_to_the_next_retained_request() {
    let tel = ConfiguredTelemetry::new();
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| observed.borrow_mut().push(session.work_ledger().ran),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_before_standalone_drive.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    let cold_events = finished.borrow().len();
    let before_drive = compiler.world().work_start_tally();

    compiler.submit_code(CodeSubmission {
        name: Some("unrelated_standalone_drive.fz".to_string()),
        text: "def unrelated(), do: 9\n".to_string(),
    });
    assert!(matches!(compiler.drive(), DriveOutcome::Resolved));
    let bare_drive_delta = compiler.world().work_start_tally().delta_since(before_drive);
    assert_ne!(bare_drive_delta, WorkStartTally::default());
    assert_eq!(finished.borrow().len(), cold_events);

    assert_eq!(compiler.run_root_interp(root), Ok(7));
    assert_eq!(finished.borrow().len(), cold_events + 1);
    assert_eq!(
        finished.borrow()[cold_events],
        WorkStartTally::default(),
        "a retained cache hit must not inherit work consumed by a standalone drive"
    );
}

#[test]
fn standalone_drive_owns_the_prefix_before_a_nested_root_product_session() {
    let tel = ConfiguredTelemetry::new();
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| {
            observed.borrow_mut().push((session.root(), session.work_ledger().ran));
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_before_nested_standalone_drive.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    let cold_events = finished.borrow().len();

    compiler.submit_code(CodeSubmission {
        name: Some("unrelated_before_nested_product.fz".to_string()),
        text: "defmacro define_answer() do\n  {:def, [], [{:answer, [], []}, [{:do, 9}]]}\nend\ndefine_answer()\n"
            .to_string(),
    });
    let before_drive = compiler.world().work_start_tally();
    assert!(matches!(compiler.drive(), DriveOutcome::Resolved));
    let nested_events = finished.borrow().len();
    assert!(
        nested_events > cold_events,
        "the item macro must enter a nested retained product session"
    );
    let mut nested_work = WorkStartTally::default();
    for (nested_root, work) in &finished.borrow()[cold_events..] {
        assert_ne!(*nested_root, Some(root), "the unrelated runtime root must stay cold");
        nested_work.add(*work);
    }
    let total_work = compiler.world().work_start_tally().delta_since(before_drive);
    assert_ne!(nested_work, WorkStartTally::default());
    assert_ne!(
        total_work.delta_since(nested_work),
        WorkStartTally::default(),
        "standalone source work before macro demand must remain outside nested session attribution"
    );

    assert_eq!(compiler.run_root_interp(root), Ok(7));
    assert_eq!(finished.borrow().len(), nested_events + 1);
    assert_eq!(
        finished.borrow()[nested_events],
        (Some(root), WorkStartTally::default()),
        "the next direct cache hit must not inherit completed standalone work"
    );
}

/// A retained request whose code never indexed keeps erring, the same way,
/// on every later request, because its standing need for that code is never
/// satisfied and never abandoned: each request simply retries the one job
/// still pending, attributed to that request alone.
#[test]
fn reconciliation_failure_retries_pending_work_attributed_to_each_request_alone() {
    let tel = ConfiguredTelemetry::new();
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| {
            observed
                .borrow_mut()
                .push((session.root(), session.producer_pokes(), session.work_ledger().ran));
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_reconcile_failure.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    let cold_events = finished.borrow().len();
    let before_failure = compiler.world().work_start_tally();
    let broken_owner = compiler.submit_code(CodeSubmission {
        name: Some("fatal_reconcile_edit.fz".to_string()),
        text: "def broken(\n".to_string(),
    });
    let second_failure = compiler.run_root_interp(root);
    assert!(second_failure.is_err());
    let after_failure = compiler.world().work_start_tally();
    let failed_delta = after_failure.delta_since(before_failure);
    let after_failure_events = finished.borrow().len();
    assert_eq!(after_failure_events, cold_events + 1);
    assert_eq!(finished.borrow()[cold_events], (Some(root), 0, failed_delta));
    assert_ne!(failed_delta, WorkStartTally::default());

    // The failed `IndexCode` went back on the agenda under the cause that
    // first queued it, the file's submission: the third request runs it
    // again, under that same cause, and it fails again. A failing job never
    // completes, so its run is only visible through the job span itself, not
    // through `work_graph applied` (which fires on completion).
    let started = std::rc::Rc::new(std::cell::RefCell::new(Vec::<Job>::new()));
    let observed_started = std::rc::Rc::clone(&started);
    compiler
        .telemetry()
        .attach_raw_span2_0::<Job, crate::compiler2::JobStartCause, _, _, _>(
            &["fz", "compiler2", "job"],
            move |_, _, _, job, _| observed_started.borrow_mut().push(job.clone()),
            |_, _, _, _| {},
            |_, _, _, _| {},
        );
    let third_failure = compiler.run_root_interp(root);
    assert_eq!(
        third_failure, second_failure,
        "a later request errs with the exact same diagnostic, because its pending need is unchanged"
    );
    assert_eq!(
        *started.borrow(),
        vec![Job::IndexCode(broken_owner)],
        "the third request's only work is the retried IndexCode"
    );
    assert_eq!(finished.borrow().len(), after_failure_events + 1);
    assert_eq!(
        finished.borrow()[after_failure_events],
        (
            Some(root),
            0,
            WorkStartTally::of(&[(WorkStartReason::Ignition.into(), 1)])
        ),
        "the third request's only run is the failed IndexCode, still under its submission's cause"
    );
}

#[test]
fn zero_timeout_is_a_balanced_retained_activation_and_does_not_leak_work() {
    let tel = ConfiguredTelemetry::new();
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| {
            observed
                .borrow_mut()
                .push((session.root(), session.producer_pokes(), session.work_ledger().ran));
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_zero_timeout.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    let before_failure = compiler.world().work_start_tally();
    let cold_events = finished.borrow().len();

    compiler.submit_code(CodeSubmission {
        name: Some("retained_zero_timeout.fz".to_string()),
        text: "def main(), do: 8\n".to_string(),
    });
    compiler.set_drive_timeout(std::time::Duration::ZERO);
    assert!(compiler.run_root_interp(root).is_err());
    let after_failure = compiler.world().work_start_tally();
    let failed_delta = after_failure.delta_since(before_failure);
    let after_failure_events = finished.borrow().len();
    assert_eq!(after_failure_events, cold_events + 1);
    assert_eq!(finished.borrow()[cold_events], (Some(root), 0, failed_delta));
    // A reason is charged when `pop_runnable` commits a job to run, not when
    // the edit's own jobs are enqueued, so a zero-duration budget -- spent
    // before the drive pops anything -- charges nothing at all.
    assert_eq!(failed_delta, WorkStartTally::default());

    compiler.set_drive_timeout(std::time::Duration::from_secs(30));
    assert_eq!(compiler.run_root_interp(root), Ok(8));
    let success = finished.borrow()[after_failure_events];
    assert_ne!(success.2, failed_delta);
    assert_eq!(
        success.2[WorkStartReason::Ignition.into()],
        2,
        "the edit's ignition belongs to the retry: the failed drive popped nothing to charge it to",
    );
}

#[test]
fn an_unresolved_unrelated_root_does_not_poison_a_retained_root_hit() {
    let tel = ConfiguredTelemetry::new();
    let evaluations = std::rc::Rc::new(std::cell::Cell::new(0));
    let evaluated = std::rc::Rc::clone(&evaluations);
    tel.attach_raw_event1::<ProductKey, _>(
        &["fz", "compiler2", "pull", "product", "evaluated"],
        move |_, _, _, _| evaluated.set(evaluated.get() + 1),
    );
    let displacements = std::rc::Rc::new(std::cell::Cell::new(0));
    let displaced = std::rc::Rc::clone(&displacements);
    tel.attach_raw_event2::<ProductKey, Option<crate::compiler2::pull::PullSessionId>, _>(
        &["fz", "compiler2", "pull", "product", "displaced"],
        move |_, _, _, _, _| displaced.set(displaced.get() + 1),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("retained_root_isolation.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    evaluations.set(0);
    displacements.set(0);

    compiler.submit_root(RootSubmission {
        module_name: None,
        name: "missing".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    assert_eq!(compiler.run_root_interp(root), Ok(7));
    assert_eq!(evaluations.get(), 0, "the retained product must remain a cache hit");
    assert_eq!(
        displacements.get(),
        0,
        "the unrelated wait must displace no root product"
    );
}

#[test]
fn a_root_backend_contains_only_struct_schemas_its_reachable_program_needs() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("reachable_struct_schemas.fz".to_string()),
        text: "def main(), do: 7\n".to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(main), Ok(7));
    assert!(compiler.retained_backend_program(main).struct_schemas.is_empty());

    compiler.submit_code(CodeSubmission {
        name: Some("unrelated_struct_root.fz".to_string()),
        text: "defmodule Spare do\n  defstruct [:value]\nend\n\
               def other() do\n  spare = %Spare{value: 9}\n  spare.value\nend\n"
            .to_string(),
    });
    let other = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "other".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(other), Ok(9));
    assert_eq!(compiler.run_root_interp(main), Ok(7));
    let retained = compiler.retained_backend_program(main);
    assert!(
        retained.struct_schemas.is_empty(),
        "an independently reached struct must not enter an unrelated retained root"
    );

    assert!(compiler.retire_root_products(main));
    assert_eq!(compiler.run_root_interp(main), Ok(7));
    let fresh = compiler.retained_backend_program(main);
    assert!(
        !std::rc::Rc::ptr_eq(&retained, &fresh),
        "retirement releases memo ownership; a new session builds a fresh canonical handle"
    );
    assert_eq!(
        retained.struct_schemas, fresh.struct_schemas,
        "retained and fresh calculations must derive the same root-reachable schema inventory"
    );
    assert!(fresh.struct_schemas.is_empty());
}

/// A map can be given its module under `__struct__` while the program runs,
/// and a program holds a module's atom only if a body writes it. So the
/// schema travels with the body that writes the name, whatever its types say,
/// and a struct no reached body names stays out.
#[test]
fn a_body_that_writes_a_struct_modules_name_carries_its_schema() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("written_struct_module.fz".to_string()),
        text: concat!(
            "defmodule Written do\n",
            "  defstruct [:value]\n",
            "end\n",
            "defmodule Unwritten do\n",
            "  defstruct [:value]\n",
            "end\n",
            "def pick(true), do: Written\n",
            "def pick(false), do: :other\n",
            "def main() do\n",
            "  _module = pick(true)\n",
            "  7\n",
            "end\n",
        )
        .to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(main), Ok(7));
    let program = compiler.retained_backend_program(main);
    assert!(
        program.schema(&module_name("Written")).is_some(),
        "the module a reached body writes brings its schema"
    );
    assert_eq!(program.struct_schemas.len(), 1, "no other declared struct enters");
}

#[test]
fn a_newly_reached_callee_adds_its_exact_struct_schema() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("schema_callee_initial.fz".to_string()),
        text: concat!(
            "defmodule Added do\n",
            "  defstruct [:value]\n",
            "end\n",
            "def leaf(), do: 1\n",
            "def main(), do: leaf()\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(1));
    assert!(compiler.retained_backend_program(root).struct_schemas.is_empty());

    compiler.submit_code(CodeSubmission {
        name: Some("schema_callee_replacement.fz".to_string()),
        text: concat!(
            "def replacement(), do: %Added{value: 2}\n",
            "def main() do\n",
            "  added = replacement()\n",
            "  added.value\n",
            "end\n",
        )
        .to_string(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(2));
    assert_eq!(
        compiler
            .retained_backend_program(root)
            .schema(&module_name("Added"))
            .map(Vec::as_slice),
        Some(["value".to_string()].as_slice()),
        "the retained root must gain the schema carried by its newly reached callee"
    );
}

#[test]
fn root_backend_schema_contributions_depend_on_exactly_their_struct_facts() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("exact_struct_dependencies.fz".to_string()),
        concat!(
            "defmodule Needed do\n",
            "  defstruct [:value]\n",
            "end\n",
            "defmodule Spare do\n",
            "  defstruct [:other]\n",
            "end\n",
            "def main(), do: %Needed{value: 3}.value\n",
        )
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let mut sessions = super::super::pull::ProductSessions::default();
    let program =
        super::super::product_drive::drive_retained_root_backend_product(&mut world, &tel, &mut sessions, root, None)
            .expect("the exact struct dependency fixture should settle");
    let needed = world.reference_module(module_name("Needed"));
    let spare = world.reference_module(module_name("Spare"));
    assert!(program.schema(&module_name("Needed")).is_some());
    assert_eq!(program.struct_schemas.len(), 1, "only the reached schema is packaged");
    // A struct schema's one answer lives in the program session: every root
    // that reaches `Needed` shares this exact entry, never a copy in its own
    // session.
    let program_session = sessions.get(ProductScope::Program).expect("program session");
    let dependencies = program_session
        .memo()
        .fact_dependencies(&ProductKey::StructSchema(needed))
        .expect("the exact schema contribution should retain its fact dependencies");
    let structs = dependencies
        .keys()
        .filter(|dependency| matches!(dependency.fact(), FactKey::StructDefined(_)))
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        structs,
        vec![FactUse::settled(FactKey::StructDefined(needed))],
        "the packaged schema contribution depends on its own definition"
    );
    assert!(!structs.contains(&FactUse::settled(FactKey::StructDefined(spare))));
    assert!(
        program_session.memo().get(&ProductKey::StructSchema(spare)).is_none(),
        "the unrelated schema is never requested"
    );
}

#[test]
fn nested_structs_with_the_same_leaf_name_keep_distinct_runtime_schemas() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("same_leaf_struct_schemas.fz".to_string()),
        text: concat!(
            "defmodule A do\n",
            "  defmodule Item do\n",
            "    defstruct [:left]\n",
            "    def new(value), do: %Item{left: value}\n",
            "  end\n",
            "end\n",
            "defmodule B do\n",
            "  defmodule Item do\n",
            "    defstruct [:right]\n",
            "    def new(value), do: %Item{right: value}\n",
            "  end\n",
            "end\n",
            "def main() do\n",
            "  a = A.Item.new(2)\n",
            "  b = B.Item.new(3)\n",
            "  a.left + b.right\n",
            "end\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(5));
    let program = compiler.retained_backend_program(root);
    assert_eq!(
        program.schema(&module_name("A.Item")).map(Vec::as_slice),
        Some(["left".to_string()].as_slice())
    );
    assert_eq!(
        program.schema(&module_name("B.Item")).map(Vec::as_slice),
        Some(["right".to_string()].as_slice())
    );
    assert!(
        program.schema(&module_name("Item")).is_none(),
        "runtime schema keys must remain fully qualified"
    );
}

#[test]
fn a_struct_used_only_by_pruned_control_does_not_enter_the_root_artifact() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("pruned_struct_schema.fz".to_string()),
        text: concat!(
            "defmodule Spare do\n",
            "  defstruct [:value]\n",
            "end\n",
            "def choose(x) when is_integer(x), do: x + 6\n",
            "def choose(%Spare{} = x), do: x.value\n",
            "def main(), do: choose(1)\n",
        )
        .to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    assert!(
        compiler
            .retained_backend_program(root)
            .schema(&module_name("Spare"))
            .is_none(),
        "a struct present only in an eliminated typed clause must not survive through unpruned value types"
    );
}

#[test]
fn backend_and_native_front_doors_share_exact_content_without_a_world_native_mirror() {
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.set_output(Box::new(fz_runtime::output::NullOutput));
    compiler.submit_code(CodeSubmission {
        name: Some("cross_door_backend.fz".to_string()),
        text: "def leaf(), do: 1\ndef main(), do: leaf()\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    compiler
        .drive_root_to_dump_stage(root, DumpStage::Native)
        .expect("cold native request");
    let content_key = ProductKey::RootBackendProduct(root);
    let native_key = ProductKey::NativeProgram(root);
    let cold_content_generation = compiler.retained_product_generation(root, &content_key);
    let cold_native = compiler.retained_native_program(root);
    compiler
        .drive_root_to_dump_stage(root, DumpStage::Native)
        .expect("unchanged native request");
    assert_eq!(
        compiler.retained_product_generation(root, &content_key),
        cold_content_generation
    );
    assert!(
        std::rc::Rc::ptr_eq(&cold_native, &compiler.retained_native_program(root)),
        "an unchanged backend request must not replace the native artifact"
    );

    compiler.submit_code(CodeSubmission {
        name: Some("cross_door_backend.fz".to_string()),
        text: "def leaf(), do: 2\n".to_string(),
    });
    assert_eq!(compiler.run_root_interp(root), Ok(2));

    compiler
        .drive_root_to_dump_stage(root, DumpStage::Native)
        .expect("warm native request");
    assert_eq!(
        compiler.retained_product_generation(root, &content_key),
        cold_content_generation.map(|generation| generation + 1),
    );
    assert!(
        !std::rc::Rc::ptr_eq(&cold_native, &compiler.retained_native_program(root)),
        "the backend movement must invalidate and replace the native artifact"
    );

    let interp_native = compiler.retained_native_program(root);
    let interp_native_generation = compiler.retained_product_generation(root, &native_key);
    compiler.submit_code(CodeSubmission {
        name: Some("cross_door_backend.fz".to_string()),
        text: "def leaf(), do: 3\n".to_string(),
    });
    compiler
        .drive_root_to_dump_stage(root, DumpStage::Native)
        .expect("native-only refresh");
    assert_eq!(
        compiler.retained_product_generation(root, &native_key),
        interp_native_generation.map(|generation| generation + 1),
    );
    assert!(!std::rc::Rc::ptr_eq(
        &interp_native,
        &compiler.retained_native_program(root)
    ));
}

#[test]
fn product_fact_waits_use_semantic_order_across_type_mint_histories() {
    let order = |non_empty_first: bool| {
        let mut world = World::new();
        let root = RootId::for_test(0);
        let function = world.reference_function(super::super::ModuleId::GLOBAL, "lists", 1);
        let int = world.types_mut().int();
        let (list_key, non_empty_key) = if non_empty_first {
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_key =
                super::super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            let list = world.types_mut().list(int);
            let list_key = super::super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            (list_key, non_empty_key)
        } else {
            let list = world.types_mut().list(int);
            let list_key = super::super::ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            let non_empty = world.types_mut().non_empty_list(int);
            let non_empty_key =
                super::super::ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            (list_key, non_empty_key)
        };
        let raw_order = list_key.arrow < non_empty_key.arrow;
        let list_fact = FactKey::ReturnType(list_key);
        let non_empty_fact = FactKey::ReturnType(non_empty_key);
        let mut waits = if non_empty_first {
            vec![
                PullWait::Fact(FactUse::settled(non_empty_fact.clone())),
                PullWait::Fact(FactUse::settled(list_fact.clone())),
            ]
        } else {
            vec![
                PullWait::Fact(FactUse::settled(list_fact.clone())),
                PullWait::Fact(FactUse::settled(non_empty_fact.clone())),
            ]
        };
        super::super::product_drive::sort_product_waits(world.types(), &mut waits);
        let labels = waits
            .iter()
            .map(|wait| match wait {
                PullWait::Fact(fact) if fact.fact() == &list_fact => "list",
                PullWait::Fact(fact) if fact.fact() == &non_empty_fact => "non_empty_list",
                other => panic!("unexpected product wait: {other:?}"),
            })
            .collect::<Vec<_>>();
        (raw_order, labels)
    };

    let list_first = order(false);
    let non_empty_first = order(true);
    assert_ne!(list_first.0, non_empty_first.0, "the fixture must reverse raw Ty order");
    assert_eq!(
        list_first.1, non_empty_first.1,
        "product fact waits must use the same semantic order"
    );
}

/// fz-k22.13 regression: JIT-compiling one fixed root twice, in two
/// independent `Compiler2`/`World`/`Types` instances within the same test
/// process, must reach the exact same outcome -- both the success/failure
/// shape and, on failure, the byte-identical diagnostic text.
///
/// This is not an inert test: `RandomState` reseeds per `HashMap`/`HashSet`
/// instantiation even within one process, not just across process runs, so
/// two fresh interners built in one test function genuinely land on
/// different iteration orders wherever an order-dependence survives -- the
/// same hazard `enum_predicate_search.fz` exposed run-to-run at the `fz2`
/// CLI before this fix (a different closure-target ABI diagnostic on almost
/// every invocation). `compile_root_jit` is the exact API `fz2 run` calls.
#[test]
fn compiling_the_same_root_twice_through_the_jit_reaches_the_same_outcome() {
    fn compile_enum_predicate_search() -> Result<crate::fz_ir::FnId, String> {
        let tel = ConfiguredTelemetry::new();
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("fixtures/00571_enum_predicate_search.fz".to_string()),
            text: include_str!("../../fixtures/00571_enum_predicate_search.fz").to_string(),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        compiler.compile_root_jit(root).map(|(_compiled, entry)| entry)
    }

    let outcome_a = compile_enum_predicate_search();
    let outcome_b = compile_enum_predicate_search();

    assert_eq!(
        outcome_a.is_ok(),
        outcome_b.is_ok(),
        "compiling the same root twice must succeed or fail identically, got {outcome_a:?} vs {outcome_b:?}"
    );
    if let (Err(error_a), Err(error_b)) = (&outcome_a, &outcome_b) {
        assert_eq!(
            error_a, error_b,
            "compiling the same root twice must report a byte-identical diagnostic"
        );
    }
}

/// Compiles `enum_predicate_search` and reports both halves of the determinism
/// contract: the ordered sequence of jobs the drive actually ran (observed
/// through the production `fz.compiler2.job` span, not a test-only hook) and
/// the `BackendProgram` it published.
fn compile_enum_predicate_search() -> (Vec<Job>, std::rc::Rc<super::super::BackendProgram>) {
    let tel = ConfiguredTelemetry::new();
    let jobs: std::rc::Rc<std::cell::RefCell<Vec<Job>>> = Default::default();
    let recorded = std::rc::Rc::clone(&jobs);
    tel.attach_raw_span2_0::<Job, crate::compiler2::JobStartCause, _, _, _>(
        &["fz", "compiler2", "job"],
        move |_, _, _, job, _| recorded.borrow_mut().push(job.clone()),
        |_, _, _, _| {},
        |_, _, _, _| {},
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/00571_enum_predicate_search.fz".to_string()),
        text: include_str!("../../fixtures/00571_enum_predicate_search.fz").to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler
        .compile_root_jit(root)
        .unwrap_or_else(|error| panic!("expected the fixture to compile, got {error}"));
    let program = compiler.retained_backend_program(root);
    (jobs.take(), program)
}

/// Same input, same work — the CAUSAL half of the determinism contract.
///
/// One of THREE properties, none of which subsumes another: the canonical
/// external form (`compiler2::canon`) measures the ARTIFACT, raw `Ty` equality
/// below measures the BOOKKEEPING, and this test measures the CAUSE.
///
/// Job order is not an implementation detail. It decides which conclusion lands
/// first at a keep-first merge, and it decides the order fresh types reach the
/// interner, whose ids are arena positions. So a run-to-run difference here is
/// what makes the published `BackendProgram` irreproducible, and it is where a
/// determinism defect actually lives.
///
/// Its sibling below asserts the end state instead. Both are needed and neither
/// subsumes the other: this one names the cause and fails at the first swapped
/// pair; that one proves nothing downstream reintroduced a hazard. Byte
/// equality alone is a 1.5MB inequality message that names nothing (fz-f98.19).
#[test]
fn compiling_the_same_root_twice_runs_the_same_jobs_in_the_same_order() {
    let (jobs_a, _) = compile_enum_predicate_search();
    let (jobs_b, _) = compile_enum_predicate_search();

    let divergence = jobs_a.iter().zip(jobs_b.iter()).position(|(a, b)| a != b);
    assert!(
        divergence.is_none() && jobs_a.len() == jobs_b.len(),
        "compiling the same root twice must run the same jobs in the same order; \
         first run drove {} jobs, second drove {}{}",
        jobs_a.len(),
        jobs_b.len(),
        divergence.map_or(String::new(), |at| format!(
            ", and they first diverge at job {at}:\n  first:  {:?}\n  second: {:?}",
            jobs_a[at], jobs_b[at]
        )),
    );
}

/// The END STATE of the determinism contract: same input, byte-identical
/// artifact -- including every raw `Ty` an executable's signature or body
/// carries, not just the executable inventory's shape.
///
/// This is the BOOKKEEPING property, one of three (see the sibling above for
/// the CAUSE, and `compiler2::canon` for the ARTIFACT). Raw `Ty` equality is a
/// valid comparand HERE and nowhere else. A `Ty` is an arena index in one
/// `World`, so comparing ids across two worlds is normally far too strong a bar
/// -- one extra incidental intern shifts every later id without changing what
/// the program means. What makes it sound in this test is that both compiles
/// run the same binary over the same input in one process: the code path is
/// identical, so the ONLY thing that can renumber the arena is nondeterminism.
/// Under those conditions "different ids" implies "different work order", which
/// is a real defect.
///
/// Do not lift this comparison to cross-process, cross-version, or
/// cached-artifact equivalence. That is what `compiler2::canon` is for, and it
/// answers a strictly different question: it is blind to renumbering, so it
/// would pass on fz-f98.19's defect (the same 836 types minted in a permuted
/// order) that this test catches. It also cannot be faked from `{:?}` --
/// `HashMap`'s own Debug order is unstable, so a Debug-derived rendering
/// differs run to run even when the structs are equal.
///
/// fz-k22.21 raised this past bare success/failure (the JIT-outcome check
/// above), and fz-k22.28 pinned the folds that minted types AS THEY ITERATED
/// (`jobs/runtime_demand.rs`'s direct-peer and per-value callable-flow lists,
/// `World::demand_activation_frontier_analyses`'s frontier). fz-f98.19 is the
/// same disease one layer down: the folds that
/// reorder JOB WAKES, whose effect on the interner is second-order. Its cause
/// is named by the sibling test above; this one additionally catches a
/// nondeterminism that never reaches job order -- an unordered fold inside a
/// single job that only reorders what it emits -- so neither test subsumes the
/// other.
#[test]
fn compiling_the_same_root_twice_publishes_byte_identical_backend_programs() {
    let (_, program_a) = compile_enum_predicate_search();
    let (_, program_b) = compile_enum_predicate_search();

    assert_eq!(
        program_a, program_b,
        "compiling the same root twice must publish a byte-identical BackendProgram -- \
         including raw Ty numbering, not just the same executable inventory"
    );
}

/// Compiles `source` on its own compiler, and answers every type that compile
/// interned, in id order.
fn interned_types(source: &str) -> Vec<String> {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("ids.fz".to_string()),
        text: source.to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    compiler
        .product_executable_inventory(root)
        .unwrap_or_else(|failure| panic!("the program should compile, got {failure}"));
    let types = compiler.types_for_test();
    types.interned_tys().iter().map(|ty| types.display(ty)).collect()
}

/// The ids a compile gives its types are a function of the program: every
/// compile of `source` gives the same id to the same type.
///
/// Every hash table draws its own seed when it is built, so many compiles in
/// one process meet the visit orders that many processes would. A loop over a
/// hash table that interns as it goes shows here as two ids trading types.
fn assert_every_compile_gives_the_same_ids(source: &str) {
    const COMPILES: usize = 20;
    let first = interned_types(source);
    for compile in 2..=COMPILES {
        let again = interned_types(source);
        let moved = first.iter().zip(&again).position(|(a, b)| a != b);
        assert!(
            moved.is_none() && first.len() == again.len(),
            "one program must give one table of type ids; compile 1 interned {} types and compile {compile} \
             interned {}{}",
            first.len(),
            again.len(),
            moved.map_or(String::new(), |id| format!(
                ", and id {id} is `{}` in one and `{}` in the other",
                first[id], again[id]
            )),
        );
    }
}

#[test]
fn the_bounds_of_a_spec_give_their_types_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(
        "@spec f(a, b, c) :: {a, b, c} when a: [c], b: {c}, c: var\n\
         def f(x, y, z), do: {x, y, z}\n\
         def main(), do: f([1], {1}, 1)\n",
    );
}

/// A bound that names a protocol's domain is also read as the values it
/// admits, and each such reading is a type of its own.
#[test]
fn the_protocol_bounds_of_a_spec_give_their_types_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(
        "@spec f(a, b) :: {a, b} when a: {:x, Enumerable.t()}, b: {:y, Enumerable.t()}\n\
         def f(x, y), do: {x, y}\n\
         def main(), do: f({:x, [1]}, {:y, [1]})\n",
    );
}

/// `Enum.concat/2`'s spec has variables that share one position, so their
/// addressed forms are first interned as the spec is resolved.
#[test]
fn the_variables_of_a_spec_get_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids("def main(), do: Enum.concat([1], [\"a\"])\n");
}

/// Both arguments bind both variables, so each variable takes the union of two
/// readings, and each union is a type of its own.
#[test]
fn the_variables_two_arguments_share_get_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(
        "@spec f({a, b}, {a, b}) :: {a, b} when a: var, b: var\n\
         def f(x, _y), do: x\n\
         def main(), do: f({1, :a}, {\"s\", 2.5})\n",
    );
}

/// Several calls in one body each choose between destinations, and planning
/// each choice interns types.
#[test]
fn the_calls_that_choose_a_destination_give_their_types_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(include_str!(
        "../../fixtures/01760_a_literal_made_of_constants_reads_the_same_as_one_built_from_its_parts.fz"
    ));
}

/// Two calls in `main` each have targets that are given a tuple or an atom,
/// and recording what a target is given interns types.
#[test]
fn the_targets_of_a_bodys_calls_give_their_types_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(
        "def p(n) when n > 0, do: {:a, n}\n\
         def p(_), do: :b\n\
         def q(n) when n > 0, do: {:c, n}\n\
         def q(_), do: :d\n\
         def r({:a, n}), do: n\n\
         def r(x), do: x\n\
         def s({:c, n}), do: n\n\
         def s(x), do: x\n\
         def main(), do: {r(p(1)), s(q(1))}\n",
    );
}

/// A body holds values of several types that no job has projected yet, and
/// projecting a type interns the types inside it.
#[test]
fn the_value_types_of_a_body_give_their_parts_the_same_ids_on_every_compile() {
    assert_every_compile_gives_the_same_ids(
        r#"
def decode(b), do: val(b)
def val(<<"{", r :: binary>>), do: object(r, %{})
def val(<<"[", r :: binary>>), do: array(r, [])
def val(b), do: {:error, b}
def object(<<"}", r :: binary>>, acc), do: {:ok, acc, r}
def object(b, acc), do: object_value(val(b), acc)
def object_value({:ok, v, r}, acc), do: object(r, Map.put(acc, "k", v))
def object_value(other, _acc), do: other
def array(<<"]", r :: binary>>, acc), do: {:ok, acc, r}
def array(b, acc), do: array_value(val(b), acc)
def array_value({:ok, v, r}, acc), do: array(r, [v | acc])
def array_value(other, _acc), do: other
def roundtrip(v), do: same(decode("true"), v)
def same(_other, _original), do: false
def main(), do: {roundtrip(true), decode("{true}"), decode("[{true}]")}
"#,
    );
}

#[test]
fn live_executable_order_distinguishes_every_pair_of_distinct_live_types() {
    use fz_engine::SemanticOrd;
    let tel = ConfiguredTelemetry::new();
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("fixtures/00571_enum_predicate_search.fz".to_string()),
        text: include_str!("../../fixtures/00571_enum_predicate_search.fz").to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let executables = compiler
        .product_executable_inventory(root)
        .expect("fixture must compile");
    let types = compiler.types_for_test();
    let live = types.interned_tys();
    let reachable_by_executable = executables
        .iter()
        .map(|executable| types.activation_reachable_tys(executable.activation.arrow))
        .collect::<Vec<_>>();
    let mut measured_pairs = Vec::new();
    for (index, left) in live.iter().enumerate() {
        for right in &live[index + 1..] {
            let distinct_executable_owners = reachable_by_executable.iter().enumerate().any(|(left_index, tys)| {
                tys.contains(left)
                    && reachable_by_executable
                        .iter()
                        .enumerate()
                        .any(|(right_index, tys)| right_index != left_index && tys.contains(right))
            });
            if !distinct_executable_owners {
                continue;
            }
            let activation_forward = types.cmp_activation_ty(*left, *right);
            let activation_reverse = types.cmp_activation_ty(*right, *left);
            let storage_forward = types.cmp_ty(*left, *right);
            let storage_reverse = types.cmp_ty(*right, *left);
            assert_ne!(
                activation_forward,
                std::cmp::Ordering::Equal,
                "distinct live types must not collapse in activation order: {}",
                types.activation_order_evidence_for_test(*left, *right),
            );
            assert_eq!(
                activation_forward,
                activation_reverse.reverse(),
                "activation order must be antisymmetric: {}",
                types.activation_order_evidence_for_test(*left, *right),
            );
            assert_ne!(
                storage_forward,
                std::cmp::Ordering::Equal,
                "distinct live types must not collapse in storage order: {}",
                types.activation_order_evidence_for_test(*left, *right),
            );
            assert_eq!(
                storage_forward,
                storage_reverse.reverse(),
                "storage order must be antisymmetric: {}",
                types.activation_order_evidence_for_test(*left, *right),
            );
            measured_pairs.push((*left, *right));
        }
    }
    assert!(
        !measured_pairs.is_empty(),
        "fixture must hold live types owned by different executables, or nothing was measured"
    );
    for (index, left) in executables.iter().enumerate() {
        for right in &executables[index + 1..] {
            assert_ne!(
                left, right,
                "executable inventory must be deduplicated by exact identity"
            );
            assert_ne!(
                left.semantic_cmp(right, types),
                std::cmp::Ordering::Equal,
                "typed executable order must be total for distinct live keys: left={left:?}; right={right:?}"
            );
        }
    }
}

/// The `add1` fixture, submitted and rooted at `main/0`: the shared "ordinary,
/// fully resolvable root" setup the `fact_wait_budget_exceeded`/
/// `request_budget_exhausted` end-to-end tests drive through the budget seam.
fn add1_world(_tel: &ConfiguredTelemetry) -> (World, RootId) {
    let mut world = World::new();
    world.submit_code(
        Some("fixtures/00382_add1_call_fuse.fz".to_string()),
        include_str!("../../fixtures/00382_add1_call_fuse.fz").to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    (world, root)
}

#[test]
fn string_error_reports_fact_wait_budget_exceeded() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = RootId::for_test(7);
    let fact = some_fact();
    let budget = 12;

    let message = <String as ProductDriveError>::fact_wait_budget_exceeded(
        &mut world,
        &tel,
        ProductScope::Root(root),
        budget,
        &fact,
    );

    assert_eq!(
        message,
        format!(
            "compiler2 root {} product path exhausted its fact-wait budget of {} jobs; the last wait was on {}",
            root.as_u32(),
            budget,
            fact.fact().kind_label()
        )
    );
}

#[test]
fn string_error_reports_request_budget_exhausted_with_last_wait() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let root = RootId::for_test(7);
    let last_wait = Some((ProductKey::RootBackendProduct(root), vec![PullWait::Fact(some_fact())]));
    let budget = 7;

    let message = <String as ProductDriveError>::request_budget_exhausted(
        &mut world,
        &tel,
        ProductScope::Root(root),
        budget,
        last_wait.as_ref().map(|(key, waits)| (key, waits.as_slice())),
    );

    let (key, waits) = last_wait.as_ref().expect("test built a Some last_wait");
    assert_eq!(
        message,
        format!(
            "compiler2 root {} product backend exhausted its budget of {} requests; the last request was waiting on {}, with {} pending wait",
            root.as_u32(),
            budget,
            key.kind(),
            waits.len()
        )
    );
}

// --- end-to-end: genuine drive failures reaching each hook ---------------

/// `no_ready_producer`: a root submitted for a function name that is never
/// defined by any submitted code. `produce_root_backend_product`'s keying
/// waits (`RootEntry`, `InputDemand`, `Recursive`) are all still unsettled
/// -- `SeedRoot` claims `RootEntry` as an output on its very first
/// (still-blocked) run, but a blocked publisher's claims stay dirty
/// (`Scheduler::complete`: "pausing is not recanting"), so `RootEntry`
/// itself never reads as settled either. Every one of the three keying
/// waits is an equally genuine dead end here, so which one this hook names
/// in its own (undiagnosed) fallback message is the order the pull-drive
/// tries them in -- pinned deterministically (`drive_root_backend_product_with_budgets`
/// sorts a multi-wait `PullOutcome` before processing it), not an accident
/// of hash iteration. But the hook also shares
/// `ExecutionContext::report_unresolved_waits`, which scans the whole
/// frontier, not just that one keying wait -- and among these three, the
/// one fact kind `World::unresolved_issue` recognizes is the function
/// itself, so the diagnostic actually reported names the undefined
/// function, not `RootEntry`. This is a real dead end reachable from
/// ordinary (if buggy) input -- a typo'd entry-point name -- not a
/// fabricated one.
#[test]
fn string_error_end_to_end_no_ready_producer_from_undefined_root_entry() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut compiler = Compiler2::new(tel);
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "totally_undefined_entry".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });

    let error = compiler
        .run_root_interp(root)
        .expect_err("a root naming an entry no code ever defines should never settle");

    let fact = FactUse::settled(FactKey::RootEntry(root));
    assert_eq!(
        error,
        RunFailure::Error(format!(
            "compiler2 root {} product path waited on {} with no ready producer",
            root.as_u32(),
            fact.fact().kind_label()
        )),
        "the String path's own fallback should still name the undefined entry's RootEntry keying wait, got: {error}"
    );

    let event = capture
        .last(&["fz", "diag", "error"])
        .expect("no-ready-producer should also emit the shared unresolved-function diagnostic");
    assert_eq!(diagnostic_code(&event), codes::RESOLVE_UNKNOWN_FUNCTION.0);
    assert_eq!(
        diagnostic_message(&event),
        "function `totally_undefined_entry/0` is not defined",
        "the shared diagnostic should name the actual undefined function, not the RootEntry keying wait"
    );
}

#[test]
fn fatal_error_end_to_end_no_ready_producer_from_undefined_root_entry() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut world = World::new();
    let root = world.submit_root(None, "totally_undefined_entry".to_string(), 0, ExecutableNeed::Value);

    let outcome = drive_retained_backend_fatal(&mut world, &tel, root);
    assert!(
        matches!(&outcome, Err(FatalError)),
        "the retained backend product should fail fatally when its entry is never defined, got: {outcome:?}"
    );

    let event = capture
        .last(&["fz", "diag", "error"])
        .expect("no-ready-producer should emit the shared unresolved-function diagnostic");
    assert_eq!(diagnostic_code(&event), codes::RESOLVE_UNKNOWN_FUNCTION.0);
    assert_eq!(
        diagnostic_message(&event),
        "function `totally_undefined_entry/0` is not defined",
        "the FatalError path should report the same shared diagnostic the String path does"
    );
}

/// `fact_wait_budget_exceeded`: an ordinary, fully resolvable root (`add1`),
/// driven through the test-only budget seam with the per-prerequisite job
/// budget forced to zero. The exact prerequisite-set loop's budget check runs
/// after every job unconditionally, so the very first job any real prerequisite runs
/// already exceeds a budget of zero -- this is the same check production
/// hits at 50,001 jobs, just forced early so the test stays fast.
#[test]
fn string_error_end_to_end_fact_wait_budget_exceeded_on_a_real_drive() {
    let tel = ConfiguredTelemetry::new();
    let (mut world, root) = add1_world(&tel);

    let result = super::super::product_drive::drive_root_backend_product_with_budgets::<_, String>(
        &mut world,
        &tel,
        &mut Default::default(),
        root,
        super::super::product_drive::PRODUCT_DRIVE_BUDGET,
        0,
    );
    let error = match result {
        Ok(_) => panic!("a zero fact-wait budget should trip on the first job any real fact-wait runs"),
        Err(error) => error,
    };
    assert!(
        error.contains(&format!(
            "compiler2 root {} product path exhausted its fact-wait budget of 0 jobs; the last wait was on ",
            root.as_u32()
        )),
        "should report the fact-wait budget exceeded template, got: {error}"
    );
}

#[test]
fn one_product_prerequisite_set_emits_one_quiescence_step_with_both_readiness_changes() {
    let tel = ConfiguredTelemetry::new();
    let steps = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&steps);
    tel.attach_raw_event1::<fz_engine::AppliedStep<Job, DependencyKey>, _>(
        &["fz", "compiler2", "work_graph", "quiesced"],
        move |_, _, _, step| observed.borrow_mut().push(step.clone()),
    );
    let mut world = World::new();
    let root = RootId::for_test(88);
    let code = super::super::SourceOwner::for_test(0);
    let left = FactKey::CodeIndexed(code);
    let right = FactKey::CodeScoped(code);
    let left_job = Job::IndexCode(code);
    let right_job = Job::ScopeCode(code);

    let complete = |world: &mut World, job, reads, outputs, changed| {
        super::super::drive::ExecutionContext::new(world, &tel).complete_job(
            job,
            super::super::drive::JobEffects {
                reads,
                outputs,
                changed,
                ..super::super::drive::JobEffects::default()
            },
        )
    };
    complete(
        &mut world,
        left_job.clone(),
        vec![FactUse::current(right.clone())],
        vec![left.clone()],
        vec![left.clone()],
    );
    complete(
        &mut world,
        right_job,
        vec![FactUse::current(left.clone())],
        vec![right.clone()],
        vec![right.clone()],
    );
    assert_eq!(world.work_graph.pop().map(|(job, _)| job), Some(left_job.clone()));
    complete(
        &mut world,
        left_job,
        vec![FactUse::current(right.clone())],
        vec![left.clone()],
        Vec::new(),
    );
    while world.work_graph.pop().map(|(job, _)| job).is_some() {}
    assert!(!world.fact_is_settled(&left));
    assert!(!world.fact_is_settled(&right));

    let mut driver = super::super::pull::ProductDriver::new(&tel, root);
    super::super::product_drive::drive_root_product_with::<_, String>(
        &mut world,
        &tel,
        ProductScope::Root(root),
        ProductKey::RootBackendProduct(root),
        &mut driver,
        None,
        10,
        10,
        |world, _, _| {
            let waits = [&left, &right]
                .into_iter()
                .filter(|fact| !world.fact_is_settled(fact))
                .map(|fact| PullWait::Fact(FactUse::settled(fact.clone())))
                .collect::<Vec<_>>();
            if waits.is_empty() {
                PullOutcome::Produced(ProductValue::Unit)
            } else {
                PullOutcome::Waiting(waits)
            }
        },
    )
    .expect("the locally clean prerequisite cycle should settle at the drain");

    let steps = steps.borrow();
    assert_eq!(steps.len(), 1, "one prerequisite set must cross one arbiter boundary");
    assert_eq!(
        steps[0]
            .changed
            .iter()
            .map(|change| change.key.clone())
            .collect::<crate::fast_hash::HashSet<_>>(),
        crate::fast_hash::HashSet::from_iter([DependencyKey::Fact(left), DependencyKey::Fact(right)]),
        "the atomic step must retain both typed readiness changes"
    );
}

#[test]
fn fatal_error_end_to_end_fact_wait_budget_exceeded_on_a_real_drive() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let (mut world, root) = add1_world(&tel);

    let result = super::super::product_drive::drive_root_backend_product_with_budgets::<_, FatalError>(
        &mut world,
        &tel,
        &mut Default::default(),
        root,
        super::super::product_drive::PRODUCT_DRIVE_BUDGET,
        0,
    );
    assert_eq!(
        result.err(),
        Some(FatalError),
        "a zero fact-wait budget should trip fatally on a real drive"
    );

    // `add1` is fully resolvable; a forced budget of zero cuts the loop off
    // mid-progress, not at a genuine dead end, so `World::unresolved_waits`
    // has nothing for `ExecutionContext::report_unresolved_waits` to name —
    // same as a push drive that was never actually stuck reports nothing.
    assert_eq!(
        capture.count(&["fz", "diag", "error"]),
        0,
        "an artificially tiny budget on an otherwise-resolvable root should not fabricate a diagnostic"
    );
}

/// `request_budget_exhausted`: the same ordinary `add1` root, driven with the outer
/// product-stack budget forced small enough that the stack pull cannot reach
/// a settled `RootBackendProduct` before the budget runs out, while the inner
/// fact-wait budget stays generous so real jobs run and populate `last_wait`
/// with genuine content (not `None`).
#[test]
fn string_error_end_to_end_request_budget_exhausted_on_a_real_drive() {
    let tel = ConfiguredTelemetry::new();
    let (mut world, root) = add1_world(&tel);

    let result = super::super::product_drive::drive_root_backend_product_with_budgets::<_, String>(
        &mut world,
        &tel,
        &mut Default::default(),
        root,
        3,
        super::super::product_drive::PRODUCT_DRIVE_BUDGET,
    );
    let error = match result {
        Ok(_) => panic!("a product-stack budget of 3 should exhaust before add1's product settles"),
        Err(error) => error,
    };
    assert!(
        error.starts_with(&format!(
            "compiler2 root {} product backend exhausted its budget of 3 requests; the last request was waiting on ",
            root.as_u32()
        )) && error.contains("pending wait"),
        "should report the request budget exhausted with a populated last wait, got: {error}"
    );
}

/// Every drive ends with one `pull.drive.finished` naming the turns it was
/// charged against its budget: all of the budget when it ran out, and no more
/// than the budget otherwise. Drives of program-scoped products nested inside
/// the root's report on their own.
#[test]
fn every_drive_reports_the_requests_it_spent() {
    let tel = ConfiguredTelemetry::new();
    let drives = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed_drives = std::rc::Rc::clone(&drives);
    let root_of_drive = std::rc::Rc::new(std::cell::Cell::new(RootId::for_test(0)));
    let root_of_drive_observed = std::rc::Rc::clone(&root_of_drive);
    tel.attach_raw_event2::<ProductKey, super::super::pull::ProductDriveReport, _>(
        &["fz", "compiler2", "pull", "drive", "finished"],
        move |_, _, _, key, report| {
            if key == &ProductKey::RootBackendProduct(root_of_drive_observed.get()) {
                observed_drives.borrow_mut().push(*report);
            }
        },
    );
    let (mut world, root) = add1_world(&tel);
    root_of_drive.set(root);

    let mut sessions = Default::default();
    let exhausted = super::super::product_drive::drive_root_backend_product_with_budgets::<_, String>(
        &mut world,
        &tel,
        &mut sessions,
        root,
        3,
        super::super::product_drive::PRODUCT_DRIVE_BUDGET,
    );
    assert!(exhausted.is_err());
    let settled = super::super::product_drive::drive_root_backend_product_with_budgets::<_, String>(
        &mut world,
        &tel,
        &mut sessions,
        root,
        super::PRODUCT_DRIVE_BUDGET,
        super::PRODUCT_DRIVE_BUDGET,
    );
    assert!(settled.is_ok(), "{:?}", settled.err());

    let drives = drives.borrow();
    let budget = super::super::product_drive::PRODUCT_DRIVE_BUDGET;
    assert_eq!(drives.len(), 2);
    assert_eq!(drives[0].requests, 3, "an exhausted drive spent its whole budget");
    assert_eq!(drives[0].budget, 3);
    assert!(
        0 < drives[1].requests && drives[1].requests < budget,
        "a settled drive spent some of its budget, got {}",
        drives[1].requests
    );
    assert_eq!(drives[1].budget, budget);
}

/// `job_failed`: a runtime root submitted against a `defmacro` entry.
/// `jobs::root::seed_root` rejects a `RootKind::Runtime` root whose function
/// `is_macro` before it publishes anything, returning `Err(FatalError)`
/// straight from `jobs::run`. `SeedRoot` is the sole producer named by every
/// one of `produce_root_backend_product`'s keying waits
/// (`RootEntry`/`InputDemand`/`Recursive`) and is already agenda-queued
/// from the root's own ignition, so it runs -- and fails -- inside
/// `drive_product_fact_wait`'s own job loop while satisfying the first of
/// those waits, not somewhere else in the pipeline: a genuine, minimal
/// construction of the seam under test, not a fabricated one.
#[test]
fn string_error_end_to_end_job_failed_from_runtime_root_targeting_a_macro() {
    let tel = ConfiguredTelemetry::new();
    let finished = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let observed = std::rc::Rc::clone(&finished);
    tel.attach_raw_event1::<PullSession, _>(
        &["fz", "compiler2", "pull", "session", "finished"],
        move |_, _, _, session| observed.borrow_mut().push(session.work_ledger().ran),
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("macro_only_root.fz".to_string()),
        text: "defmacro inc(x) do\n  quote do: unquote(x) + 1\nend\n".to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "inc".to_string(),
        arity: 1,
        need: ExecutableNeed::Value,
    });

    let error = compiler
        .run_root_interp(root)
        .expect_err("a runtime root targeting a macro entry must fail, not silently succeed");

    // `produce_root_backend_product`'s keying waits are all still unsettled
    // (`RootEntry`, `InputDemand`, `Recursive`), and `SeedRoot` -- the only
    // producer any of the three names -- is already agenda-queued from the
    // root's own ignition, so it runs while satisfying the *first* wait the
    // pull-drive tries. That order is pinned deterministically (a
    // multi-wait `PullOutcome` is sorted before processing), not an
    // accident of hash iteration: `RootEntry`, not `Recursive`, even though
    // `SeedRoot` never gets far enough to publish either fact on this
    // rejecting run.
    let fact = FactUse::settled(FactKey::RootEntry(root));
    let job = Job::SeedRoot(root);
    assert_eq!(
        error,
        RunFailure::Error(format!(
            "compiler2 root {} product path failed while producing {:?}: {:?}",
            root.as_u32(),
            fact,
            job
        )),
        "the String path should report the RootEntry fact-wait's SeedRoot job failure, got: {error}"
    );
    let mut finished_work = WorkStartTally::default();
    for work in finished.borrow().iter().copied() {
        finished_work.add(work);
    }
    assert_eq!(finished_work, compiler.world().work_start_tally());
    assert_eq!(
        compiler.retained_product_counts().0,
        finished.borrow().len(),
        "every failed nested activation must finish and restore its retained session"
    );
}

#[test]
fn fatal_error_end_to_end_job_failed_from_runtime_root_targeting_a_macro() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let mut world = World::new();
    world.submit_code(
        Some("macro_only_root.fz".to_string()),
        "defmacro inc(x) do\n  quote do: unquote(x) + 1\nend\n".to_string(),
    );
    let root = world.submit_root(None, "inc".to_string(), 1, ExecutableNeed::Value);

    let outcome = drive_retained_backend_fatal(&mut world, &tel, root);
    assert!(
        matches!(&outcome, Err(FatalError)),
        "the retained backend product should fail fatally when its root targets a macro, got: {outcome:?}"
    );

    // `job_failed` forwards the failed job's own `FatalError` unchanged, so
    // exactly one diagnostic reaches telemetry: `SeedRoot`'s own
    // `emit_root_error`, not a second one from this boundary.
    assert_eq!(
        capture.count(&["fz", "diag", "error"]),
        1,
        "job_failed must not emit a diagnostic on top of the failing job's own"
    );
    let event = capture
        .last(&["fz", "diag", "error"])
        .expect("SeedRoot's macro rejection should emit an error diagnostic");
    let message = diagnostic_message(&event);
    assert_eq!(
        message, "compiler2 runtime root cannot target macro `inc/1`",
        "should surface SeedRoot's own rejection message unchanged"
    );
}

#[test]
fn fatal_error_end_to_end_request_budget_exhausted_on_a_real_drive() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &[]);
    let (mut world, root) = add1_world(&tel);

    let result = super::super::product_drive::drive_root_backend_product_with_budgets::<_, FatalError>(
        &mut world,
        &tel,
        &mut Default::default(),
        root,
        3,
        super::super::product_drive::PRODUCT_DRIVE_BUDGET,
    );
    assert_eq!(
        result.err(),
        Some(FatalError),
        "a product-stack budget of 3 should exhaust fatally before add1's product settles"
    );

    // Same as `fatal_error_end_to_end_fact_wait_budget_exceeded_on_a_real_drive`:
    // `add1` is fully resolvable, so an artificially small outer product-stack
    // budget stops the pull mid-progress, not at a genuine dead end, and
    // `ExecutionContext::report_unresolved_waits` has nothing to name.
    assert_eq!(
        capture.count(&["fz", "diag", "error"]),
        0,
        "an artificially tiny stack budget on an otherwise-resolvable root should not fabricate a diagnostic"
    );
}

#[test]
fn recursive_effect_publication_releases_parked_group_members() {
    let tel = ConfiguredTelemetry::new();
    let events = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let requested = std::rc::Rc::clone(&events);
    tel.attach_raw_event2::<ProductKey, super::super::pull::ProductRequestId, _>(
        &["fz", "compiler2", "pull", "product", "requested"],
        move |_, _, _, key, _| {
            if matches!(key, ProductKey::ExecutableEffects(_)) {
                requested.borrow_mut().push((key.clone(), false));
            }
        },
    );
    let settled = std::rc::Rc::clone(&events);
    tel.attach_raw_event3::<ProductKey, ProductValue, ProductSettlement, _>(
        &["fz", "compiler2", "pull", "product", "settled"],
        move |_, _, _, key, _, settlement| {
            if matches!(key, ProductKey::ExecutableEffects(_)) && settlement.group.is_some() {
                settled.borrow_mut().push((key.clone(), true));
            }
        },
    );

    let mut world = World::new();
    world.submit_code(
        Some("effects_star.fz".to_string()),
        r#"
        def hub(<<>>, acc), do: acc
        def hub(<<0, rest::binary>>, acc), do: left(rest, acc)
        def hub(<<_byte, rest::binary>>, acc), do: right(rest, acc)
        def left(<<>>, acc), do: acc
        def left(<<0, rest::binary>>, acc), do: hub(rest, acc + 1)
        def left(<<_byte, _::binary>>, acc), do: acc + 7
        def right(<<>>, acc), do: acc
        def right(<<0, rest::binary>>, acc), do: hub(rest, acc + 2)
        def right(<<_byte, _::binary>>, acc), do: acc + 8
        def main(), do: hub(<<0, 0, 1, 0>>, 0)
        "#
        .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
        .expect("the mutually recursive effect group should settle");

    let mut published_members = crate::fast_hash::HashSet::default();
    let mut repulled_members = Vec::new();
    for (member, publication) in events.borrow().iter() {
        if *publication {
            published_members.insert(member.clone());
        } else if published_members.contains(member) {
            repulled_members.push(member.clone());
        }
    }
    assert!(
        published_members.len() >= 3,
        "the fixture must exercise mutual recursion"
    );
    assert!(
        repulled_members.is_empty(),
        "repulled already published members: {repulled_members:?}"
    );
}

/// A settled product depends only on settled products.
///
/// `ProductMemo::dependency_reaches` -- the recursive-group gate and the strong
/// component behind it -- walks only the dependencies of products that have not
/// settled. Its justification is that a wait cycle cannot run through a settled
/// product: reading one returns the value it already holds, so nothing waits on
/// it and it waits on nothing. This test pins the memo state that makes that
/// true, and so makes skipping settled products lossless rather than merely
/// safe: if a settled product could depend on an unsettled one, a real cycle
/// could route through it and the walk would answer `false` where the answer is
/// `true`, waiting on a dependency that is waiting back.
///
/// A closure passed through a runtime-library reducer is the shape that builds
/// the widest graph: callable constructions, runtime demand and executable
/// facts all take part, and the recursive kind appears.
#[test]
fn settled_products_depend_only_on_settled_products() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("settled_dependencies.fz".to_string()),
        "def main() do\n  dbg(Enum.reduce([1, 2, 3], 0, fn (x, acc) -> acc + x end))\nend\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);

    let (_program, driver) =
        super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
            .expect("the reducer root should settle");
    let session = driver.session();
    let memo = session.memo();

    let unsettled = memo
        .dependency_edges()
        .filter(|(reader, _)| memo.is_settled(reader))
        .filter(|(_, dependency)| !memo.is_settled(dependency))
        .map(|(reader, dependency)| (reader.kind(), dependency.kind()))
        .collect::<std::collections::BTreeSet<_>>();
    assert!(
        unsettled.is_empty(),
        "settled products should hold no dependency on an unsettled product, \
         or a wait cycle could route through one: {unsettled:?}"
    );

    // Guard against the assertion above passing vacuously: the kind whose
    // recursive groups the walk serves must be present and self-loop, so this
    // drive really did exercise the graph the walk is pruning.
    let kinds = memo
        .dependency_edges()
        .map(|(reader, dependency)| (reader.kind(), dependency.kind()))
        .collect::<std::collections::BTreeSet<_>>();
    let kind = "callable_construction";
    assert!(
        kinds.contains(&(kind, kind)),
        "{kind} should depend on its own kind here, or this drive is not exercising \
         the recursive groups the walk serves (edges: {kinds:?})"
    );
}

#[test]
fn executable_scoped_products_record_the_shared_executable_fact_as_an_ordinary_dependency() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("executable_fact_consumers.fz".to_string()),
        "def left(x), do: fn(y) -> x + y end\n\
         def right(x), do: fn(y) -> x * y end\n\
         def count(0), do: fn(x) -> x end\n\
         def count(n), do: count(n - 1)\n\
         def even(0), do: fn(x) -> x end\n\
         def even(n), do: odd(n - 1)\n\
         def odd(0), do: fn(x) -> x + 1 end\n\
         def odd(n), do: even(n - 1)\n\
         def main() do\n\
           l = left(1)\n\
           r = right(2)\n\
           c = count(3)\n\
           e = even(4)\n\
           dbg({l.(3), r.(4), c.(1), e.(1)})\n\
         end\n"
            .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let (_program, driver) =
        super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
            .expect("the executable-fact consumer fixture should settle");
    let session = driver.session();
    let memo = session.memo();

    let mut observed = std::collections::BTreeSet::new();
    for key in memo.produced_keys() {
        if !matches!(key, ProductKey::CallableConstruction(_) | ProductKey::AbiExecutable(_)) {
            continue;
        }
        observed.insert(key.kind());
        let dependencies = memo
            .fact_dependencies(key)
            .unwrap_or_else(|| panic!("settled product should expose dependencies: {key:?}"));
        let reads_body = match key {
            ProductKey::AbiExecutable(executable) => {
                dependencies.contains_key(&FactUse::settled(FactKey::MaterializedExecutable(executable.clone())))
            }
            ProductKey::CallableConstruction(_) => dependencies
                .keys()
                .any(|fact| matches!(fact, FactUse::Settled(FactKey::ExecutableFacts(_)))),
            _ => unreachable!(),
        };
        assert!(
            reads_body,
            "{} must record its settled body input directly: {dependencies:?}",
            key.kind(),
        );
    }
    for expected in ["abi_executable", "callable_construction"] {
        assert!(
            observed.contains(expected),
            "fixture did not exercise {expected}; observed {observed:?}"
        );
    }
}

/// A settled prerequisite's readiness movement re-runs nobody. Dirtying
/// `LoweredBody` moves `ExecutableFacts` in readiness only (same revision) and
/// wakes no completed subscriber, `Settled` or `Current`; when the
/// prerequisite settles again at the same revision the executable fact is
/// settled again without its producer running, and no product is touched.
#[test]
fn a_settled_prerequisites_readiness_flip_settles_its_dependent_fact_without_running_its_producer() {
    let tel = ConfiguredTelemetry::new();
    let executable_fact_trace = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(
        Job,
        Vec<fz_engine::FactChange<DependencyKey>>,
        Vec<fz_engine::FactMovement<DependencyKey>>,
    )>::new()));
    let observed_trace = std::rc::Rc::clone(&executable_fact_trace);
    tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            observed_trace.borrow_mut().push((
                completion.job.clone(),
                completion.changed.clone(),
                completion.movements.clone(),
            ));
        },
    );
    let mut world = World::new();
    world.submit_code(
        Some("equal_executable_facts.fz".to_string()),
        "def main(), do: 42\ndef observer_subject(), do: 0\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let (_program, mut driver) =
        super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
            .expect("the equal-reproduction fixture should settle");
    let observer_root = world.submit_root(None, "observer_subject".to_string(), 0, ExecutableNeed::Value);
    let generations = driver
        .session()
        .memo()
        .produced_keys()
        .map(|key| (key.clone(), driver.session().memo().generation(key)))
        .collect::<crate::fast_hash::HashMap<_, _>>();
    let executable = generations
        .keys()
        .find_map(|key| match key {
            ProductKey::AbiExecutable(executable) if executable.activation.function == world.root_function(root) => {
                Some(executable.clone())
            }
            _ => None,
        })
        .expect("the settled root should contain a materialized executable");
    let fact = FactKey::ExecutableFacts(executable.clone());
    let revision = world
        .fact_revision(&fact)
        .expect("the executable fact should already be published");
    let producer = Job::DeriveExecutableFacts(executable.clone());
    let prerequisite = FactKey::LoweredBody(executable.activation.function);
    let prerequisite_revision = world
        .fact_revision(&prerequisite)
        .expect("the lowered body prerequisite should already be published");
    let prerequisite_job = Job::LowerFunction(executable.activation.function);
    let observer = Job::DefineFunction(world.root_function(observer_root));
    // A root submitted for a name no code defines: real and allocated, but
    // deliberately left unsettled, so it stays as unrelated as a wait target
    // needs to be.
    let unrelated_root = world.submit_root(None, "unrelated_sentinel".to_string(), 0, ExecutableNeed::Value);
    let observer_completion = super::super::drive::ExecutionContext::new(&mut world, &tel).complete_job(
        observer.clone(),
        super::super::drive::JobEffects {
            reads: vec![FactUse::current(fact.clone()), FactUse::settled(fact.clone())],
            ..super::super::drive::JobEffects::default()
        },
    );
    assert!(observer_completion.changed.is_empty());
    executable_fact_trace.borrow_mut().clear();

    let (prerequisite_outputs, prerequisite_reads) = world.standing_claims_and_reads(&prerequisite_job);
    assert!(prerequisite_outputs.contains(&prerequisite));
    let dirtied = super::super::drive::ExecutionContext::new(&mut world, &tel).complete_job(
        prerequisite_job.clone(),
        super::super::drive::JobEffects {
            reads: prerequisite_reads.into_iter().collect(),
            waits: vec![FactUse::settled(FactKey::RootEntry(unrelated_root))],
            outputs: prerequisite_outputs,
            ..super::super::drive::JobEffects::default()
        },
    );
    let executable_fact_dirtied = dirtied
        .movements
        .iter()
        .find(|movement| movement.key == DependencyKey::Fact(fact.clone()))
        .unwrap_or_else(|| {
            panic!(
                "dirtying a settled prerequisite must make its executable-fact reader unready: {:?}",
                dirtied.movements
            )
        });
    assert_eq!(
        executable_fact_dirtied.state,
        fz_engine::FactState {
            revision: Some(revision),
            settled: false,
        },
        "the executable fact must move only in readiness while its settled prerequisite can move",
    );
    for wake in &dirtied.wakes {
        assert_ne!(
            wake.job, producer,
            "a completed Settled subscriber is not woken: {wake:?}"
        );
        assert_ne!(
            wake.job, observer,
            "a completed Settled subscriber is not woken: {wake:?}"
        );
        assert_ne!(
            wake.cause,
            FactUse::current(DependencyKey::Fact(prerequisite.clone())),
            "readiness-only movement must not wake a Current reader",
        );
        assert_ne!(
            wake.cause,
            FactUse::current(DependencyKey::Fact(fact.clone())),
            "readiness-only movement must not wake a Current reader",
        );
    }
    assert_eq!(world.fact_revision(&prerequisite), Some(prerequisite_revision));
    assert_eq!(world.fact_revision(&fact), Some(revision));
    assert!(!world.fact_is_settled(&prerequisite));
    assert!(!world.fact_is_settled(&fact));

    let unrelated_content = ProductKey::NativeProgram(unrelated_root);
    assert_eq!(driver.session().memo().generation(&unrelated_content), None);
    apply_world_fact_movements(&mut driver, &dirtied.movements);
    assert_eq!(
        driver.pull(
            &mut WorldProductProducers::new(&mut world, &tel),
            unrelated_content.clone()
        ),
        PullOutcome::wait_on_product(ProductKey::RootBackendProduct(unrelated_root)),
        "reconciling through an unrelated request must not validate the dirty root"
    );
    for (key, generation) in &generations {
        assert_eq!(
            driver.session().memo().generation(key),
            *generation,
            "reconciling the unready movement must retain {key:?} while the fact can settle equal",
        );
    }

    let effects = super::super::jobs::run(
        &mut super::super::drive::ExecutionContext::new(&mut world, &tel),
        &prerequisite_job,
    )
    .expect("the unchanged prerequisite should reproduce");
    let prerequisite_settled =
        super::super::drive::ExecutionContext::new(&mut world, &tel).complete_job(prerequisite_job.clone(), effects);
    assert_eq!(world.fact_revision(&prerequisite), Some(prerequisite_revision));
    assert!(
        world.fact_is_settled(&prerequisite),
        "the equal prerequisite conclusion must restore settledness"
    );
    apply_world_fact_movements(&mut driver, &prerequisite_settled.movements);

    let mut rerun = Vec::new();
    while let Some((ready, _)) = world.pop_runnable(&tel) {
        if ready == observer {
            continue;
        }
        let effects = super::super::jobs::run(
            &mut super::super::drive::ExecutionContext::new(&mut world, &tel),
            &ready,
        )
        .expect("the unchanged prerequisite cone should reproduce");
        let completion =
            super::super::drive::ExecutionContext::new(&mut world, &tel).complete_job(ready.clone(), effects);
        apply_world_fact_movements(&mut driver, &completion.movements);
        rerun.push(ready);
    }
    assert!(
        !rerun.contains(&producer),
        "the executable fact settles again without its producer running: {rerun:?}",
    );
    assert_eq!(world.fact_revision(&fact), Some(revision));
    assert!(world.fact_is_settled(&fact));

    assert_eq!(
        driver.pull(&mut WorldProductProducers::new(&mut world, &tel), unrelated_content),
        PullOutcome::wait_on_product(ProductKey::RootBackendProduct(unrelated_root)),
        "reconciling equal readiness must leave the unrelated dependency unresolved"
    );
    let root_outcome = driver.pull(
        &mut WorldProductProducers::new(&mut world, &tel),
        ProductKey::RootBackendProduct(root),
    );
    assert!(
        matches!(root_outcome, PullOutcome::Produced(_)),
        "the reconciled root must remain a cache hit: {root_outcome:?}"
    );
    for (key, generation) in &generations {
        assert_eq!(
            driver.session().memo().generation(key),
            *generation,
            "after both readiness movements reconcile, {key:?} must remain standing",
        );
    }

    let trace = executable_fact_trace.borrow();
    let fact_movements = |settled: bool| {
        trace
            .iter()
            .flat_map(|(_, _, movements)| movements)
            .filter(|movement| {
                movement.key == DependencyKey::Fact(fact.clone())
                    && movement.state.revision == Some(revision)
                    && movement.state.settled == settled
            })
            .count()
    };
    assert_eq!(
        fact_movements(false),
        1,
        "the work-graph trace must retain the fact's loss of readiness: {trace:?}",
    );
    assert_eq!(
        fact_movements(true),
        1,
        "the work-graph trace must retain the fact's restored readiness: {trace:?}",
    );
    assert!(
        trace.iter().any(|(job, changes, _)| job == &prerequisite_job
            && changes.iter().any(|change| {
                change.key == DependencyKey::Fact(prerequisite.clone())
                    && change.old_revision == Some(prerequisite_revision)
                    && change.new_revision == Some(prerequisite_revision)
                    && !change.old_settled
                    && change.new_settled
            })),
        "the work-graph trace must retain the prerequisite's readiness change: {trace:?}",
    );
    assert!(
        trace.iter().all(|(job, _, _)| job != &producer),
        "no completion of the executable fact's producer appears in the trace: {trace:?}",
    );
}

/// An executable's facts are derived once per executable: no readiness flip
/// and no equal re-derivation sends a producer around again.
#[test]
fn each_executable_derives_its_facts_exactly_once() {
    let tel = ConfiguredTelemetry::new();
    let runs = std::rc::Rc::new(std::cell::RefCell::new(Vec::<super::super::ExecutableKey>::new()));
    let observed = std::rc::Rc::clone(&runs);
    tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| {
            if let Job::DeriveExecutableFacts(key) = &completion.job {
                observed.borrow_mut().push(key.clone());
            }
        },
    );
    let mut world = World::new();
    world.submit_code(
        Some("derive_once.fz".to_string()),
        "def main(), do: Enum.count(Stream.map([1], fn x -> x + 1 end))\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
        .expect("the program should settle");

    let runs = runs.borrow();
    let keys = runs.iter().collect::<crate::fast_hash::HashSet<_>>();
    assert!(!keys.is_empty());
    assert_eq!(runs.len(), keys.len(), "every executable derives its facts once");
}

#[test]
fn a_callsite_movement_rederives_each_exact_executable_reader_and_leaves_other_roots_standing() {
    fn materialized_executables(
        world: &mut World,
        tel: &ConfiguredTelemetry,
        root: RootId,
    ) -> Vec<super::super::ExecutableKey> {
        let (_program, driver) = super::super::product_drive::drive_root_backend_product::<_, String>(world, tel, root)
            .expect("the root should settle");
        driver
            .session()
            .memo()
            .produced_keys()
            .filter_map(|key| match key {
                ProductKey::AbiExecutable(executable) => Some(executable.clone()),
                _ => None,
            })
            .collect()
    }

    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("executable_fact_movement.fz".to_string()),
        "def add_one(x), do: x + 1\n\
         def main(), do: add_one(41)\n\
         def quiet(), do: :unchanged\n"
            .to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let other_root = world.submit_root(None, "quiet".to_string(), 0, ExecutableNeed::Value);
    let root_executables = materialized_executables(&mut world, &tel, root);
    let other_executables = materialized_executables(&mut world, &tel, other_root);
    let main = root_executables
        .iter()
        .find(|executable| executable.activation.function == world.root_function(root))
        .expect("the root inventory should contain main")
        .clone();
    let alternate = super::super::ExecutableKey {
        activation: main.activation.clone(),
        need: ExecutableNeed::TupleFields(2),
    };
    let alternate_job = Job::DeriveExecutableFacts(alternate.clone());
    assert!(world.demand(alternate_job));
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "the second executable need should derive on the same activation"
    );

    let exact_readers = [main.clone(), alternate];
    let unrelated_revisions = root_executables
        .iter()
        .filter(|executable| executable.activation != main.activation)
        .chain(other_executables.iter())
        .map(|executable| {
            let fact = FactKey::ExecutableFacts(executable.clone());
            (
                executable.clone(),
                world.fact_revision(&fact).expect("unrelated fact revision"),
            )
        })
        .collect::<crate::fast_hash::HashMap<_, _>>();

    let analysis = world
        .activation_analysis(&main.activation)
        .expect("main analysis should be settled");
    let callsite = *analysis.callsites.first().expect("main should contain one callsite");
    let callsite_key = super::super::CallSiteKey {
        activation: main.activation.clone(),
        callsite,
    };
    let mut summary = world
        .callsite_summary(&callsite_key)
        .expect("main callsite summary should be settled")
        .clone();
    summary.return_ty = super::super::semantic::PathResult::Value(world.types_mut().atom());
    assert!(world.define_callsite_summary(callsite_key, super::super::semantic::CallSiteAnswer::Resolved(summary),));
    let callsite_fact = FactKey::ActivationAnalyzed(main.activation.clone());
    let analyze = Job::AnalyzeActivation(main.activation.clone());
    let (outputs, reads) = world.standing_claims_and_reads(&analyze);
    let movement = world.complete_job(
        analyze,
        super::super::drive::JobEffects {
            reads: reads.into_iter().collect(),
            outputs,
            changed: vec![callsite_fact.clone()],
            ..super::super::drive::JobEffects::default()
        },
    );
    let moved_readers = movement
        .wakes
        .iter()
        .filter(|wake| wake.cause == FactUse::settled(DependencyKey::Fact(callsite_fact.clone())))
        .filter_map(|wake| match &wake.job {
            Job::DeriveExecutableFacts(executable) => Some(executable.clone()),
            _ => None,
        })
        .collect::<crate::fast_hash::HashSet<_>>();
    assert_eq!(moved_readers, exact_readers.iter().cloned().collect());

    let revisions = super::super::drive_harness::RevisionCapture::install(&tel);
    assert!(
        matches!(
            super::super::drive::ExecutionContext::new(&mut world, &tel).drive(),
            DriveOutcome::Resolved
        ),
        "the exact executable-fact readers should rederive"
    );
    for executable in exact_readers {
        assert_eq!(
            revisions.contents(&FactKey::ExecutableFacts(executable)),
            1,
            "each need sharing the moved activation should publish changed facts"
        );
    }
    for (executable, revision) in unrelated_revisions {
        assert_eq!(
            world.fact_revision(&FactKey::ExecutableFacts(executable)),
            Some(revision),
            "unrelated executable keys and roots should remain standing"
        );
    }
}

#[test]
fn runtime_demand_is_a_settled_world_fact_for_the_exact_executable() {
    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("runtime_demand_fact.fz".to_string()),
        "def main(), do: 42\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    super::super::product_drive::drive_root_backend_product::<_, String>(&mut world, &tel, root)
        .expect("the root should settle");
    let executable = world.root_entry_executable(root);
    let fact = FactKey::RuntimeDemand(executable.clone());
    assert!(
        world.fact_is_settled(&fact),
        "artifact completion must consume settled demand"
    );
    let input_fact = FactKey::RuntimeDemandInput(executable.clone());
    assert!(
        world.job_outputs(&Job::SeedRoot(root)).contains(&input_fact),
        "the root seed must own the entry executable's liveness contribution",
    );
    assert_eq!(
        world
            .runtime_demand_input(&executable)
            .and_then(|contribution| contribution.return_demand.clone()),
        Some(super::super::RuntimeDemand::whole()),
    );
}

#[cfg(test)]
mod wait_frame_tests {
    use super::super::*;
    use crate::compiler2::pull::{ProductProducers, ProductReadContext};
    use crate::telemetry::ConfiguredTelemetry;

    #[derive(Debug)]
    struct WaitStorage {
        buffer: *const PullWait,
        functions: Vec<crate::compiler2::FunctionId>,
        message: String,
    }

    impl ProductDriveError for WaitStorage {
        fn job_failed<T: crate::telemetry::Telemetry>(
            _: &World,
            _: &T,
            _: ProductScope,
            _: &FactUse<FactKey>,
            _: &Job,
            _: FatalError,
        ) -> Self {
            panic!("unexpected job failure")
        }
        fn no_ready_producer(_: ProductScope, _: &FactUse<FactKey>) -> Self {
            panic!("unexpected missing producer")
        }
        fn fact_wait_budget_exceeded<T: crate::telemetry::Telemetry>(
            _: &mut World,
            _: &T,
            _: ProductScope,
            _: u64,
            _: &FactUse<FactKey>,
        ) -> Self {
            panic!("unexpected fact budget failure")
        }
        fn product_failed<T: crate::telemetry::Telemetry>(_: &World, _: &T, _: ProductScope, _: &ProductKey) -> Self {
            panic!("unexpected product failure")
        }
        fn dependency_failed<T: crate::telemetry::Telemetry>(
            _: &World,
            _: &T,
            _: ProductAddress,
            _: FatalError,
        ) -> Self {
            panic!("unexpected dependency failure")
        }
        fn request_budget_exhausted<T: crate::telemetry::Telemetry>(
            world: &mut World,
            tel: &T,
            scope: ProductScope,
            budget: u64,
            last_wait: Option<(&ProductKey, &[PullWait])>,
        ) -> Self {
            let (_, waits) = last_wait.as_ref().expect("the drive observed a wait");
            Self {
                buffer: waits.as_ptr(),
                functions: waits
                    .iter()
                    .filter_map(|wait| {
                        let PullWait::Product(key) = wait else { return None };
                        Some(positioned_function(key))
                    })
                    .collect(),
                message: String::request_budget_exhausted(world, tel, scope, budget, last_wait),
            }
        }
    }

    fn any_arrow(types: &mut crate::compiler2::Types) -> crate::compiler2::Ty {
        let any = types.any();
        types.arrow(&[any], any)
    }

    fn positioned_key(types: &mut crate::compiler2::Types, arrow: crate::compiler2::Ty, id: u32) -> ProductKey {
        use crate::compiler2::transport::{ActivationSymbol, ExecutableSymbol, TransportPosition};
        ProductKey::CallableConstruction(TransportPosition::ExecutableReturn {
            executable: ExecutableSymbol {
                activation: ActivationSymbol {
                    function: crate::compiler2::identity::test_function(types, id),
                    arrow,
                    seat: None,
                },
                need: crate::compiler2::identity::ExecutableNeed::Value,
            },
        })
    }

    fn positioned_function(key: &ProductKey) -> crate::compiler2::FunctionId {
        let ProductKey::CallableConstruction(position) = key else {
            panic!("expected a positioned product")
        };
        position.executable().activation.function
    }

    #[test]
    fn budget_diagnostics_retain_the_original_wait_batch_even_after_its_frame_drains() {
        for (product_count, budget) in [(0, 1), (3, 1), (3, 4)] {
            let tel = ConfiguredTelemetry::new();
            let mut world = World::new();
            let root = RootId::for_test(91);
            let root_key = ProductKey::RootBackendProduct(root);
            let arrow = any_arrow(world.types_mut());
            let mut waits = (100..100 + product_count)
                .map(|id| PullWait::Product(positioned_key(world.types_mut(), arrow, id)))
                .collect::<Vec<_>>();
            sort_product_waits(world.types(), &mut waits);
            let buffer = waits.as_ptr();
            let functions = waits
                .iter()
                .map(|wait| {
                    let PullWait::Product(key) = wait else { unreachable!() };
                    positioned_function(key)
                })
                .collect::<Vec<_>>();
            let expected_message = format!(
                "compiler2 root {} product backend exhausted its budget of {} requests; the last request was waiting on {}, with {} pending wait{}",
                root.as_u32(),
                budget,
                root_key.kind(),
                waits.len(),
                if waits.len() == 1 { "" } else { "s" },
            );
            let mut waits = Some(waits);
            let mut driver = ProductDriver::new(&tel, root);
            let error = drive_root_product_with::<_, WaitStorage>(
                &mut world,
                &tel,
                ProductScope::Root(root),
                root_key.clone(),
                &mut driver,
                None,
                budget,
                PRODUCT_DRIVE_BUDGET,
                |_, _, key| {
                    if key == &root_key {
                        PullOutcome::Waiting(waits.take().expect("the budget ends before root retry"))
                    } else {
                        PullOutcome::Produced(ProductValue::Unit)
                    }
                },
            )
            .unwrap_err();
            assert_eq!(
                error.message, expected_message,
                "the full historic diagnostic survives frame consumption"
            );
            assert_eq!(
                error.buffer, buffer,
                "remembering a wait moves its vector rather than cloning it"
            );
            assert_eq!(
                error.functions, functions,
                "the diagnostic remembers the same positioned keys in the same order"
            );
        }
    }

    #[test]
    fn the_latest_nested_mixed_wait_keeps_its_full_original_snapshot_after_completion() {
        for budget in [2, 4, 5] {
            let tel = ConfiguredTelemetry::new();
            let mut world = World::new();
            let code = world.submit_code(None, "def indexed_only() do\n 1\nend\n".to_owned());
            let root = RootId::for_test(95);
            let root_key = ProductKey::RootBackendProduct(root);
            let arrow = any_arrow(world.types_mut());
            let child = positioned_key(world.types_mut(), arrow, 100);
            let mut waits = vec![
                PullWait::Product(positioned_key(world.types_mut(), arrow, 102)),
                PullWait::Fact(FactUse::current(FactKey::CodeIndexed(code))),
                PullWait::Product(positioned_key(world.types_mut(), arrow, 101)),
            ];
            sort_product_waits(world.types(), &mut waits);
            let buffer = waits.as_ptr();
            let functions = waits
                .iter()
                .filter_map(|wait| {
                    let PullWait::Product(key) = wait else { return None };
                    Some(positioned_function(key))
                })
                .collect::<Vec<_>>();
            let expected = format!(
                "compiler2 root {} product backend exhausted its budget of {} requests; the last request was waiting on {}, with {} pending wait{}",
                root.as_u32(),
                budget,
                child.kind(),
                waits.len(),
                if waits.len() == 1 { "" } else { "s" },
            );
            let mut waits = Some(waits);
            let mut selected_functions = Vec::new();
            let mut driver = ProductDriver::new(&tel, root);
            let error = drive_root_product_with::<_, WaitStorage>(
                &mut world,
                &tel,
                ProductScope::Root(root),
                root_key.clone(),
                &mut driver,
                None,
                budget,
                PRODUCT_DRIVE_BUDGET,
                |_, _, key| {
                    if key == &root_key {
                        PullOutcome::Waiting(vec![PullWait::Product(child.clone())])
                    } else if key == &child {
                        waits
                            .take()
                            .map_or(PullOutcome::Produced(ProductValue::Unit), PullOutcome::Waiting)
                    } else {
                        selected_functions.push(positioned_function(key));
                        PullOutcome::Produced(ProductValue::Unit)
                    }
                },
            )
            .unwrap_err();
            assert!(
                world.fact_revision(&FactKey::CodeIndexed(code)).is_some(),
                "the mixed prefix drove its real fact producer"
            );
            assert_eq!(
                error.message, expected,
                "last_wait names the child, not the completed parent frame"
            );
            assert_eq!(error.buffer, buffer);
            assert_eq!(error.functions, functions);
            if budget >= 4 {
                assert_eq!(
                    selected_functions, functions,
                    "fact-prefix indices select each original product exactly once"
                );
            }
        }
    }

    #[test]
    fn product_index_storage_is_sized_once_for_the_exact_suffix() {
        for fact_count in [0, 2] {
            for product_count in [0, 1, 64, 1024] {
                let owner = ProductKey::RootBackendProduct(RootId::for_test(96));
                let mut waits = (0..fact_count)
                    .map(|id| PullWait::Fact(FactUse::current(FactKey::RootEntry(RootId::for_test(id as u32)))))
                    .collect::<Vec<_>>();
                waits.extend(
                    (0..product_count)
                        .map(|id| PullWait::Product(ProductKey::RootBackendProduct(RootId::for_test(id as u32)))),
                );
                let storage = waits.as_ptr();
                let frame =
                    ProductWaitFrame::take_selection(&mut Some(SelectedProduct::Owned(owner)), None, waits, fact_count);
                assert_eq!(frame.batch.waits.as_ptr(), storage);
                let indices = frame.products.into_values();
                assert_eq!(indices.len(), product_count);
                assert_eq!(
                    indices.capacity(),
                    product_count,
                    "the exact-size suffix does not grow an initially undersized heap"
                );
                assert!(indices.iter().enumerate().all(|(index, product)| matches!(product, FrameProduct::Observed(actual) if *actual == fact_count + index)));
            }
        }
    }

    #[test]
    fn a_failed_selected_product_cleans_up_before_the_same_driver_retries() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = RootId::for_test(97);
        let root_key = ProductKey::RootBackendProduct(root);
        let child = {
            let arrow = any_arrow(world.types_mut());
            positioned_key(world.types_mut(), arrow, 100)
        };
        let function = positioned_function(&child);
        let mut waits = Some(vec![PullWait::Product(child)]);
        let mut driver = ProductDriver::new(&tel, root);
        let error = drive_root_product_with::<_, String>(
            &mut world,
            &tel,
            ProductScope::Root(root),
            root_key.clone(),
            &mut driver,
            None,
            PRODUCT_DRIVE_BUDGET,
            PRODUCT_DRIVE_BUDGET,
            |_, _, key| {
                if key == &root_key {
                    PullOutcome::Waiting(waits.take().unwrap())
                } else {
                    assert_eq!(
                        positioned_function(key),
                        function,
                        "a failed selection is the originally waited key"
                    );
                    PullOutcome::Failed
                }
            },
        )
        .unwrap_err();
        assert!(
            error.contains("failed"),
            "the selected product owns its failure: {error}"
        );
        let mut pulls = 0;
        let result = drive_root_product_with::<_, String>(
            &mut world,
            &tel,
            ProductScope::Root(root),
            root_key.clone(),
            &mut driver,
            None,
            PRODUCT_DRIVE_BUDGET,
            PRODUCT_DRIVE_BUDGET,
            |_, _, key| {
                pulls += 1;
                assert_eq!(key, &root_key, "no discarded child is requested on retry");
                PullOutcome::Produced(ProductValue::Unit)
            },
        );
        assert_eq!(result, Ok(ProductValue::Unit));
        assert_eq!(pulls, 1);
    }

    #[test]
    fn healthy_wait_selection_hands_the_producer_the_waited_key() {
        struct Producers<'a> {
            world: &'a World,
            root: &'a ProductKey,
            waits: &'a mut Option<Vec<PullWait>>,
            function: crate::compiler2::FunctionId,
            child_pulls: &'a mut usize,
        }
        impl ProductProducers for Producers<'_> {
            fn product_types(&self) -> &crate::compiler2::Types {
                self.world.types()
            }
            fn produce(&mut self, _: &mut ProductReadContext<'_>, key: &ProductKey) -> PullOutcome {
                if key == self.root {
                    self.waits
                        .take()
                        .map_or(PullOutcome::Produced(ProductValue::Unit), PullOutcome::Waiting)
                } else {
                    *self.child_pulls += 1;
                    assert_eq!(
                        positioned_function(key),
                        self.function,
                        "selection and ProductDriver hand the producer the original key"
                    );
                    PullOutcome::Produced(ProductValue::Unit)
                }
            }
        }
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = RootId::for_test(92);
        let root_key = ProductKey::RootBackendProduct(root);
        let child = {
            let arrow = any_arrow(world.types_mut());
            positioned_key(world.types_mut(), arrow, 101)
        };
        let function = positioned_function(&child);
        let mut waits = Some(vec![PullWait::Product(child)]);
        let mut driver = ProductDriver::new(&tel, root);
        let mut child_pulls = 0;
        let result = drive_root_product_with::<_, String>(
            &mut world,
            &tel,
            ProductScope::Root(root),
            root_key.clone(),
            &mut driver,
            None,
            PRODUCT_DRIVE_BUDGET,
            PRODUCT_DRIVE_BUDGET,
            |world, driver, key| {
                driver.pull(
                    &mut Producers {
                        world,
                        root: &root_key,
                        waits: &mut waits,
                        function,
                        child_pulls: &mut child_pulls,
                    },
                    key,
                )
            },
        );
        assert_eq!(result, Ok(ProductValue::Unit));
        assert_eq!(child_pulls, 1);
    }

    #[test]
    fn canceling_nested_frames_releases_batches_and_resumes_the_original_owner() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let arrow = any_arrow(world.types_mut());
        let root = RootId::for_test(93);
        let owner = positioned_key(world.types_mut(), arrow, 100);
        let owner_function = positioned_function(&owner);
        let child = positioned_key(world.types_mut(), arrow, 101);
        let child_function = positioned_function(&child);
        let mut current = Some(SelectedProduct::Owned(owner));
        let first = ProductWaitFrame::take_selection(&mut current, None, vec![PullWait::Product(child)], 0);
        let first_lifetime = Rc::downgrade(&first.batch);
        let mut stack = vec![first];
        let mut driver = ProductDriver::new(&tel, root);
        let mut work = ProductValidation::default();
        current = next_waiting_product(&mut stack, &mut driver, world.types(), &mut work);
        assert_eq!(positioned_function(current.as_ref().unwrap().key()), child_function);
        let second = ProductWaitFrame::take_selection(&mut current, None, Vec::new(), 0);
        let second_lifetime = Rc::downgrade(&second.batch);
        assert_eq!(
            positioned_function(&second.batch.owner),
            child_function,
            "a waiting child becomes the owner of its own observation"
        );
        let last_wait = Rc::clone(&second.batch);
        stack.push(second);
        let boundary = discard_wait_frames(&mut stack, &mut driver, 0, None, &mut work).unwrap();
        assert!(stack.is_empty());
        assert_eq!(
            positioned_function(boundary.key()),
            owner_function,
            "canceling intermediate frames resumes the original owner"
        );
        drop(boundary);
        assert!(
            first_lifetime.upgrade().is_none(),
            "the latest diagnostic cannot retain its parent batch"
        );
        assert!(
            second_lifetime.upgrade().is_some(),
            "the last diagnostic alone retains its complete observation"
        );
        drop(last_wait);
        assert!(
            second_lifetime.upgrade().is_none(),
            "dropping the last diagnostic releases its observation"
        );
    }

    #[test]
    fn completed_owner_retry_keeps_its_key_and_allocates_no_product_inventory_for_fact_only_waits() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let arrow = any_arrow(world.types_mut());
        let root = RootId::for_test(94);
        for waits in [
            Vec::new(),
            vec![PullWait::Fact(FactUse::current(FactKey::RootEntry(root)))],
        ] {
            let owner = positioned_key(world.types_mut(), arrow, 100);
            let function = positioned_function(&owner);
            let mut current = Some(SelectedProduct::Owned(owner));
            let fact_count = waits.len();
            let frame = ProductWaitFrame::take_selection(&mut current, None, waits, fact_count);
            assert_eq!(
                Rc::strong_count(&frame.batch),
                1,
                "the frame owns one shared batch allocation"
            );
            let old_batch = Rc::downgrade(&frame.batch);
            let mut last_wait = Some(Rc::clone(&frame.batch));
            assert_eq!(
                Rc::strong_count(&frame.batch),
                2,
                "the diagnostic shares that allocation"
            );
            let ProductWaitFrame {
                batch,
                request,
                products,
            } = frame;
            let products = products.into_values();
            assert_eq!(
                products.capacity(),
                0,
                "empty and fact-only batches need no product-index allocation"
            );
            let mut stack = vec![ProductWaitFrame {
                batch,
                request,
                products: OrderedWorklist::from_sorted(products),
            }];
            let mut driver = ProductDriver::new(&tel, root);
            current = next_waiting_product(
                &mut stack,
                &mut driver,
                world.types(),
                &mut ProductValidation::default(),
            );
            assert!(stack.is_empty());
            assert_eq!(positioned_function(current.as_ref().unwrap().key()), function);
            drop(last_wait.take());
            let replacement = ProductWaitFrame::take_selection(&mut current, None, Vec::new(), 0);
            assert_eq!(
                positioned_function(&replacement.batch.owner),
                function,
                "a drained owner moves into its next observation"
            );
            assert!(old_batch.upgrade().is_none());
        }
    }

    #[test]
    fn a_waiting_frame_takes_the_selected_positioned_key() {
        use crate::compiler2::transport::{ActivationSymbol, ExecutableSymbol, TransportPosition};
        let mut types = crate::compiler2::Types::new();
        let arrow = any_arrow(&mut types);
        let key = ProductKey::CallableConstruction(TransportPosition::ExecutableReturn {
            executable: ExecutableSymbol {
                activation: ActivationSymbol {
                    function: crate::compiler2::identity::test_function(&mut types, 91),
                    arrow,
                    seat: None,
                },
                need: crate::compiler2::identity::ExecutableNeed::Value,
            },
        });
        let mut selected = Some(SelectedProduct::Owned(key.clone()));
        let frame = ProductWaitFrame::take_selection(&mut selected, None, Vec::new(), 0);
        assert!(
            selected.is_none(),
            "the suspended owner has exactly one current location"
        );
        assert_eq!(
            frame.batch.owner, key,
            "the frame's observation is owned by the selected key"
        );
    }

    #[test]
    fn a_product_wait_batch_drives_facts_in_descending_semantic_order() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let roots = ["missing_first", "missing_second"].map(|name| {
            world.submit_root(
                None,
                name.to_owned(),
                0,
                crate::compiler2::identity::ExecutableNeed::Value,
            )
        });
        let mut facts = roots.map(|root| FactUse::settled(FactKey::RootEntry(root)));
        facts.sort_by(|left, right| left.semantic_cmp(right, world.types()));
        let root = roots[0];
        let expected_fact = facts[1].clone();
        let waits = facts.into_iter().map(PullWait::Fact).collect::<Vec<_>>();
        let mut driver = ProductDriver::new(&tel, root);
        let result = drive_root_product_with::<_, String>(
            &mut world,
            &tel,
            ProductScope::Root(root),
            ProductKey::RootBackendProduct(root),
            &mut driver,
            None,
            PRODUCT_DRIVE_BUDGET,
            PRODUCT_DRIVE_BUDGET,
            |_, _, _| PullOutcome::Waiting(waits.clone()),
        );
        let expected = <String as ProductDriveError>::no_ready_producer(ProductScope::Root(root), &expected_fact);
        assert_eq!(
            result,
            Err(expected),
            "the actual pump must begin with the last semantically sorted fact"
        );
    }

    #[test]
    fn a_fact_pump_rechecks_retired_demand_before_reporting_an_obsolete_missing_producer() {
        struct Producers<'a> {
            world: &'a World,
            tel: &'a ConfiguredTelemetry,
            indexed: FactKey,
            missing: FactKey,
            remove_after_index: bool,
            keys: [ProductKey; 4],
        }
        impl ProductProducers for Producers<'_> {
            fn product_types(&self) -> &crate::compiler2::Types {
                self.world.types()
            }
            fn produce(&mut self, context: &mut ProductReadContext<'_>, key: &ProductKey) -> PullOutcome {
                let [owner, old_seed, empty_seed, child] = &self.keys;
                if key == owner {
                    let indexed = context.read_fact(self.world, FactUse::current(self.indexed.clone()));
                    let seed = if indexed && self.remove_after_index {
                        empty_seed
                    } else {
                        old_seed
                    };
                    return match context.read_rooted_products(self.tel, key.clone(), seed.clone(), self.world.types()) {
                        Ok(_) => PullOutcome::Produced(ProductValue::Unit),
                        Err(waits) => PullOutcome::Waiting(waits),
                    };
                }
                if key == old_seed {
                    context.include_product(child.clone());
                }
                if key == child {
                    let fact = FactUse::settled(self.missing.clone());
                    if !context.read_fact(self.world, fact.clone()) {
                        return PullOutcome::wait_on_fact(fact);
                    }
                }
                PullOutcome::Produced(ProductValue::Unit)
            }
        }
        for remove_after_index in [false, true] {
            let tel = ConfiguredTelemetry::new();
            let mut world = World::new();
            let code = world.submit_code(None, "def indexed_only() do\n 1\nend\n".to_owned());
            let root = world.submit_root(
                None,
                "undefined_wait_entry".to_owned(),
                0,
                crate::compiler2::identity::ExecutableNeed::Value,
            );
            let keys = [100, 101, 102, 103].map(|id| ProductKey::RootBackendProduct(RootId::for_test(id)));
            let mut driver = ProductDriver::new(&tel, root);
            let result = drive_root_product_with::<_, String>(
                &mut world,
                &tel,
                ProductScope::Root(root),
                keys[0].clone(),
                &mut driver,
                None,
                PRODUCT_DRIVE_BUDGET,
                PRODUCT_DRIVE_BUDGET,
                |world, driver, current| {
                    driver.pull(
                        &mut Producers {
                            world,
                            tel: &tel,
                            indexed: FactKey::CodeIndexed(code),
                            missing: FactKey::RootEntry(root),
                            remove_after_index,
                            keys: keys.clone(),
                        },
                        current,
                    )
                },
            );
            if remove_after_index {
                assert_eq!(
                    result,
                    Ok(ProductValue::Unit),
                    "IndexCode retires the observation that owned the undefined-root wait"
                );
            } else {
                let error = result.unwrap_err();
                assert!(
                    error.contains("no ready producer"),
                    "a still-required undefined root remains an error: {error}"
                );
            }
        }
    }
}

/// `%{m | k: v}` raises KeyError only when `m` may lack `k`. When the types
/// prove every updated key is present the update cannot miss, so the program
/// compiles no KeyError path; when they do not, it compiles one.
#[test]
fn an_update_that_cannot_miss_compiles_no_key_error_path() {
    fn compiles_key_error_path(text: &str) -> bool {
        let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
        compiler.submit_code(CodeSubmission {
            name: Some("update_key_check.fz".to_string()),
            text: text.to_string(),
        });
        let main = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".to_string(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        assert_eq!(compiler.run_root_interp(main), Ok(5));
        compiler
            .product_executable_inventory(main)
            .expect("update inventory")
            .iter()
            .any(|executable| {
                compiler
                    .world()
                    .function_ref(executable.activation.function)
                    .is_named("update_failure")
            })
    }

    assert!(
        !compiles_key_error_path("def main() do\n  m = %{a: 1, b: 2}\n  %{m | a: 3, b: 2}.b + 3\nend\n"),
        "a literal map surely has a and b"
    );
    assert!(
        compiles_key_error_path(
            "def pick(0), do: %{a: 1}\ndef pick(_), do: %{a: 1, b: 2}\n\
             def main() do\n  m = pick(1)\n  %{m | b: 2}.b + 3\nend\n"
        ),
        "one of pick's maps lacks b"
    );
}

/// A map literal whose keys are all literal atoms is written into the
/// backend program in the runtime's key order, one entry per key, so no path
/// sorts it at run time, and so is a literal of one entry, whatever its key.
/// Every value is still evaluated, in source order. A literal of several keys
/// that are not all literal atoms keeps its source order for the runtime to
/// sort.
#[test]
fn a_map_literal_of_literal_atom_keys_is_written_in_key_order() {
    use crate::compiler2::{BackendBody, BackendStep};

    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("map_literal.fz".to_string()),
        text: concat!(
            "def keyed(k), do: %{k => 1, a: 2}\n",
            "def lone(k), do: %{k => 5}\n",
            "def main() do\n",
            "  one = 1\n",
            "  m = %{c: 3, a: one, b: 2, a: 10}\n",
            "  m.a + m.b + m.c + keyed(:z).z + lone(:q).q + %{\"a\" => 1}[\"a\"]\n",
            "end\n",
        )
        .to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(main), Ok(22));

    let program = compiler.retained_backend_program(main);
    let literals: Vec<(usize, bool)> = program
        .executables()
        .into_iter()
        .filter_map(|executable| match &executable.body {
            BackendBody::Clauses { entries, .. } => Some(entries.values().flat_map(|entry| &entry.steps)),
            _ => None,
        })
        .flatten()
        .filter_map(|step| match step {
            BackendStep::Map {
                entries, in_key_order, ..
            } => Some((entries.len(), *in_key_order)),
            _ => None,
        })
        .collect();
    assert!(
        literals.contains(&(3, true)),
        "four entries over three atom keys are three entries in key order: {literals:?}"
    );
    assert!(
        literals.contains(&(2, false)),
        "a key known only at run time leaves both entries for the runtime to sort: {literals:?}"
    );
    assert!(
        literals.contains(&(1, true)),
        "one entry has no order to keep, whatever its key: {literals:?}"
    );
}

/// Where the type says which struct is being updated and every key names one
/// of its fields, the compiler writes the slots to replace into the backend
/// program: the update copies the struct and stores them, and cannot miss. A
/// value that may be something else finds each key at run time.
#[test]
fn an_update_of_a_known_struct_replaces_slots_and_any_other_update_finds_its_keys() {
    use crate::compiler2::{BackendBody, BackendStep};

    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("struct_update.fz".to_string()),
        text: concat!(
            "defmodule Point do\n  defstruct [:x, :y, :z]\nend\n",
            "def pick(0), do: %{x: 1, y: 2, z: 3}\n",
            "def pick(n), do: %Point{x: n, y: 2, z: 3}\n",
            "def moved(p, n), do: %{p | z: n, x: 7}\n",
            "def raised(m), do: %{m | y: 9}\n",
            "def main() do\n",
            "  p = moved(%Point{x: 1, y: 40, z: 3}, 20)\n",
            "  p.x + p.y + p.z + raised(pick(1)).y + raised(pick(0)).y\n",
            "end\n",
        )
        .to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(main), Ok(85));

    let program = compiler.retained_backend_program(main);
    let steps: Vec<&BackendStep> = program
        .executables()
        .into_iter()
        .filter_map(|executable| match &executable.body {
            BackendBody::Clauses { entries, .. } => Some(entries.values().flat_map(|entry| &entry.steps)),
            _ => None,
        })
        .flatten()
        .collect();
    let replaced: Vec<(u32, Vec<u32>)> = steps
        .iter()
        .filter_map(|step| match step {
            BackendStep::StructUpdate { arity, stores, .. } => {
                Some((*arity, stores.iter().map(|store| store.slot).collect()))
            }
            _ => None,
        })
        .collect();
    let found_by_key = steps
        .iter()
        .filter(|step| matches!(step, BackendStep::MapUpdate { .. }))
        .count();
    assert_eq!(
        replaced,
        [(3, vec![2, 0])],
        "moved is given a Point, whose z and x are its third and first fields"
    );
    assert_eq!(
        found_by_key, 1,
        "pick answers a map or a Point, so raised finds y at run time"
    );
}

/// A producer that is demanded again and runs again without changing anything
/// moves no fact. The counter behind a serve pass's progress verdict is
/// `World::fact_movements`; a re-demand of a settled producer starts nothing,
/// a re-run that republishes the same answer reports nothing, and a producer
/// that concludes blocked on the same missing fact twice flips its claims
/// dirty once. Movement follows only ground that really shifted, so a serve
/// pass that moved nothing is quiescence, not a do-nothing job to wait for.
#[test]
fn a_producer_demanded_again_that_changes_nothing_moves_no_fact() {
    use crate::compiler2::WorkStartReason;
    let tel = ConfiguredTelemetry::new();
    let movements = std::rc::Rc::new(std::cell::Cell::new(0usize));
    let observed = std::rc::Rc::clone(&movements);
    tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _, completion| observed.set(observed.get() + completion.step.movements.len()),
    );
    let mut world = World::new();
    let code = super::super::SourceOwner::for_test(0);
    let left = FactKey::CodeIndexed(code);
    let right = FactKey::CodeScoped(code);
    let missing = FactKey::CodeIndexed(super::super::SourceOwner::for_test(1));
    let left_job = Job::IndexCode(code);
    let right_job = Job::ScopeCode(code);

    let complete = |world: &mut World, job: &Job, reads, waits, outputs, changed| {
        super::super::drive::ExecutionContext::new(world, &tel).complete_job(
            job.clone(),
            super::super::drive::JobEffects {
                reads,
                waits,
                outputs,
                changed,
                ..super::super::drive::JobEffects::default()
            },
        )
    };
    let publish_left = |world: &mut World, changed: Vec<FactKey>| {
        complete(world, &left_job, vec![], vec![], vec![left.clone()], changed)
    };
    let publish_right = |world: &mut World| {
        complete(
            world,
            &right_job,
            vec![FactUse::current(left.clone())],
            vec![],
            vec![right.clone()],
            vec![],
        )
    };

    publish_left(&mut world, vec![left.clone()]);
    publish_right(&mut world);
    while world.work_graph.pop().map(|(job, _)| job).is_some() {}
    let concluded = movements.get();

    let pokes = world.demand_fact_producer(&right, WorkStartReason::BlockedWaiterExpansion);
    assert_eq!(pokes, 0, "a settled producer is not started again");
    assert!(world.pop_runnable(&tel).is_none());
    assert_eq!(
        movements.get(),
        concluded,
        "re-demanding a settled producer moves nothing"
    );

    publish_left(&mut world, vec![]);
    publish_right(&mut world);
    assert_eq!(
        movements.get(),
        concluded,
        "producers that republish the same answers move nothing"
    );

    let blocked = |world: &mut World| {
        complete(
            world,
            &right_job,
            vec![],
            vec![FactUse::current(missing.clone())],
            vec![],
            vec![],
        )
    };
    blocked(&mut world);
    let first_block = movements.get();
    assert_eq!(first_block, concluded + 1, "concluding blocked reopens the claim once");
    blocked(&mut world);
    assert_eq!(
        movements.get(),
        first_block,
        "concluding blocked on the same missing fact again moves nothing"
    );

    publish_left(&mut world, vec![left.clone()]);
    assert!(movements.get() > first_block, "a content movement is counted");
}

/// A map whose type fixes every key and value holds no lanes at run time. A
/// field read of it is a decision whose subject is read out of that map, and
/// the interpreter answers it from the type: the value read holds no lanes
/// either.
#[test]
fn a_field_read_out_of_a_map_the_type_fixes_entirely_runs_in_the_interpreter() {
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    compiler.submit_code(CodeSubmission {
        name: Some("fixed_map_field.fz".to_string()),
        text: concat!(
            "defmodule Frozen do\n  def code(), do: 7\nend\n",
            "def main() do\n  held = %{first: Frozen, second: Frozen}\n  held.second.code()\nend\n",
        )
        .to_string(),
    });
    let main = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(main), Ok(7));
}

#[test]
fn replacing_a_root_call_withdraws_its_fault_proof_and_restoring_it_proves_it_again() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("field.fz".into()),
        text: "defmodule FieldProof do\n  def field(x), do: x.label\nend\n".into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    for (body, fault) in [
        ("FieldProof.field(:bad)", true),
        ("7", false),
        ("FieldProof.field(:bad)", true),
    ] {
        capture.clear();
        compiler.submit_code(CodeSubmission {
            name: Some("caller.fz".into()),
            text: format!("def main(), do: {body}\n"),
        });
        let result = compiler.run_root_interp(root);
        if fault {
            assert!(result.is_err());
            let error = capture
                .last(&["fz", "diag", "error"])
                .expect("the current call proves a fault");
            assert_eq!(diagnostic_code(&error), "type/not-a-map");
        } else {
            assert_eq!(result, Ok(7));
            assert!(capture.last(&["fz", "diag", "error"]).is_none());
        }
    }
}

#[test]
fn a_map_warning_follows_the_settled_argument_on_fresh_and_retained_builds() {
    compare_map_read_after_edits("", "value = W.{function}(hd(System.argv()))", true, 0);
}

#[test]
fn editing_a_recursive_map_capture_replaces_its_old_return_evidence() {
    compare_map_read_after_edits("def map([h | t], f), do: [f.(h) | map(t, f)]", TWO_MAP_CALLS, true, 1);
}

#[test]
fn editing_a_capture_carried_through_mutual_recursion_replaces_its_old_return_evidence() {
    compare_map_read_after_edits(
        "def map([h | t], f), do: [f.(h) | step(t, f)]\ndef step(xs, f), do: map(xs, f)",
        TWO_MAP_CALLS,
        true,
        2,
    );
}

const TWO_MAP_CALLS: &str =
    "[_first, _] = W.map(System.argv(), &W.pick/1)\n[value, _] = W.map(System.argv(), &W.{function}/1)";

#[test]
fn another_caller_can_still_supply_the_recursive_row_an_edit_removes() {
    compare_map_read_after_edits(
        "def map([h | t], f), do: [f.(h) | map(t, f)]\ndef other(xs) do\nmap(xs, &W.pick/1)\nmap(xs, &W.opaque/1)\nend",
        "[_first, _] = W.other(System.argv())\n[value, _] = W.map(System.argv(), &W.{function}/1)",
        false,
        0,
    );
}

fn compare_map_read_after_edits(recursion: &str, bind_value: &str, pick_is_precise: bool, expected_resets: usize) {
    const HELPERS: &str = r#"
defmodule W do
  def map([], _f), do: []
  {recursion}
  def pick(x), do: if(x == "ab", do: %{a: 1}, else: 7)
  def opaque(_x) do
    send(self(), %{a: 1})
    receive do value -> value end
  end
  def read(x), do: x.a
end
"#;
    fn setup(
        recursion: &str,
    ) -> (
        Compiler2<ConfiguredTelemetry>,
        Capture,
        RootId,
        std::rc::Rc<std::cell::Cell<usize>>,
    ) {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &["fz", "diag"]);
        let resets = std::rc::Rc::new(std::cell::Cell::new(0));
        let observed = resets.clone();
        tel.attach_raw_event2::<World, super::super::JobCompletion, _>(
            &["fz", "compiler2", "work_graph", "applied"],
            move |_, _, _, _, completion| observed.set(observed.get() + completion.recursive_returns_reset),
        );
        let mut compiler = Compiler2::new(tel);
        compiler.set_program_args(fz_runtime::exec_ctx::Argv::new(vec![b"ab".to_vec(), b"cd".to_vec()]));
        compiler.submit_code(CodeSubmission {
            name: Some("helpers.fz".into()),
            text: HELPERS.replace("{recursion}", recursion),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        (compiler, capture, root, resets)
    }
    let mut retained = setup(recursion);
    for (function, warns, narrows) in [
        ("opaque", false, false),
        ("pick", true, true),
        ("pick", true, false),
        ("opaque", false, false),
    ] {
        let mut fresh = setup(recursion);
        let mut read_inputs = Vec::new();
        for (label, (compiler, capture, root, resets)) in [("fresh", &mut fresh), ("retained", &mut retained)] {
            capture.clear();
            resets.set(0);
            compiler.submit_code(CodeSubmission {
                name: Some("caller.fz".into()),
                text: format!(
                    "def main() do\n{}\nW.read(value)\nend\n",
                    bind_value.replace("{function}", function)
                ),
            });
            assert_eq!(compiler.run_root_interp(*root), Ok(1), "{label} {function}");
            assert_eq!(
                resets.get(),
                if label == "retained" && narrows {
                    expected_resets
                } else {
                    0
                },
                "{label} {function}: only narrowing external support restarts a cycle"
            );
            let program = compiler.retained_backend_program(*root);
            let world = compiler.world();
            let read = program
                .executables()
                .iter()
                .map(|executable| &executable.key.activation)
                .find(|key| world.function_ref(key.function).display_name() == "read")
                .expect("the program calls W.read/1");
            let super::super::identity::KeySlot::Type(first) = read.slot(world.types(), 0) else {
                panic!("W.read/1 is no cycle member");
            };
            read_inputs.push(world.types().display(&first));
            let warnings = capture.find(&["fz", "diag", "warning"]);
            assert_eq!(
                warnings
                    .iter()
                    .filter(|event| diagnostic_code(event) == "type/maybe-not-a-map")
                    .count(),
                usize::from(warns && pick_is_precise),
                "{label}: read receives the settled result of {function}"
            );
        }
        assert_eq!(
            read_inputs[0], read_inputs[1],
            "fresh and retained read/1 inputs for {function}"
        );
    }
}

#[test]
fn submitting_every_file_again_unchanged_gives_the_first_answer() {
    // Resubmitting the module indexes it again, so it is not defined until it
    // is defined once more, while its earlier definition is still published.
    // The caller's expansion stops for that definition and must be run again
    // when it comes, not wait on a fact the engine already counts as present.
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let files = || {
        [
            CodeSubmission {
                name: Some("helpers.fz".into()),
                text: "defmodule Helpers do\n  def seven(), do: 7\nend\n".into(),
            },
            CodeSubmission {
                name: Some("caller.fz".into()),
                text: "def main(), do: Helpers.seven()\n".into(),
            },
        ]
    };
    for submission in 1..=2 {
        for file in files() {
            compiler.submit_code(file);
        }
        assert_eq!(compiler.run_root_interp(root), Ok(7), "submission {submission}");
    }
}
#[test]
fn a_job_whose_run_failed_runs_again_on_the_next_request_instead_of_sleeping() {
    // A macro defined at top level in one file and used in another fails to
    // lower the caller. The kept compiler must fail the same way on every
    // request: the failed job is pending, never left asleep on waits its
    // earlier run recorded.
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let files = [
        ("macro.fz", "defmacro plus_one(x) do\n  quote do: unquote(x) + 1\nend\n"),
        ("caller.fz", "def main(), do: plus_one(41)\n"),
    ];
    let mut submit_and_run = || {
        for (name, text) in files {
            compiler.submit_code(CodeSubmission {
                name: Some(name.into()),
                text: text.into(),
            });
        }
        compiler.run_root_interp(root)
    };
    let first = submit_and_run();
    assert!(
        format!("{first:?}").contains("LowerFunction(FunctionId(0))"),
        "the first request fails lowering main: {first:?}"
    );
    let second = submit_and_run();
    assert!(
        format!("{second:?}").contains("LowerFunction(FunctionId(0))"),
        "the second request runs the failed lowering again and fails on it: {second:?}"
    );
    assert_eq!(submit_and_run(), second, "every later request gives the second's error");
}

/// Counts each published `ExecutableFacts` whose revision rose: every such
/// move re-runs the jobs that read it.
fn count_executable_facts_moves(tel: &ConfiguredTelemetry) -> std::rc::Rc<std::cell::RefCell<usize>> {
    let moved: std::rc::Rc<std::cell::RefCell<usize>> = std::rc::Rc::default();
    let observed = std::rc::Rc::clone(&moved);
    tel.attach_raw_event2::<World, super::super::world::JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, _world, completion| {
            *observed.borrow_mut() += completion
                .step
                .changed
                .iter()
                .filter(|change| matches!(change.key.fact(), Some(FactKey::ExecutableFacts(_))))
                .filter(|change| change.old_revision.is_some() && change.old_revision != change.new_revision)
                .count();
        },
    );
    moved
}

fn one_file(seven: &str) -> CodeSubmission {
    CodeSubmission {
        name: Some("main.fz".into()),
        text: format!("def seven(), do: {seven}\ndef twice(x), do: x + x\ndef main(), do: twice(seven())\n"),
    }
}

fn main_root(compiler: &mut Compiler2<ConfiguredTelemetry>) -> RootId {
    compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    })
}

#[test]
fn submitting_unchanged_text_again_moves_no_executable_facts() {
    // Equal name and text are one source entry, so every span in the
    // resubmitted file is the span it was, each executable's facts compare
    // equal to the ones already published, and nothing that read them runs
    // again.
    let tel = ConfiguredTelemetry::new();
    let moved = count_executable_facts_moves(&tel);
    let mut compiler = Compiler2::new(tel);
    let root = main_root(&mut compiler);
    compiler.submit_code(one_file("7"));
    assert_eq!(compiler.run_root_interp(root), Ok(14));
    *moved.borrow_mut() = 0;
    compiler.submit_code(one_file("7"));
    assert_eq!(compiler.run_root_interp(root), Ok(14));
    assert_eq!(*moved.borrow(), 0, "unchanged text moved an executable's facts");
}

#[test]
fn an_edit_and_its_revert_each_move_the_facts_they_change() {
    // The revert's text is one already seen, so it gets that entry's version
    // back; its facts still move, because they differ from the edit's.
    let tel = ConfiguredTelemetry::new();
    let moved = count_executable_facts_moves(&tel);
    let mut compiler = Compiler2::new(tel);
    let root = main_root(&mut compiler);
    compiler.submit_code(one_file("7"));
    assert_eq!(compiler.run_root_interp(root), Ok(14));
    for (seven, expected) in [("8", 16), ("7", 14)] {
        *moved.borrow_mut() = 0;
        compiler.submit_code(one_file(seven));
        assert_eq!(compiler.run_root_interp(root), Ok(expected), "seven() returns {seven}");
        assert!(
            *moved.borrow() > 0,
            "changing seven() to {seven} moved no executable's facts"
        );
    }
}

/// Compiles `versions` one after the other in one compiler and returns what
/// `main/0` halts with after each, beside what a fresh compiler makes of it.
fn kept_and_fresh(versions: &[Vec<(&str, String)>]) -> Vec<(Result<i64, String>, Result<i64, String>)> {
    let submit = |compiler: &mut Compiler2<ConfiguredTelemetry>, files: &[(&str, String)]| {
        for (name, text) in files {
            compiler.submit_code(CodeSubmission {
                name: Some((*name).into()),
                text: text.clone(),
            });
        }
    };
    let run = |compiler: &mut Compiler2<ConfiguredTelemetry>, root| {
        compiler.run_root_interp(root).map_err(|error| format!("{error:?}"))
    };
    let mut kept = Compiler2::new(ConfiguredTelemetry::new());
    let kept_root = main_root(&mut kept);
    versions
        .iter()
        .map(|files| {
            submit(&mut kept, files);
            let mut fresh = Compiler2::new(ConfiguredTelemetry::new());
            let fresh_root = main_root(&mut fresh);
            submit(&mut fresh, files);
            (run(&mut kept, kept_root), run(&mut fresh, fresh_root))
        })
        .collect()
}

/// A struct is what its module's body declares now. A compiler kept across an
/// edit must replace what it knew of one, whether the edit is to the
/// `defstruct`, to a value it computes from another file, or to both the
/// fields and the code that names them.
#[test]
fn an_edited_struct_replaces_the_one_before_it() {
    let held = "defmodule Held do\n  @held Seed.value()\n  defstruct by_default: @held\nend\n\
                def main(), do: %Held{}.by_default\n";
    let seed = |value: i64| format!("defmodule Seed do\n  def value(), do: {value}\nend\n");
    assert_eq!(
        kept_and_fresh(&[
            vec![("seed.fz", seed(7)), ("held.fz", held.to_string())],
            vec![("seed.fz", seed(8)), ("held.fz", held.to_string())],
            vec![("seed.fz", seed(7)), ("held.fz", held.to_string())],
        ]),
        [7, 8, 7].map(|value| (Ok(value), Ok(value))),
        "the default is computed from another file"
    );

    let point =
        |fields: &str, main: &str| format!("defmodule Point do\n  defstruct {fields}\nend\ndef main(), do: {main}\n");
    let versions = [
        point("x: 1", "%Point{}.x"),
        point("x: 2", "%Point{}.x"),
        point("x: 2, y: 3", "%Point{x: 4}.y"),
        point("y: 5, x: 6", "%Point{x: 4}.y + %Point{}.x"),
        point("z: 9", "%Point{z: 8}.z"),
    ];
    assert_eq!(
        kept_and_fresh(&versions.map(|text| vec![("point.fz", text)])),
        [1, 2, 3, 11, 8].map(|value| (Ok(value), Ok(value))),
        "the `defstruct` is edited"
    );
}

/// The field a struct declares and the code that names it are edited together.
/// Neither is held to the other's last edition, wherever the field is named
/// and whichever file is submitted first.
#[test]
fn a_struct_and_the_code_that_names_its_field_are_edited_together() {
    let named_in = [
        (
            "a literal and a parameter",
            "def main(), do: read(%Point{FIELD: 5})\ndef read(%Point{FIELD: n}), do: n\n",
        ),
        (
            "a `case`",
            "def main() do\n  case %Point{FIELD: 5} do\n    %Point{FIELD: n} -> n\n  end\nend\n",
        ),
        (
            "a closure",
            "def main(), do: (fn %Point{FIELD: n} -> n end).(%Point{FIELD: 5})\n",
        ),
        (
            "a `@spec`",
            "@spec make() :: %Point{FIELD: integer}\ndef make(), do: %Point{FIELD: 5}\ndef main(), do: make().FIELD\n",
        ),
        (
            "a `@callback`",
            "defmodule Use do\n  @callback make() :: %Point{FIELD: integer}\nend\ndef main(), do: %Point{FIELD: 5}.FIELD\n",
        ),
        (
            "a `@type`",
            "defmodule Use do\n  @type t :: %Point{FIELD: integer}\n  @spec make() :: t\n  def make(), do: %Point{FIELD: 5}\nend\n\
             def main(), do: Use.make().FIELD\n",
        ),
    ];
    for (place, user) in named_in {
        for order in [["point.fz", "main.fz"], ["main.fz", "point.fz"], ["both.fz", ""]] {
            let edition = |field: &str| {
                let point = format!("defmodule Point do\n  defstruct [:{field}]\nend\n");
                let user = user.replace("FIELD", field);
                order
                    .into_iter()
                    .filter(|name| !name.is_empty())
                    .map(|name| match name {
                        "point.fz" => (name, point.clone()),
                        "main.fz" => (name, user.clone()),
                        both => (both, format!("{point}{user}")),
                    })
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                kept_and_fresh(&[edition("x"), edition("y"), edition("x")]),
                [5, 5, 5].map(|value| (Ok(value), Ok(value))),
                "named in {place}, submitted as {order:?}"
            );
        }
    }
}

/// An edit to a struct alone leaves the code that names its old field wrong.
/// Waiting for an edit to settle does not lose that.
#[test]
fn a_field_an_edit_removed_is_refused_where_the_unedited_code_names_it() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag", "error"]);
    let mut compiler = Compiler2::new(tel);
    let root = main_root(&mut compiler);
    let submit = |compiler: &mut Compiler2<ConfiguredTelemetry>, name: &str, text: &str| {
        compiler.submit_code(CodeSubmission {
            name: Some(name.into()),
            text: text.into(),
        });
    };
    submit(&mut compiler, "point.fz", "defmodule Point do\n  defstruct [:x]\nend\n");
    submit(&mut compiler, "main.fz", "def main(), do: %Point{x: 5}.x\n");
    assert_eq!(compiler.run_root_interp(root).expect("the first edition runs"), 5);

    submit(&mut compiler, "point.fz", "defmodule Point do\n  defstruct [:y]\nend\n");
    assert!(compiler.run_root_interp(root).is_err(), "`main/0` still names `x`");
    let refused = capture
        .events()
        .iter()
        .filter_map(|event| event.diagnostic.as_ref())
        .map(|diagnostic| diagnostic.message.clone())
        .collect::<Vec<_>>();
    assert_eq!(refused, vec!["struct `Point` has no field `x`".to_string()]);
}

/// What a module's body computed is not among what its definitions stand on.
/// An edit that changes the value must still reach every definition that holds
/// it: a function through an attribute, and another module's body that called
/// that function.
#[test]
fn an_edit_that_changes_a_computed_value_reaches_every_definition_that_holds_it() {
    let seed = |value: &str| CodeSubmission {
        name: Some("seed.fz".into()),
        text: format!("defmodule Seed do\n  def value(), do: {value}\nend\n"),
    };
    let mut compiler = Compiler2::new(ConfiguredTelemetry::new());
    let root = main_root(&mut compiler);
    compiler.submit_code(CodeSubmission {
        name: Some("holders.fz".into()),
        text: "defmodule Held do\n  @held Seed.value()\n  def held(), do: @held\nend\n\
               defmodule Again do\n  @again Held.held() * 10\n  def again(), do: @again\nend\n\
               defmodule Main do\n  def sum(), do: Again.again() + Held.held()\nend\n\
               def main(), do: Main.sum()\n"
            .into(),
    });
    for (value, expected) in [("7", 77), ("8", 88), ("7", 77)] {
        compiler.submit_code(seed(value));
        assert_eq!(
            compiler.run_root_interp(root),
            Ok(expected),
            "Seed.value() returns {value}"
        );
    }
}

fn helpers_module(seven: &str, twice: &str) -> CodeSubmission {
    CodeSubmission {
        name: Some("helpers.fz".into()),
        text: format!("defmodule Helpers do\n  def seven(), do: {seven}\n  def twice(x), do: {twice}\nend\n"),
    }
}

fn helpers_caller() -> CodeSubmission {
    CodeSubmission {
        name: Some("caller.fz".into()),
        text: "def main(), do: Helpers.twice(Helpers.seven())\n".into(),
    }
}

/// What a compiler answers for `main` and the backend program it compiled it
/// to, written without the compiler's own ids so two compilers compare.
fn answer_and_program(
    compiler: &mut Compiler2<ConfiguredTelemetry>,
    root: RootId,
) -> (Result<i64, RunFailure>, String) {
    let answer = compiler.run_root_interp(root);
    let program = compiler.retained_backend_program(root);
    (
        answer,
        super::super::canon::canon_backend_program(compiler.world(), &program),
    )
}

#[test]
fn a_kept_compiler_that_has_run_sees_an_edit_to_a_modules_function() {
    // Submitting the module's file again indexes the module again. Its
    // definition read that index, so it is defined again from the new text,
    // and the kept compiler ends where a fresh one starts.
    for (seven, twice, expected) in [("8", "x + x", 16), ("7", "x * 3", 21)] {
        let mut kept = Compiler2::new(ConfiguredTelemetry::new());
        let kept_root = main_root(&mut kept);
        kept.submit_code(helpers_module("7", "x + x"));
        kept.submit_code(helpers_caller());
        assert_eq!(kept.run_root_interp(kept_root), Ok(14));
        kept.submit_code(helpers_module(seven, twice));

        let mut fresh = Compiler2::new(ConfiguredTelemetry::new());
        let fresh_root = main_root(&mut fresh);
        fresh.submit_code(helpers_module(seven, twice));
        fresh.submit_code(helpers_caller());

        let edit = format!("seven() = {seven}, twice(x) = {twice}");
        let (kept_answer, kept_program) = answer_and_program(&mut kept, kept_root);
        let (fresh_answer, fresh_program) = answer_and_program(&mut fresh, fresh_root);
        assert_eq!(fresh_answer, Ok(expected), "{edit}: fresh");
        assert_eq!(kept_answer, fresh_answer, "{edit}: kept answer");
        assert_eq!(kept_program, fresh_program, "{edit}: kept backend program");
    }
}

/// A caller that ignores what it calls has nothing of its own to change when
/// the callee's return does: its analysis reads the same. The call is still
/// compiled to the callee's new return, so the kept compiler's program must
/// be the one a fresh compiler writes.
#[test]
fn a_caller_that_ignores_a_callees_result_compiles_the_call_to_its_edited_return() {
    let ignoring_caller = || CodeSubmission {
        name: Some("caller.fz".into()),
        text: "def main() do\n  Helpers.seven()\n  1\nend\n".into(),
    };
    for seven in [":seven", "{7, 7}", "7"] {
        let mut kept = Compiler2::new(ConfiguredTelemetry::new());
        let kept_root = main_root(&mut kept);
        kept.submit_code(helpers_module("7", "x + x"));
        kept.submit_code(ignoring_caller());
        assert_eq!(kept.run_root_interp(kept_root), Ok(1));
        let _ = kept.retained_backend_program(kept_root);
        kept.submit_code(helpers_module(seven, "x + x"));

        let mut fresh = Compiler2::new(ConfiguredTelemetry::new());
        let fresh_root = main_root(&mut fresh);
        fresh.submit_code(helpers_module(seven, "x + x"));
        fresh.submit_code(ignoring_caller());

        let (kept_answer, kept_program) = answer_and_program(&mut kept, kept_root);
        let (fresh_answer, fresh_program) = answer_and_program(&mut fresh, fresh_root);
        assert_eq!(fresh_answer, Ok(1), "seven() = {seven}: fresh");
        assert_eq!(kept_answer, fresh_answer, "seven() = {seven}: kept answer");
        assert_eq!(kept_program, fresh_program, "seven() = {seven}: kept backend program");
    }
}

#[test]
fn a_kept_compiler_sees_a_modules_edit_reverted() {
    // Text seen before is the source entry it was, so the reverted module's
    // definition is written where the first one was. It still replaces the
    // edit, because it was submitted after it.
    let mut kept = Compiler2::new(ConfiguredTelemetry::new());
    let root = main_root(&mut kept);
    kept.submit_code(helpers_caller());
    for (seven, expected) in [("7", 14), ("8", 16), ("7", 14)] {
        kept.submit_code(helpers_module(seven, "x + x"));
        assert_eq!(kept.run_root_interp(root), Ok(expected), "seven() returns {seven}");
    }
}

/// What a product request that ends in failure leaves behind: the diagnostics
/// it reported and how the agenda stopped.
mod failed_requests {
    use super::super::agenda::{self, Stop};
    use super::super::{ExecutionContext, Traversal};
    use super::*;
    use crate::diag::Diagnostic;
    use std::cell::RefCell;
    use std::rc::Rc;

    const REFUSED: &str = "defmodule M do\n  @spec add1(float) :: float\n  def add1(n), do: n + 1\nend\n\
                           def main(), do: dbg(M.add1(41))\n";
    const CLEAN: &str = "def add1(n), do: n + 1\ndef main(), do: dbg(add1(41))\n";

    enum Ended {
        Product(String),
        Fatal,
        Other,
    }

    struct Run {
        ended: Ended,
        codes: Vec<&'static str>,
        unsettled: Vec<crate::compiler2::FailedUnsettled>,
    }

    /// Drives `main`'s backend product for `source`; `fail_after` decides, from
    /// the real pull's answer, whether the producer then reports `Failed`.
    fn drive_failing(source: &str, fail: impl FnMut(&PullOutcome, &World) -> bool) -> Run {
        drive_failing_from("main", source, fail)
    }

    /// As `drive_failing`, for the backend product of the root named `entry`.
    fn drive_failing_from(entry: &str, source: &str, mut fail: impl FnMut(&PullOutcome, &World) -> bool) -> Run {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &["fz", "diag"]);
        let unsettled = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&unsettled);
        tel.attach_raw_event1::<crate::compiler2::FailedUnsettled, _>(
            &["fz", "compiler2", "drive", "failed_unsettled"],
            move |_, _, _, event| sink.borrow_mut().push(*event),
        );
        let mut world = World::new();
        world.submit_code(Some("failed_request.fz".to_string()), source.to_string());
        let root = world.submit_root(None, entry.to_string(), 0, ExecutableNeed::Value);
        let scope = ProductScope::Root(root);
        let root_key = ProductKey::RootBackendProduct(root);
        let key = root_key.clone();
        let mut sessions = super::super::super::pull::ProductSessions::default();
        let result = super::super::with_retained_root_request(
            &mut world,
            &tel,
            &mut sessions,
            scope,
            |world, tel, sessions, driver, _| {
                let mut context = ExecutionContext::with_product_sessions(world, tel, sessions);
                Ok::<_, std::convert::Infallible>(agenda::run::<_, String>(
                    &mut context,
                    tel,
                    Some((Traversal::new(scope, key), driver)),
                    agenda::AgendaPolicy {
                        after: true,
                        ..Default::default()
                    },
                    super::super::PRODUCT_DRIVE_BUDGET,
                    super::super::PRODUCT_DRIVE_BUDGET,
                    |world, driver, key| {
                        let outcome = driver.pull(&mut WorldProductProducers::new(world, tel), key);
                        if driver.session().scope() == scope && key == &root_key && fail(&outcome, world) {
                            PullOutcome::Failed
                        } else {
                            outcome
                        }
                    },
                ))
            },
        )
        .unwrap();
        let ended = match result {
            Err(Stop::Product(message)) => Ended::Product(message.into_inner()),
            Err(Stop::Fatal(_)) => Ended::Fatal,
            _ => Ended::Other,
        };
        let codes = capture
            .find(&["fz", "diag"])
            .into_iter()
            .filter_map(|event| event.diagnostic)
            .map(|diagnostic: Diagnostic| diagnostic.code.0)
            .collect();
        let unsettled = unsettled.borrow().clone();
        Run {
            ended,
            codes,
            unsettled,
        }
    }

    fn the_settled_product(outcome: &PullOutcome, _: &World) -> bool {
        matches!(outcome, PullOutcome::Produced(ProductValue::RootBackendProduct(_)))
    }

    #[test]
    fn a_refused_program_whose_product_fails_still_reports_its_refusal() {
        let run = drive_failing(REFUSED, the_settled_product);
        assert!(
            matches!(run.ended, Ended::Fatal),
            "the refusal is the program's last word, so the drive ends as a refusal and not as the product failure",
        );
        assert_eq!(
            run.codes
                .iter()
                .filter(|code| **code == codes::SPEC_VIOLATION.0)
                .count(),
            1,
            "the standing refusal is reported once: {:?}",
            run.codes,
        );
        assert!(run.unsettled.is_empty(), "a settled exit is not an unsettled failure");
    }

    #[test]
    fn a_program_with_no_refusal_whose_product_fails_ends_as_the_product_failure() {
        let run = drive_failing(CLEAN, the_settled_product);
        let Ended::Product(message) = run.ended else {
            panic!("a failed product with no refusal ends as the product failure");
        };
        assert!(message.contains("failed producing"), "{message}");
        assert!(run.codes.is_empty(), "nothing else is reported: {:?}", run.codes);
        assert!(run.unsettled.is_empty(), "a settled exit is not an unsettled failure");
    }

    #[test]
    fn a_failure_while_work_is_still_queued_reports_no_refusal_and_says_so() {
        let run = drive_failing(REFUSED, |_, _| true);
        assert!(
            matches!(run.ended, Ended::Product(_)),
            "with work queued the refusal is not final, so the failure stands",
        );
        assert!(run.codes.is_empty(), "no refusal is reported: {:?}", run.codes);
        assert_eq!(
            run.unsettled,
            [crate::compiler2::FailedUnsettled { failure: "product" }],
            "the exit names that it left with work queued",
        );
    }

    /// `Helper.make` is a macro whose helper calls into `M`, the module that
    /// uses the macro: the macro's program waits on `M` and `M` waits on the
    /// macro. That request is set aside with nothing left to run, and the
    /// program's own request goes on pulling beside it.
    const A_REQUEST_LEFT_SUSPENDED: &str = "defmodule Helper do\n  def g(), do: M.seven()\n\n  \
                                            defmacro make() do\n    n = g()\n    quote do\n      \
                                            def f(), do: unquote(n)\n    end\n  end\nend\n\n\
                                            defmodule M do\n  import Helper\n  def seven(), do: 7\n  make()\nend\n\n\
                                            def main() do\n  dbg(M.f())\nend\n";

    #[test]
    fn a_failure_while_a_request_is_suspended_leaves_unsettled_and_says_so() {
        let mut pulls_with_nothing_queued = 0;
        let run = drive_failing_from(
            crate::compiler2::source_publish::PROGRAM_ENTRY,
            A_REQUEST_LEFT_SUSPENDED,
            |_, world| {
                let nothing_queued = world.work_graph.pending_jobs() == 0;
                pulls_with_nothing_queued += usize::from(nothing_queued);
                nothing_queued
            },
        );
        assert_eq!(
            pulls_with_nothing_queued, 1,
            "the failure came on a pull made with no job queued, so only a suspended request leaves the drive unsettled",
        );
        assert!(
            matches!(run.ended, Ended::Product(_)),
            "a suspended request may still withdraw what stands, so the failure stands",
        );
        assert!(run.codes.is_empty(), "nothing is reported: {:?}", run.codes);
        assert_eq!(
            run.unsettled,
            [crate::compiler2::FailedUnsettled { failure: "product" }],
            "the exit is unsettled, which is what keeps a standing refusal from being reported",
        );
    }
}

#[test]
fn only_a_proven_failure_warns_at_the_call_that_supplied_the_bad_argument() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    for (argument, warns) in [(":oops", true), ("value", false), ("\"ok\"", false), (":oops", true)] {
        capture.clear();
        let source = format!(
            r#"
def main() do
  send(self(), :oops)
  value = receive do x -> x end
  try do
    :binary.copy({argument})
    8
  rescue
    ArgumentError -> 7
  end
end
"#
        );
        let start = source.find(":binary.copy(").unwrap() + ":binary.copy(".len();
        compiler.submit_code(CodeSubmission {
            name: Some("caller.fz".into()),
            text: source,
        });
        assert_eq!(
            compiler.run_root_interp(root),
            Ok(if argument == "\"ok\"" { 8 } else { 7 })
        );
        let warnings = capture.find(&["fz", "diag", "warning"]);
        let mut failures = warnings
            .iter()
            .filter(|event| diagnostic_code(event) == "type/always-raises");
        if warns {
            let warning = failures.next().expect("a literal atom cannot reach the binary clause");
            let diagnostic = warning.diagnostic.as_ref().unwrap();
            assert_eq!(diagnostic.primary.span.start as usize, start);
            assert!(diagnostic.message.contains("ArgumentError"));
            assert!(
                diagnostic
                    .notes
                    .iter()
                    .any(|note| note.contains("copy/1") && note.contains("copy/2"))
            );
        }
        assert!(failures.next().is_none(), "only the current proven failure should warn");
    }
}

#[test]
fn neither_a_recursive_call_nor_an_intentional_raise_is_an_argument_failure() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("intentional.fz".into()),
        text: r#"
defmodule Stop do
  @spec stop(any()) :: no_return()
  def stop(x), do: raise ArgumentError, message: x
  def loop(x), do: loop(x)
end
def main() do
  send(self(), :stop)
  try do
    receive do
      :stop -> Stop.stop("done")
      x -> Stop.loop(x)
    end
  rescue
    ArgumentError -> 7
  end
end
"#
        .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(7));
    assert!(
        !capture
            .find(&["fz", "diag", "warning"])
            .iter()
            .any(|event| diagnostic_code(event) == "type/always-raises")
    );
}

#[test]
fn a_no_return_fallback_that_actually_returns_does_not_prove_failure() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("returning.fz".into()),
        text: r#"
defmodule Fallback do
  @spec choose(integer()) :: integer()
  def choose(x) when is_integer(x), do: x
  @spec choose(any()) :: no_return()
  def choose(_), do: 8
end
def main(), do: Fallback.choose(:bad)
"#
        .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(8));
    assert!(
        !capture
            .find(&["fz", "diag", "warning"])
            .iter()
            .any(|event| diagnostic_code(event) == "type/always-raises")
    );
}

#[test]
fn only_a_matching_local_handler_downgrades_a_proven_argument_failure() {
    for (handler, handled) in [
        ("rescue ArithmeticError -> 7", true),
        ("rescue _ -> 7", true),
        ("catch :error, :badarith -> 7", true),
        ("rescue KeyError -> 7", false),
        ("catch :error, :badarg -> 7", false),
    ] {
        let tel = ConfiguredTelemetry::new();
        let capture = Capture::new();
        capture.install(&tel, &["fz", "diag"]);
        let mut compiler = Compiler2::new(tel);
        compiler.submit_code(CodeSubmission {
            name: Some("handler.fz".into()),
            text: format!("def main() do\n try do\n :bad + 1\n {handler}\n end\nend"),
        });
        let root = compiler.submit_root(RootSubmission {
            module_name: None,
            name: "main".into(),
            arity: 0,
            need: ExecutableNeed::Value,
        });
        let result = compiler.run_root_interp(root);
        if handled {
            assert_eq!(result, Ok(7), "{handler}");
            assert!(
                capture
                    .find(&["fz", "diag", "warning"])
                    .iter()
                    .any(|event| diagnostic_code(event) == "type/always-raises"),
                "{handler}"
            );
        } else {
            assert!(result.is_err(), "{handler}");
            assert_eq!(
                diagnostic_code(&capture.last(&["fz", "diag", "error"]).unwrap()),
                "spec/violation",
                "{handler}"
            );
        }
    }
}

#[test]
fn argument_warnings_require_a_visible_alternative_outside_the_returning_domain() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    for (domain, warning) in [
        ("integer() | atom()", true),
        ("any()", false),
        ("integer()", false),
        ("integer() | float()", false),
    ] {
        capture.clear();
        let text = format!(
            r#"
defmodule Arithmetic do
  @spec increment({domain}) :: integer()
  def increment(x), do: x + 1
end
def main() do
  send(self(), 6)
  receive do
    n -> Arithmetic.increment(n)
  end
end
"#
        );
        compiler.submit_code(CodeSubmission {
            name: Some("mixed.fz".into()),
            text,
        });
        assert_eq!(compiler.run_root_interp(root), Ok(7), "{domain}");
        let warnings = capture.find(&["fz", "diag", "warning"]);
        let mixed = warnings
            .iter()
            .filter(|event| diagnostic_code(event) == "type/possible-argument-error")
            .count();
        assert_eq!(mixed, usize::from(warning), "{domain}");
    }
}

#[test]
fn a_visible_bad_branch_warns_but_a_guarded_operand_does_not() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("branch.fz".into()),
        text: r#"
defmodule M do
  defguardp even(n) when is_integer(n) and rem(n,2) == 0
  def test(n), do: even(n)
end
def main() do
  x = if System.argv() == [], do: 1, else: :bad
  M.test(x)
  x + 1
end
"#
        .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(2));
    let events = capture.find(&["fz", "diag", "warning"]);
    let warnings = events
        .iter()
        .filter(|e| diagnostic_code(e) == "type/possible-argument-error")
        .collect::<Vec<_>>();
    assert_eq!(warnings.len(), 1);
    assert!(diagnostic_message(warnings[0]).contains("+/2"));
}

#[test]
fn an_inferred_return_needs_an_input_that_distinguishes_the_bad_clause() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("producer.fz".into()),
        text: r#"
defmodule Choice do
  def pick([]), do: 1
  def pick(_), do: :bad
  def rest(<<_, tail :: binary>>), do: tail
  def rest(_), do: :short
end
def main() do
  n = byte_size(Choice.rest("xyz"))
  Choice.pick(System.argv()) + n
end
"#
        .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(3));
    let events = capture.find(&["fz", "diag", "warning"]);
    let mut warnings = events
        .iter()
        .filter(|e| diagnostic_code(e) == "type/possible-argument-error");
    let event = warnings.next().expect("a non-empty argv selects :bad");
    assert!(diagnostic_message(event).contains("+/2"));
    assert!(
        event
            .diagnostic
            .as_ref()
            .unwrap()
            .helps
            .iter()
            .any(|s| s.contains(":bad"))
    );
    assert!(warnings.next().is_none());
}

#[test]
fn an_earlier_case_arm_consumes_the_incompatible_alternative() {
    let tel = ConfiguredTelemetry::new();
    let capture = Capture::new();
    capture.install(&tel, &["fz", "diag"]);
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("handled_choice.fz".into()),
        text: r#"
defmodule M do
  def pick([]), do: 1
  def pick(_), do: :bad
end
def main() do
  case M.pick(System.argv()) do
    :bad -> 0
    n -> n + 1
  end
end
"#
        .into(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".into(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    assert_eq!(compiler.run_root_interp(root), Ok(2));
    assert!(
        !capture
            .find(&["fz", "diag", "warning"])
            .iter()
            .any(|e| diagnostic_code(e) == "type/possible-argument-error")
    );
}
