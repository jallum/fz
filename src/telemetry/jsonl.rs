//! JSON-lines file backend for the telemetry bus (fz-ndf.13).
//!
//! `JsonlBackend` is a `Handler` that serializes every event to one JSON
//! line and writes it to a `Write` sink (usually a file opened by the
//! driver). No external dep — values are serialized with a hand-rolled
//! emitter because the format is simple and we want zero extra compile-time
//! cost for telemetry encoding.
//!
//! Format per line (keys always in this order, no pretty-printing):
//!
//! ```json
//! {"name":["fz","lexer","pass"],"time_ns":12345,"kind":"span_stop","span_id":3,
//!  "parent_span_id":2,"elapsed_ns":12345,
//!  "measurements":{},"metadata":{}}
//! ```
//!
//! `time_ns` is a monotonic nanosecond offset from when the `JsonlBackend`
//! was constructed. All events in one session share the same epoch, making
//! it trivial to profile relative ordering.
//!
//! Opaque metadata values are rendered as `{"opaque_type":"..."}`. `Value::Bytes`
//! is rendered as `"<N bytes>"`; `Value::StrSeq` is rendered as a JSON string
//! array.

use std::any::Any;
#[cfg(test)]
use std::cell::Cell;
use std::cell::RefCell;
use std::fs::File;
use std::io::Write;
use std::path::Path;
use std::rc::Rc;

use super::bus::ConfiguredTelemetry;
use super::clock::Clock;
use super::event::{Measurements, Metadata};
use super::handler::{Event, EventKind, Handler};
use super::value::Value;
use fz_engine::SemanticOrd;
use fz_runtime::telemetry::{
    ALLOC_SITE, EXECUTION_READY, GC, PROCESS_EXITED, RAISE, REUSE_SITE, RUN_ENDED, RaiseRecord, RunEnded, RuntimeEvent,
    SCHEDULER_SLEPT, SEND_PROBE, SIGNAL, TIMER_ARMED, TIMER_CANCELLED, TIMER_FIRED, TimerArmed, TimerCancelled,
    TimerFired, write_line as write_runtime_line,
};

#[cfg(test)]
thread_local! {
    static CODEGEN_PROJECTIONS: Cell<u64> = const { Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_codegen_projection_count() {
    CODEGEN_PROJECTIONS.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn codegen_projection_count() -> u64 {
    CODEGEN_PROJECTIONS.with(Cell::get)
}

fn note_codegen_projection() {
    #[cfg(test)]
    CODEGEN_PROJECTIONS.with(|count| count.set(count.get() + 1));
}

thread_local! {
    /// The raw ids named by the line currently being rendered (fz-kdt.34.6).
    ///
    /// The identity writers below are pure `String` builders reached through
    /// the 350-line `write_opaque` match, and none of them has any use for an
    /// out-parameter. A collector threaded through every signature on that
    /// path would be a parameter ~30 functions carry and none reads. The
    /// backend is single-threaded by construction (`RefCell` fields, no
    /// `Send`/`Sync`) and renders one line at a time, so this thread-local is
    /// exactly as precise and costs one `Cell` check per id when the sink is
    /// not collecting.
    static NAMED_IDS: RefCell<NamedIds> = const { RefCell::new(NamedIds::new()) };
}

/// The raw ids one rendered line names, in first-appearance order.
struct NamedIds {
    collecting: bool,
    types: Vec<crate::compiler2::Ty>,
    functions: Vec<crate::compiler2::FunctionId>,
}

impl NamedIds {
    const fn new() -> Self {
        Self {
            collecting: false,
            types: Vec::new(),
            functions: Vec::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.types.is_empty() && self.functions.is_empty()
    }
}

fn note_named_type(ty: crate::compiler2::Ty) {
    NAMED_IDS.with(|named| {
        let mut named = named.borrow_mut();
        if named.collecting && !named.types.contains(&ty) {
            named.types.push(ty);
        }
    });
}

fn note_named_function(function: crate::compiler2::FunctionId) {
    NAMED_IDS.with(|named| {
        let mut named = named.borrow_mut();
        if named.collecting && !named.functions.contains(&function) {
            named.functions.push(function);
        }
    });
}

/// Renders one line and reports the raw ids it named. Collection is armed only
/// for the duration of `render`, so a non-public sink pays a single flag test
/// per id and nothing else.
fn render_naming_ids(render: impl FnOnce()) -> NamedIds {
    NAMED_IDS.with(|named| {
        let mut borrowed = named.borrow_mut();
        borrowed.collecting = true;
        borrowed.types.clear();
        borrowed.functions.clear();
    });
    render();
    NAMED_IDS.with(|named| {
        let mut borrowed = named.borrow_mut();
        borrowed.collecting = false;
        NamedIds {
            collecting: false,
            types: std::mem::take(&mut borrowed.types),
            functions: std::mem::take(&mut borrowed.functions),
        }
    })
}

/// The buffered writer's auto-flush threshold: a write that pushes the
/// internal buffer to at least this many bytes flushes immediately. Every
/// production constructor uses this; only the `#[cfg(test)]`
/// `new_public_writer_with_threshold` seam overrides it, to force a
/// deterministic mid-stream flush boundary a test can reason about instead
/// of one that depends on incidental total byte volume.
const DEFAULT_FLUSH_THRESHOLD: usize = 64 * 1024;

pub struct JsonlBackend {
    writer: RefCell<Box<dyn Write>>,
    buffer: RefCell<Vec<u8>>,
    clock: Clock,
    public_compiler2_trace: bool,
    buffered: bool,
    flush_threshold: usize,
    canon: RefCell<CanonStream>,
}

/// Makes the public stream self-describing (fz-kdt.34.6).
///
/// A raw `Ty` or `FunctionId` is a position in one `World`; across processes
/// the same position means something else (fz-kdt.47 measured 16 differing
/// arena slots over four runs). Raw ids stay on the stream because they are
/// the free within-run join key, and every one of them is *defined* the first
/// time the sink renders it, by a `canon.type`/`canon.function` line carrying
/// the id-free canonical form (fz-f98.21). A reader then joins raw -> canonical
/// per log and compares two logs written by two processes.
///
/// Definitions need a `&World`, which only some events carry. A line naming a
/// still-undefined id is therefore PARKED until an event arrives that can
/// define it; once anything is parked everything parks, so the stream's own
/// order never changes. Measured on `enum_take_drop_split`: 128 of 325 distinct
/// types are first named by a world-less event — 99 by a `pull.product.settled`
/// and 29 by a `job` span_start. The subsequent `work_graph.applied` event
/// carries the world and defines those ids before the job's payload-free
/// `span_stop`.
#[derive(Default)]
struct CanonStream {
    defined_types: crate::fast_hash::HashSet<crate::compiler2::Ty>,
    defined_functions: crate::fast_hash::HashSet<crate::compiler2::FunctionId>,
    parked_types: Vec<crate::compiler2::Ty>,
    parked_functions: Vec<crate::compiler2::FunctionId>,
    parked_lines: Vec<u8>,
}

impl CanonStream {
    /// True when `named` cannot be written yet: it names an undefined id, or
    /// an earlier line is already parked and order must be preserved.
    fn must_park(&self, named: &NamedIds) -> bool {
        !self.parked_lines.is_empty()
            || named.types.iter().any(|ty| !self.defined_types.contains(ty))
            || named.functions.iter().any(|f| !self.defined_functions.contains(f))
    }

    fn park(&mut self, named: NamedIds, line: &str) {
        self.parked_types.extend(named.types);
        self.parked_functions.extend(named.functions);
        self.parked_lines.extend_from_slice(line.as_bytes());
    }

    /// Appends a definition line for every not-yet-defined id in `named` and
    /// in the parked backlog. Cost is per DISTINCT id: a defined id is a set
    /// hit and renders nothing.
    fn define(&mut self, world: &crate::compiler2::World, named: &NamedIds, time_ns: u64, out: &mut String) {
        let functions = self
            .parked_functions
            .drain(..)
            .chain(named.functions.iter().copied())
            .filter(|function| !self.defined_functions.contains(function))
            .collect::<Vec<_>>();
        let types = self
            .parked_types
            .drain(..)
            .chain(named.types.iter().copied())
            .filter(|ty| !self.defined_types.contains(ty))
            .collect::<Vec<_>>();
        if functions.is_empty() && types.is_empty() {
            return;
        }
        for function in functions {
            if self.defined_functions.insert(function) {
                let label = crate::compiler2::function_label(world, function);
                write_canon_definition(out, time_ns, "function", "function_id", function.as_u32(), &label);
            }
        }
        // Built here rather than held on the backend: `TyCanon` borrows a
        // label resolver that borrows the `World`, which lives only for this
        // event. It is constructed only when a type is actually undefined.
        if !types.is_empty() {
            let labels = |fn_id| {
                crate::compiler2::function_label(world, crate::compiler2::FunctionId::from_closure_target(fn_id))
            };
            let mut canon = crate::compiler2::TyCanon::new(&labels);
            for ty in types {
                if self.defined_types.insert(ty) {
                    let rendered = canon.render(world.types(), ty);
                    write_canon_definition(out, time_ns, "type", "type_id", ty.as_u32(), &rendered);
                }
            }
        }
    }
}

/// One definition line, in the same shape `write_event` produces so a reader
/// needs no special case: a span-less `fz.compiler2.canon.*` event whose
/// metadata is the raw id and its canonical form.
fn write_canon_definition(out: &mut String, time_ns: u64, domain: &str, id_key: &str, id: u32, canon: &str) {
    out.push_str("{\"name\":[\"fz\",\"compiler2\",\"canon\",");
    write_str_lit(out, domain);
    out.push_str("],\"time_ns\":");
    push_u64(out, time_ns);
    out.push_str(",\"kind\":\"event\",\"span_id\":0,\"parent_span_id\":0,\"measurements\":{},\"metadata\":{");
    write_str_lit(out, id_key);
    out.push(':');
    push_u64(out, id as u64);
    out.push_str(",\"canon\":");
    write_str_lit(out, canon);
    out.push_str("}}\n");
}

impl JsonlBackend {
    pub fn new_file(path: &Path) -> std::io::Result<Self> {
        let f = File::create(path)?;
        Ok(Self {
            writer: RefCell::new(Box::new(f)),
            buffer: RefCell::new(Vec::with_capacity(DEFAULT_FLUSH_THRESHOLD)),
            clock: Clock::system(),
            public_compiler2_trace: false,
            buffered: false,
            flush_threshold: DEFAULT_FLUSH_THRESHOLD,
            canon: RefCell::new(CanonStream::default()),
        })
    }

    pub fn new_public_file(path: &Path) -> std::io::Result<Self> {
        let mut backend = Self::new_file(path)?;
        backend.public_compiler2_trace = true;
        backend.buffered = true;
        Ok(backend)
    }

    pub fn install(self, telemetry: &ConfiguredTelemetry) {
        let backend = Rc::new(self);
        let legacy = Rc::clone(&backend);
        telemetry.attach(&[], Box::new(move |event: &Event<'_, '_, '_>| legacy.handle(event)));
        Self::install_world_key::<crate::compiler2::SourceOwner>(
            telemetry,
            &backend,
            &["fz", "compiler2", "code", "submitted"],
            "code",
        );
        Self::install_world_key::<crate::compiler2::ActivationKey>(
            telemetry,
            &backend,
            &["fz", "compiler2"],
            "activation",
        );
        Self::install_world_key::<crate::compiler2::CallSiteKey>(telemetry, &backend, &["fz", "compiler2"], "callsite");
        Self::install_world_key::<crate::compiler2::FunctionId>(telemetry, &backend, &["fz", "compiler2"], "function");
        let module_backend = Rc::clone(&backend);
        telemetry.attach_raw_event2::<crate::compiler2::World, crate::compiler2::ModuleId, _>(
            &["fz", "compiler2"],
            move |name, span_id, parent_span_id, world, module| {
                let metadata = if name == ["fz", "compiler2", "protocol_dispatch", "defined"] {
                    crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        protocol: crate::telemetry::opaque(module),
                    }
                } else {
                    crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        module: crate::telemetry::opaque(module),
                    }
                };
                module_backend.handle_raw_event(name, span_id, parent_span_id, metadata);
            },
        );
        Self::install_world_key::<crate::compiler2::RootId>(telemetry, &backend, &["fz", "compiler2"], "root");
        Self::install_world_key::<crate::compiler2::TypeName>(telemetry, &backend, &["fz", "compiler2"], "name");
        Self::install_world_key::<crate::compiler2::JobCompletion>(
            telemetry,
            &backend,
            &["fz", "compiler2"],
            "completion",
        );
        Self::install_world_key::<crate::compiler2::Job>(telemetry, &backend, &["fz", "compiler2", "refusal"], "job");
        let retirement_backend = Rc::clone(&backend);
        telemetry.attach_raw_event2::<crate::compiler2::World, crate::compiler2::JobRetirement, _>(
            &["fz", "compiler2", "job", "retired"],
            move |name, span_id, parent_span_id, world, retirement| {
                let metadata = match &retirement.ground {
                    crate::compiler2::RetirementGround::OrphanedLambda { function, owner } => crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        job: crate::telemetry::opaque(&retirement.job),
                        reason: retirement.ground.name(),
                        function: crate::telemetry::opaque(function),
                        owner: crate::telemetry::opaque(owner),
                    },
                    crate::compiler2::RetirementGround::UnclaimedActivation => crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        job: crate::telemetry::opaque(&retirement.job),
                        reason: retirement.ground.name(),
                    },
                };
                retirement_backend.handle_raw_event(name, span_id, parent_span_id, metadata);
            },
        );
        let reparked_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<crate::compiler2::Job, crate::compiler2::JobStartCause, fz_engine::ParkCause, _>(
            &["fz", "compiler2", "job", "reparked"],
            move |name, span_id, parent_span_id, job, cause, park| {
                reparked_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        job: crate::telemetry::opaque(job),
                        cause: crate::telemetry::opaque(cause),
                        park: park.name(),
                    },
                );
            },
        );
        let routed_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<
            crate::compiler2::World,
            crate::compiler2::ExecutableKey,
            crate::compiler2::callsite_dispatch::CallDestinations,
            _,
        >(
            &["fz", "compiler2", "callsite", "routed"],
            move |name, span_id, parent_span_id, world, executable, destinations| {
                routed_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        executable: crate::telemetry::opaque(executable),
                        destinations: crate::telemetry::opaque(destinations),
                    },
                );
            },
        );
        let refused_backend = Rc::clone(&backend);
        telemetry
            .attach_raw_event3::<crate::compiler2::World, crate::compiler2::Job, crate::compiler2::ActivationKey, _>(
                &["fz", "compiler2", "activation_inputs", "withdrawal_refused"],
                move |name, span_id, parent_span_id, world, publisher, callee| {
                    refused_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            world: crate::telemetry::opaque(world),
                            publisher: crate::telemetry::opaque(publisher),
                            callee: crate::telemetry::opaque(callee),
                        },
                    );
                },
            );
        let dropped_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<crate::compiler2::FunctionId, crate::compiler2::DataError, Vec<crate::compiler2::StackLabel>, _>(
            &["fz", "compiler2", "stack_root", "dropped"],
            move |name, span_id, parent_span_id, from, decline, labels| {
                dropped_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        function_id: u64::from(from.as_u32()),
                        decline: crate::telemetry::opaque(decline),
                        labels: crate::telemetry::opaque(labels),
                    },
                );
            },
        );
        let solving_backend = Rc::clone(&backend);
        telemetry
            .attach_raw_event2::<std::collections::BTreeSet<crate::compiler2::NodeId>, Vec<crate::compiler2::Node>, _>(
                &["fz", "compiler2", "stack_data", "solving"],
                move |name, span_id, parent_span_id, live, nodes| {
                    solving_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            live: crate::telemetry::opaque(live),
                            nodes: crate::telemetry::opaque(nodes),
                        },
                    );
                },
            );
        let declined_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<fz_types::Types, crate::compiler2::ActivationKey, crate::compiler2::DeclinedClashFold, _>(
            &["fz", "compiler2", "type", "clash_declined"],
            move |name, span_id, parent_span_id, types, activation, fold| {
                declined_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        types: crate::telemetry::opaque(types),
                        activation: crate::telemetry::opaque(activation),
                        fold: crate::telemetry::opaque(fold),
                    },
                );
            },
        );
        Self::install_world_activation_value::<Vec<crate::compiler2::Ty>>(
            telemetry,
            &backend,
            &["fz", "compiler2", "stack_seed", "solved"],
            "seed",
        );
        Self::install_world_activation_value::<crate::compiler2::Reachable>(
            telemetry,
            &backend,
            &["fz", "compiler2", "stack_routes", "solved"],
            "reach",
        );
        Self::install_world_activation_value::<crate::compiler2::ReceiverSplit>(
            telemetry,
            &backend,
            &["fz", "compiler2", "stack_receiver", "split"],
            "split",
        );
        let function_owner_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<
            crate::compiler2::World,
            crate::compiler2::FunctionId,
            crate::compiler2::FunctionId,
            _,
        >(
            &["fz", "compiler2", "function", "defined"],
            move |name, span_id, parent_span_id, world, function, owner| {
                function_owner_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        function: crate::telemetry::opaque(function),
                        owner: crate::telemetry::opaque(owner),
                    },
                );
            },
        );
        let callback_backend = Rc::clone(&backend);
        telemetry
            .attach_raw_event3::<crate::compiler2::World, crate::compiler2::FunctionId, crate::compiler2::ModuleId, _>(
                &["fz", "compiler2", "protocol_callback", "defined"],
                move |name, span_id, parent_span_id, world, function, protocol| {
                    callback_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            world: crate::telemetry::opaque(world),
                            function: crate::telemetry::opaque(function),
                            protocol: crate::telemetry::opaque(protocol),
                        },
                    );
                },
            );
        let protocol_impl_backend = Rc::clone(&backend);
        telemetry
            .attach_raw_event3::<crate::compiler2::World, crate::compiler2::ModuleId, crate::compiler2::ModuleId, _>(
                &["fz", "compiler2", "protocol_impl", "defined"],
                move |name, span_id, parent_span_id, world, protocol, target| {
                    protocol_impl_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            world: crate::telemetry::opaque(world),
                            protocol: crate::telemetry::opaque(protocol),
                            target: crate::telemetry::opaque(target),
                        },
                    );
                },
            );
        let session_started_backend = Rc::clone(&backend);
        telemetry.attach_raw_event1::<crate::compiler2::pull::PullSessionId, _>(
            &["fz", "compiler2", "pull", "session", "started"],
            move |name, span_id, parent_span_id, session_id| {
                session_started_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! { session_id: session_id.get() },
                );
            },
        );
        let session_backend = Rc::clone(&backend);
        telemetry.attach_raw_event1::<crate::compiler2::pull::PullSession, _>(
            &["fz", "compiler2", "pull", "session", "finished"],
            move |name, span_id, parent_span_id, session| {
                session_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        session_id: session.id().expect("an emitted session has an identity").get(),
                        session: crate::telemetry::opaque(session),
                    },
                );
            },
        );
        for name in [
            &["fz", "compiler2", "pull", "recursive_group", "published"][..],
            &["fz", "compiler2", "pull", "product", "copublished"][..],
        ] {
            let publication_backend = Rc::clone(&backend);
            telemetry.attach_raw_event2::<crate::compiler2::pull::ProductKey, crate::compiler2::pull::ProductKey, _>(
                name,
                move |name, span_id, parent_span_id, publisher, peer| {
                    publication_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            publisher: crate::telemetry::opaque(publisher),
                            peer: crate::telemetry::opaque(peer),
                        },
                    );
                },
            );
        }
        Self::install_raw_value::<crate::compiler2::pull::ProductKey>(
            telemetry,
            &backend,
            &["fz", "compiler2", "pull", "product"],
            "product",
        );
        let requested_product_backend = Rc::clone(&backend);
        telemetry.attach_raw_event2::<crate::compiler2::pull::ProductKey, crate::compiler2::pull::ProductRequestId, _>(
            &["fz", "compiler2", "pull", "product", "requested"],
            move |name, span_id, parent_span_id, product, request| {
                requested_product_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        product: crate::telemetry::opaque(product),
                        request_id: request.get(),
                    },
                );
            },
        );
        let evaluated_product_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<
            crate::compiler2::pull::ProductKey,
            crate::compiler2::pull::ProductRequestId,
            crate::compiler2::pull::PullOutcome,
            _,
        >(
            &["fz", "compiler2", "pull", "product", "evaluated"],
            move |name, span_id, parent_span_id, product, request, outcome| {
                evaluated_product_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        product: crate::telemetry::opaque(product),
                        request_id: request.get(),
                        outcome: crate::telemetry::opaque(outcome),
                    },
                );
            },
        );
        let product_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<
            crate::compiler2::pull::ProductKey,
            crate::compiler2::pull::ProductValue,
            crate::compiler2::pull::ProductSettlement,
            _,
        >(
            &["fz", "compiler2", "pull", "product", "settled"],
            move |name, span_id, parent_span_id, product, value, settlement| {
                product_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        product: crate::telemetry::opaque(product),
                        value: crate::telemetry::opaque(value),
                        settlement: crate::telemetry::opaque(settlement),
                    },
                );
            },
        );
        let recursive_search_backend = Rc::clone(&backend);
        let validation_backend = Rc::clone(&backend);
        telemetry.attach_raw_event2::<crate::compiler2::pull::ProductKey, crate::compiler2::pull::ProductValidation, _>(
            &["fz", "compiler2", "pull", "product", "validation"],
            move |name, span_id, parent_span_id, product, work| {
                validation_backend.handle_raw_event(name, span_id, parent_span_id,
                    crate::metadata! { product: crate::telemetry::opaque(product), work: crate::telemetry::opaque(work) });
            },
        );
        let drive_backend = Rc::clone(&backend);
        telemetry
            .attach_raw_event2::<crate::compiler2::pull::ProductKey, crate::compiler2::pull::ProductDriveReport, _>(
                &["fz", "compiler2", "pull", "drive", "finished"],
                move |name, span_id, parent_span_id, product, report| {
                    drive_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            product: crate::telemetry::opaque(product),
                            requests: report.requests,
                            budget: report.budget,
                            lane_asks: report.answers.lane.asks,
                            lane_repeats: report.answers.lane.repeats,
                            lane_live: report.answers.lane.live,
                            clash_fold_asks: report.answers.clash_fold.asks,
                            clash_fold_repeats: report.answers.clash_fold.repeats,
                            clash_fold_live: report.answers.clash_fold.live,
                            self_key_asks: report.answers.self_key.asks,
                            self_key_repeats: report.answers.self_key.repeats,
                            self_key_live: report.answers.self_key.live,
                        },
                    );
                },
            );
        telemetry.attach_raw_event3::<
            crate::compiler2::pull::ProductKey,
            crate::compiler2::pull::ProductKey,
            crate::compiler2::pull::RecursiveGroupSearch,
            _,
        >(
            &["fz", "compiler2", "pull", "recursive_group", "searched"],
            move |name, span_id, parent_span_id, product, dependency, search| {
                recursive_search_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        product: crate::telemetry::opaque(product),
                        dependency: crate::telemetry::opaque(dependency),
                        search: crate::telemetry::opaque(search),
                    },
                );
            },
        );
        let request_backend = Rc::clone(&backend);
        telemetry.attach_raw_event3::<
            crate::compiler2::World,
            crate::compiler2::RootId,
            crate::compiler2::BackendRequestEvent,
            _,
        >(
            &["fz", "compiler2", "backend_request"],
            move |name, span_id, parent_span_id, world, root, request| {
                request_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        world: crate::telemetry::opaque(world),
                        root: crate::telemetry::opaque(root),
                        request: crate::telemetry::opaque(request),
                    },
                );
            },
        );
        let native_backend = Rc::clone(&backend);
        telemetry.attach_raw_event2::<crate::compiler2::RootId, crate::compiler2::BackendProgram, _>(
            &["fz", "compiler2", "native_program", "list_retention"],
            move |name, span_id, parent_span_id, root, program| {
                native_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        root: crate::telemetry::opaque(root),
                        program: crate::telemetry::opaque(program),
                    },
                );
            },
        );
        Self::install_compiler_spans(telemetry, &backend);
        Self::install_remaining_raw_boundaries(telemetry, &backend);
    }

    fn handle_raw_event<'a>(&self, name: &[&'static str], span_id: u64, parent_span_id: u64, metadata: Metadata<'a>) {
        let measurements = Measurements::new();
        self.handle(&Event {
            name,
            kind: EventKind::Event,
            measurements: &measurements,
            metadata: &metadata,
            span_id,
            parent_span_id,
        });
    }

    fn handle_raw_span<'a>(
        &self,
        name: &[&'static str],
        kind: EventKind,
        span_id: u64,
        parent_span_id: u64,
        elapsed_ns: Option<u64>,
        metadata: Metadata<'a>,
    ) {
        let measurements = elapsed_ns.map_or_else(Measurements::new, |elapsed_ns| {
            crate::measurements! { elapsed_ns: elapsed_ns }
        });
        self.handle(&Event {
            name,
            kind,
            measurements: &measurements,
            metadata: &metadata,
            span_id,
            parent_span_id,
        });
    }

    fn install_compiler_spans(telemetry: &ConfiguredTelemetry, backend: &Rc<Self>) {
        let drive_start = Rc::clone(backend);
        let drive_stop = Rc::clone(backend);
        let drive_exception = Rc::clone(backend);
        telemetry.attach_raw_span0_1::<fz_engine::DriveOutcome<crate::compiler2::Job, crate::compiler2::DependencyKey>, _, _, _>(
            &["fz", "compiler2", "drive"],
            move |name, span_id, parent_span_id| {
                drive_start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    Metadata::new(),
                );
            },
            move |name, span_id, parent_span_id, elapsed_ns, outcome| {
                drive_stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    crate::metadata! { outcome: crate::telemetry::opaque(outcome) },
                );
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                drive_exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                );
            },
        );
        let job_start = Rc::clone(backend);
        let job_stop = Rc::clone(backend);
        let job_exception = Rc::clone(backend);
        telemetry.attach_raw_span2_0::<crate::compiler2::Job, crate::compiler2::JobStartCause, _, _, _>(
            &["fz", "compiler2", "job"],
            move |name, span_id, parent_span_id, job, cause| {
                job_start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    crate::metadata! {
                        job: crate::telemetry::opaque(job),
                        cause: crate::telemetry::opaque(cause),
                    },
                );
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                job_stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                );
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                job_exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                );
            },
        );
    }

    fn install_remaining_raw_boundaries(telemetry: &ConfiguredTelemetry, backend: &Rc<Self>) {
        Self::install_raw_value::<crate::diag::Diagnostic>(telemetry, backend, &["fz", "diag"], "diagnostic");
        // Readiness and externally owned product movements have no job
        // completion. Each carries its one causal graph step directly.
        Self::install_raw_value::<fz_engine::AppliedStep<crate::compiler2::Job, crate::compiler2::DependencyKey>>(
            telemetry,
            backend,
            &["fz", "compiler2", "work_graph", "dependencies_moved"],
            "step",
        );
        Self::install_raw_value::<fz_engine::AppliedStep<crate::compiler2::Job, crate::compiler2::DependencyKey>>(
            telemetry,
            backend,
            &["fz", "compiler2", "work_graph", "quiesced"],
            "step",
        );
        Self::install_raw_value::<std::time::Duration>(
            telemetry,
            backend,
            &["fz", "compiler2", "drive", "timed_out"],
            "timeout",
        );
        Self::install_raw_value::<crate::compiler2::FailedUnsettled>(
            telemetry,
            backend,
            &["fz", "compiler2", "drive", "failed_unsettled"],
            "exit",
        );
        let timeout_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<Option<std::time::Duration>, _>(
            &["fz", "compiler2", "drive", "timed_out"],
            move |name, span_id, parent_span_id, timeout| {
                timeout_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! { timeout: crate::telemetry::opaque(timeout) },
                );
            },
        );
        let demand_backend = Rc::clone(backend);
        telemetry.attach_raw_event2::<crate::compiler2::FunctionId, crate::compiler2::InputDemand, _>(
            &["fz", "compiler2", "input_demand", "derived"],
            move |name, span_id, parent_span_id, function, demand| {
                demand_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! {
                        function: crate::telemetry::opaque(function),
                        demand: crate::telemetry::opaque(demand),
                    },
                );
            },
        );
        let service_backend = Rc::clone(backend);
        telemetry.attach_raw_event3::<crate::compiler2::World, crate::compiler2::FunctionId, crate::compiler2::FunctionSource, _>(
            &["fz", "compiler2", "compiler_service", "define"],
            move |name, span_id, parent_span_id, world, function, source| {
                service_backend.handle_raw_event(name, span_id, parent_span_id, crate::metadata! {
                    origin: "fz_compiler",
                    world: crate::telemetry::opaque(world),
                    function: crate::telemetry::opaque(function),
                    source: crate::telemetry::opaque(source),
                });
            },
        );
        let macro_backend = Rc::clone(backend);
        telemetry.attach_raw_event3::<crate::compiler2::World, crate::compiler2::FunctionId, crate::compiler2::QuotedSourceRoot, _>(
            &["fz", "compiler2", "macro", "expanded"],
            move |name, span_id, parent_span_id, world, function, output| {
                macro_backend.handle_raw_event(name, span_id, parent_span_id, crate::metadata! {
                    world: crate::telemetry::opaque(world),
                    function: crate::telemetry::opaque(function),
                    output: crate::telemetry::opaque(output),
                });
            },
        );
        let exit_backend = Rc::clone(backend);
        telemetry.attach_raw_event2::<crate::ir_codegen::PidId, fz_runtime::process::Process, _>(
            &PROCESS_EXITED,
            move |_, _, _, _, process| exit_backend.append_runtime_event(&RuntimeEvent::ProcessExited(process)),
        );
        let raise_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<RaiseRecord, _>(&RAISE, move |_, _, _, raise| {
            raise_backend.append_runtime_event(&RuntimeEvent::Raise(&raise.as_raise()));
        });
        let slept_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<std::time::Duration, _>(&SCHEDULER_SLEPT, move |_, _, _, wait| {
            slept_backend.append_runtime_event(&RuntimeEvent::SchedulerSlept(*wait));
        });
        let armed_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<TimerArmed, _>(&TIMER_ARMED, move |_, _, _, armed| {
            armed_backend.append_runtime_event(&RuntimeEvent::TimerArmed(*armed));
        });
        let fired_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<TimerFired, _>(&TIMER_FIRED, move |_, _, _, fired| {
            fired_backend.append_runtime_event(&RuntimeEvent::TimerFired(*fired));
        });
        let cancelled_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<TimerCancelled, _>(&TIMER_CANCELLED, move |_, _, _, cancelled| {
            cancelled_backend.append_runtime_event(&RuntimeEvent::TimerCancelled(*cancelled));
        });
        let site_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<fz_runtime::alloc_site::AllocSiteCount, _>(&ALLOC_SITE, move |_, _, _, site| {
            site_backend.append_runtime_event(&RuntimeEvent::AllocSite(site));
        });
        let reuse_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<fz_runtime::reuse_site::ReuseSiteCount, _>(&REUSE_SITE, move |_, _, _, site| {
            reuse_backend.append_runtime_event(&RuntimeEvent::ReuseSite(site));
        });
        let ended_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<RunEnded, _>(&RUN_ENDED, move |_, _, _, ended| {
            ended_backend.append_runtime_event(&RuntimeEvent::RunEnded(*ended));
        });
        let interp_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<crate::ir_interp::InterpRan, _>(
            &crate::ir_interp::INTERP_RAN,
            move |name, span_id, parent_span_id, ran| {
                interp_backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    crate::metadata! { entries: ran.entries, calls: ran.calls, frames: ran.frames },
                );
            },
        );
        let gc_backend = Rc::clone(backend);
        telemetry
            .attach_raw_event3::<fz_runtime::process::Collection, fz_runtime::heap::GcStats, fz_runtime::heap::Heap, _>(
                &GC,
                move |_, _, _, collection, stats, heap| {
                    gc_backend.append_runtime_event(&RuntimeEvent::Gc(*collection, stats, heap));
                },
            );
        let probe_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<fz_runtime::sched::SendProbe, _>(&SEND_PROBE, move |_, _, _, probe| {
            probe_backend.append_runtime_event(&RuntimeEvent::SendProbe(probe));
        });
        let signal_backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<fz_runtime::telemetry::SignalEvent, _>(&SIGNAL, move |_, _, _, signal| {
            signal_backend.append_runtime_event(&RuntimeEvent::Signal(*signal));
        });
        let ready_backend = Rc::clone(backend);
        telemetry.attach_raw_event0(&EXECUTION_READY, move |_, _, _| {
            ready_backend.append_runtime_event(&RuntimeEvent::ExecutionReady);
        });
        let tokens_backend = Rc::clone(backend);
        telemetry
            .attach_raw_event3::<crate::source::SourceVersion, Option<std::rc::Rc<str>>, Vec<crate::parser::lexer::Token>, _>(
                &["fz", "lexer", "tokens_built"],
                move |name, span_id, parent_span_id, code, source_name, tokens| {
                    tokens_backend.handle_raw_event(
                        name,
                        span_id,
                        parent_span_id,
                        crate::metadata! {
                            code: crate::telemetry::opaque(code),
                            source_name: crate::telemetry::opaque(source_name),
                            tokens: crate::telemetry::opaque(tokens),
                        },
                    );
                },
            );
        Self::install_raw_span2_0::<crate::source::SourceVersion, Option<std::rc::Rc<str>>>(
            telemetry,
            backend,
            &["fz", "lexer", "pass"],
            "code",
            "source_name",
        );
        Self::install_raw_span1_0::<crate::compiler2::NativeProgram>(
            telemetry,
            backend,
            &["fz", "compiler2", "native_backend", "compile"],
            "program",
        );
        Self::install_raw_span1_0::<crate::ir_codegen::AotArtifact>(
            telemetry,
            backend,
            &["fz", "compiler2", "aot", "write_object"],
            "artifact",
        );
        let archive_start = Rc::clone(backend);
        let archive_stop = Rc::clone(backend);
        let archive_exception = Rc::clone(backend);
        telemetry.attach_raw_span0_1::<crate::aot_link::RuntimeArchiveSource, _, _, _>(
            &["fz", "compiler2", "aot", "resolve_runtime_archive"],
            move |name, span_id, parent_span_id| {
                archive_start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    Metadata::new(),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns, source| {
                archive_stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    crate::metadata! { source: crate::telemetry::opaque(source) },
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                archive_exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
        );
        Self::install_raw_span1_0::<crate::ir_codegen::AotArtifact>(
            telemetry,
            backend,
            &["fz", "compiler2", "aot", "link"],
            "artifact",
        );
        Self::install_raw_span1_0::<crate::fz_ir::Module>(telemetry, backend, &["fz", "codegen", "compile"], "module");
        Self::install_raw_span1_0::<crate::fz_ir::Module>(telemetry, backend, &["fz", "codegen", "declare"], "module");
        Self::install_raw_span1_0::<crate::fz_ir::Module>(
            telemetry,
            backend,
            &["fz", "codegen", "emit_runtime"],
            "module",
        );
        Self::install_raw_span1_0::<crate::fz_ir::Module>(telemetry, backend, &["fz", "codegen", "finalize"], "module");
        Self::install_raw_span2_0::<crate::fz_ir::Module, crate::fz_ir::FnId>(
            telemetry,
            backend,
            &["fz", "codegen", "lower_function"],
            "module",
            "function",
        );
        Self::install_raw_span1_1::<crate::fz_ir::FnId, crate::compiler2::native_codegen::Defined>(
            telemetry,
            backend,
            &["fz", "codegen", "define_function"],
            "function",
            "defined",
        );
    }

    fn install_raw_span1_0<S: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        prefix: &[&'static str],
        start_name: &'static str,
    ) {
        let start = Rc::clone(backend);
        let stop = Rc::clone(backend);
        let exception = Rc::clone(backend);
        telemetry.attach_raw_span1_0::<S, _, _, _>(
            prefix,
            move |name, span_id, parent_span_id, value| {
                start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    Metadata::from_pairs([(start_name, crate::telemetry::opaque(value))]),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
        );
    }

    fn install_raw_span2_0<A: Any, B: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        prefix: &[&'static str],
        a_name: &'static str,
        b_name: &'static str,
    ) {
        let start = Rc::clone(backend);
        let stop = Rc::clone(backend);
        let exception = Rc::clone(backend);
        telemetry.attach_raw_span2_0::<A, B, _, _, _>(
            prefix,
            move |name, span_id, parent_span_id, a, b| {
                start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    Metadata::from_pairs([
                        (a_name, crate::telemetry::opaque(a)),
                        (b_name, crate::telemetry::opaque(b)),
                    ]),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
        );
    }

    fn install_raw_span1_1<S: Any, P: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        prefix: &[&'static str],
        start_name: &'static str,
        stop_name: &'static str,
    ) {
        let start = Rc::clone(backend);
        let stop = Rc::clone(backend);
        let exception = Rc::clone(backend);
        telemetry.attach_raw_span1_1::<S, P, _, _, _>(
            prefix,
            move |name, span_id, parent_span_id, value| {
                start.handle_raw_span(
                    name,
                    EventKind::SpanStart,
                    span_id,
                    parent_span_id,
                    None,
                    Metadata::from_pairs([(start_name, crate::telemetry::opaque(value))]),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns, value| {
                stop.handle_raw_span(
                    name,
                    EventKind::SpanStop,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::from_pairs([(stop_name, crate::telemetry::opaque(value))]),
                )
            },
            move |name, span_id, parent_span_id, elapsed_ns| {
                exception.handle_raw_span(
                    name,
                    EventKind::SpanException,
                    span_id,
                    parent_span_id,
                    Some(elapsed_ns),
                    Metadata::new(),
                )
            },
        );
    }

    fn install_world_key<K: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        prefix: &[&'static str],
        key_name: &'static str,
    ) {
        let backend = Rc::clone(backend);
        telemetry.attach_raw_event2::<crate::compiler2::World, K, _>(
            prefix,
            move |name, span_id, parent_span_id, world, key| {
                backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    Metadata::from_pairs([
                        ("world", crate::telemetry::opaque(world)),
                        (key_name, crate::telemetry::opaque(key)),
                    ]),
                );
            },
        );
    }

    /// A `(World, ActivationKey, value)` event: the activation is the subject
    /// and the value is what the event reports about it.
    fn install_world_activation_value<V: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        name: &[&'static str],
        value_name: &'static str,
    ) {
        let backend = Rc::clone(backend);
        telemetry.attach_raw_event3::<crate::compiler2::World, crate::compiler2::ActivationKey, V, _>(
            name,
            move |name, span_id, parent_span_id, world, activation, value| {
                backend.handle_raw_event(
                    name,
                    span_id,
                    parent_span_id,
                    Metadata::from_pairs([
                        ("world", crate::telemetry::opaque(world)),
                        ("activation", crate::telemetry::opaque(activation)),
                        (value_name, crate::telemetry::opaque(value)),
                    ]),
                );
            },
        );
    }

    fn install_raw_value<K: Any>(
        telemetry: &ConfiguredTelemetry,
        backend: &Rc<Self>,
        prefix: &[&'static str],
        key_name: &'static str,
    ) {
        let backend = Rc::clone(backend);
        telemetry.attach_raw_event1::<K, _>(prefix, move |name, span_id, parent_span_id, value| {
            backend.handle_raw_event(
                name,
                span_id,
                parent_span_id,
                Metadata::from_pairs([(key_name, crate::telemetry::opaque(value))]),
            );
        });
    }

    #[cfg(test)]
    pub fn new_writer(w: impl Write + 'static) -> Self {
        Self {
            writer: RefCell::new(Box::new(w)),
            buffer: RefCell::new(Vec::with_capacity(DEFAULT_FLUSH_THRESHOLD)),
            clock: Clock::system(),
            public_compiler2_trace: false,
            buffered: false,
            flush_threshold: DEFAULT_FLUSH_THRESHOLD,
            canon: RefCell::new(CanonStream::default()),
        }
    }

    /// A writer whose `time_ns` is read from `clock`.
    #[cfg(test)]
    pub fn new_writer_with_clock(w: impl Write + 'static, clock: Clock) -> Self {
        let mut backend = Self::new_writer(w);
        backend.clock = clock;
        backend
    }

    #[cfg(test)]
    pub fn new_public_writer(w: impl Write + 'static) -> Self {
        let mut backend = Self::new_writer(w);
        backend.public_compiler2_trace = true;
        backend.buffered = true;
        backend
    }

    /// A public-projection writer whose auto-flush threshold is `threshold`
    /// bytes instead of the production 64KB -- lets a test that reasons
    /// about the buffered/Drop-flush boundary itself (not about production
    /// content) pick a threshold no natural compile's byte volume can
    /// coincidentally straddle, rather than depending on incidental total
    /// output size lining up (or not) with a fixed 64KB boundary.
    #[cfg(test)]
    pub fn new_public_writer_with_threshold(w: impl Write + 'static, threshold: usize) -> Self {
        let mut backend = Self::new_public_writer(w);
        backend.flush_threshold = threshold;
        backend
    }
}

impl Handler for JsonlBackend {
    fn handle(&self, ev: &Event<'_, '_, '_>) {
        if self.public_compiler2_trace && !is_public_compiler2_trace_event(ev) {
            return;
        }
        let time_ns = self.clock.now_ns();
        let mut line = String::with_capacity(128);
        if !self.public_compiler2_trace {
            write_event(&mut line, ev, time_ns);
            line.push('\n');
            self.append(line.as_bytes());
            return;
        }
        let named = render_naming_ids(|| {
            write_event(&mut line, ev, time_ns);
            line.push('\n');
        });
        self.append_self_describing(ev, named, &line, time_ns);
    }
}

impl JsonlBackend {
    /// Writes one already-rendered line, preceded by definitions for the raw
    /// ids it names, so the stream never references an id it has not defined.
    /// See `CanonStream`.
    fn append_self_describing(&self, ev: &Event<'_, '_, '_>, named: NamedIds, line: &str, time_ns: u64) {
        let world = ev
            .metadata
            .get("world")
            .and_then(Value::downcast_ref::<crate::compiler2::World>);
        let Some(world) = world else {
            self.append_without_world(named, line);
            return;
        };
        let mut canon = self.canon.borrow_mut();
        if named.is_empty() && canon.parked_lines.is_empty() {
            self.append(line.as_bytes());
            return;
        }
        let mut out = String::new();
        canon.define(world, &named, time_ns, &mut out);
        let mut bytes = out.into_bytes();
        bytes.append(&mut canon.parked_lines);
        bytes.extend_from_slice(line.as_bytes());
        self.append(&bytes);
    }

    /// Writes a line that carries no world, parking it behind any line still
    /// waiting on an id definition so the stream keeps its order.
    fn append_without_world(&self, named: NamedIds, line: &str) {
        let mut canon = self.canon.borrow_mut();
        if canon.must_park(&named) {
            canon.park(named, line);
        } else {
            self.append(line.as_bytes());
        }
    }

    /// Writes one runtime event as a line through `fz_runtime`'s writer. A
    /// runtime event names no ids and carries no world.
    fn append_runtime_event(&self, event: &RuntimeEvent<'_>) {
        let time_ns = self.clock.now_ns();
        let mut line = String::with_capacity(128);
        write_runtime_line(&mut line, time_ns, 0, 0, event);
        line.push('\n');
        if self.public_compiler2_trace {
            self.append_without_world(NamedIds::new(), &line);
        } else {
            self.append(line.as_bytes());
        }
    }

    fn append(&self, bytes: &[u8]) {
        let mut buffer = self.buffer.borrow_mut();
        buffer.extend_from_slice(bytes);
        if !self.buffered || buffer.len() >= self.flush_threshold {
            let mut writer = self.writer.borrow_mut();
            write_buffer(&mut **writer, &mut buffer);
        }
    }

    #[cfg(test)]
    pub fn flush(&self) {
        let mut buffer = self.buffer.borrow_mut();
        {
            let mut writer = self.writer.borrow_mut();
            write_buffer(&mut **writer, &mut buffer);
        }
        let _ = self.writer.borrow_mut().flush();
    }
}

impl Drop for JsonlBackend {
    fn drop(&mut self) {
        // Tail lines parked for a `&World` that never arrived: the stream ends
        // here, so writing them is the only way not to lose them.
        let parked = std::mem::take(&mut self.canon.get_mut().parked_lines);
        let buffer = self.buffer.get_mut();
        buffer.extend_from_slice(&parked);
        write_buffer(self.writer.get_mut(), buffer);
        let _ = self.writer.get_mut().flush();
    }
}

fn write_buffer(writer: &mut dyn Write, buffer: &mut Vec<u8>) {
    while !buffer.is_empty() {
        match writer.write(buffer) {
            Ok(0) | Err(_) => break,
            Ok(written) => {
                buffer.drain(..written);
            }
        }
    }
}

fn is_public_compiler2_trace_event(ev: &Event<'_, '_, '_>) -> bool {
    if !ev.name.starts_with(&["fz", "compiler2"]) {
        return true;
    }
    matches!(
        ev.name,
        ["fz", "compiler2", "pull", "session", ..]
            | ["fz", "compiler2", "pull", "phase", ..]
            | ["fz", "compiler2", "pull", "product", "settled"]
            | ["fz", "compiler2", "pull", "product", "cache_hit"]
            | ["fz", "compiler2", "pull", "product", "displaced"]
            | ["fz", "compiler2", "pull", "product", "requested"]
            | ["fz", "compiler2", "pull", "product", "evaluated"]
            | ["fz", "compiler2", "pull", "product", "validation"]
            | ["fz", "compiler2", "pull", "drive", "finished"]
            | ["fz", "compiler2", "pull", "product", "copublished"]
            | ["fz", "compiler2", "pull", "recursive_group", "published"]
            | ["fz", "compiler2", "backend_request", ..]
            | ["fz", "compiler2", "pull", "recursive_group", "searched"]
            | ["fz", "compiler2", "work", "started"]
            // The semantic fixpoint's own ascent. `return_type.defined` is the
            // join point every recursive activation climbs through, so it says
            // how many rounds a return took. `activation_analysis.defined`
            // is the round itself -- the analysis that produced that evidence --
            // and `callsite.defined` is the edge that carries a callee's return
            // back to its caller, which is what wakes the next round. Each
            // already has a semantic projection below; without them the stream
            // shows the cost of the climb but not the claim that drove it.
            | ["fz", "compiler2", "return_type", "defined"]
            | ["fz", "compiler2", "activation_analysis", "defined"]
            | ["fz", "compiler2", "callsite", "defined"]
            // The stack solver's decisions: the families it finds, each seed it
            // solves (or refuses, or waits on), each route it re-solves, and
            // the rows each receiver splits its inputs into.
            | ["fz", "compiler2", "stack_family", "defined"]
            | ["fz", "compiler2", "stack_seed", "solved"]
            | ["fz", "compiler2", "stack_routes", "solved"]
            | ["fz", "compiler2", "stack_receiver", "split"]
            // A stack root the solver dropped, with the first label that did
            // not materialize.
            | ["fz", "compiler2", "stack_root", "dropped"]
            // The equations a data solve hands the kernel to solve together.
            | ["fz", "compiler2", "stack_data", "solving"]
            // Lowering's routing decision: which executables a call can
            // reach, in the order its plan tests them.
            | ["fz", "compiler2", "callsite", "routed"]
            | ["fz", "compiler2", "drive"]
            | ["fz", "compiler2", "drive", "stalled"]
            | ["fz", "compiler2", "drive", "timed_out"]
            | ["fz", "compiler2", "drive", "failed_unsettled"]
            | ["fz", "compiler2", "job"]
            | ["fz", "compiler2", "refusal", "held" | "withdrawn"]
            | ["fz", "compiler2", "job", "retired"]
            | ["fz", "compiler2", "job", "reparked"]
            | ["fz", "compiler2", "work_graph", "applied"]
            | ["fz", "compiler2", "activation_inputs", "withdrawal_refused"]
            | ["fz", "compiler2", "type", "clash_folded"]
            // A column the evidence fold declined, as it was decided: the
            // column that stood, the one offered, and the kernel's reason.
            | ["fz", "compiler2", "type", "clash_declined"]
            | ["fz", "compiler2", "work_graph", "quiesced"]
            | ["fz", "compiler2", "work_graph", "dependencies_moved"]
            | ["fz", "compiler2", "native_program", "list_retention"]
            | ["fz", "compiler2", "native_backend", ..]
            | ["fz", "compiler2", "aot", ..]
            // Born in the sink (`CanonStream`), never emitted by the compiler.
            // Listed so "public" has exactly one definition.
            | ["fz", "compiler2", "canon", ..]
    )
}

fn write_event(out: &mut String, ev: &Event<'_, '_, '_>, time_ns: u64) {
    out.push('{');
    // name
    out.push_str("\"name\":");
    write_name(out, ev.name);
    // time_ns — monotonic offset from backend construction
    out.push_str(",\"time_ns\":");
    push_u64(out, time_ns);
    // kind
    out.push_str(",\"kind\":");
    write_str_lit(out, kind_str(ev.kind));
    // span_id
    out.push_str(",\"span_id\":");
    push_u64(out, ev.span_id);
    // parent_span_id
    out.push_str(",\"parent_span_id\":");
    push_u64(out, ev.parent_span_id);
    // elapsed_ns — present only for span events
    match ev.kind {
        EventKind::SpanStop | EventKind::SpanException => {
            out.push_str(",\"elapsed_ns\":");
            // elapsed_ns is not on Event directly; measurements carry it
            // if the bus filled it in, otherwise omit by emitting null
            match ev.measurements.get("elapsed_ns") {
                Some(Value::U64(n)) => push_u64(out, *n),
                _ => out.push_str("null"),
            }
        }
        _ => {}
    }
    // measurements
    out.push_str(",\"measurements\":");
    write_kv(out, ev.measurements.iter());
    // metadata
    out.push_str(",\"metadata\":");
    write_kv(out, ev.metadata.iter());
    write_compiler2_semantic(out, ev);
    out.push('}');
}

fn write_compiler2_semantic(out: &mut String, ev: &Event<'_, '_, '_>) {
    if ev.name == ["fz", "compiler2", "type", "clash_declined"] {
        write_clash_declined(out, ev);
        return;
    }
    if ev.name == ["fz", "compiler2", "stack_root", "dropped"] {
        write_stack_root_dropped(out, ev);
        return;
    }
    if ev.name == ["fz", "compiler2", "stack_data", "solving"] {
        write_stack_data_solving(out, ev);
        return;
    }
    let Some(world) = ev
        .metadata
        .get("world")
        .and_then(Value::downcast_ref::<crate::compiler2::World>)
    else {
        return;
    };
    if ev.name == ["fz", "compiler2", "callsite", "routed"] {
        if let (Some(executable), Some(destinations)) = (
            ev.metadata
                .get("executable")
                .and_then(Value::downcast_ref::<crate::compiler2::ExecutableKey>),
            ev.metadata
                .get("destinations")
                .and_then(Value::downcast_ref::<crate::compiler2::callsite_dispatch::CallDestinations>),
        ) {
            write_callsite_routed(out, world, executable, destinations);
        }
        return;
    }
    if ev.name == ["fz", "compiler2", "callsite", "defined"] {
        if let Some(callsite) = ev
            .metadata
            .get("callsite")
            .and_then(|value| value.downcast_ref::<crate::compiler2::CallSiteKey>())
            && let Some(resolution) = world.callsite_resolution(callsite)
        {
            out.push_str(",\"semantic\":");
            write_callsite_resolution(out, world, resolution);
        }
        return;
    }
    if ev.name == ["fz", "compiler2", "activation_inputs", "defined"] {
        let Some(completion) = ev
            .metadata
            .get("completion")
            .and_then(Value::downcast_ref::<crate::compiler2::JobCompletion>)
        else {
            return;
        };
        let mut activations = completion.activation_input_changed.iter().collect::<Vec<_>>();
        activations.sort_by(|left, right| left.semantic_cmp(right, world.types()));
        out.push_str(",\"semantic\":{\"activations\":[");
        for (index, activation) in activations.into_iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str("{\"activation\":");
            write_activation_key(out, activation);
            if let Some(alternatives) = world.activation_input_alternatives(activation) {
                out.push_str(",\"rows\":[");
                for (row_index, row) in alternatives.rows().iter().enumerate() {
                    if row_index > 0 {
                        out.push(',');
                    }
                    write_types(out, world, row.columns());
                }
                out.push(']');
            }
            out.push('}');
        }
        out.push_str("]}");
        return;
    }
    if ev.name == ["fz", "compiler2", "work_graph", "applied"] {
        let Some(completion) = ev
            .metadata
            .get("completion")
            .and_then(Value::downcast_ref::<crate::compiler2::JobCompletion>)
        else {
            return;
        };
        let distinct_reads = world
            .work_graph
            .reads(&completion.job)
            .collect::<crate::fast_hash::HashSet<_>>();
        let mut reads = distinct_reads.into_iter().collect::<Vec<_>>();
        reads.sort_by(|left, right| left.semantic_cmp(right, world.types()));
        out.push_str(",\"semantic\":{\"reads\":[");
        for (index, entry) in reads.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            write_dependency_use_identity(out, entry);
        }
        out.push_str("]}");
        return;
    }
    if ev.name.starts_with(&["fz", "compiler2", "stack_family"]) {
        write_stack_family(out, world, ev);
        return;
    }
    let Some(activation) = ev
        .metadata
        .get("activation")
        .and_then(Value::downcast_ref::<crate::compiler2::ActivationKey>)
    else {
        return;
    };
    match ev.name {
        ["fz", "compiler2", "return_type", "defined"] => {
            // `ascents` is the ladder's own round counter, not a fact
            // revision: it counts strict ascents of this activation's return
            // evidence since its last rebase, so it says how close the climb
            // has come to `RETURN_ASCENT_BOUND`.
            out.push_str(",\"semantic\":{\"return\":");
            write_optional_type(out, world, world.activation_return_evidence(activation));
            out.push_str(",\"ascents\":");
            push_u64(out, world.activation_return_ascents(activation) as u64);
            out.push('}');
        }
        ["fz", "compiler2", "stack_seed", "solved"] => write_stack_seed(out, world, activation, ev),
        ["fz", "compiler2", "stack_routes", "solved"] => write_stack_routes(out, world, ev),
        ["fz", "compiler2", "stack_receiver", "split"] => {
            if let Some(split) = ev
                .metadata
                .get("split")
                .and_then(Value::downcast_ref::<crate::compiler2::ReceiverSplit>)
            {
                out.push_str(",\"semantic\":{\"rows\":[");
                for (index, row) in split.rows.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    write_types(out, world, row);
                }
                out.push(']');
                write_kept_rows(out, world, split);
                out.push('}');
            }
        }
        ["fz", "compiler2", "activation_analysis", "defined"] => {
            if let Some(analysis) = world.activation_analysis(activation) {
                out.push_str(",\"semantic\":{\"reachable_clauses\":");
                push_u64(out, analysis.entry_reachability.clauses().len() as u64);
                out.push_str(",\"fail_reachable\":");
                out.push_str(if analysis.fail_reachable() { "true" } else { "false" });
                out.push_str(",\"reachable_entries\":");
                push_u64(out, analysis.reachable_entries.len() as u64);
                out.push_str(",\"trimmed_tests\":");
                push_u64(out, analysis.trimmed.trimmed_tests as u64);
                out.push_str(",\"removed_fails\":");
                push_u64(out, analysis.trimmed.removed_fails as u64);
                out.push_str(",\"callsites\":");
                push_u64(out, analysis.callsites.len() as u64);
                out.push_str(",\"values\":");
                push_u64(out, analysis.value_types.len() as u64);
                out.push('}');
            }
        }
        _ => {}
    }
}

/// A stack family: each member and the argument that carries its stack.
fn write_stack_family(out: &mut String, world: &crate::compiler2::World, ev: &Event<'_, '_, '_>) {
    let Some(cycle) = ev
        .metadata
        .get("function")
        .and_then(Value::downcast_ref::<crate::compiler2::FunctionId>)
        .and_then(|function| world.stack_relations().family(*function))
    else {
        return;
    };
    out.push_str(",\"semantic\":{\"carriers\":[");
    for (index, (function, argument)) in cycle.carriers().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str("{\"argument\":");
        push_u64(out, argument as u64);
        write_function_id(out, function);
        out.push('}');
    }
    out.push_str("]}");
}

/// A solved seed: its rows, and whether the solver refused it or still awaits
/// facts it read before they existed.
fn write_stack_seed(
    out: &mut String,
    world: &crate::compiler2::World,
    entry: &crate::compiler2::ActivationKey,
    ev: &Event<'_, '_, '_>,
) {
    let Some(seed) = ev
        .metadata
        .get("seed")
        .and_then(Value::downcast_ref::<Vec<crate::compiler2::Ty>>)
    else {
        return;
    };
    let Some(solution) = world.stack_relations().solution(entry.function, seed) else {
        return;
    };
    out.push_str(",\"semantic\":{\"seed\":");
    write_types(out, world, seed);
    write_stack_refusal(out, solution.refusal());
    out.push_str(",\"awaiting\":[");
    for (index, wait) in solution.pending(world).enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str("{\"kind\":");
        write_str_lit(out, fact_kind(wait.fact()));
        write_fact_identity(out, wait.fact());
        out.push('}');
    }
    out.push_str("]}");
}

/// A re-solved route: how many direct calls it follows, and the stacks it
/// hands each receiver.
fn write_stack_routes(out: &mut String, world: &crate::compiler2::World, ev: &Event<'_, '_, '_>) {
    let Some(reach) = ev
        .metadata
        .get("reach")
        .and_then(Value::downcast_ref::<crate::compiler2::Reachable>)
    else {
        return;
    };
    out.push_str(",\"semantic\":{\"links\":");
    push_u64(out, reach.links().len() as u64);
    out.push_str(",\"receivers\":[");
    for (index, (receiver, rows)) in reach.rows().iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str("{\"kind\":\"Activation\"");
        write_activation_key(out, receiver);
        out.push_str(",\"stacks\":[");
        for (row_index, row) in rows.iter().enumerate() {
            if row_index > 0 {
                out.push(',');
            }
            write_str_lit(out, &world.types().display(&row.stack));
        }
        out.push_str("]}");
    }
    out.push(']');
    write_stack_refusal(out, reach.refusal());
    out.push('}');
}

/// Why the stack solver declined, `null` when it did not. An operand it could
/// not label adds where that operand sits and the value the solver saw there.
fn write_stack_refusal(out: &mut String, refusal: Option<&crate::compiler2::StackProofFailure>) {
    use crate::compiler2::{OperandPlace, StackProofFailure};
    out.push_str(",\"refusal\":");
    let Some(failure) = refusal else {
        out.push_str("null");
        return;
    };
    let StackProofFailure::UnsupportedFiniteOperand { place, value } = failure else {
        write_str_lit(out, &format!("{failure:?}"));
        return;
    };
    write_str_lit(out, "UnsupportedFiniteOperand");
    out.push_str(",\"operand\":{\"place\":");
    match place {
        OperandPlace::SeedArgument(slot) => {
            write_str_lit(out, "seed_argument");
            out.push_str(",\"argument\":");
            push_u64(out, slot.0 as u64);
        }
        OperandPlace::SeedCell(depth) => {
            write_str_lit(out, "seed_cell");
            out.push_str(",\"depth\":");
            push_u64(out, *depth as u64);
        }
        OperandPlace::Call { function, entry, path } => {
            write_str_lit(out, "call");
            write_function_id(out, *function);
            write_id_field(out, "entry", entry.as_u32());
            out.push_str(",\"path\":[");
            for (index, step) in path.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                push_u64(out, *step as u64);
            }
            out.push(']');
        }
    }
    out.push_str(",\"value\":");
    write_str_lit(out, &format!("{value:?}"));
    out.push('}');
}

/// Each input row the split kept as it is, against each route product it was
/// compared with: why the product's stack, and each partition, cannot absorb
/// the actual stack with its compilation evidence (`null` when it can), and
/// the first other column the product's operand domains do not dominate.
fn write_kept_rows(out: &mut String, world: &crate::compiler2::World, split: &crate::compiler2::ReceiverSplit) {
    let types = world.types();
    let relation = |out: &mut String, actual: &crate::compiler2::Ty, route: &crate::compiler2::Ty| match types
        .dominance_refusal(actual, route)
    {
        None => out.push_str("null"),
        Some(refusal) => write_str_lit(out, refusal.name()),
    };
    out.push_str(",\"kept\":[");
    let kept = split
        .inputs
        .iter()
        .enumerate()
        .filter(|(_, row)| split.rows.contains(row));
    for (at, (input, row)) in kept.enumerate() {
        if at > 0 {
            out.push(',');
        }
        out.push_str("{\"input\":");
        push_u64(out, input as u64);
        out.push_str(",\"against\":[");
        for (index, (slot, product)) in split.products.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            let actual = &row[slot.0];
            out.push_str("{\"stack\":");
            relation(out, actual, &product.stack);
            out.push_str(",\"partitions\":[");
            for (index, partition) in product.partitions.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                relation(out, actual, partition);
            }
            out.push_str("],\"blocking_column\":");
            match crate::compiler2::product_row(types, row, *slot, product, product.stack) {
                Ok(_) => out.push_str("null"),
                Err(column) => push_u64(out, column as u64),
            }
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push(']');
}

/// The live equation count, and how many live nodes are of each kind.
fn write_stack_data_solving(out: &mut String, ev: &Event<'_, '_, '_>) {
    use crate::compiler2::{Node, NodeId};
    use std::collections::{BTreeMap, BTreeSet};
    let (Some(live), Some(nodes)) = (
        ev.metadata
            .get("live")
            .and_then(Value::downcast_ref::<BTreeSet<NodeId>>),
        ev.metadata.get("nodes").and_then(Value::downcast_ref::<Vec<Node>>),
    ) else {
        return;
    };
    let mut kinds = BTreeMap::<&str, u64>::new();
    for node in live {
        *kinds.entry(nodes[node.index()].shape()).or_default() += 1;
    }
    out.push_str(",\"semantic\":{\"equations\":");
    push_u64(out, live.len() as u64);
    out.push_str(",\"kinds\":{");
    for (at, (kind, count)) in kinds.into_iter().enumerate() {
        if at > 0 {
            out.push(',');
        }
        write_str_lit(out, kind);
        out.push(':');
        push_u64(out, count);
    }
    out.push_str("}}");
}

/// A dropped stack root's blocking label: its kind, and the constructor site
/// or callable arity where the label has one.
/// A dropped stack root: why its materialization declined, and the label the
/// decline names.
fn write_stack_root_dropped(out: &mut String, ev: &Event<'_, '_, '_>) {
    use crate::compiler2::{DataError, SiteKind, StackLabel};
    let (Some(decline), Some(labels)) = (
        ev.metadata.get("decline").and_then(Value::downcast_ref::<DataError>),
        ev.metadata
            .get("labels")
            .and_then(Value::downcast_ref::<Vec<StackLabel>>),
    ) else {
        return;
    };
    let (reason, leaf) = match *decline {
        DataError::MissingLabel(_) => ("missing_label", None),
        DataError::MissingSite(_) => ("missing_site", None),
        DataError::ConflictingSite(_) => ("conflicting_site", None),
        DataError::Unsupported(_) => ("unsupported", None),
        DataError::UnexpectedLeaf { leaf, .. } => ("unexpected_leaf", Some(leaf)),
    };
    out.push_str(",\"semantic\":{\"reason\":");
    write_str_lit(out, reason);
    if let Some(leaf) = leaf {
        out.push_str(",\"leaf\":");
        write_str_lit(out, leaf);
    }
    out.push_str(",\"label\":");
    let label = &labels[decline.label().0];
    match label {
        StackLabel::Ground(value) => {
            write_str_lit(out, "ground");
            out.push_str(",\"value\":");
            write_str_lit(out, &format!("{value:?}"));
        }
        StackLabel::Empty => write_str_lit(out, "empty"),
        StackLabel::Kind(_) => write_str_lit(out, "kind"),
        StackLabel::Callable(arity) => {
            write_str_lit(out, "callable");
            out.push_str(",\"arity\":");
            push_u64(out, *arity as u64);
        }
        StackLabel::EmptyMap => write_str_lit(out, "empty_map"),
        StackLabel::Site(site) => {
            write_str_lit(out, "site");
            out.push_str(",\"site\":");
            match site {
                SiteKind::Primitive(operation) => write_str_lit(out, &format!("{operation:?}")),
                other => write_str_lit(out, &format!("{other:?}")),
            }
        }
    }
    out.push('}');
}

/// A declined evidence fold: where it was declined (`standing`, `joint` or
/// `bounded_offer`), the types it weighed as the kernel displays them, and why.
fn write_clash_declined(out: &mut String, ev: &Event<'_, '_, '_>) {
    let (Some(types), Some(fold)) = (
        ev.metadata
            .get("types")
            .and_then(Value::downcast_ref::<fz_types::Types>),
        ev.metadata
            .get("fold")
            .and_then(Value::downcast_ref::<crate::compiler2::DeclinedClashFold>),
    ) else {
        return;
    };
    let ty = |out: &mut String, key: &str, ty: &crate::compiler2::Ty| {
        out.push_str(",\"");
        out.push_str(key);
        out.push_str("\":");
        write_str_lit(out, &types.display(ty));
    };
    let slot = |out: &mut String, key: &str, slot: usize| {
        out.push_str(",\"");
        out.push_str(key);
        out.push_str("\":");
        push_u64(out, slot as u64);
    };
    out.push_str(",\"semantic\":{\"site\":");
    match fold {
        crate::compiler2::DeclinedClashFold::Standing {
            column,
            joined,
            offered,
            reason,
        } => {
            write_str_lit(out, "standing");
            slot(out, "column", *column);
            ty(out, "joined", joined);
            ty(out, "offered", offered);
            out.push_str(",\"reason\":");
            write_str_lit(out, reason.name());
        }
        crate::compiler2::DeclinedClashFold::Joint(decline) => {
            use crate::compiler2::JointDecline;
            write_str_lit(out, "joint");
            out.push_str(",\"reason\":");
            match decline {
                JointDecline::Bounded => write_str_lit(out, "bounded"),
                JointDecline::OneAlternative => write_str_lit(out, "one_alternative"),
                JointDecline::ContextDiffers { slot: column } => {
                    write_str_lit(out, "context_differs");
                    slot(out, "column", *column);
                }
                JointDecline::Kernel {
                    slot: column,
                    joined,
                    step,
                    reason,
                } => {
                    write_str_lit(out, reason.name());
                    slot(out, "column", *column);
                    ty(out, "joined", joined);
                    ty(out, "offered", step);
                }
                JointDecline::NotDominated { slot: column, folded } => {
                    write_str_lit(out, "not_dominated");
                    slot(out, "column", *column);
                    ty(out, "folded", folded);
                }
            }
        }
        crate::compiler2::DeclinedClashFold::BoundedOffer => write_str_lit(out, "bounded_offer"),
    }
    out.push('}');
}

fn write_types(out: &mut String, world: &crate::compiler2::World, types: &[crate::compiler2::Ty]) {
    out.push('[');
    for (index, ty) in types.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_str_lit(out, &world.types().display(ty));
    }
    out.push(']');
}

fn write_optional_type(out: &mut String, world: &crate::compiler2::World, ty: Option<crate::compiler2::Ty>) {
    match ty {
        Some(ty) => write_str_lit(out, &world.types().display(&ty)),
        None => out.push_str("null"),
    }
}

/// A reached callsite's published answer. The unresolved state renders as
/// itself -- it is a value, not a gap in the stream (fz-kdt.69.2).
fn write_callsite_resolution(
    out: &mut String,
    world: &crate::compiler2::World,
    resolution: &crate::compiler2::CallSiteResolution<crate::compiler2::CallSiteSummary>,
) {
    match resolution.resolved() {
        None => out.push_str("{\"unresolved\":true}"),
        Some(summary) => write_callsite_summary(out, world, summary),
    }
}

fn write_callsite_summary(
    out: &mut String,
    world: &crate::compiler2::World,
    summary: &crate::compiler2::CallSiteSummary,
) {
    out.push_str("{\"return\":");
    write_optional_type(out, world, summary.return_ty);
    out.push_str(",\"targets\":");
    write_call_targets(out, world, &summary.targets);
    out.push('}');
}

fn write_call_targets(
    out: &mut String,
    world: &crate::compiler2::World,
    targets: &[crate::compiler2::CallTargetSummary],
) {
    out.push('[');
    for (index, target) in targets.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str("{\"callee\":");
        let (kind, name, arity) = match &target.callee {
            crate::compiler2::SelectedCallee::Function(function) => {
                let function_ref = world.function_ref(*function);
                ("function", function_ref.display_name(), function_ref.arity)
            }
            crate::compiler2::SelectedCallee::ProviderBoundary(function) => {
                let function_ref = world.function_ref(*function);
                ("provider_boundary", function_ref.display_name(), function_ref.arity)
            }
            crate::compiler2::SelectedCallee::Undefined(undefined) => {
                ("undefined", undefined.function.clone(), undefined.arity)
            }
        };
        out.push('{');
        write_str_lit(out, "kind");
        out.push(':');
        write_str_lit(out, kind);
        out.push(',');
        write_str_lit(out, "name");
        out.push(':');
        write_str_lit(out, &name);
        out.push(',');
        write_str_lit(out, "arity");
        out.push(':');
        push_u64(out, arity as u64);
        out.push('}');
        out.push_str(",\"narrowed\":");
        out.push_str(if target.narrowed { "true" } else { "false" });
        out.push_str(",\"inputs\":");
        write_types(out, world, &target.surface_inputs);
        out.push_str(",\"return\":");
        write_optional_type(out, world, target.return_ty);
        out.push('}');
    }
    out.push(']');
}

/// Where lowering sends one callsite's calls: its destinations in the order
/// the plan tests them, and how many questions the plan asks to choose.
fn write_callsite_routed(
    out: &mut String,
    world: &crate::compiler2::World,
    executable: &crate::compiler2::ExecutableKey,
    destinations: &crate::compiler2::callsite_dispatch::CallDestinations,
) {
    use crate::compiler2::callsite_dispatch::CallRoute;
    out.push_str(",\"semantic\":{\"callsite\":");
    push_u64(out, u64::from(destinations.callsite.as_u32()));
    write_executable_key(out, executable);
    out.push_str(",\"route\":");
    match &destinations.route {
        CallRoute::None => out.push_str("\"none\",\"destinations\":[]"),
        CallRoute::Direct(target) => {
            out.push_str("\"direct\",\"destinations\":");
            write_call_targets(out, world, std::slice::from_ref(target));
        }
        CallRoute::Dispatch(dispatch) => {
            out.push_str("\"dispatch\",\"tests\":");
            push_u64(out, dispatch.plan.graph.test_count() as u64);
            out.push_str(",\"destinations\":");
            write_call_targets(out, world, &dispatch.targets);
        }
    }
    out.push('}');
}

fn write_name(out: &mut String, name: &[&'static str]) {
    out.push('[');
    for (i, seg) in name.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_str_lit(out, seg);
    }
    out.push(']');
}

fn write_kv<'a, 'v: 'a>(out: &mut String, iter: impl Iterator<Item = &'a (&'static str, Value<'v>)>) {
    out.push('{');
    let mut first = true;
    for (k, v) in iter {
        if !first {
            out.push(',');
        }
        first = false;
        write_str_lit(out, k);
        out.push(':');
        write_value(out, v);
    }
    out.push('}');
}

fn write_value(out: &mut String, v: &Value) {
    match v {
        Value::I64(n) => {
            // manual i64 → decimal, no alloc
            push_i64(out, *n);
        }
        Value::U64(n) => push_u64(out, *n),
        Value::F64(f) => {
            // finite floats only; NaN/Inf → null (not valid JSON numbers)
            if f.is_finite() {
                use std::fmt::Write as _;
                let _ = write!(out, "{}", f);
            } else {
                out.push_str("null");
            }
        }
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Str(s) => write_str_lit(out, s),
        Value::StrSeq(values) => {
            out.push('[');
            for (idx, value) in values.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_str_lit(out, value);
            }
            out.push(']');
        }
        Value::Bytes(b) => {
            // Emit length tag rather than raw bytes — keeps lines ASCII-clean
            // and avoids a base64 dep. Callers that need binary round-trips
            // should use a different channel.
            out.push('"');
            out.push('<');
            push_u64(out, b.len() as u64);
            out.push_str(" bytes>");
            out.push('"');
        }
        Value::BorrowedBytes(bytes) => write_str_lit(out, std::str::from_utf8(bytes).unwrap_or("<non-utf8 bytes>")),
        Value::Opaque(opaque) => write_opaque(out, *opaque),
    }
}

fn write_opaque(out: &mut String, opaque: super::value::OpaqueRef<'_>) {
    out.push('{');
    write_str_lit(out, "opaque_type");
    out.push(':');
    write_str_lit(out, opaque.type_name());
    if let Some(job) = opaque.downcast_ref::<crate::compiler2::Job>() {
        out.push(',');
        write_str_lit(out, "kind");
        out.push(':');
        write_str_lit(out, job_kind(job));
        write_job_identity(out, job);
    } else if let Some(outcome) =
        opaque.downcast_ref::<fz_engine::DriveOutcome<crate::compiler2::Job, crate::compiler2::DependencyKey>>()
    {
        out.push(',');
        write_str_lit(out, "status");
        out.push(':');
        match outcome {
            fz_engine::DriveOutcome::Resolved => write_str_lit(out, "resolved"),
            fz_engine::DriveOutcome::Unresolved { waits } => {
                write_str_lit(out, "unresolved");
                out.push(',');
                write_str_lit(out, "wait_count");
                out.push(':');
                push_u64(out, waits.len() as u64);
            }
            fz_engine::DriveOutcome::Fatal { job } => {
                write_str_lit(out, "fatal");
                out.push(',');
                write_str_lit(out, "job_kind");
                out.push(':');
                write_str_lit(out, job_kind(job));
                write_job_identity(out, job);
            }
            fz_engine::DriveOutcome::DependencyFailed { dependency } => {
                write_str_lit(out, "dependency_failed");
                out.push_str(",\"dependency\":{\"kind\":");
                write_dependency_identity(out, dependency);
                out.push('}');
            }
            fz_engine::DriveOutcome::TimedOut { jobs_ran, pending_jobs } => {
                write_str_lit(out, "timed_out");
                out.push(',');
                write_str_lit(out, "jobs_ran");
                out.push(':');
                push_u64(out, *jobs_ran);
                out.push(',');
                write_str_lit(out, "pending_jobs");
                out.push(':');
                push_u64(out, *pending_jobs as u64);
            }
        }
    } else if let Some(diagnostic) = opaque.downcast_ref::<crate::diag::Diagnostic>() {
        out.push(',');
        write_str_lit(out, "severity");
        out.push(':');
        write_str_lit(
            out,
            match diagnostic.severity {
                crate::diag::diagnostic::Severity::Error => "error",
                crate::diag::diagnostic::Severity::Warning => "warning",
            },
        );
        out.push(',');
        write_str_lit(out, "code");
        out.push(':');
        write_str_lit(out, diagnostic.code.0);
        out.push(',');
        write_str_lit(out, "message");
        out.push(':');
        write_str_lit(out, &diagnostic.message);
    } else if let Some(effects) = opaque.downcast_ref::<crate::compiler2::JobEffects>() {
        out.push(',');
        write_str_lit(out, "reads");
        out.push(':');
        push_u64(out, effects.reads.len() as u64);
        out.push(',');
        write_str_lit(out, "waits");
        out.push(':');
        push_u64(out, effects.waits.len() as u64);
        out.push(',');
        write_str_lit(out, "outputs");
        out.push(':');
        push_u64(out, effects.outputs.len() as u64);
        out.push(',');
        write_str_lit(out, "changed");
        out.push(':');
        push_u64(out, effects.changed.len() as u64);
    } else if let Some(request) = opaque.downcast_ref::<crate::compiler2::BackendRequestEvent>() {
        use crate::compiler2::BackendRequestEvent;
        out.push_str(",\"status\":");
        match request {
            BackendRequestEvent::Started => write_str_lit(out, "started"),
            BackendRequestEvent::Succeeded {
                executables,
                construction_wrappers,
            } => {
                write_str_lit(out, "success");
                out.push_str(",\"executables\":");
                push_u64(out, *executables as u64);
                out.push_str(",\"construction_wrappers\":");
                push_u64(out, *construction_wrappers as u64);
            }
            BackendRequestEvent::Failed => write_str_lit(out, "failure"),
        }
    } else if let Some(program) = opaque.downcast_ref::<crate::compiler2::BackendProgram>() {
        let (construction_count, physical_capture_count) = list_retention_counts(program);
        out.push(',');
        write_str_lit(out, "executables");
        out.push(':');
        push_u64(out, program.executables().len() as u64);
        out.push(',');
        write_str_lit(out, "construction_wrappers");
        out.push(':');
        push_u64(out, program.construction_wrappers().len() as u64);
        out.push(',');
        write_str_lit(out, "construction_count");
        out.push(':');
        push_u64(out, construction_count);
        out.push(',');
        write_str_lit(out, "physical_capture_count");
        out.push(':');
        push_u64(out, physical_capture_count);
    } else if let Some(session) = opaque.downcast_ref::<crate::compiler2::PullSession>() {
        let ledger = session.work_ledger();
        out.push(',');
        write_str_lit(out, "producer_pokes");
        out.push(':');
        push_u64(out, session.producer_pokes());
        out.push(',');
        write_str_lit(out, "work_starts");
        out.push(':');
        write_reason_counts(out, &ledger.ran);
        out.push(',');
        write_str_lit(out, "park_causes");
        out.push(':');
        write_park_counts(out, &ledger.parked);
        out.push(',');
        write_str_lit(out, "requests");
        out.push_str(":{");
        for (position, (name, tally)) in [
            ("started", &ledger.started),
            ("already_pending", &ledger.already_pending),
            ("reparked", &ledger.reparked),
            ("retracted", &ledger.retracted),
        ]
        .into_iter()
        .enumerate()
        {
            if position > 0 {
                out.push(',');
            }
            write_str_lit(out, name);
            out.push(':');
            write_reason_counts(out, tally);
        }
        out.push('}');
    } else if let Some(defined) = opaque.downcast_ref::<crate::compiler2::native_codegen::Defined>() {
        note_codegen_projection();
        out.push(',');
        write_str_lit(out, "code_bytes");
        out.push(':');
        push_u64(out, defined.code_bytes as u64);
        out.push(',');
        write_str_lit(out, "machine_code");
        out.push(':');
        write_str_lit(
            out,
            match defined.machine_code {
                crate::compiler2::native_codegen::MachineCode::Compiled => "compiled",
                crate::compiler2::native_codegen::MachineCode::Reused => "reused",
            },
        );
    } else if let Some(code) = opaque.downcast_ref::<crate::source::SourceVersion>() {
        out.push(',');
        write_str_lit(out, "source_version");
        out.push(':');
        push_u64(out, code.as_u32() as u64);
    } else if let Some(source_name) = opaque.downcast_ref::<Option<std::rc::Rc<str>>>() {
        if let Some(source_name) = source_name {
            out.push(',');
            write_str_lit(out, "source_name");
            out.push(':');
            write_str_lit(out, source_name);
        }
    } else if let Some(tokens) = opaque.downcast_ref::<Vec<crate::parser::lexer::Token>>() {
        out.push(',');
        write_str_lit(out, "count");
        out.push(':');
        push_u64(out, tokens.len() as u64);
    } else if let Some(step) =
        opaque.downcast_ref::<fz_engine::AppliedStep<crate::compiler2::Job, crate::compiler2::DependencyKey>>()
    {
        write_applied_step_body(out, step);
        out.push_str(",\"publishers_checked\":");
        push_u64(out, step.publishers_checked as u64);
    } else if let Some(key) = opaque.downcast_ref::<crate::compiler2::ActivationKey>() {
        write_activation_key(out, key);
    } else if let Some(key) = opaque.downcast_ref::<crate::compiler2::CallSiteKey>() {
        write_callsite_key_identity(out, key);
    } else if let Some(position) = opaque.downcast_ref::<crate::compiler2::transport::TransportPosition>() {
        write_transport_position(out, position);
    } else if let Some(function) = opaque.downcast_ref::<crate::compiler2::FunctionRef>() {
        out.push(',');
        write_str_lit(out, "module_id");
        out.push(':');
        push_u64(out, function.module.as_u32() as u64);
        out.push(',');
        write_str_lit(out, "name");
        out.push(':');
        write_str_lit(out, &function.display_name());
        out.push(',');
        write_str_lit(out, "arity");
        out.push(':');
        push_u64(out, function.arity as u64);
    } else if let Some(key) = opaque.downcast_ref::<crate::compiler2::ProductKey>() {
        out.push(',');
        write_str_lit(out, "kind");
        out.push(':');
        write_str_lit(out, key.kind());
        write_product_key_identity(out, key);
    } else if let Some(settlement) = opaque.downcast_ref::<crate::compiler2::pull::ProductSettlement>() {
        out.push(',');
        write_str_lit(out, "generation");
        out.push(':');
        push_u64(out, settlement.generation);
        out.push(',');
        write_str_lit(out, "changed");
        out.push(':');
        out.push_str(if settlement.changed { "true" } else { "false" });
        out.push(',');
        write_str_lit(out, "group");
        out.push(':');
        match settlement.group {
            Some(group) => push_u64(out, group),
            None => out.push_str("null"),
        }
    } else if let Some(work) = opaque.downcast_ref::<crate::compiler2::pull::ProductValidation>() {
        for (name, value) in [
            ("vertex_visits", work.vertex_visits),
            ("edge_scans", work.edge_scans),
            ("witness_visits", work.witness_visits),
            ("witness_updates", work.witness_updates),
            ("cursor_rewinds", work.cursor_rewinds),
            ("mutation_admissions", work.mutation_admissions),
            ("mutation_pops", work.mutation_pops),
            ("mutation_edges", work.mutation_edges),
            ("reparent_candidates", work.reparent_candidates),
            ("reparent_proof_nodes", work.reparent_proof_nodes),
            ("ordering_comparisons", work.ordering_comparisons),
        ] {
            out.push(',');
            write_str_lit(out, name);
            out.push(':');
            push_u64(out, value);
        }
    } else if let Some(search) = opaque.downcast_ref::<crate::compiler2::pull::RecursiveGroupSearch>() {
        for (name, value) in [
            ("candidate_inventory", search.candidate_inventory),
            ("vertex_visits", search.vertex_visits),
            ("edge_scans", search.edge_scans),
            ("group_members", search.group_members),
        ] {
            out.push(',');
            write_str_lit(out, name);
            out.push(':');
            push_u64(out, value);
        }
        out.push(',');
        write_str_lit(out, "cycle_closed");
        out.push(':');
        out.push_str(if search.cycle_closed { "true" } else { "false" });
    } else if let Some(crate::compiler2::pull::ProductValue::CallableConstruction(owner)) =
        opaque.downcast_ref::<crate::compiler2::pull::ProductValue>()
    {
        write_transport_layout_fields(out, owner.layout);
        out.push_str(",\"construction\":");
        out.push_str(if owner.construction.is_some() { "true" } else { "false" });
        out.push_str(",\"callable_facts\":");
        push_u64(out, owner.callable_facts.len() as u64);
        out.push_str(",\"boundary_facts\":");
        push_u64(out, owner.boundary_facts.len() as u64);
    } else if let Some(crate::compiler2::pull::ProductValue::RootBackendProduct(answer)) =
        opaque.downcast_ref::<crate::compiler2::pull::ProductValue>()
    {
        out.push(',');
        write_str_lit(out, "executables");
        out.push(':');
        push_u64(out, answer.executables().len() as u64);
        out.push(',');
        write_str_lit(out, "construction_wrappers");
        out.push(':');
        push_u64(out, answer.construction_wrappers().len() as u64);
    } else if let Some(outcome) = opaque.downcast_ref::<crate::compiler2::pull::PullOutcome>() {
        out.push(',');
        write_str_lit(out, "status");
        out.push(':');
        match outcome {
            crate::compiler2::pull::PullOutcome::Produced(_) => {
                write_str_lit(out, "produced");
                out.push(',');
                write_str_lit(out, "wait_count");
                out.push(':');
                push_u64(out, 0);
            }
            crate::compiler2::pull::PullOutcome::Waiting(waits) => {
                write_str_lit(out, "waiting");
                out.push(',');
                write_str_lit(out, "wait_count");
                out.push(':');
                push_u64(out, waits.len() as u64);
                out.push(',');
                write_str_lit(out, "wait_kinds");
                out.push(':');
                out.push('[');
                let mut kinds = waits
                    .iter()
                    .map(|wait| match wait {
                        crate::compiler2::pull::PullWait::Product(key) => key.kind(),
                        crate::compiler2::pull::PullWait::Fact(fact) => fact_kind(fact.fact()),
                    })
                    .collect::<Vec<_>>();
                kinds.sort_unstable();
                for (index, kind) in kinds.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    write_str_lit(out, kind);
                }
                out.push(']');
                out.push(',');
                write_str_lit(out, "waits");
                out.push(':');
                out.push('[');
                for (index, wait) in waits.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    match wait {
                        crate::compiler2::pull::PullWait::Product(key) => {
                            out.push_str("{\"product\":{\"kind\":");
                            write_str_lit(out, key.kind());
                            write_product_key_identity(out, key);
                            out.push_str("}}");
                        }
                        crate::compiler2::pull::PullWait::Fact(fact) => {
                            out.push_str("{\"fact\":");
                            write_fact_use_identity(out, fact);
                            out.push('}');
                        }
                    }
                }
                out.push(']');
            }
            crate::compiler2::pull::PullOutcome::Failed => {
                write_str_lit(out, "failed");
                out.push_str(",\"wait_count\":0");
            }
        }
    } else if let Some(timeout) = opaque.downcast_ref::<Option<std::time::Duration>>() {
        out.push(',');
        write_str_lit(out, "timeout_ms");
        out.push(':');
        push_u64(
            out,
            timeout.map_or(0, |duration| duration.as_millis().min(u64::MAX as u128) as u64),
        );
    } else if let Some(exit) = opaque.downcast_ref::<crate::compiler2::FailedUnsettled>() {
        out.push(',');
        write_str_lit(out, "failure");
        out.push(':');
        write_str_lit(out, exit.failure);
    } else if let Some(source) = opaque.downcast_ref::<crate::aot_link::RuntimeArchiveSource>() {
        out.push(',');
        write_str_lit(out, "source");
        out.push(':');
        write_str_lit(
            out,
            match source {
                crate::aot_link::RuntimeArchiveSource::EnvOverride => "override",
                crate::aot_link::RuntimeArchiveSource::Embedded => "embedded",
                crate::aot_link::RuntimeArchiveSource::IsolatedCoverageBuild => "isolated_coverage_build",
            },
        );
    } else if let Some(cause) = opaque.downcast_ref::<crate::compiler2::JobStartCause>() {
        out.push(',');
        write_str_lit(out, "reason");
        out.push(':');
        write_str_lit(out, cause.reason().name());
        if let Some(fact_use) = cause.woken_by() {
            out.push_str(",\"woken_by\":");
            write_dependency_use_identity(out, fact_use);
        }
    } else if let Some(completion) = opaque.downcast_ref::<crate::compiler2::JobCompletion>() {
        out.push(',');
        write_str_lit(out, "kind");
        out.push(':');
        write_str_lit(out, job_kind(&completion.job));
        write_job_identity(out, &completion.job);
        if matches!(completion.job, crate::compiler2::Job::DeriveRuntimeDemand(_)) {
            out.push_str(",\"runtime_demand_evaluations\":");
            push_u64(out, completion.runtime_demand_evaluations);
        }
        out.push(',');
        write_str_lit(out, "rebased");
        out.push(':');
        out.push_str(if completion.rebased { "true" } else { "false" });
        out.push_str(",\"activation_input_refolds\":");
        push_u64(out, completion.activation_input_refolds);
        if completion.recursive_returns_reset > 0 {
            out.push_str(",\"recursive_returns_reset\":");
            push_u64(out, completion.recursive_returns_reset as u64);
        }
        out.push_str(",\"derivations\":");
        push_u64(out, completion.derivations);
        out.push_str(",\"reads_handed\":");
        push_u64(out, completion.reads_handed);
        out.push_str(",\"retired\":");
        out.push_str(if completion.retired { "true" } else { "false" });
        write_applied_step_body(out, &completion.step);
    } else if let Some(world) = opaque.downcast_ref::<crate::compiler2::World>() {
        let (codes, roots) = world.telemetry_counts();
        out.push(',');
        write_str_lit(out, "codes");
        out.push(':');
        push_u64(out, codes as u64);
        out.push(',');
        write_str_lit(out, "roots");
        out.push(':');
        push_u64(out, roots as u64);
    } else if let Some(ty) = opaque.downcast_ref::<crate::compiler2::Ty>() {
        out.push(',');
        write_str_lit(out, "interned");
        out.push(':');
        write_str_lit(out, &format!("{ty:?}"));
    } else if let Some(types) = opaque.downcast_ref::<Vec<crate::compiler2::Ty>>() {
        out.push(',');
        write_str_lit(out, "values");
        out.push(':');
        write_str_lit(out, &format!("{types:?}"));
    } else if let Some(ty) = opaque.downcast_ref::<Option<crate::compiler2::Ty>>() {
        out.push(',');
        write_str_lit(out, "value");
        out.push(':');
        write_str_lit(out, &format!("{ty:?}"));
    } else if let Some(analysis) = opaque.downcast_ref::<crate::compiler2::ActivationAnalysis>() {
        out.push(',');
        write_str_lit(out, "value");
        out.push(':');
        write_str_lit(out, &format!("{analysis:?}"));
    } else if let Some(summary) = opaque.downcast_ref::<crate::compiler2::CallSiteSummary>() {
        out.push(',');
        write_str_lit(out, "value");
        out.push(':');
        write_str_lit(out, &format!("{summary:?}"));
    } else if let Some(facts) = opaque.downcast_ref::<Vec<crate::compiler2::FactKey>>() {
        out.push(',');
        write_str_lit(out, "count");
        out.push(':');
        push_u64(out, facts.len() as u64);
        out.push(',');
        write_str_lit(out, "facts");
        out.push(':');
        out.push('[');
        for (index, fact) in facts.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str("{\"kind\":");
            write_str_lit(out, fact_kind(fact));
            write_fact_identity(out, fact);
            out.push('}');
        }
        out.push(']');
    }
    out.push('}');
}

pub(crate) fn list_retention_counts(program: &crate::compiler2::BackendProgram) -> (u64, u64) {
    let mut construction_count = 0;
    let mut physical_capture_count = 0;
    for executable in program.executables() {
        let crate::compiler2::BackendBody::Clauses { entries, .. } = &executable.body else {
            continue;
        };
        construction_count += entries
            .iter()
            .flat_map(|entry| &entry.steps)
            .filter(|step| matches!(step, crate::compiler2::BackendStep::List { retention: Some(_), .. }))
            .count() as u64;
        physical_capture_count += entries
            .iter()
            .map(|entry| entry.physical_captures.len() as u64)
            .sum::<u64>();
    }
    (construction_count, physical_capture_count)
}

fn write_activation_key(out: &mut String, key: &crate::compiler2::ActivationKey) {
    write_root_id(out, key.root);
    write_function_id(out, key.function);
    write_arrow(out, key.arrow);
    write_seat(out, key.seat);
}

/// The activation that entered the cycle an activation runs inside, and the
/// input slots the cycle supplies, as a nested identity: two activations that
/// differ only in their seat are two activations in the stream, as they are
/// in the engine.
fn write_seat(out: &mut String, seat: Option<crate::compiler2::CycleSeat>) {
    let Some(crate::compiler2::CycleSeat {
        entry: (function, arrow),
        supplied,
    }) = seat
    else {
        return;
    };
    note_named_function(function);
    note_named_type(arrow);
    out.push_str(",\"cycle_entry\":{\"function_id\":");
    push_u64(out, function.as_u32() as u64);
    out.push_str(",\"arrow\":");
    push_u64(out, arrow.as_u32() as u64);
    out.push_str(",\"supplied\":");
    push_u64(out, supplied.bits());
    out.push('}');
}

fn write_id_field(out: &mut String, key: &'static str, id: u32) {
    out.push(',');
    write_str_lit(out, key);
    out.push(':');
    push_u64(out, id as u64);
}

fn write_source_owner(out: &mut String, code: crate::compiler2::SourceOwner) {
    write_id_field(out, "source_owner", code.as_u32());
}

fn write_module_id(out: &mut String, module: crate::compiler2::ModuleId) {
    write_id_field(out, "module_id", module.as_u32());
}

fn write_function_id(out: &mut String, function: crate::compiler2::FunctionId) {
    note_named_function(function);
    write_id_field(out, "function_id", function.as_u32());
}

/// An activation's arrow, the one raw `Ty` the public stream carries. Its
/// canonical form is what makes the stream comparable across processes, so
/// every rendering funnels through here to be noted for definition.
fn write_arrow(out: &mut String, arrow: crate::compiler2::Ty) {
    note_named_type(arrow);
    write_id_field(out, "arrow", arrow.as_u32());
}

fn write_root_id(out: &mut String, root: crate::compiler2::RootId) {
    write_id_field(out, "root_id", root.as_u32());
}

/// A program-scoped product has no owning root: it names the shared answer
/// by `root_id: null` rather than omitting the field, so every `Product`
/// dependency identity carries the same keys regardless of scope.
fn write_product_scope(out: &mut String, scope: crate::compiler2::ProductScope) {
    match scope {
        crate::compiler2::ProductScope::Root(root) => write_root_id(out, root),
        crate::compiler2::ProductScope::Program => out.push_str(",\"root_id\":null"),
    }
}

fn write_type_name(out: &mut String, name: &crate::compiler2::TypeName) {
    write_module_id(out, name.module);
    out.push(',');
    write_str_lit(out, "name");
    out.push(':');
    write_str_lit(out, &name.name);
    out.push(',');
    write_str_lit(out, "arity");
    out.push(':');
    push_u64(out, name.arity as u64);
}

fn write_executable_need(out: &mut String, need: crate::compiler2::ExecutableNeed) {
    use crate::compiler2::ExecutableNeed;
    out.push(',');
    write_str_lit(out, "need");
    out.push(':');
    match need {
        ExecutableNeed::Value => write_str_lit(out, "value"),
        ExecutableNeed::TupleFields(n) => {
            write_str_lit(out, "tuple_fields");
            out.push(',');
            write_str_lit(out, "tuple_fields");
            out.push(':');
            push_u64(out, n as u64);
        }
        ExecutableNeed::Into(recipe) => {
            write_str_lit(out, "into");
            out.push(',');
            write_str_lit(out, "into");
            out.push(':');
            write_str_lit(out, &format!("{recipe:?}"));
        }
    }
}

fn write_executable_key(out: &mut String, key: &crate::compiler2::ExecutableKey) {
    write_activation_key(out, &key.activation);
    write_executable_need(out, key.need);
}

fn write_transport_layout_fields(out: &mut String, layout: crate::compiler2::transport::TransportLayout) {
    out.push_str(",\"structural_shape_id\":");
    push_u64(out, layout.structural.as_u32() as u64);
    out.push_str(",\"carrier\":");
    match layout.carrier {
        crate::compiler2::transport::TransportCarrier::Absent => write_str_lit(out, "absent"),
        crate::compiler2::transport::TransportCarrier::ValueRef(lane) => {
            write_str_lit(out, "value_ref");
            out.push_str(",\"carrier_lane_id\":");
            push_u64(out, lane.as_u32() as u64);
        }
    }
}

fn write_callable_construction_target_key(out: &mut String, key: &crate::compiler2::CallableConstructionTargetKey) {
    write_executable_key(out, &key.owner);
    write_id_field(out, "value", key.value.as_u32());
    out.push_str(",\"surface\":[");
    for (index, ty) in key.surface.inputs.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        note_named_type(*ty);
        push_u64(out, ty.as_u32() as u64);
    }
    out.push(']');
}

fn write_callsite_id(out: &mut String, callsite: crate::compiler2::CallSiteId) {
    write_id_field(out, "callsite", callsite.as_u32());
}

fn write_control_entry_id(out: &mut String, entry: crate::compiler2::ControlEntryId) {
    write_id_field(out, "entry", entry.as_u32());
}

fn write_semantic_index(out: &mut String, semantic_index: usize) {
    write_id_field(out, "semantic_index", semantic_index as u32);
}

fn write_callsite_key_identity(out: &mut String, key: &crate::compiler2::CallSiteKey) {
    write_callsite_id(out, key.callsite);
    write_activation_key(out, &key.activation);
}

/// `TransportPosition`'s variant kind — analogous to `job_kind`/`fact_kind`,
/// kept alongside `write_transport_position_body` since both are driven by
/// the same match.
fn transport_position_kind(position: &crate::compiler2::transport::TransportPosition) -> &'static str {
    use crate::compiler2::transport::TransportPosition;
    match position {
        TransportPosition::ExecutableInput { .. } => "ExecutableInput",
        TransportPosition::ExecutableReturn { .. } => "ExecutableReturn",
        TransportPosition::ResumePayload { .. } => "ResumePayload",
        TransportPosition::ReturnPayload { .. } => "ReturnPayload",
        TransportPosition::CallArg { .. } => "CallArg",
        TransportPosition::EntryCapture { .. } => "EntryCapture",
        TransportPosition::Value { .. } => "Value",
    }
}

fn write_activation_symbol(out: &mut String, symbol: &crate::compiler2::transport::ActivationSymbol) {
    write_function_id(out, symbol.function);
    write_arrow(out, symbol.arrow);
    write_seat(out, symbol.seat);
}

fn write_executable_symbol(out: &mut String, symbol: &crate::compiler2::transport::ExecutableSymbol) {
    write_activation_symbol(out, &symbol.activation);
    write_executable_need(out, symbol.need);
}

/// Appends the identity fields of `position` beyond its `kind` (which the
/// caller writes first, either flat or as the first field of a nested
/// object) — the owning executable's identity plus whatever
/// callsite/entry/semantic_index/capture_index/value_id the variant carries.
fn write_transport_position_body(out: &mut String, position: &crate::compiler2::transport::TransportPosition) {
    use crate::compiler2::transport::TransportPosition;
    write_executable_symbol(out, position.executable());
    match position {
        TransportPosition::ExecutableInput { semantic_index, .. } => {
            write_semantic_index(out, *semantic_index);
        }
        TransportPosition::ExecutableReturn { .. } => {}
        TransportPosition::ResumePayload { entry, .. } => {
            write_control_entry_id(out, *entry);
        }
        TransportPosition::ReturnPayload { callsite, .. } => {
            write_callsite_id(out, *callsite);
        }
        TransportPosition::CallArg {
            callsite,
            semantic_index,
            ..
        } => {
            write_callsite_id(out, *callsite);
            write_semantic_index(out, *semantic_index);
        }
        TransportPosition::EntryCapture {
            entry, capture_index, ..
        } => {
            write_control_entry_id(out, *entry);
            write_id_field(out, "capture_index", *capture_index as u32);
        }
        TransportPosition::Value { value, .. } => {
            write_id_field(out, "value_id", value.as_u32());
        }
    }
}

/// Flat rendering for an event whose sole payload is a `TransportPosition`
/// (the standalone `write_opaque` downcast arm): appends `"kind"` plus the
/// identity body directly under the enclosing object.
fn write_transport_position(out: &mut String, position: &crate::compiler2::transport::TransportPosition) {
    out.push(',');
    write_str_lit(out, "kind");
    out.push(':');
    write_str_lit(out, transport_position_kind(position));
    write_transport_position_body(out, position);
}

/// Nested rendering for a `TransportPosition` carried inside a `ProductKey`
/// (`CallableConstruction`), whose own `"kind"` field
/// already names the product — the position's identity goes under
/// `"position"` so the two `kind`s never collide.
fn write_transport_position_field(out: &mut String, position: &crate::compiler2::transport::TransportPosition) {
    out.push_str(",\"position\":{\"kind\":");
    write_str_lit(out, transport_position_kind(position));
    write_transport_position_body(out, position);
    out.push('}');
}

fn write_executable_reach_identity(out: &mut String, seed: &crate::compiler2::ReachSeed) {
    match seed {
        crate::compiler2::ReachSeed::Entry(root) => write_root_id(out, *root),
        crate::compiler2::ReachSeed::Callee(key) => write_executable_key(out, key),
    }
}

/// The identity payload for a `Job`, shared by the `Job` arm and the
/// `JobCompletion` arm (a completion carries the job it completed).
fn write_job_identity(out: &mut String, job: &crate::compiler2::Job) {
    use crate::compiler2::Job;
    match job {
        Job::IndexCode(code) | Job::ScopeCode(code) | Job::CheckDeclarations(code) => write_source_owner(out, *code),
        Job::DefineModule(module) | Job::DefineModuleInterface(module) => write_module_id(out, *module),
        Job::ExpandFunctionSource(function)
        | Job::DefineFunction(function)
        | Job::DeriveFunctionContract(function)
        | Job::LowerFunction(function)
        | Job::ReifyGuardDispatch(function)
        | Job::PlanEntryDispatch(function)
        | Job::DeriveStaticCallees(function)
        | Job::DeriveRecursive(function)
        | Job::DeriveStaticReach(function)
        | Job::DeriveInputDemand(function) => write_function_id(out, *function),
        Job::DeriveTypeDef(type_name) => write_type_name(out, type_name),
        Job::SeedRoot(root) => write_root_id(out, *root),
        Job::SeedActivation(key) | Job::AnalyzeActivation(key) => write_activation_key(out, key),
        Job::DeriveExecutableFacts(key)
        | Job::DeriveRuntimeDemand(key)
        | Job::DeriveTransportInterface(key)
        | Job::DeriveTransportBody(key) => write_executable_key(out, key),
        Job::DeriveExecutableReach(seed) => write_executable_reach_identity(out, seed),
        Job::DeriveCallableConstructionTarget(key) => write_callable_construction_target_key(out, key),
    }
}

/// The identity payload for a `FactKey`, shared by the `blocked` wait lists
/// (`AppliedStep`, `JobCompletion`) and any event that carries a `FactKey`
/// directly.
fn write_fact_identity(out: &mut String, fact: &crate::compiler2::FactKey) {
    use crate::compiler2::FactKey;
    match fact {
        FactKey::CodeIndexed(code) | FactKey::CodeScoped(code) | FactKey::DeclarationsChecked(code) => {
            write_source_owner(out, *code)
        }
        FactKey::ModuleIndexed(module)
        | FactKey::ModuleDefined(module)
        | FactKey::ModuleInterface(module)
        | FactKey::StructDefined(module)
        | FactKey::ProtocolDispatch(module)
        | FactKey::ProtocolImplProviders(module) => write_module_id(out, *module),
        FactKey::FunctionSource(function)
        | FactKey::ExpandedFunctionSource(function)
        | FactKey::FunctionDefined(function)
        | FactKey::FunctionContract(function)
        | FactKey::LoweredBody(function)
        | FactKey::GuardDispatch(function)
        | FactKey::EntryDispatch(function)
        | FactKey::StaticCallees(function)
        | FactKey::Recursive(function)
        | FactKey::StackFamily(function)
        | FactKey::StaticReach(function)
        | FactKey::InputDemand(function) => write_function_id(out, *function),
        FactKey::TypeDefined(type_name) => write_type_name(out, type_name),
        FactKey::NameableModules => {}
        FactKey::RootEntry(root) | FactKey::Raisable(root) => write_root_id(out, *root),
        FactKey::Activation(key)
        | FactKey::StackOrigins(key)
        | FactKey::ActivationInputs(key)
        | FactKey::ActivationAnalyzed(key)
        | FactKey::ReturnType(key) => write_activation_key(out, key),
        FactKey::CallSiteTargets(key) => write_callsite_key_identity(out, key),
        FactKey::CallableConstructionTarget(key) => write_callable_construction_target_key(out, key),
        FactKey::Executable(key)
        | FactKey::ExecutableFacts(key)
        | FactKey::RuntimeDemandInput(key)
        | FactKey::RuntimeDemand(key)
        | FactKey::TransportInterface(key)
        | FactKey::TransportBody(key)
        | FactKey::RuntimeDemandInputs(key) => write_executable_key(out, key),
        FactKey::ExecutableReach(seed) => write_executable_reach_identity(out, seed),
        FactKey::IncomingInputSlot(slot) => {
            write_executable_key(out, &slot.executable);
            write_semantic_index(out, slot.semantic_index);
        }
    }
}

fn write_dependency_identity(out: &mut String, dependency: &crate::compiler2::DependencyKey) {
    use crate::compiler2::DependencyKey;
    match dependency {
        DependencyKey::Fact(fact) => {
            write_str_lit(out, fact_kind(fact));
            write_fact_identity(out, fact);
        }
        DependencyKey::Product(address) => {
            write_str_lit(out, "Product");
            write_product_scope(out, address.scope);
            out.push_str(",\"product\":{\"kind\":");
            write_str_lit(out, address.key.kind());
            write_product_key_identity(out, &address.key);
            out.push('}');
        }
    }
}

fn write_blocked(out: &mut String, blocked: &[fz_engine::FactUse<crate::compiler2::DependencyKey>]) {
    out.push_str(",\"blocked\":[");
    for (index, wait) in blocked.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str("{\"kind\":");
        write_dependency_identity(out, wait.fact());
        out.push('}');
    }
    out.push(']');
}

/// The use-marker for a `FactUse`, shared by every renderer that needs to
/// distinguish which subscription a fact identity is standing in for.
fn fact_use_marker<F>(fact_use: &fz_engine::FactUse<F>) -> &'static str {
    use fz_engine::FactUse;
    match fact_use {
        FactUse::Current(_) => "current",
        FactUse::Concluded(_) => "concluded",
        FactUse::Settled(_) => "settled",
    }
}

/// The identity payload for a `FactUse<FactKey>`: the use marker plus the
/// underlying fact's own identity (`"kind"` + ids), as one self-contained
/// object. Shared by `wakes[].cause` and `semantic.reads[]` — both project a
/// fact subscription, not a bare fact.
fn write_fact_use_identity(out: &mut String, fact_use: &fz_engine::FactUse<crate::compiler2::FactKey>) {
    out.push_str("{\"use\":");
    write_str_lit(out, fact_use_marker(fact_use));
    out.push_str(",\"kind\":");
    write_str_lit(out, fact_kind(fact_use.fact()));
    write_fact_identity(out, fact_use.fact());
    out.push('}');
}

fn write_dependency_use_identity(out: &mut String, dependency: &fz_engine::FactUse<crate::compiler2::DependencyKey>) {
    out.push_str("{\"use\":");
    write_str_lit(out, fact_use_marker(dependency));
    out.push_str(",\"kind\":");
    write_dependency_identity(out, dependency.fact());
    out.push('}');
}

fn write_optional_u64(out: &mut String, value: Option<u64>) {
    match value {
        Some(n) => push_u64(out, n),
        None => out.push_str("null"),
    }
}

fn write_fact_change_identity(out: &mut String, change: &fz_engine::FactChange<crate::compiler2::DependencyKey>) {
    out.push_str("{\"kind\":");
    write_dependency_identity(out, &change.key);
    out.push_str(",\"old_revision\":");
    write_optional_u64(out, change.old_revision);
    out.push_str(",\"new_revision\":");
    write_optional_u64(out, change.new_revision);
    out.push_str(",\"old_settled\":");
    out.push_str(if change.old_settled { "true" } else { "false" });
    out.push_str(",\"new_settled\":");
    out.push_str(if change.new_settled { "true" } else { "false" });
    out.push('}');
}

/// A tally as one object: each work-start reason's spelling, in telemetry
/// order, mapped to its count.
fn write_reason_counts(out: &mut String, tally: &crate::compiler2::WorkStartTally) {
    out.push('{');
    for (position, reason) in crate::compiler2::WorkStartReason::TELEMETRY_ORDER
        .into_iter()
        .enumerate()
    {
        if position > 0 {
            out.push(',');
        }
        write_str_lit(out, reason.name());
        out.push(':');
        push_u64(out, tally[reason]);
    }
    out.push('}');
}

/// A park tally as one object: each park cause's spelling, in telemetry
/// order, mapped to its count.
fn write_park_counts(out: &mut String, tally: &fz_engine::ParkTally) {
    out.push('{');
    for (position, cause) in fz_engine::ParkCause::TELEMETRY_ORDER.into_iter().enumerate() {
        if position > 0 {
            out.push(',');
        }
        write_str_lit(out, cause.name());
        out.push(':');
        push_u64(out, tally[cause]);
    }
    out.push('}');
}

/// One dependency wake: the cause use, the woken job's identity,
/// its admission (new work start vs. already-pending), and the
/// ground-shift classification `complete` computed for the cause.
fn write_wake(out: &mut String, wake: &fz_engine::Wake<crate::compiler2::Job, crate::compiler2::DependencyKey>) {
    use fz_engine::Admission;

    out.push_str("{\"cause\":");
    write_dependency_use_identity(out, &wake.cause);
    out.push_str(",\"job\":{\"kind\":");
    write_str_lit(out, job_kind(&wake.job));
    write_job_identity(out, &wake.job);
    out.push('}');
    out.push_str(",\"admission\":");
    write_str_lit(
        out,
        match wake.admission {
            Admission::Started => "started",
            Admission::AlreadyPending => "already_pending",
        },
    );
    out.push_str(",\"shift\":");
    out.push_str(if wake.shift { "true" } else { "false" });
    out.push('}');
}

fn write_movement(out: &mut String, movement: &fz_engine::FactMovement<crate::compiler2::DependencyKey>) {
    out.push_str("{\"kind\":");
    write_dependency_identity(out, &movement.key);
    out.push_str(",\"revision\":");
    write_optional_u64(out, movement.state.revision);
    out.push_str(",\"settled\":");
    out.push_str(if movement.state.settled { "true" } else { "false" });
    out.push('}');
}

/// The shared applied-step body: `"changed"`, `"wakes"`, `"movements"`, and
/// `"blocked"`, appended directly onto an already-open JSON object. Used by
/// both the standalone `AppliedStep` opaque arm and the `JobCompletion` arm
/// (a completion's `step` carries the exact same shape) so the two never
/// drift apart.
fn write_applied_step_body(
    out: &mut String,
    step: &fz_engine::AppliedStep<crate::compiler2::Job, crate::compiler2::DependencyKey>,
) {
    out.push_str(",\"changed\":[");
    for (index, change) in step.changed.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_fact_change_identity(out, change);
    }
    out.push(']');

    out.push_str(",\"wakes\":[");
    for (index, wake) in step.wakes.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_wake(out, wake);
    }
    out.push(']');

    out.push_str(",\"movements\":[");
    for (index, movement) in step.movements.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_movement(out, movement);
    }
    out.push(']');

    write_blocked(out, &step.blocked);
}

/// The identity payload for a `ProductKey`, appended after its `"kind"`.
fn write_product_key_identity(out: &mut String, key: &crate::compiler2::ProductKey) {
    use crate::compiler2::ProductKey;
    match key {
        ProductKey::RootBackendProduct(root) | ProductKey::NativeProgram(root) => write_root_id(out, *root),
        ProductKey::BackendExecutable(executable)
        | ProductKey::AbiExecutable(executable)
        | ProductKey::MaterializedExecutable(executable)
        | ProductKey::ExecutableEffects(executable) => write_executable_key(out, executable),
        ProductKey::CallableConstruction(position) => {
            write_transport_position_field(out, position);
        }
        ProductKey::StructSchema(module) => {
            out.push_str(",\"module_id\":");
            push_u64(out, module.as_u32() as u64);
        }
    }
}

fn fact_kind(fact: &crate::compiler2::FactKey) -> &'static str {
    use crate::compiler2::FactKey;

    match fact {
        FactKey::CodeIndexed(_) => "CodeIndexed",
        FactKey::CodeScoped(_) => "CodeScoped",
        FactKey::DeclarationsChecked(_) => "DeclarationsChecked",
        FactKey::ModuleIndexed(_) => "ModuleIndexed",
        FactKey::ModuleDefined(_) => "ModuleDefined",
        FactKey::ModuleInterface(_) => "ModuleInterface",
        FactKey::FunctionSource(_) => "FunctionSource",
        FactKey::ExpandedFunctionSource(_) => "ExpandedFunctionSource",
        FactKey::TypeDefined(_) => "TypeDefined",
        FactKey::StructDefined(_) => "StructDefined",
        FactKey::ProtocolDispatch(_) => "ProtocolDispatch",
        FactKey::ProtocolImplProviders(_) => "ProtocolImplProviders",
        FactKey::NameableModules => "NameableModules",
        FactKey::Raisable(_) => "Raisable",
        FactKey::FunctionDefined(_) => "FunctionDefined",
        FactKey::FunctionContract(_) => "FunctionContract",
        FactKey::LoweredBody(_) => "LoweredBody",
        FactKey::GuardDispatch(_) => "GuardDispatch",
        FactKey::EntryDispatch(_) => "EntryDispatch",
        FactKey::StaticCallees(_) => "StaticCallees",
        FactKey::Recursive(_) => "Recursive",
        FactKey::StackFamily(_) => "StackFamily",
        FactKey::StaticReach(_) => "StaticReach",
        FactKey::ExecutableReach(..) => "ExecutableReach",
        FactKey::TransportInterface(_) => "TransportInterface",
        FactKey::TransportBody(_) => "TransportBody",
        FactKey::InputDemand(_) => "InputDemand",
        FactKey::RootEntry(_) => "RootEntry",
        FactKey::Activation(_) => "Activation",
        FactKey::ActivationInputs(_) => "ActivationInputs",
        FactKey::StackOrigins(_) => "StackOrigins",
        FactKey::ActivationAnalyzed(_) => "ActivationAnalyzed",
        FactKey::ReturnType(_) => "ReturnType",
        FactKey::CallSiteTargets(_) => "CallSiteTargets",
        FactKey::Executable(_) => "Executable",
        FactKey::ExecutableFacts(_) => "ExecutableFacts",
        FactKey::CallableConstructionTarget(_) => "CallableConstructionTarget",
        FactKey::RuntimeDemandInput(_) => "RuntimeDemandInput",
        FactKey::RuntimeDemand(_) => "RuntimeDemand",
        FactKey::RuntimeDemandInputs(_) => "RuntimeDemandInputs",
        FactKey::IncomingInputSlot(_) => "IncomingInputSlot",
    }
}

fn job_kind(job: &crate::compiler2::Job) -> &'static str {
    use crate::compiler2::Job;

    match job {
        Job::IndexCode(_) => "IndexCode",
        Job::ScopeCode(_) => "ScopeCode",
        Job::CheckDeclarations(_) => "CheckDeclarations",
        Job::DefineModule(_) => "DefineModule",
        Job::DefineModuleInterface(_) => "DefineModuleInterface",
        Job::ExpandFunctionSource(_) => "ExpandFunctionSource",
        Job::DefineFunction(_) => "DefineFunction",
        Job::DeriveTypeDef(_) => "DeriveTypeDef",
        Job::DeriveFunctionContract(_) => "DeriveFunctionContract",
        Job::LowerFunction(_) => "LowerFunction",
        Job::ReifyGuardDispatch(_) => "ReifyGuardDispatch",
        Job::PlanEntryDispatch(_) => "PlanEntryDispatch",
        Job::DeriveStaticCallees(_) => "DeriveStaticCallees",
        Job::DeriveRecursive(_) => "DeriveRecursive",
        Job::DeriveStaticReach(_) => "DeriveStaticReach",
        Job::DeriveExecutableReach(..) => "DeriveExecutableReach",
        Job::DeriveTransportInterface(_) => "DeriveTransportInterface",
        Job::DeriveTransportBody(_) => "DeriveTransportBody",
        Job::DeriveInputDemand(_) => "DeriveInputDemand",
        Job::SeedRoot(_) => "SeedRoot",
        Job::SeedActivation(_) => "SeedActivation",
        Job::AnalyzeActivation(_) => "AnalyzeActivation",
        Job::DeriveExecutableFacts(_) => "DeriveExecutableFacts",
        Job::DeriveCallableConstructionTarget(_) => "DeriveCallableConstructionTarget",
        Job::DeriveRuntimeDemand(_) => "DeriveRuntimeDemand",
    }
}

fn write_str_lit(out: &mut String, s: &str) {
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x00..=0x1f => {
                out.push_str("\\u00");
                let hi = b >> 4;
                let lo = b & 0xf;
                out.push(hex_digit(hi));
                out.push(hex_digit(lo));
            }
            _ => out.push(b as char),
        }
    }
    out.push('"');
}

fn kind_str(k: EventKind) -> &'static str {
    match k {
        EventKind::Event => "event",
        EventKind::SpanStart => "span_start",
        EventKind::SpanStop => "span_stop",
        EventKind::SpanException => "span_exception",
    }
}

fn push_u64(out: &mut String, mut n: u64) {
    if n == 0 {
        out.push('0');
        return;
    }
    let mut buf = [0u8; 20];
    let mut pos = 20;
    while n > 0 {
        pos -= 1;
        buf[pos] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    for &b in &buf[pos..] {
        out.push(b as char);
    }
}

fn push_i64(out: &mut String, n: i64) {
    if n < 0 {
        out.push('-');
        // For i64::MIN, -n overflows. Cast to u64 via wrapping.
        push_u64(out, (n as u64).wrapping_neg());
    } else {
        push_u64(out, n as u64);
    }
}

fn hex_digit(n: u8) -> char {
    match n {
        0..=9 => (b'0' + n) as char,
        _ => (b'a' + n - 10) as char,
    }
}

#[cfg(test)]
#[path = "jsonl_test.rs"]
mod jsonl_test;
