# Telemetry

Compile-time telemetry is the compiler's observability bus. Every output that is
not control flow — diagnostics, pass spans, counters, and internal markers —
flows through it as an event. Requested compiler output such as IR dumps uses
the synchronous `RequestedOutputSink`, not telemetry. Fatal errors stay on
`Result<T, FatalError>`. Telemetry is the side channel; the `Result` is the
answer.

The compiler depends on the object-safe `Telemetry` event surface and, where it
opens raw spans, the `RawSpanTelemetry` capability (`sink.rs`). Production paths
retain the concrete `T` from the front door through every emitter and call typed
raw methods with borrowed values. There is no production telemetry trait-object
boundary. Who is listening, and what handlers do with the borrowed values, is
none of the compiler's business.

This doc covers compile-time telemetry. The running scheduler's events — process
exit, `dbg` output, how tests observe a run — live in
[`runtime-telemetry`](runtime-telemetry.md).

## The Pieces

**`Telemetry` and `RawSpanTelemetry` traits** (`sink.rs`) — the sink surfaces.
Raw event and span methods receive references to values the compiler already
owns. Their generic type and arity identify the callback signature without
constructing an `Event`, `Metadata`, or `Value`. `RawSpanTelemetry` selects a
guard type for each supported start/stop arity, so a caller can invoke only the
stop operation declared by that span signature. `name` is a
`&[&'static str]` path like `&["fz", "lexer", "tokens_built"]` — broad to
specific.

**Silence by type** — `NullTelemetry` is a zero-sized implementation whose raw
methods are empty and whose associated raw-span guard is the zero-sized,
non-dropping `NullSpan`. Because front doors preserve its concrete type,
optimized compiler, lexer, interpreter, and runtime paths erase the calls and
the guard itself.
`ConfiguredTelemetry` activates a raw event only for an exact arity callback and
activates a raw span only for an exact start/stop type signature or a matching
payload-free lifecycle observer. An inactive span does not timestamp, allocate
an id, or touch stack state.

**`ConfiguredTelemetry`** (`bus.rs`) — the listening impl the driver
instantiates. It owns exact typed raw callback registries, a payload-free raw
lifecycle registry, the legacy handler registry, a span stack, and monotonic
ids. It is single-threaded by design. The CLI driver and each test root own
their own bus.

**Raw callbacks** — the normal subscriber surface. A callback receives the
static name, span ids, and exact borrowed authorities synchronously. It may
render, derive, or copy them; the emitter may not. Prefix-only lifecycle
callbacks receive no payload and are sufficient for stats and structural test
capture. Legacy `Handler::handle(&Event)` routing remains for legacy emitters
and does not enable raw events. Concrete handlers:

- `DiagRenderer` (`diag_render.rs`) — events under `[fz, diag]` carrying a
  raw `Diagnostic`; it hands that value to
  `diag::render::Renderer` for stderr/writer output. `fz2` gives it the
  compiler-owned `CodeMap` source index at front-door construction, so source
  text remains shared with compilation rather than being copied, formatted, or
  attached to each event. The renderer owns only its output/status state.
- `JsonlBackend` (`jsonl.rs`) — serializes every routed event to one JSON line.
- `StatsHandler` (`stats.rs`) — counts events by name.
- `Capture` (`capture.rs`) — the test handler; copies events into an owned
  buffer for assertions. Gated behind `#[cfg(test)]`.

**`PublicTrace`** (`public_trace.rs`, `#[cfg(test)]`) — parses the rendered
public JSONL text a `JsonlBackend::new_public_writer` produces, the same
allowlisted stream `fz2 --log-telemetry` writes in production. `compile`
drives a source string to completion behind a public-only writer inside an
inner scope, drops the `Compiler2` so the buffered backend flushes its tail,
then parses the shared buffer into ordered `PublicEvent`s and paired
`PublicSpan`s. It parses text rather than reusing `Capture` because `Capture`
attaches ahead of the allowlist and would expose pre-projection `Any`
payloads a production reader of the JSONL stream never sees.

**Legacy compatibility surface** — `Event`, `Measurements`, `Metadata`, and
`Value` remain for legacy emitters and tests. They do not define the production
compiler2 payload model and do not enable raw events or spans.

**`EventKind`** (`handler.rs`) — raw lifecycle observers receive `Event`,
`SpanStart`, `SpanStop`, or `SpanException` with ids and optional elapsed time,
but no typed payload. Stats uses this surface without activating payload
handlers.

## Dataflow

```text
compiler<T>              ConfiguredTelemetry                  handler
-----------              -------------------                  -------
raw_event2(name, &a, &b) ─ exact arity callback for A, B ────▶ project/copy
raw_span1_1(name, &a)    ─ exact A start/B stop signature ───▶ project/copy
                         └ matching lifecycle observer ──────▶ ids/kind/time
```

The emitter constructs no telemetry payload. The handler receives raw references
only for the duration of the synchronous callback and owns every transformation
or retained copy. The bus borrows its handler list immutably for the dispatch;
attaching or detaching from inside a callback is a programmer error.

## Spans

A span is a timed region whose child events know their parent. Typed raw span
methods return the concrete sink's associated guard without erasing `T` or
copying the static name. `ConfiguredTelemetry` returns the RAII `Span<'_, T,
...>` and starts it only when an exact typed handler or a matching lifecycle
observer exists. The active guard owns the id and timestamp; drop emits a
payload-free stop for zero-stop-payload signatures or an exception during
unwinding. Explicit `stop0` and `stop1` close successfully; `stop1` lends its
raw stop authority synchronously. `NullTelemetry` returns `NullSpan`, which has
no state and no drop glue.

While an active span is open, raw events receive its id and its parent id.
Lifecycle observers receive the same structure without registering interest in
the span payload.

```text
let span = tel.raw_span2_0(["fz", "compiler2", "job"], job, cause)
  exact handler → start(id=7, parent=0, &Job, &JobStartCause)
  ... raw child events carry span_id=7 ...
tel.raw_event2(["fz", "compiler2", "work_graph", "applied"], world, completion)
  exact handler → event(parent=7, &World, &JobCompletion)
span.stop0()
  exact handler → stop(id=7, elapsed_ns)
  lifecycle observer → stop(id=7, elapsed_ns)
```

## Policy Choices

**Fatal vs telemetry.** A failure that must stop compilation returns
`Err(FatalError)`. Everything observational — including diagnostics that get
rendered as user errors — is an event. So the trait has no fallible method: a
handler cannot change what the compiler computes.

**Emitters pass authorities, handlers present them.** Raw emitters pass existing
references and direct scalars only. They do not format, clone, collect, query
`World`, or build metadata for telemetry. A handler that wants owned or
presentational data performs that work during the callback and copies only what
it retains.

**Routing is prefix plus signature.** A typed raw callback runs only when the
name matches its prefix and the event arity or span start/stop types match
exactly. A lifecycle observer is payload-free and needs only a prefix.

**An unobserved raw event returns at once.** `ConfiguredTelemetry` keeps the
prefixes of its raw event and lifecycle registrations in one trie
(`interest.rs`), updated on attach and detach. `is_raw_event_enabled` and every
raw event dispatch ask it; a name no registered prefix covers is answered by
walking at most its own segments, so a raise costs the same with one listener
attached elsewhere as with twenty, and visits no listener entry. A raise that
is observed scans the registrations in attach order as before.

**Stats observes lifecycle without payloads.** `StatsHandler` counts raw events
by their `.`-joined name and raw spans as `.start`, `.stop`, and `.exception`.
Its lifecycle registration does not register interest in any typed payload.
`print_summary()` writes the sorted table to stderr after a run.

**Jsonl owns presentation.** `JsonlBackend` registers exact raw handlers and a
payload-free lifecycle observer, projects borrowed authorities during each
callback, and writes one JSON line. Emitters do not construct JSON fields.

**The bus is single-threaded.** No `Send`/`Sync`; the driver and each test hold
their own `ConfiguredTelemetry`. This is why handlers can share state through
plain `Rc<RefCell<…>>` while exact callbacks project or retain values.

## Compiler2 Conventions

Compiler2 uses telemetry as its only observability surface. `Compiler2<T>` owns
its lifetime-free semantic `World` and its `T: Telemetry` side by side. A drive
constructs a short-lived `ExecutionContext<'_, T>` that split-borrows
`&mut World` and `&T`; `World` never stores, accepts, or dispatches telemetry.
Every job/event
under `[fz, compiler2, ...]` flows through the compiler's one telemetry value.

**Emit points are cheap: raw borrowed authorities only.** An emit site places
existing references and direct scalars directly into a typed raw method. It
performs no formatting, processing, allocation, calculation, cloning, or World
lookup for telemetry. It passes O(1) immutable keys and the smallest borrowed
authority that already owns the decision, normally `&World`. The event does not
also extract a `FunctionRef`, source, body, dispatch plan, activation result, or
program from that authority. A handler that needs one copies or renders it
during the callback. The JSONL backend derives semantic activation inputs,
returns, and call summaries from `World` plus their keys. A return or call
without a value renders as `"return":null` beside the `return_kind` and
`return_why` of the stored `PathResult`, one whose value may not be all carries
its value beside `"return_kind":"value_so_far"` and the reason, and an unresolved callsite carries the
same fields beside `"unresolved":true`.

Signals must be nonredundant. An id belongs either as a direct scalar or as the
key used to query an authority, never both under alternate names. Raw emitters
pass existing authorities by reference, borrowed byte slices, and direct
scalars. They never construct a display string, collect a derived vector, query
`World`, or clone a value for telemetry. A handler copies borrowed data only
when it retains that data beyond the callback. The compiler2 source-inventory
test rejects known construction and legacy emitter APIs in production paths;
typed callback signatures and code review establish semantic authority. The
test intentionally does not attempt interprocedural provenance inference.

Two recurring patterns keep emit sites clone-free and erasable:

- **Define in `World`, then pass the authority.** A `World::define_*` core owns
  mutation and invariants without accepting telemetry. Its typed
  `ExecutionContext::define_*` wrapper calls that core, then emits only
  `&World` and the fact key when the store reports an actual change. Event
  presence is the change signal; no parallel `changed` scalar is emitted. The handler performs any
  post-mutation lookup. A `store.define(k, v.clone())`, World getter, or
  projection written so an emitter can report a detail is telemetry work on the
  wrong side of the boundary.
- **Spans borrow.** Raw span start and explicit stop methods accept existing
  authorities by reference. The guard stores no payload for later projection.
- **Front doors borrow labels until storage.** CLI helpers, `compile_pipeline`,
  and `parse_quoted_program` thread `source_name` as `&str` across the public
  entry seams. If both the lexer and parser need the same label at once, they
  share one `Rc<str>` internally; owned `String`s are created only where a
  semantic storage actually requires ownership.

The workspace ratchets this boundary through Cargo-owned clippy policy:
`redundant_clone`, `map_clone`, `iter_cloned_collect`, `implicit_clone`,
`useless_conversion`, and `unnecessary_to_owned` all warn in both workspace
crates, and the canonical `cargo clippy --workspace --all-targets -- -D warnings`
path promotes them to errors in the hook and CI.

**Slot revisions are the stable change signal.** Compiler2 state stores and fact
slots bump revisions only when their aggregate value changes. Handlers and
tests that care about "did this semantic thing actually change?" should key on
the reported revision or the published fact/output, not on the mere existence
of a repeated event. This matters most for joined facts like
`FactValue::Inputs(Vec<Ty>)`, callsite summaries, and product artifacts.
Revision **0** is a real, renderable value: it means a cumulative fact
(`ReturnType`, `ReturnForInputs`, `ActivationInputs`) is present at the bottom of its join, which a
`Current` reader cannot tell from absence, so `null -> 0` on the stream is a
publisher appearing and not a change (`.agents/docs/fact-engine.md`, *Absence is
bottom*). Reading a stream for content movement means comparing
`old_revision.unwrap_or(0)` against `new_revision.unwrap_or(0)`, not comparing
the two optionals.

**Local type ids are world-owned facts.** Compiler2 `Ty` values are interned
`u32` handles owned by `World.types`. They are valid only inside that one
compiler world. Telemetry therefore treats them like `FunctionId` or `ModuleId`:
cheap compiler-owned identity, never a printable semantic contract by itself.
If a handler wants a rendered type, it must derive that rendering on its side.

**Drive and job spans are the execution spine.** `ExecutionContext::drive()` opens one
`[fz, compiler2, drive]` span. Each popped job opens one
`[fz, compiler2, job]` span. The drive span has no start payload and closes once
at the return boundary with the raw `DriveOutcome<Job, DependencyKey>` that the caller
receives. Successful job spans start with the raw `Job` already popped from the
agenda and the `JobStartCause` that queued it, and close with elapsed time but
no payload. The raw `World` and
`JobCompletion` ride only the separate `[fz, compiler2, work_graph, applied]`
event, which observes every job completion. Returned job failures and panics close as payloadless
exceptions under the start/stop signature. JSONL
handlers derive timing and presentation fields only after matching these raw
signatures. There is no separate per-outcome drive stop schema, extra
`job_fatal` event, or redundant `fact_published` stream.

`DriveOutcome::DependencyFailed` identifies a failed direct product request.
Its JSON status is `dependency_failed` and its `dependency` field carries the
typed address. `Fatal` identifies an actual failed scheduler job.

The public JSONL projection (`jsonl.rs::write_opaque`) renders `Job`,
`DependencyKey`, `FactKey`, `ProductKey`, `CallSiteKey`, and `TransportPosition` as
within-run identity, not a bare variant name: each carries its raw payload
ids (`root_id`, `function_id`, `arrow`, `source_owner`, `module_id`, `callsite`,
`entry`, `semantic_index`, `need`, ...) alongside `kind`. `arrow` is the
interned `Ty`'s raw handle (`Ty::as_u32`), never `Types::display` — display
is measured non-injective and would conflate distinct activations that
happen to render the same. A raw handle is a within-run join key only; the
`fz.compiler2.canon.*` definition lines below are what make it mean something
to a reader in another process. This is what lets a reader of the public log
distinguish, for example, the many separate `AnalyzeActivation` evaluations
one real compile can produce, each a different `(root, function, arrow)`
triple where the projection used to render only `"kind":"AnalyzeActivation"`
for all of them alike. An activation that runs inside a call cycle it did not
enter also carries `cycle_entry`, a nested `{function_id, arrow, supplied}` naming the
activation that entered the cycle and, as a bit mask over input slots, the
slots the cycle supplies; activations that differ only there are
different activations in the log, as they are in the engine. `DeriveExecutableFacts(E)` and
`FactKey::ExecutableFacts(E)` likewise render the complete executable identity;
the value is owned by `World` and its lifecycle is visible through the normal
`work_graph.applied` projection. There is deliberately no
`pull.product` event whose kind is `executable_facts`.
`ExecutableKey` and `TransportPosition`'s
`ExecutableSymbol` render the same way nested inside a `ProductKey`
(`BackendExecutable`, `CallableConstruction`, ...): activation identity plus
`need` (`"value"` or `"tuple_fields"` with a count). The blocked-wait lists
on `AppliedStep` and `JobCompletion` render each waited-on `DependencyKey` as its
own identity object in the typed order established by the scheduler owner.
Rendering does not reorder identities.
`DependencyKey::Fact` uses the fact's flat `kind` and identity fields.
`DependencyKey::Product` uses `kind: "Product"`, its owning `root_id`, and a
nested `product` object containing the product's `kind` and typed identity.
This keeps the session owner distinct from the identity inside the product
key. Reads and wake causes additionally carry their `current` or `settled`
use marker.

`[fz, compiler2, activation_key, literal_widened]` fires from
`ExecutionContext::complete_job`, once per distinct (function, slot, before,
after), when minting an activation key drops a literal its evidence held:
`measurements.slot` is the input position, `metadata.function_id` the function,
and `metadata.before` / `metadata.after` the display forms of the slot's
evidence type and key type. It is not public: it states where the key widened,
for a reader asking why two callers share an activation. The widenings reach
the emitter by the same producer/drain split as the next event
(`World::take_literal_widenings`).

`[fz, compiler2, activation_inputs, budget_collapsed]` is public (fz-0xp,
allowlisted in `is_public_compiler2_trace_event`). It fires from
`ExecutionContext::complete_job` only when that completion widened at least one
correlated-input row set past `ACTIVATION_INPUT_ROW_BUDGET`, carrying
`measurements.collapses` — how many row sets the completion collapsed. A
collapse discards the correlation its publishers kept, so one wide activation
key stands where several narrow ones would have; since fz-kdt.106 nothing in
`fixtures2` produces one, which is what makes a single event worth reading.
The count reaches the emitter by the same producer/drain split
`flush_reported_warnings` and `take_quiescence_steps` use: the producer tallies
into an owned field, and `ExecutionContext` drains it with
`World::take_activation_input_collapses`, which is what lets a fact produced
inside a `World` method be reported by a `World` that holds no telemetry
handle. The field itself is `Types::activation_input_collapses` rather than a
`World` field, because the collapse fires inside
`ActivationInputAlternatives`' monotone join, whose `JoinContribution::Ctx` is
`Types` — an associated type no borrowed sink can ride without a GAT on every
implementor — and the join is measurably where every collapse happens (the one
path that could return a count to its caller, `push_row`, produced none of the
28/30 the lenses recorded before fz-kdt.106). Keeping the tally in the type
store makes it per-`World` by construction, so an undrained collapse dies with
the `World` that produced it instead of leaking into the next reader.

`[fz, compiler2, type, clash_folded]` is public (allowlisted in
`is_public_compiler2_trace_event`). It fires from
`ExecutionContext::complete_job`, once per slot a clash fold cut: a type that
repeated itself became a back edge to its ancestor at the slot where it grew (see
[the clash rule](type-specialization.md#the-clash-rule)).
`measurements.ancestor_depth` is the depth of the covering ancestor, root 0;
`measurements.path_len` is the length of the slot path from the folded type's
root. `metadata.site` is `evidence` (an activation's standing input row met a
new contribution, `World::normalize_contributions`) or `return` (an
activation's previous return met the next round's, `ActivationMap::define_return`);
`metadata.kind` is `cycle` (the node's values lie among the ancestor's) or
`replace` (the ancestor covers the node's functors but not all its values);
`metadata.path` is the `.`-separated slot indices; `metadata.function_id` is
the function whose row or return folded. The folds reach the emitter by the
producer/drain split `activation_inputs.budget_collapsed` uses: `Types::clash_fold`
notes each fold in `Types::clash_folds`, the `World` method that called it moves
them into its report queue with the site and function (`report_clash_folds`),
and `ExecutionContext` drains the queue with `World::take_clash_folds`. A
fixture asserts the count as `# assert.metric.type.clash_folded: N`. A run that
folds nothing dispatches nothing.

`[fz, compiler2, work_graph, applied]` is public. Every
`ExecutionContext::complete_job` call routes through `emit_job_completion`
(`drive.rs`), carrying the raw `JobCompletion` under
`metadata.completion`. `write_applied_step_body` (`jsonl.rs`) renders the
shared `AppliedStep` body once and both the standalone `AppliedStep` opaque
arm and the `JobCompletion` arm call it, so the two can never drift apart:
`"changed"` is every `FactChange` as a full identity object (`kind` + ids,
`old_revision`/`new_revision`, `old_settled`/`new_settled`), in the order the
completion's derivations emitted them. That order is not stable across facts:
a job that publishes facts from a hash set (for one, a runtime demand's
`RuntimeDemandInput` sends) emits them in an order that moves from one process
to the next. One fact's own records keep their order, and nothing reads the
order across facts: the scheduler dispatches by typed key, and two runs compare
by `canonical_multiset()`; `"wakes"` is every `Wake` this completion
caused, in wake order, each `{"cause": <FactUse identity>, "job": <Job
identity>, "admission": "started"|"already_pending", "shift": bool}` —
a job found already pending by two distinct causes in the same `Scheduler::
complete` call renders as two `Wake` records, not one; `"movements"` is
the full typed owner-ordered `FactMovement` report, each entry a full identity
object. A completion that resets recursive return evidence also reports
`recursive_returns_reset`, the number of standing returns reset after the
cycle lost external input evidence. The `JobCompletion` arm also carries `"activation_input_refolds"`, how
many activation-input keys the completion folded every contributor of again;
it counts work, not facts, so the causal report lists it with the state
fields. The event's `"semantic":{"reads":[...]}` projection reads the
completed job's current `deps.reads` directly from `World.work_graph` and
typed-sorts the actual `FactUse` keys with `World::types()` before rendering.
No rendered string determines public event order.

`old_settled`/`new_settled` and `movements[].settled` render TRANSITIVE
finality (fz-kdt.44): `true` means the fact's whole upstream cone is
quiescent, not merely that its own publishers are clean
(`.agents/docs/fact-engine.md`, *Content, cleanliness and finality are three
questions*). Two consequences for anyone reading the stream. First, `changed`
arrays got SMALLER — a fact that is transitively unfinal stops flipping its
settled bit on each local dirty/clean cycle, worth -5% of the log on 00181 and
-30% on `enum_take_drop_split`. Second, the settled bit can now move with no
job completion behind it, so it gets its own event.

`[fz, compiler2, work_graph, quiesced]` is public. It carries a bare
`AppliedStep` under `metadata.step`, rendered by the same
`write_applied_step_body`. Its enclosing span identifies the drive. It fires when the drain arbiter
(`Scheduler::settle_quiescent`) discharges the settled questions standing at an
empty agenda. Beside the step body it carries `publishers_checked`: how many
publishers the arbitration's cone walks checked (each publisher of a walk once),
zero when the arbiter had nothing to walk (every bare step renders it, so
`dependencies_moved` carries zero). The causal report lists it among
`STATE_FIELDS`, so it never enters a formula's identity. `blocked` is always
empty and every `changed` entry is readiness-only: `old_revision == new_revision`, `old_settled != new_settled`.
Without this event a fact's `settled` bit would change between
two `movements` renderings with nothing on the log to explain it, and any
evaluation woken by such a flip would classify as `Cause::Uncaused`.

`[fz, compiler2, work_graph, dependencies_moved]` carries a bare
`AppliedStep<Job, DependencyKey>` under `metadata.step`. It records external
product changes and their propagated readiness and wakes. Product memos own
the values and generations; the scheduler observes these through the exact
root/product address. `write_applied_step_body` renders this causal report
once, with the same fields as job completion and quiescence steps.

Fact waits returned by product producers in `jobs::artifact`, `jobs::backend`,
`jobs::transport`, and `jobs::runtime_demand` are polled by the pull driver, so
they do not register scheduler waiters. Scheduler jobs are different:
`SeedRoot`, for example, returns settled `JobEffects` waits that
`World::complete_job` registers with the work graph. fz-kdt.45 added another
scheduler formula, `DeriveExecutableFacts(E)`, for the direct
`ExecutableFacts(E)` World fact. It stands directly on settled semantic facts;
in this fixture, `ActivationAnalyzed` finality flips wake
that exact producer and exercise `Cause::Readiness`. This signal comes from
direct `ExecutableFacts` scheduling and is independent of how root analysis is
ignited. On
`00181_enum_reduce_operator_ref` the readiness-only steps record no producer
wakes and no evaluation is readiness-caused or uncaused.
`the_drain_arbiter_publishes_readiness_only_movement_and_attributes_every_evaluation`
(`tests/fz2_cli.rs`) pins the cause identities and the surrounding causal and
output counts, and pins the session `WorkLedger` by reason: runs (work) apart
from `already_pending` and `reparked` (churn), and the same reparks by park
cause.

The public stream is SELF-DESCRIBING (fz-kdt.34.6). A raw `Ty` or `FunctionId`
is a position in one `World`, so a log that carries only ids means nothing to a
second process — fz-kdt.47 measured 16 differing arena slots over four runs, and
the `World` that could translate them is gone by the time the log is read. So
the first time the sink renders a given raw id it emits a DEFINITION line first,
then the referencing event:

```json
{"name":["fz","compiler2","canon","type"],...,"metadata":{"type_id":133,"canon":"fp[F] (list(int)) -> r0"}}
{"name":["fz","compiler2","canon","function"],...,"metadata":{"function_id":230,"canon":"Enum.reduce/3"}}
```

`canon` is fz-f98.21's faithful canonical form (`types::canon::TyCanon` for a
type, `compiler2::canon::function_label` for a function), never
`Types::display` — display is measured non-injective, so two different
activations would compare equal. The `type` domain covers every raw `Ty` on the
stream: the `arrow` field of an `ActivationSymbol` resolves through it; the
symbol is its function and arrow, and the parameter list is read from the
arrow. The canonical form is an EQUIVALENCE, not an
injection on ids: two mutually-subtype arena slots share one canonical form and
are one identity to a reader, which is the point — that is the pair a
renumbering is free to swap.

This lives entirely in the sink (`CanonStream`, `jsonl.rs`). No production emit
site changed, telemetry-off renders nothing, and the cost is per DISTINCT id
(measured on `00181_enum_reduce_operator_ref`: 203 definition lines, 38KB, on a
917KB log). Definitions need a `&World`, which only some events carry, so a line
naming a still-undefined id is PARKED until an event arrives that can define it;
once anything is parked everything parks, so the stream's own order never
changes and a streaming reader never sees an id it has no dictionary entry for.
On `enum_take_drop_split`, 128 of 325 distinct types are first named by an event
that carries no world — 99 by a `pull.product.settled`, 29 by a `job`
`span_start`. The subsequent `work_graph.applied` event carries the world and
defines those ids before the job's payload-free `span_stop`.

`telemetry::causal` (`causal.rs`, `pub`, re-exported as `fz::causal`) replays a
public log into a `CausalReport`: per canonical formula identity, evaluations
classified `Initial`/`Content`/`Readiness`/`Concluded`/`Uncaused` plus changed outputs,
`already_pending` wakes (churn) and blocked completions; per canonical `ProductKey`, settlements,
generations, the changed split, cache hits, displacements (settled values
thrown away: rework) and retractions (pending formulas dropped); the summed
session tallies; per FACT KIND a `FactLifecycle` (distinct facts, first
appearances, retractions — `first_appearances > distinct` is the
retract-and-remint signature); and a `ShiftWork` count of shift-classified
wakes and rebased completions. Causality is DERIVED, never stored: for evaluation `e` of
formula `F` at stream position `t`, the moved inputs are `(F's reads UNION F's
blocked-set from its previous completion)` for which a movement appears in
`[F's previous conclusion, t)`. Both boundaries are load-bearing and both are
measured — `reads` alone false-flags wait-satisfied jobs as uncaused, and the
window must INCLUDE the previous conclusion because a formula that writes a fact
it also reads wakes itself. A fact concluding moves neither its revision nor
its settled bit, so an evaluation whose inputs did not move but which was woken
in that window by a wake whose cause use is `concluded` is `Concluded`: the
answer it waited for became usable. A completion that applies several
derivations can list one fact more than once in `changed`; the replay takes the
first record's before-state and the last record's after-state. The replay keeps
each pull session for the whole stream: `started`/`finished` bracket one drive,
and a product's movement is filed under the session its event names, so a
displacement between two drives of a retained session causes that session's
next evaluation of the product, whose prior evaluation is the earlier drive's.
A product evaluation's cause is read from what moved after its prior
evaluation: a waited fact (`FactMovement`); a waited product settling, hitting
the cache, or being displaced or retracted (`ProductMovement`); both
(`Mixed`); or else the product's own `displaced` (`Displacement`) or
`retracted` (`Retraction`) before the evaluation. The product's own
displacement or retraction beside a moved wait is the memo's reaction to that
wait, not a second cause, so it names the cause only when no wait moved: the
case where what moved was a dependency the product read without waiting on
it. `Reentry` is a run of a still-pending product (no settlement,
displacement or retraction of its own since its prior run) that nothing moved
and that returned the waits its prior run recorded: `ProductDriver::pull`
begins a pending key afresh, so a re-request re-runs its producer.
`Unexplained` is an evaluation after a prior one with none of these. Every run
of a still-pending product that returns its prior waits is also flagged
`repeated` on its record and counted in the product's `repeated_evaluations`,
whatever its cause, so the repeat stays visible where a moved wait names it.
Raw ids are the
within-run join key; the canon
tables are applied at report time, which is what makes `canonical_multiset()`
comparable across processes. Never infer identity or causality from counts: both
are on the stream exactly.

The `[fz, compiler2, job]` span covers `drive.rs`'s and `product_drive.rs`'s
job-pop loops through `start_job_span`/`stop_job_span`. It carries job identity on start
and elapsed time on its payload-free stop. `work_graph.applied` is the one
signal that observes every completion — it is the causality record, the job
span is the clock.

There is no drain-time demand pass left to instrument: a need starts its
producer the moment it is recorded, not when the agenda happens to run dry
(fz-afu.13). `World::demand_recorded_needs`, reached from `complete_job`
right after a completion's outputs are applied, demands the producer of
every fact that completion still waits on (`BlockedWaiterExpansion`) and the
first `AnalyzeActivation` of every activation it published that has never
run (`ActivationPublished`). `pop_runnable` demands a never-run job's own
missing gates the moment it pops that job (`GateExpansion`), rather than
starting the job to discover the same fact missing from inside its body.
None of these three emit a standalone raw event the way the old drain pass's
`demand_on_stall` did — each demanded enqueue is an ordinary
`Scheduler::enqueue`, visible as any other agenda insertion through the
charging job's own `work_graph.applied` completion and through the
`pull.session.finished` fields below. After the agenda empties,
`ExecutionContext::drain` serves the product requests completions queued
(each one is an ordinary `pull.product.requested`), and only when there is
none does `settle_quiescent_waits` arbitrate facts that are already quiescent
over quiesced ground; neither starts a need, so a round that settles nothing new
is a genuine stall, and the drive then reports `DriveOutcome::Resolved` when
no waiters remain or `DriveOutcome::Unresolved` otherwise. Separately,
`[fz, compiler2, drive, timed_out]` fires
when a deadline passed to `drive` elapses mid-agenda, before any stall pass
runs. It carries only the independently semantic raw configured timeout;
`pending_jobs` and `jobs_ran` belong to the drive span's raw `TimedOut`
outcome. JSON and test handlers derive `timeout_ms` during the callback.
`[fz, compiler2, drive, failed_unsettled]` fires when a product pull, a job or
a budget fails while jobs are queued or a request is suspended: the standing
refusals are not reported because they may still be withdrawn. Its raw payload
is `FailedUnsettled { failure }`, the kind of failure (`product` or `fatal`).
The JSON stream carries it as `failure`.

Product artifact producers lean on pull telemetry as their contract surface. The
tests assert that the interpreter front door requests `RootBackendProduct(root)`,
that producers wait on exact `ProductKey` / `FactUse<FactKey>` prerequisites,
and that native and macro consumers reuse retained products. Scheduler job
spans measure semantic formulas; product evaluations and settlements measure
artifact production.

The public 00181 no-dump proof should be gathered from CLI telemetry, not from
world internals:

```sh
rm -f /tmp/fz-00181.jsonl
cargo run -q -- --log-telemetry /tmp/fz-00181.jsonl \
  interp fixtures/00181_enum_reduce_operator_ref.fz

jq -sr '
  def nm: (.name | join("."));
  "job_starts=\([.[] | select(nm=="fz.compiler2.job" and .kind=="span_start")] | length)",
  "root_sessions=\([.[] | select(nm=="fz.compiler2.pull.session.finished")] | length)"
' /tmp/fz-00181.jsonl
```

The fixture call-edge oracle sources its activation set from
`Compiler2::product_executable_inventory`
(`compiler.rs`), which drives the root through the product backend path and
collects the keys projected by
`driver.session().memo().materialized_executables()` — there is no parallel
session inventory or separate frontier scan.
The root session carries the raw `PullSession`. An in-process
handler derives scheduler counters, demanded-set cardinalities, and root
identity during the callback instead of making the emit site traverse the
session. Backend dumps may be requested with `--dump
backend=/tmp/fz-00181.backend`; types and activations are served synchronously
from the product-path activation inventory.

Transport product construction emits `[fz, compiler2, pull, product, *]` for
per-position product demand. There is no root-wide `transport_flow` signal: the
legacy `DeriveTransportPlan` job that emitted it — and its `TransportPlan(root)`
fact — do not exist. The product path treats the settled
`RuntimeDemand(E)` World fact as pre-transport evidence; `TransportPosition ->
ShapeId`, `CallableId` facts, and `BoundaryId` contracts
are produced for the positions and boundaries named by demanded executable
products. Tests assert sharing and representation through exact positioned
products, retained ABI layouts, and emitted backend contracts. No root-wide
transport or synthetic seam inventory stands in for those consumers.

`ProductDriver`/`ProductMemo` (`pull.rs`) expose distinct public request,
evaluation, settlement, cache-hit, displacement, retraction, validation, and
recursive group events (allowlisted in `jsonl.rs::is_public_compiler2_trace_event`). Every
safe caller owns `&mut ProductDriver`, and a producer receives only its
`ProductReadContext`, so producer calls cannot overlap or invoke nested
`ProductDriver::pull`; an in-progress duplicate asserts before request telemetry
instead of fabricating a wait. `cache_hit` identifies a request that did not run a producer.
`displaced` carries the raw `ProductKey` of a settled product whose value the
memo just threw away (rejected group member, or a reader invalidated by a
changed dependency, stale fact, or explicit reproduction): it is rework. A memo
learns a settled product is stale when it is next requested, so its
`displaced` can fall between that `requested` and the `evaluated` it causes.
`retracted` carries the raw `ProductKey` of a pending product whose recorded
formula the memo just dropped because something it waited on or read moved
(`ProductMemo::displace_for_reproduction_shallow`): no settled value is lost,
and it runs again when next requested. `displaced`, `retracted`, `cache_hit`
and `settled` each carry `session_id`, the session whose memo moved the
product.
A retained session's memo outlives each drive of it:
`ProductSessions::publish` delivers fact movements to an observed session that
is not being driven and reconciles them at once, so a product can be displaced
or retracted between the session's `started` and its next `started`. The id is the one the
session's lifecycle events carry, minted the first time the session is driven
with lifecycle telemetry on; a stream without lifecycle events has no ids, and
its product events carry none. Waiting evaluations retain
their exact typed waits; no generic `produced`, `waited`, or `finished` alias
exists.

`settled` is the memo's own act of installing a value, not the driver's: it
fires once per product that actually settles, from the one
`ProductMemo::finish_completion` authority. A recursive group settle (for
example executable effects or callable construction) fires once per member,
not once for the anchor `ProductDriver::pull` happened to be pulling. Ordinary
completion publishes only that anchor; no ordinary peer-staging API exists.
The event carries the raw `ProductKey`, the authoritative
`ProductValue`, and a stack-built `ProductSettlement { generation, changed,
group }`: `generation` and `changed` are the memo's own bookkeeping (no
longer discarded after computation), and `group` is `Some(id)` for every
member of one group settle (a monotone id, distinct per settle, `None`
outside a group).

Callable construction uses the product events. A settled
`CallableConstruction(position)` event carries the raw `ProductKey`,
`ProductValue`, and `ProductSettlement`; handlers inspect the borrowed
position-owned answer directly. There is no parallel projection, component, or
solve event.

`[fz, compiler2, pull, session, finished]` (`pull.rs::PullSession::emit_finished`,
called from `ProductDriver::finish_session`) fires once per retained-session
activation, when the driving front door finishes that request's product demand.
Later activations reuse the same session id and allocate fresh monotone request
ids. Producer pokes and work starts are reset for each activation; nested
sessions partition the World's cumulative work-start changes rather than each
repeating the same snapshot. Standalone `Compiler2::drive` owns the work across
its balanced boundary, so a nested session excludes the drive's prefix and the
next retained request cannot inherit it. The event carries the raw
`PullSession`, from which handlers derive its root and demanded set cardinalities,
`producer_pokes`, the per-reason runs (the `work_starts` object), the per-reason request
counts (the `requests` object: `started`, `already_pending` and `reparked`,
each an object with one count per reason; see "Request counts at the door" in
`fact-engine.md`) and the reparks by park cause (the `park_causes` object:
`gate`, `read` and `standing_wait`) during the callback. The emitter does not
duplicate those values into measurements. The separate World-cumulative guard
in `work_start_reason_test` asserts the whole production path: its
`pull_only_guard_holds_for_*` cases assert
`ignition == 1` (the true external front-door count: `submit_code`'s
`IndexCode`; `submit_root`'s first demand is a gate detour) for every fixture
they drive.

### Job start and repark causes

Each `[fz, compiler2, job]` span start carries a `cause` object beside `job`,
rendered from the `JobStartCause` the job's agenda entry held when it was
popped:

```text
{"job": {...}, "cause": {"opaque_type": "...", "reason": "ignition"}}
{"job": {...}, "cause": {"opaque_type": "...", "reason": "changed_revision_wake",
                         "woken_by": {"use": "current", "kind": "...", ...}}}
```

`reason` is a `WorkStartReason::TELEMETRY_ORDER` spelling. A wake names the
fact use that woke the job in `woken_by`, rendered like the `cause` of a wake
record in `work_graph.applied`; every other reason carries no `woken_by`. A job
queued twice before it runs keeps the first request's cause. Both job-pop loops
(the drive loop and the product drive) emit it.

A `ReturnForInputs` dependency includes its activation identity and a `guard`
array of type IDs, in callee parameter order. That key identifies a read of one
row's return evidence. `ReturnType` identifies a read of the whole return.


`World::pop_runnable` reports each park as one `[fz, compiler2, job, reparked]`
event carrying the parked `job`, its queue `cause` (the same rendering) and
`park`, why the pop gate parked it:

- `gate`: a fact the job cannot start without is missing (`Job::missing_gates`).
- `read`: a concluded answer the job's last run read is being derived again. A
  job missing both a read and a standing wait is parked as `read`.
- `standing_wait`: a concluded answer the job waits on is being derived again,
  and none of its reads is.

The session `park_causes` object counts the same parks by cause, beside the
`reparked` request counts by queue reason: `park_causes` summed equals
`reparked` summed. The session tallies pull sessions only, so the events cover
at least what `park_causes` counts.

### Work-Start Attribution (`WorkStart`, `WorkStartReason`)

`Scheduler::admit` (the door under `Scheduler::enqueue` and every wake) tags
each new agenda entry with the cause that started it (a `StartCause`) and
counts the request in the `WorkLedger`. The agenda entry carries the cause until
the job is popped, and `Scheduler::pop` returns both. `record_run_start` spends
that cause's reason into the ledger's `ran` `WorkStartTally`, charging it the
moment `pop_runnable` commits the job to actually run; an entry the pop gate
parks again without running is spent into `reparked` instead, so a job
re-enqueued for the same eventual run is not charged twice as work. The finished `PullSession` is
the raw telemetry authority. The sanctioned reasons mirror the pull model. The engine (`fz_engine::WorkStart`)
owns `ChangedRevisionWake`; `compiler2::WorkStartReason`
owns the rest and reaches the engine as `WorkStart::Client`:

- `Ignition` is the one job started by an external code, interface, or root
  submission.
- `ChangedRevisionWake` is scheduler-owned wake propagation after a subscribed
  fact changes.
- `ActivationPublished` is `World::demand_recorded_needs` demanding the first
  `AnalyzeActivation` of an activation the instant a completion publishes
  it — never on a later drain. Root entries and caller-discovered callees use
  the same path, and a key that has already run at least once is skipped,
  since its own read/wait subscriptions carry every later revision from
  there.
- `GateExpansion` is `park_on_gates`'s own tag when `pop_runnable` pops a job
  and finds a gate still missing (`Job::missing_gates`): the still-missing
  gate's own producer is a different job than the one waiting on it, so it is
  tallied here instead of folding into whichever reason the parked job was
  itself demanded under. `demand_producer_if_needed` checks the same gates
  before even enqueuing a never-run job, redirecting straight to the gate's
  producer under this same reason, so a job that would only be popped and
  immediately parked is never enqueued at all.
- `BlockedWaiterExpansion` is `World::demand_recorded_needs` demanding the
  producer of a fact a completion still waits on, the instant that
  completion is applied — never on a later drain.

`Agenda::enqueue` takes a reason, so an untagged start cannot be written. A
test that seeds a job directly (`World::demand`, `cfg(test)`) is an outside
caller and starts it as `Ignition`. The fixture guard pins `ignition == 1`, so
internal work mislabeled as an external start fails. Other
deliberate mislabeling remains a review concern made visible by the session's
per-reason breakdown. Bounded inner product pulls complete directly rather
than entering the shared scheduler agenda, so they have no work-start tag.

Macro readiness is the settlement of `RootBackendProduct(macro_root)` in its
retained memo. Source-expansion jobs record that exact product dependency in
their reads or waits. The nested retained-session test in
`product_drive_test.rs` observes backend production without requesting
`NativeProgram(macro_root)`.

Macro expansion emits `[fz, compiler2, macro, expanded]` after a
backend interpreter runs over quoted source and before recursive expansion
continues. Its exact raw signature is `(&World, &FunctionId,
&QuotedSourceRoot)` for the expanded output. Handlers derive module identity
and quoted-source heap/root identity during the callback. The shared quoted
expander emits the same event for item macros and demanded function-body macros.
It is an execution event, not a traversal event: blocked retries reuse the
memoized immediate output and do not emit it again. A changed invocation or a
different retained macro backend executes again and emits a new event.

Demand-time body staging emits `[fz, compiler2, function, source, expanded]`
when `ExpandFunctionSource(function)` materializes `ExpandedFunctionSource`.
It carries raw `World` and `FunctionId`. A handler
selects quoted-source identity during the callback. `ScopeCode` does not emit
this event for ordinary undemanded bodies; item-macro publication remains
scope-order work, while body-local expansion remains demand-time work.

Source-order compiler services emit `[fz, compiler2, compiler_service, define]`
when `Fz.Compiler.define` changes the published grouped source root. Blocked
scope retries that reproduce the same source do not emit it again. Its exact raw
signature is `(&World, &FunctionId, &FunctionSource)`. Handlers derive ids,
namespace, and quoted-source identity during the callback. Literal functions,
protocol callbacks, synthesized module-info functions, item-macro returned
definitions, and explicit compiler-service forms all use this same event.

World-owned definition events share one schema instead of reconstructing each
stored fact beside its owner. The observer-free `World` core mutates first; a
typed `ExecutionContext::emit_*` helper runs only when that mutation reports a
change. The raw callback receives `World` plus the stable
key that addresses the result: `FunctionId`, `ModuleId`, `RootId`, `TypeName`,
`ActivationKey`, or `CallSiteKey`. Generated-function publication adds its typed owning
`FunctionId`. `[fz,compiler2,job,reparked]` carries a popped job the pop gate
parked without running, its queue cause and its park cause (see "Job start and
repark causes" below). `[fz,compiler2,job,retired]` carries a `JobRetirement` (the
retired job and its ground: an orphaned generated function with its owner, or
an unclaimed activation, whose retired job is its `AnalyzeActivation` or the
`DeriveRuntimeDemand` of one of its executables), once for each job that
concludes without running its body; the `reason` metadata is `orphaned_lambda` or `unclaimed_activation`. The
completion of a retired job reports `derivations` 0, `reads_handed` 0 and
`retired` true. `[fz,compiler2,activation_inputs,withdrawal_refused]` carries
the publisher job and the callee whose withdrawal the guard refused. A
handler reads the stored function source, contract, lowered body, dispatch,
type, protocol wiring, activation analysis, or callsite summary from those
authorities during the callback.

Type-reference publication keeps the two owning key domains explicit.
`[fz,compiler2,type,references,function,recorded]` carries raw `World` plus
`FunctionId`; `[fz,compiler2,type,references,type,recorded]` carries raw
`World` plus `TypeName`. There is no generic `consumer_kind`/`Value` envelope,
and recording borrows the source `TypeName` while the semantic map takes its
own required key clone.

This schema covers function `defined` and source `noted`/`expanded`,
function contracts, lowered bodies, guard and entry dispatch, modules, structs,
types, protocol dispatch, activation analysis, callsite summaries, roots, and
code submissions. Backend and native programs live only in the
retained product memo: `pull.product.settled` carries successful typed product
settlement, and `native_program.list_retention` carries the root plus its exact
backend input when native lowering succeeds. A failed evaluation appears as a
typed `pull.product.evaluated` failure with no native settlement. Code
submission carries raw
`World` plus either its `SourceOwner` or the existing runtime-module registration
result. No event duplicates ids, arities, counts, names, source references, or
stored artifacts.

The JSON projection of `native_program.list_retention` reports
`construction_count` (List instructions with a retained source) and
`physical_capture_count` (actual physical source capture lanes). Destructuring
alone counts as neither. What ran is reported by the `fz.runtime.reuse_site`
events, raised only when the program counts memory (see
[runtime-telemetry](runtime-telemetry.md#counting) and
[the events](runtime-telemetry.md#fzruntimereuse_site)):
a site's hits include unchanged identity retention as well as guarded
rewriting.

`native_program.frame_refused` carries the root plus a `RefusedFrame` (the
root function and its slot count) once per body frame whose slots a closure
header cannot count; it fires from native lowering only for such a frame, and
the body's chain then runs a continuation per call.

`work_graph.applied` carries raw `World` and `JobCompletion`; its handlers read
the job and applied step, including changed facts, movements, wakes, and waits.
The job span does not duplicate either payload: its start owns job identity
and the cause that started it, and its successful stop owns elapsed time. Published keys remain in the scheduler's per-job claim ledger;
test-only output capture reads those standing claims from `World` instead of
making every completion rebuild them. One `activation_inputs.defined` event
carries the same completion plus `World`, and handlers iterate its affected
activation-key set.
Return publication carries raw `World` plus `ActivationKey` only when the
stored return changes. Event presence is the change signal; handlers read the
settled return from `World`. It is public (allowlisted in `is_public_compiler2_trace_event`),
as are `activation_analysis.defined` and `callsite.defined`; the JSONL
projection adds a `semantic` object carrying the standing return and the
activation's ascent count.

`activation_analysis.defined` carries raw `World` plus `ActivationKey` and
fires when the stored analysis changes. Its JSONL projection adds the
analysis's counts and `equations`: the activation's type equations as that
analysis built them, one line each. `ActivationEquations`
(`src/compiler2/type_equations.rs`) is the one reader; it lays the terms the
function's lowered body states beside the types the analysis gave them, all
read from `World`:

```text
function build/1
row (int)
read p0 : int
build {p0, build/1(Kernel.-/2(p0, 1))} : {int, μt. :start | {int, t}}
call build/1(Kernel.-/2(p0, 1) : int) -> μt. :start | {int, t}
answer {p0, build/1(Kernel.-/2(p0, 1))} : {int, μt. :start | {int, t}}
return μt. :start | {int, t}
```

A `row` is one input row the analysis read. A `read` is a parameter (`p0`,
`p1`, ...) or a value a reached pattern reads out of one, written as its path
(`p2.tail.head`). A `build` is a value a reached step builds, written as that
step over its operands. A `call` is a reached call with each argument's type
and the answer its callsite holds. An `answer` is what a reached returning
tail hands back, and `return` is the return standing when the line was
written. A type the analysis did not give is `-`.

`callsite.routed` is lowering's routing decision, once per callsite each time
an executable's call edges are materialized. It carries raw `World`, the
`ExecutableKey` the callsite sits in, and the `CallDestinations` lowering
routes by: the `CallSiteId` and a `CallRoute` that is no destination, one
direct target, or a dispatch whose targets are in the order its plan tests
them. It is public; the JSONL projection adds a `semantic` object with the
callsite, the executable's identity, the route kind, each destination's callee
and inputs, and, for a dispatch, how many tests the plan asks. A dispatch that
asks no tests has more than one destination and sends every value to the first,
so `"tests":0` beside two destinations is a call the runtime cannot route.
`CallsiteRouteCapture` in `drive_harness.rs` is the test capture.

`root.submitted` carries raw `World` and `RootId`. `code.submitted` carries raw
`World` with the submitted `SourceOwner` or runtime registration. Protocol callback
and implementation events carry raw `World` plus their already-existing
function/protocol/target keys. The list-retention handler derives its counts
from the raw `BackendProgram`.

`--dump` output is synchronous requested output, not telemetry. One
`RequestedOutputSink` receives types, activations, backend, native, FNIR, and
CLIF at the compiler boundary where each authority is populated. The null sink
is inert. A file sink selects requested kinds and renders or copies immediately;
requesting no dump cannot enable telemetry or retain compiler borrows.

**Compiler2 tests should observe telemetry, not world internals.** The common
captures live in `src/compiler2/drive_test.rs` and assert on emitted
definitions, work-graph steps, callsite summaries, product pulls, and native
handoff products where relevant. The quicksort,
`Enum.reduce`, and variadic-extern contracts are the fast summary probe; the
compiler2-owned native JIT fixture tests prove the in-house backend can consume
`NativeProgram(root)` directly, while the `Compiler2::compile_root_jit` /
`run_root_jit` / `compile_root_aot` front-door tests prove that the public
runtime setup now stays on that same compiler2-owned backend path without
falling back to planner or type-preparation
telemetry. `tests/fz2_cli.rs` extends that proof to the real `fz2` binary
surface; its source-production macro/sugar fixture test asserts successful
execution and the compiler2-only telemetry namespace. Its
`Enum.reduce` CLI probe also asserts that `lexer.pass` span-start events match
the exact submitted source set one-for-one: user source plus the demanded
runtime sources, with no duplicate pass and no fragment pseudo-source. The
quicksort CLI probe carries the original perf question: on 2026-06-10,
running `target/debug/fz2` with telemetry on `fixtures/01577_quicksort.fz`
emitted four lexer span-starts, exactly
`fixtures/01577_quicksort.fz`, `runtime:runtime.fz`, `runtime:Kernel.fz`, and
`runtime:Process.fz`. The old source-fragment re-lex is gone by construction.
`fz.compiler2.native_backend.compile` and its `fz.codegen.compile` child account
for the post-drive native tail without conflating it with source production.

Useful reruns:

- `cargo test --lib compiler2_ -- --nocapture`
- `cargo test --test fz2_cli -- --nocapture`
- `fz2 --log-telemetry /tmp/quicksort.jsonl run fixtures/01577_quicksort.fz` writes a compile's JSONL log.

For runtime-membership regressions below the native handoff, the fast probes are
the explicit runtime-predicate projection tests:

- `cargo test --lib runtime_type_predicate_ -- --nocapture`

## Codegen Regression Events

Compiler2 emits `fz.compiler2.native_backend.compile` when a public native front
door consumes a `NativeProgram(root)` through JIT or AOT. It is the artifact
boundary span and carries no reconstructed program summary. The raw
`fz.codegen.compile` span nests under it, so a trace can account for both the
fact drive and the post-drive native backend tail without treating codegen as
an unattributed gap.

Compiler2-native codegen keeps topology and timing on the
`fz.codegen.compile`, `declare`, `lower_function`, `define_function`,
`emit_runtime`, and `finalize` spans. Their starts carry no reconstructed
program summary. The `define_function` span stop carries the raw
Cranelift `Context`; handlers derive compiled code size while that context is
valid.

ABI, callable-boundary, and closure-call correctness belong to the published
`NativeProgram`, generated CLIF, and runtime behavior. Compiler2-native does
not emit parallel events that reconstruct those facts from codegen locals.
Tests inspect the owning artifact or execute it instead.

A source edit can restart a runtime-demand group. The in-process event
`fz.compiler2.runtime_demand.restart` identifies the triggering function and
counts group members, input answers cleared, and internal contribution resets
that changed a callee’s aggregate demand. The walk event reports
`standing_demands_kept` when a group member retains part of its previous answer.

The three entry walks, `fz.compiler2.semantic.walk`,
`fz.compiler2.executable_facts.walk` and `fz.compiler2.runtime_demand.walk`,
each report `entries_walked` on one definition: the entries the walk answered
by walking them, each clause's own entry among them, and none it answered from
its memo. `walk_entries` (`entry_walk.rs`) counts them in `EntriesWalked`, so
no walker counts its own way. Where the walks reach the same entries of one
activation they report the same number (see
[performance instrumentation](performance-instrumentation.md)).

## Telemetry In Tests

The bus is the test seam for "did the compiler make the decision I expected?"
without `#[cfg(test)] pub` peepholes into pass internals. Tests attach exact raw
callbacks for payload-bearing events and copy only the assertion state they
retain. `Capture::install` combines legacy capture, raw diagnostic capture, and
the payload-free lifecycle observer for structural event/span assertions.

The ownership rule is strict: only the true root of a run creates the
`ConfiguredTelemetry`, and `Compiler2` takes ownership of it. Short-lived
execution contexts and shared helpers borrow that owned telemetry; they do not
quietly allocate a second bus or preserve a caller-owned reference through a
forwarding adapter, because either choice creates an ambiguous ownership seam.

Types are asserted against the source. `src/compiler2/type_equations_test.rs`
solves a small program's type equations by hand, builds each expected type in
the compiler's own `Types`, and judges what every analysis built for the same
term with `is_subtype`. Each program carries two pinned work lists: the terms
whose settled type is not the expected one, and the first analysis, in the
order they were defined, that built a term as something the expected type does
not hold. A failure prints that analysis's equations.

The same tests hold a compile to how much asking its hand solution takes. A
program states, per function, the input rows the hand solution gives it (one,
with one unknown per parameter) and, where the solution fixes it, the analyses
its ascent takes when counted by stages. The counts are read from the same
`activation_analysis.defined` events: a function's rows are the rows of its
settled activations, and its analyses are the events that named it. Each
program pins the functions the compile spent more on, with what it spent, and
the first analysis that left a function standing on more rows than stated. A
failure prints that analysis's equations.

The decision and the artifact are two questions. Telemetry proves the compiler
*chose* something — a pass ran, a path was selected, N items were pruned. It does
not prove the produced program is correct. When the shape matters, a structural
assertion checks the artifact directly: the IR has the right form, the ABI has
the right params, the CLIF contains the expected op, a fixture still prints the
right result. Real codegen tests inspect the published native artifact and pair
that structural evidence with CLIF or runtime behavior. Event-time handlers are
used only when a raw codegen authority needs to be projected for timing or
regression measurements.
