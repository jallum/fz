# Fact Engine

The compiler works by running small rules over a shared table of facts until the
work runs out. There is no phase order: nothing says "parse everything, then
type everything, then lower everything." A rule reads some facts, writes some
facts, and the engine re-runs whoever cared when a fact changes. When the queue
empties, compilation is done.

Two jobs serve as a running example through this document: `LowerFunction(f)`,
which turns a function's source into a lowered body, and
`AnalyzeActivation(a)`, which checks one call site's arguments against a
callee's lowered body. `LowerFunction` publishes the fact `LoweredBody(f)`;
`AnalyzeActivation` reads it. Nothing schedules the second job after the
first — the second job simply reads a fact the first job writes, and the
engine takes care of the rest. The *Tiny walkthrough* section at the end
works this pair through concretely.

The engine is domain-free. `Scheduler<J, F>` knows nothing about types, modules,
or fz — it moves jobs (`J`) and fact keys (`F`) around. The fz vocabulary lives
one layer up in `drive.rs` as the `Job` and `FactKey` enums. Semantic state
lives in the lifetime-free `World`; `Compiler2` owns telemetry separately and
a short-lived `ExecutionContext` borrows both while driving. Keeping the engine
ignorant is what lets the same loop drive parsing, lowering, type inference,
and artifact emission.

## The pieces

- **`Agenda`** — a `VecDeque` of numbered entries plus a `HashMap` from each
  pending job to its cause and the number of its live entry. `enqueue` is
  idempotent while a job is pending (a job queued ten times runs once); `pop`
  clears the entry so a later fact change can queue it again. This is
  coalescing: duplicate *pending* work is suppressed, changed work never is.
  `remove` is a hash delete that leaves the queue slot behind; `pop` skips a
  slot whose number is no longer the live one.
- **`FactTable`** — one `FactSlot` per `FactKey`. A slot holds the set of
  `publishers` claiming the fact, the `dirty_publishers` queued to re-run, the
  `unfinal_publishers` whose own reads can still move, and a `revision`
  counter (1 on a replacing fact's appearance, 0 on a cumulative fact claimed
  at bottom). Each publisher is a `Derivation`: the job that reached an answer,
  paired with which answer of that job's run it is (see *The publisher is the
  job's derivation* below). Slots hold no
  values — typed values live in `World` stores; the fact gates their visibility.
  Derived states: **present** (any publisher),
  **retracted** (none — the slot drops), **locally settled** (present and no
  claimant dirty), **quiet** (no claimant dirty and none unfinal — an absent
  fact is quiet), and **settled** (present and quiet). See *Content,
  cleanliness and finality* below.
- **`DependencyIndex`** — `reads`↔`subscribers` and `outputs` are keyed by
  publisher (`Derivation`): each answer owns its own reads and its own claims.
  `waits`↔`waiters` are keyed by the job's run identity (`Derivation::Run`)
  instead: a wait is what stopped the run, so it belongs to the job that will
  re-run, not to any one answer that run already reached. A `derivations` map
  records which publishers each job currently owns, in emission order, so the
  next run can tell which of its own past answers it no longer reaches.
  Waking a fact's interested jobs is an O(1) lookup, not a scan: when
  `LowerFunction(add)` concludes, finding that `AnalyzeActivation(a)` reads
  `LoweredBody(add)` costs one hash lookup, never a walk over every job in
  flight.
- **`Scheduler`** — owns the agenda, facts, and deps, and applies job completions.
- **`product_drive::agenda::run`** — runs queued jobs, advances product
  traversals and settles exact fact waits. `Compiler::drive()` enters with
  queued work. A backend or native build enters with its requested root
  product and uses the same loop for all work the build discovers.

## Jobs are rules; effects are their contract

Every job returns `JobEffects`:

```text
reads       facts it used        -> "wake me when these change"   (subscriber)
waits       facts it needed but  -> "wake me when these appear"   (waiter; also
            could not read yet       counts as unresolved work)
outputs     FactKey             -> facts this job OWNS this run
changed     FactKey             -> stored content that actually moved
```

`AnalyzeActivation(a)`, for instance, might conclude with
`reads: [LoweredBody(add)]`, `outputs: [ActivationAnalyzed(a)]`, and
`changed: [ActivationAnalyzed(a)]` if its answer moved — or `changed: []` if it
re-derived the exact answer it published last time. (A handful of
domain-specific fields ride alongside this core shape — product reads and
waits for the artifact-pull subsystem, and the contribution-map fields
discussed later — but `reads`/`waits`/`outputs`/`changed` is the contract
every job honors.)

`outputs`/`changed` above are the job's own answer — most jobs publish exactly
this one. A job whose walk reaches more than one answer in a run (see *The
publisher is the job's derivation*) also returns `derivations`, one per answer
reached before its own conclusion; each carries its own reads, outputs and
changed set. Co-outputs listed together under the same answer share the reads
that justify it; the job's own waits determine whether that answer's run
concluded. `World` combines fact and product dependencies, and every
derivation reached, into one `CompletionEffects` before applying them to the
scheduler.

A job that cannot proceed records `waits` and returns; it never names another
job to run. Restarting blocked work is the fact->producer map's job, not the
blocked job's: `World::demand_fact_producer` (`drive.rs`) maps a fact to its
single producing job, and every path that discovers a blocked wait —
`World::demand_recorded_needs` the instant a completion records the wait or
publishes an activation, `pop_runnable`'s own gate check for a job popped
before its gates landed, and the product pull driver's fact waits —
demands that producer through the map. A fact with more than one possible
producer (for example `ModuleInterface`, produced by either `DefineModule` or
`DefineModuleInterface` depending on whether the module has source state) maps
through the same runtime condition a demanding caller would otherwise inspect
itself, so the map still names exactly one producer for the fact's current
ground. That condition may also name NO producer: `Activation`/
`ActivationInputs` map to `Job::SeedActivation` only while nothing else
supplies the activation's inputs and the key has no seat
(`World::seed_activation_producer`), because a key a caller discovered is that
caller's to publish and to withdraw. A fact
whose producer publishes it only as a co-output of a broader
job's conclusion (`ModuleIndexed`, `ProtocolDispatch`,
`ProtocolImplProviders`, `Executable`) has
no arm: its demand rides the mapped fact that gates the job that co-produces
it. Every fact with one sole-producing job gets an arm — including
`ExpandedFunctionSource` (`Job::ExpandFunctionSource`) and `EntryDispatch`
(`Job::PlanEntryDispatch`). A fact is
a co-output exception only when no single job is its sole producer, never
because a caller already knows which job to name.

An arm may name the facts that gate the producer instead of the producer
itself, when which job publishes the fact depends on the world. A function's
source is published by whichever scope walk reaches its definition, so
`FunctionSource(f)` expands through `World::demand_function_scope`: that names
the scope facts gating the walk — `CodeIndexed` for a candidate home still
unindexed, then `CodeScoped` for the home found, or `ModuleDefined` for a
scoped function — and each of those has its own arm. A function no submitted
code names has no scope fact, so the arm demands nothing and the wait stands
until some later submission's walk publishes the source.
Blocked work is not an error; exact waits are how ordering emerges without a
separate phase schedule.

A concluding publisher replaces its set of reads. The reverse index adds
subscriptions for new fact uses and removes subscriptions for dropped uses.
A read the publisher still holds keeps its place. Changing from a current
read to a settled read changes the subscription even for the same fact.
Readers wake in semantic order.

No job names another job to run. A job that cannot proceed records a bare
wait (`JobEffects::wait_on_current(fact)`) and returns; the fact->producer map
is what restarts it. `JobEffects` has no `follow_up` field — nothing in the
engine or `World` enqueues a job by name from inside another job's
completion.

A completion never waits on a `Current` fact that is already present. Nothing
will move a present fact into view again, so such a wait can never be woken;
the job read the fact, and its answer ("the fact says this") is a read. The
scheduler asserts this at both places a completion records waits
(`complete_ordered_with_external`, `wait_without_running`). `Concluded` and
`Settled` waits are not held to it: they may be met locally and still parked.
`JobEffects::needing_current(world, fact)` makes it true by construction: a run
that stops for want of a fact waits on it while absent and reads it once
present. `DeriveTypeDef` and `DefineModule` use it for `ModuleDefined`: once a
module is defined it has noted every type it declares, so a missing type is the
answer "none", read from the module so an edit that adds the type re-runs the
job. Expansion uses it for the module of a remote call: a module submitted
again is indexed again and is not defined until it is defined once more, while
its earlier `ModuleDefined` is still published, so the expansion reads that
fact and runs again when the module's new definition moves it. The new
definition comes because `DefineModule` reads its module's `ModuleIndexed`:
indexing the module again moves that fact, which wakes `DefineModule` to
define the module from the new text.

A job must record `reads` unconditionally for every fact its conclusion
consulted, including a fact that was absent at read time. A read gated on
`has_fact` (or any other presence check) drops the subscription exactly when
it is needed most: a conclusion reached because a fact was still empty is a
legitimate current answer, but without the read it can never be re-derived
once that fact's producer publishes later. This matters most for
growing indices with many independent publishers over the course of a
drive — a protocol's implementation-provider index gains an entry per
`defimpl` as more source is scoped, so a callsite that reads it while empty
still needs the standing subscription to re-wake when the next `defimpl`
lands. `demand_producer_if_needed` (`drive.rs`) relies on every producer
observing this: a job that has already run and concluded without claiming a
given fact is never re-demanded to produce it — it is skipped outright,
because a real subscription (not a stall-poke) is what re-runs it once that
fact appears.

## The publisher is the job

The agenda, dependency edges, fact claims, rebase flag, and finality state all
use the same job identity. A job evaluates one answer over one read set, and
every co-output shares that answer's cleanliness and finality. A changed read
dirties all of the job's claims; a ground shift also marks the job rebased.
Source-publisher jobs follow this rule with typed `SourceOwner` keys; exact
text provenance stays in `SourceVersion` spans rather than becoming a second
publisher identity. See
[`quoted-source`](quoted-source.md#source-identity-and-provenance).

Each fact use wakes a subscribed job once. Distinct causes retain distinct
`Wake` records, including attempts to enqueue an already pending job. The records attribute the work to the job and exact read or wait that
caused it.

## Waiting extends, concluding replaces

A completion's meaning depends on whether its run concluded
(`Scheduler::complete_ordered_with_external`):

- **Concluded** replaces: the job's reads swap subscriptions, its output list
  replaces its claims, and retraction-by-omission is final wherever silence is
  knowledge (see *Retraction and preservation* below). Facts shrink as their
  owners stop deriving them.
- **Waiting** extends: reads union into the standing subscriptions, listed
  outputs union into the standing claims, prior activation-input contributions
  stand, and every claim the job holds is marked dirty — a waiting job's
  facts are never settled. Pausing is not recanting; a transient wait
  cannot destroy still-valid published work.

If `AnalyzeActivation(a)` had already published `ActivationAnalyzed(a)` once and
now blocks on some other fact before it can re-derive an answer, that prior
claim on `ActivationAnalyzed(a)` stays published — dirty, not settled, but not
retracted either. Only a *concluded* run can drop a claim it does not re-list.

### One block per prerequisite set

A waiter re-runs only when EVERY fact it waits on is satisfied
(`Scheduler::wake_satisfied_waiters`), so waits registered together cost one
block and one wake however many they are. What a run asks for is therefore
free; WHEN it asks is not. A run that names one prerequisite, sleeps, and
reaches the next ask only once the first has landed pays a full re-evaluation
per rung and publishes nothing on the way — a ladder built inside one job
body, invisible to the scheduler, which sees only a job that blocked twice.
Every ask a run can already name belongs in the same pass.

`require_callee` (`jobs/semantic.rs`) is that shape: before a
call surface is refined, the callee's `FunctionContract` (when it declares
one) and the facts its activation key is built from (`Recursive`,
`InputDemand`) register in one pass, so a caller holding none of them blocks
once instead of once per rung.

A named call can publish its activation before the callee's body is lowered.
For example, the caller of `f(1)` can send the integer and wait for the return.
The callee's analysis waits for its body. Lowering already needs the entry
dispatch plan, so asking for both can start the planner before the definition
is ready. A caller passing a constructed list needs the plan itself to see
which cells the patterns inspect. It waits there, in the reached clause.
The caller reads
the return and watches the contract, including the absence of a contract. If
an edit adds an argument restriction while the return stays the same, the
caller must check its arguments again. When one closure value can name
several targets, a missing body holds resolution of the alternatives until
the bodies it needs are ready.

## Two kinds of fact content: cumulative and replacing

`FactKey::is_cumulative` declares each fact's content algebra. `ReturnType`,
`ReturnForInputs`, and `ActivationInputs` are **cumulative**: their `World` stores maintain a
join, so content only grows between ground shifts. The one exception is
knowledge: a publisher that learns it no longer feeds an activation withdraws
its row (*Retraction and preservation*). Every other
fact — `LoweredBody`, for example — is
**replacing**: a publisher's latest conclusion simply overwrites the fact's
current content.

`NameableModules` is a fact about the whole compile, and `Raisable(root)` a fact
about one root's program, rather than about one function. Any activation's
analysis adds to them (`World::note_nameable_module`, `World::note_raisable`
into the activation's own root), and the analysis lists the fact as changed when
it added something, so every reader runs again. `Raisable` adds a shape only
when it changes what a handler reads, so a shape already covered is no news. `World` holds each as a set
that only grows (`NameableModules` is ordered by name); nothing removes an entry. `Raisable` is described in
[exceptions](exceptions.md).

An incoming executable input slot holds the union of its publishers’ source sets.
A first contribution from a publisher can extend that union directly, even
when its job finishes with an exact replacement. The store keeps the publisher’s
own entry so that a later replacement or withdrawal can rebuild the union from
the sources that still stand. The first publication of an empty set establishes
a readable slot.

### Absence is bottom

For a cumulative fact, a `Current` reader reads absence and bottom alike: the
store maintains a join, a join has a bottom, and the empty join gives what an
absent key gives. The two are still told apart where the answer is read: for a
return the bottom is `PathResult::NO_PATH` (the join of no paths, a proof that
nothing returns), and `World::activation_return` answers `None` while nothing
is published and `NeverReturns(NoPath)` once a claim at bottom is. Neither
holds a value, and neither is an unknown. So a first claim that carries
no content — `analyze_activation` claiming `ReturnType` on a run none of
whose reached paths saw an unknown, but whose body answers nothing (every
path a dead end) — announces a publisher and moves nothing. It is minted at
revision **0**: present, at bottom, no content movement
(`facts::appearance_revision`), and `None` <-> `Some(0)` is not a content
change in either direction (`FactChange::content_changed`). `Current` readers
stay asleep; a `Current` wait becomes satisfiable, and a job parked on a
`Settled` wait proceeds on the readiness edge. The first claim that carries
real evidence is an ordinary ascent, from 0 to a fresh revision. A run that instead reaches an unresolved call site or
an awaited callee (`reached_unknown`) claims nothing at all: an unknown
absorbs the return, so neither a bottom claim nor a content one is made, and
the previous claim, if any, simply stands (`jobs/semantic.rs::analyze_activation`).

A replacing fact arrives with content at a fresh revision and wakes its
readers. The existence facts
(`Activation`, `Executable`) are the same: their readers are gated on presence.

### Ascent and ground shift

The fact table classifies each publication transition while it still knows
whether a publisher updated, rebased, or withdrew. `FactChange` carries that
closed `ContentMovement` to the scheduler; the scheduler routes the movement
and never reconstructs its direction from revisions or key shape:

- **Ascent** — a first appearance carrying content, or growth of a cumulative
  fact from an unshifted publisher. Readers re-run and join. A cumulative
  fact's first claim at BOTTOM is not here at all: it is presence, not content
  (see *Absence is bottom* above). This is the within-epoch
  chaotic iteration: monotone transfers over finite chains converge to the
  unique least fixpoint on any fair schedule, so wake order is performance,
  never correctness.
- **Ground shift** — a retraction, a replacing fact's content change, any
  change concluded by a rebased publisher, or a changed contribution
  withdrawal even when another publisher keeps the cumulative fact present.
  Each reader's claims go unsettled, the reader is flagged **rebased** and
  re-enqueued. A rebased job's next conclusion replaces its cumulative store
  values instead of joining (the only narrowing path) and its changes
  propagate as shifts in turn; an equal withdrawal or recomputation reports
  no content movement, so the shift cone is exactly the set of jobs whose
  recomputed outputs actually differ — narrowing keeps today's minimal-rerun
  incrementality.

Satisfying a wait is never a shift: a waiter has not consumed the fact it
waits for, so it runs as an ascent. A job that also read the fact is a
subscriber, and hears the shift that way.

The revision is a change token, not a content hash: stores report `changed`
only on real content movement (equal joins and equal withdrawals are quiet),
and `ContentMovement` determines whether subscribers ascend or rebase. The
revision pair records that content moved; it cannot say in which direction.

A revision names one content for the life of the table. Every fresh revision
comes from the table's one counter (`facts::Revisions`), so no fact ever takes
a revision any fact held before, even after a retraction has forgotten its
slot. A reader that recorded the revision it read can therefore decide whether
that content is still current by comparing revisions: the product memo does
exactly that (`pull::reconcile_fact_movements` marks a reader dirty when a
recorded fact moves and refreshes it when the fact returns to the recorded
state). Were a re-published fact to restart its count, its new content would
match the old revision and a stale product would be refreshed as current.
Only the bottom revision 0 repeats, and it carries no content. The numbers
mean nothing beyond identity: a test asks how many contents a fact took
(`drive_harness::RevisionCapture`), or compares with a revision it recorded.

`ContributionMap` spends work in proportion to what changed.
`JoinContribution::join_assign` answers whether the value it joined into
changed, and every implementation answers it. A publisher's entry that did not
change ends `apply` there: the key's contributors are not folded again and
nothing is compared, because the aggregate is a function of the contributors.
An `EXACT` join widens the aggregate in place and uses the same answer. A fold
that does run goes through `JoinContribution::join_all`, which
`ActivationInputAlternatives` overrides to rebuild its rows once instead of
after every contributor; the budget is applied to the whole antichain by that
one rebuild, so a fold collapses the same rows however it is batched.
`ContributionReplace::refolds` counts the keys a conclusion folded again; the
activation-input count is `activation_input_refolds` on `JobCompletion`.

### Retraction and preservation

Retraction-by-omission is sound only where a publisher's silence about a key is
KNOWLEDGE. For `analyze_activation`'s callee `Activation` claims it is not: a
callsite whose target evidence is still climbing names no callee, and reading
that silence as a withdrawal retracts a fact that is still true. A NON-rebased
`AnalyzeActivation` conclusion therefore keeps every `Activation` claim it did
not re-emit (`World::preserved_analysis_claims`), exactly as its
`ActivationInputs` contributions ride
`ContributionMap::conclude_preserving_frontier`. Silence is not the only
thing it knows. A resolved callsite that now names a different activation
supersedes the old one, and an activation nothing claims is retired (below) and
withdraws every row it published; both name the callees whose claim and row
leave (`JobEffects::withdrawn_activations`). A rebased conclusion's rows replace
rather than join. A (publisher, callee) pair withdrawn once and added back is
never withdrawn again, so a callsite whose targets move back and forth cannot
make a row come and go forever; `World` owns that record and each refusal is
the event `fz.compiler2.activation_inputs.withdrawal_refused`. A preserved claim is RE-LISTED, never re-published: its revision does not move, its stored
value is untouched, and no `Current` reader wakes (a readiness flip on a
re-listed key is representable and reaches only jobs parked on a `Settled`
wait). One
side effect is real: re-listed `Activation` keys pass
back through the completion's frontier harvest, so an unsettled callee is
re-noted on every preserving conclusion — bounded, and retired by the drain
pass's has-run guard.

Withdrawal is scoped, not lost. A REBASED conclusion re-derived every claim from
ground that actually shifted, so what it omits is genuinely refuted and ordinary
replacement retracts it — that is how redefining a body prunes the callees it no
longer reaches (`pipeline.md`, *Redefinition retracts by ownership*).
`Activation` is claimed by EVERY caller that reaches it, and each caller's claim
is withdrawn only by that caller's own rebase, so preserving one publisher's
standing claim never resurrects another's: the fact retracts exactly when the
last publisher with an unrefuted claim lets go.

A rebased conclusion re-lists its claims for a second reason, not just to
preserve unrefuted ones: `World::standing_claims_and_reads` re-lists BOTH the
claims a job already holds AND the reads standing behind them, because a
concluded run replaces both outputs and reads together. Omitting the claims
silently retracts them; omitting the reads leaves the claims subscribed to
nothing — and a publisher whose only read is an absent fact is quiet, so the
claims would settle from amnesia rather than from genuine finality. Re-listing
both keeps every claim published at its own revision under the subscriptions
that actually derived it.

## The publisher is the job's derivation

A job run may conclude more than one derivation. A `Derivation` is
`(Job, DerivationKey)`: the job that ran, and which answer of that run this
is. `DerivationKey::Job` is the run's own answer — the one its standing waits
leave unfinished. Other keys (`Module(ModuleId)`, `Struct(ModuleId)`, `Function(FunctionId)`, and,
reserved for future publishers of the same shape, `Activation`/`Executable`) name an
answer the run reached on the way to its own conclusion. Reads, claims,
dirtiness, rebase flag, and finality are all per derivation, not per job: two
derivations of the same run can be clean and dirty at once. The agenda and
standing waits stay per job — a job's run is one unit of scheduling even when
it yields several answers.

The scope walk (`source_publish.rs`) is one publisher that reaches more than
its own answer: `ScopeSession::define_source_function` records a
`Function(f)` derivation as soon as it defines each function, carrying the
reads accumulated up to that point (`ground_derivations` in `jobs/source.rs`
splices in the reads the scope walk's own job had before the walk began, so an
answer that read nothing downstream still stands on real ground rather than
looking quiet by omission). Each module the walk itself indexes is a
`Module(m)` answer in the same way (`ScopeSession::answer_indexed`): an
implementation it registers, and a module written in a protocol or an
implementation or made by a macro, which no file's indexing reaches. The
answer holds `ModuleIndexed(m)`, `NameableModules` and, for an implementation,
`ProtocolImplProviders(protocol)`. Code that runs further down the same body
reads those facts settled, so it can call the module or go through the
implementation while the body around it is still being defined (fixtures
`02628`, `02629`). A module's answer leaves out what the values the body has
computed came from (`ScopeSession::ground_of`): no module or implementation is
named or written by such a value, and a value computed by calling a protocol
reads `ProtocolImplProviders`, so an implementation standing on the values
above it would wait on itself (fixture `02632`). A function's answer keeps
them, since an attribute or an `unquote` can put one in it. A module's
`defstruct` is its `Struct(m)` answer, holding `StructDefined(m)`. When the
field list is written out, the walk publishes it with the names the body
reserves, before any code runs, so a call of a protocol can use an
implementation for the module's own struct (fixture `02633`). A field list that
computes is published where the walk reaches it, on the values it read. When the walk later blocks on something further
down — an item-macro expansion, say — `blocked_effects` carries every
derivation reached so far out with the job's wait.
`World::complete_job_with_external` always
appends the job's own `DerivationKey::Job` derivation last, carrying the
ordinary `JobEffects::{reads,outputs,changed}` exactly as before; a job that
answers one question per run only ever has this one derivation, so its shape
is unchanged.

A run's conclusion replaces reads and claims for each derivation it concludes
this time (`concluding` — every derivation except the job's own while the job
is still waiting); a still-waiting job's own derivation extends instead,
exactly as *Waiting extends, concluding replaces* describes below, now scoped
to the one derivation that wait belongs to. A run also retracts by complete
re-listing at derivation grain: `Scheduler::complete_ordered_with_external`
compares what the job owned before this run (`DependencyIndex::derivations_of`)
against what it lists this time, and any derivation it owned but did not
re-emit is unreached — retracted outright if the job concluded, or left
standing and dirty if the job is still waiting on something else. While dirty,
the omitted answer retains its revision and input subscriptions. Withdrawing it
on conclusion releases those subscriptions. The scope
walk's re-derivation of a shorter function list (a definition dropped by a
rebase upstream) retracts exactly the `Function(f)` derivations it no longer
reaches, the same way an ordinary job's shrinking output list retracts a fact.

`DeriveRuntimeDemand` is the other. When its run concludes, the sources it
records for each input slot (`IncomingInputSlot`) and the demand it sends a
callee that names no reads of its own (`RuntimeDemandInput(callee)`) stand on
everything the run read, which is what the job's own derivation does, so they
are facts of that derivation. A send that names the reads it stands on
(`JobEffects::send_reads`) is a `DerivationKey::Executable` answer of its own
(`split_runtime_demand_sends`), so a caller's demand on a callee does not rest
on that callee's reply, and an acyclic program's demand settles as it is
published instead of waiting for the drain to break a read cycle. While the run
waits, the sends and slots stay with the job's own derivation and extend like
any other claim. Each `work_graph.applied` completion event carries
`derivations` and `reads_handed` (reads counted per derivation), the volume the
World takes per completion, and `activation_input_refolds`, the activation-input
keys whose contributors the completion folded again.

Source-publisher jobs follow this rule with typed `SourceOwner` keys; exact
text provenance stays in `SourceVersion` spans rather than becoming a second
publisher identity. See
[`quoted-source`](quoted-source.md#source-identity-and-provenance).

Cumulative-claim discipline (`ContributionMap`, `preserved_analysis_claims`,
`activation_input_contributions` — see *Absence is bottom* and *Withdrawal is
scoped, not lost* above) is unaffected: apart from `DeriveRuntimeDemand`'s
concluded sends and input slots above, those contributions are owned by a
job's own run, not split per derivation, because the jobs that make them
(`analyze_activation` and friends) answer one question per run.

Each fact use wakes a subscribed job once. Distinct causes retain distinct
`Wake` records, including attempts to enqueue an already pending job. The records attribute the work to the job and exact read or wait that
caused it.

## One job, several facts

One job may own more than one fact when both follow from its answer.
`Job::AnalyzeActivation` walks one activation's dispatch-reachable clauses
and publishes `ActivationAnalyzed` and `ReturnType`. The same walk stores
each call's targets in its summary. Executable facts wait for the analysis
to settle before reading those summaries. A type change in a summary
requires no separate target revision.
`World::demand_fact_producer`
maps every one of those keys to the one job, exactly as `Activation`/
`ActivationInputs` both map to `SeedActivation` when that job is their
producer at all (see *One activation, one existence producer*).

### Guarded returns

When a recursive activation analyzes disjoint input rows, each row carries its
own return evidence. A call uses that evidence only when a live row covers its
arguments in the callee's parameter frame. The caller records a dependency on
`ReturnForInputs` when that projection differs from the whole return. A caller
without a covering result reads `ReturnType`. Backend consumers also use that
whole projection. Publication keeps the row answers separately and builds the
whole union when it is read. Subsequent publications compare it only once a
whole-return reader has observed it.

A row can disappear as an input fold grows. Its old return ceases to certify
calls on that row immediately. If a reader still depends on the old key, the
activation publishes the transition to the whole projection on that key.
The outstanding dependency keeps the claim alive until the reader reruns.
The retired claim carries no separate return value.

## One activation, one existence producer

An activation's existence facts have exactly one producer, and which job that
is depends on how the key was reached. A root entry is `SeedRoot`'s: it
publishes `Activation`/`ActivationInputs` for its entry from the root's own
input. A callee reached over a call edge is its CALLER's: `analyze_activation`
publishes `Activation(callee)` and contributes the callee's input row, and
withdraws both only on a rebased conclusion. For a seated callee, a rebased
run that no longer claims it withdraws the row with the claim
(`world::claims_a_rebase_drops`); an unseated callee keeps its row, because
`seed_activation_producer` would hand a key with no row to `SeedActivation`.
`Job::SeedActivation` owns the
third case and only the third case -- an activation the runtime-demand
frontier minted from a callable surface (`jobs::runtime_demand`), which no
analysis ever walked and no caller ever claimed. It reconstructs the inputs
from the key's own arrow, which is the truth only there.

`World::seed_activation_producer` (`drive.rs`) is where the map states this:
`SeedActivation` answers a demand for `Activation(k)`/`ActivationInputs(k)`
only while `ActivationInputs(k)` has no publisher and `k` has no seat. A seated
key is a caller's discovery by construction (only a call between members of a
cycle seats a key), and its arrow leaves the slots its cycle supplies
unstated, so the seed is never offered it. Once something else
supplies them, seeding could only overwrite another publisher's evidence with
a reconstruction -- and, because the reconstruction is unconditional, undo
that publisher's own withdrawal of the key, so no retraction of a
caller-discovered activation could ever stick.

The other half is `analyze_activation`'s own gate: an analysis whose
`Activation` fact is absent CONCLUDES rather than waits. Nothing claims the
key, so there is no producer for a wait to name; the run records the read
(the unconditional-read rule above), so a first or later claim wakes it, and
it re-lists its standing claims and reads (`World::standing_claims_and_reads`,
see *Retraction and preservation* above) so a conclusion reached with no
ground under it retracts nothing it never refuted.

## Groups

A recursive answer is found by a climb: each job of a cycle re-runs as the
others' answers grow, until nothing moves. Between two steps no job of the
cycle is queued, because the next step is started by a wake and not by a
standing wait, so "no publisher is queued" is true at every rung. A reader
outside the cycle that took that for conclusion would read every rung it
happened to see, and each rung keys work of its own. A **group** names the
jobs of one climb so that readers outside it hear one answer.

- **Formation.** `Scheduler::partnership(producer, reader, joins)` is the
  partner question `World::answer_use` asks. A job is its own partner.
  Otherwise the two are partners when the producer waits on the reader through
  standing waits, and the question then adds the reader, the producer and
  every job on the wait path between them (`Groups::wait_path`) to `joins`
  (a `PartnerJoins`). The question is pure: it changes no group, so every
  answer of one pop is given against the same group state, whatever order the
  reads and waits are asked in. A pop asks all of its `Concluded` reads and
  unheld waits, then `Scheduler::join_partners` puts the union in one group,
  merging each group any of them already belongs to. Within one
  search, entries into the same foreign group share a reverse member iterator.
  The most recent entry reaches the remaining members first, preserving which
  path forms the group even when the search reenters it. A group that
  already holds a job of the path counts as one node, however far along the
  path it sits: a wait on any member reaches every member. A body keeps the
  joins its questions add in its own `UseCollector` and commits them with its
  reads and waits (`into_reads_waits`), so a walk that is given up forms no
  group. Membership is by run identity, so every
  answer a job owns belongs to its group. Partner detection is asked through a
  shared reference, and joining takes one too, so the groups sit behind a
  `RefCell` in the scheduler.
- **Inside a group, nothing changes.** Between two members `partnership` is
  `waits_reach` (the producer reaches the reader through waits), and a fact
  that is not a partner's is concluded for a member when it is locally
  settled. Reading every in-group answer as a partner would key a fresh
  activation for each unfinished step of a climb, and each of those would join
  the group and climb in turn.
- **Open and closed.** A group is open from formation and whenever a member is
  enqueued (`Scheduler::enqueue` and every wake). At the end of a completion
  the completing job's group closes when no member is queued and none has
  standing waits. Closing reports, in one more dispatch, each fact a member
  publishes that is now concluded and that a job is parked on a `Concluded`
  wait for, so a reader outside the group waiting on it wakes once. No pass
  looks at every group: the group of the job that completed is the only one
  asked. A fact slot carries no held flag.
- **Concluded, for whom.** For a reader outside the publisher's group a fact is
  concluded when it is locally settled and no publisher's group is open
  (`Scheduler::is_concluded`, behind `World::fact_is_concluded`). For a member
  of the publisher's group it is concluded when it is locally settled
  (`Scheduler::is_concluded_for`). A `Concluded` wait is still woken the
  moment its fact is locally settled, which is how a reader that parked before
  a cycle closed learns the cycle exists; the reader's next run asks
  `answer_use` again and, if the group is open, parks again. The wake test
  (`dependency_satisfies`) is that weaker, group-blind settledness on purpose:
  waking a parked reader only once `is_concluded_for` holds for it leaves
  the drain ending in `internal/unresolved-wait`.
- **A join wakes the members it satisfies.** A join or merge can make a fact
  concluded for a job that is parked on it with no fact changing, so no change
  announces it. That happens whichever end of the wait moved: the reader into
  the publisher's group, or the publisher into the reader's. `Groups` records
  each job a join or merge moved, and the completion that follows
  (`Scheduler::wake_moved_waiters`) looks at every moved job and every job
  parked on a fact a moved job publishes. It wakes each one whose `Concluded`
  waits all hold for it (`is_concluded_for`) and whose other waits are
  satisfied, through the same `wake_if_satisfied` that a changed fact uses. A
  job still missing another answer stays parked.
- **Quiescence.** A publisher in an open group counts as dirty in
  `quiescent_cone`: the drain arbiter does not certify a fact whose cone holds
  one, because the group is still climbing.

## Three questions a fact answers

Content, cleanliness, and finality sound like one idea. They are three, asked
of the same slot and answered separately.

- **Current content** — what the fact says right now, gated by `revision()`.
  A `Current` read takes the answer that stands.
- **Local cleanliness** — `is_locally_settled`: present, and no publisher is
  queued to re-run or paused on a wait. This is one hop. It says nothing about
  whether the publisher's own inputs have stopped moving.
- **Concluded** — `FactUse::Concluded` asks local cleanliness of a reader: it
  sees an answer only once no publisher is still deriving it. Content that
  moves while a publisher is deriving reaches `Concluded` readers when the last
  such publisher concludes, as one movement
  (`FactSlot::movement_for_concluded_readers`). Concluding again with nothing
  moved satisfies a `Concluded` wait and wakes no other reader.
- **Transitive finality** — `is_settled`: locally clean, AND no publisher is
  itself reading a fact that can still move. This is what `FactUse::Settled`
  projects, what the public stream's `settled` bit renders, and the only
  meaning of "settled" in the engine. `Settled(F)` means F's upstream cone is
  quiescent.

Finality is dependency STATE, maintained edge-triggered — never a pass, a
sweep, a group inventory, an epoch object, or a root scan. The reader state and
claim state share one publisher identity:

    read_finality[publisher]        Pending(count) or Quiescent(count), tracking
                                    that job's actual unquiet read uses
    slot.unfinal_publishers         publishers whose reader state is Pending

An absent reader entry means zero unquiet reads. Replacing a job's reads
recounts them and removes any old quiescence certificate. Exact quiet edges
decrement the count; an unquiet edge increments it and revokes certification.
A change in effective finality reaches every output of that job. A fact whose
quiet state flips propagates on.

Every wave is sign-uniform — a fact that just went unquiet can only make readers
unquiet — so each node flips
at most once and the walk is exactly the affected cone.

Reading an ABSENT fact makes no reader unfinal. Nobody is deriving it, so
nothing about it can move on its own; a reader that concluded while it was
empty wakes on the fact's first CONTENT movement, which is a content change
like any other. Once someone claims the key, the ordinary rules take over: a
claim from a publisher that is still deriving makes the fact unquiet, and that
reader unfinalises through the same wave as any other reader.

A readiness-only change (a fact losing or regaining finality with the same
content, at an unchanged revision) reaches only the jobs PARKED on a `Settled`
wait for it: they proceed once it is settled (`wake_satisfied_waiters`). A
completed `Settled` subscriber is neither enqueued nor dirtied, because
re-running it would read the same content it already holds. Routing the flip to
`Current` subscribers would recompute formulas whose input content never
moved; `compiler2_scheduler_readiness_only_movement_evaluates_nobody` holds
that line. A content movement still enqueues every `Settled` subscriber.

### The drain arbiter

Counting cannot finalize a CYCLE. Take `A <-> B`, each fact published by a job
that reads the other: once both publishers are clean, A's count still holds B
and B's still holds A, and no local rule can lower either. The counts are
correct; the fixed point they describe is wrong the moment nothing is left to
run.

So at a drain — and only at a drain — the agenda decides. With no pending job,
the only publisher that could still move a fact is one paused on a wait, and a
paused publisher cannot run until something wakes it, at which point its claims
dirty and its readers unfinalize through the ordinary path. A locally clean
publisher says nothing about the publishers it reads through, though: a dirty
publisher several hops down looks the same, from the fact's own slot, as a
settled cycle, until something actually walks the reads. So the drain arbiter
walks the fact's transitive read ground and refuses to certify while it finds a
dirty publisher there, or an external product beneath it that is unsettled.
Only a cone with no dirty publisher and no unsettled external product in it is
final, discharging the transitive rule that holds DURING the ascent.

`Scheduler::settle_quiescent_ordered_with_external(facts, external, ctx)` is
that discharge, and it is
demand-driven: it walks from the exact settled questions something is actually
asking — the blocked waiters' own settled waits (`World::settle_quiescent_waits`)
and one product evaluation's exact prerequisite set
(`product_drive::drive_product_fact_waits_with_sessions`). A product producer
names every prerequisite it can identify in the same evaluation, and the pull
driver presents that set to the arbiter atomically; serially arbitrating the
members would turn one semantic barrier into multiple public readiness steps.
Arbitration starts only from those requested facts, but the walk that proves
one of them final visits every unquiet fact in its transitive read ground, and
the same argument proves each of those final too. The walk checks each publisher
once, however many of its facts the cone holds (a publisher is dirty or in an
open group, or it is not), and returns the distinct publishers it checked. The
scheduler certifies the whole walked cone together, not only the fact that was
asked — leaving a proven member uncertified would only re-arbitrate it at a
later drain and wake its readers again. It certifies those publishers in
semantic order, which fixes the order of the emitted changes; for each, the
scheduler records quiescent certification while retaining the actual
unquiet-read count, and clears that publisher's unfinal claims through its existing output
frontier.
Other publishers of a shared output still control their own claims. Ordinary
quiet propagation carries the resulting readiness edges to readers.

A job's co-outputs are one conclusion over the same reads, not separate
arbitration requests. Certifying the publisher's finality state together with
its claims ensures that a later
quiet-to-unquiet input edge revokes certification and unfinalizes all of them
again. The real count still includes previously licensed unquiet reads, so
their later quiet edges cannot cancel a different outstanding dependency.
No value or revision changes during this certification.

Drain finality is optimistic in exactly the way settledness has always been
optimistic: a reader that acts on it may see the cone move again later, and it
re-wakes through the normal movement path. The flips are published as
`fz.compiler2.work_graph.quiesced` (`.agents/docs/telemetry.md`) so the settled
bit never changes without an event on the stream to name it. The event's step
carries `publishers_checked`, the number of publishers the arbitration's cone
walks checked, so a walk that revisits publishers shows up as a count above the
distinct publishers certified.

Dispatching a wave sends a readiness-only change (no content or concluded
movement, the fact not newly present, no new conclusion) whose fact has no
`Settled` waiter straight to the moved keys, without the typed queue. The
bypass is exact because dispatch only removes waiters: a wake takes the waiter
out and enqueues its job, and nothing in a wave adds a wait, so a fact with no
`Settled` waiter cannot gain one before its change would pop. The change still
appears in `changed` and its key in `movements`.

## Wake order is not correctness, but it is reproducibility

"Any fair schedule reaches the same fixpoint" is a statement about fact
CONTENT. It is not a statement about the artifact. Two things downstream read
the schedule itself:

- the type interner mints ids as arena positions, so the order fresh types are
  first requested IS their numbering;
- a keep-first merge keeps whichever conclusion arrived first.

So a hash-random wake order publishes a different `BackendProgram` for the same
input — same structure, different `Ty` ids — while every fact is correct. Each
owner therefore makes unordered membership typed and explicit before the next
mutation boundary:

    job emits outputs (Vec, source order)
      -> dedupe_job_facts                  keeps order (OrderedSet, not HashSet)
      -> FactReplace::output_keys          keeps order
      -> DependencyIndex::outputs          keeps order
      -> mark_dirty                        iterates in that order
      -> pending_changes                   queued by typed key; drained smallest key first
      -> DependencyIndex                   typed job order
      -> job order                         -> intern order -> Ty ids

`FactChangeQueue` (`crates/fz-engine/src/scheduler.rs`) is the pending queue of one dispatch wave: a
binary heap that pops the smallest typed key, and among equal keys the newest
arrival. Dependents append movements while the wave drains, and each pop costs
comparisons in the log of the queue length.

`OrderedSet` keeps its members in an order vector and answers membership by a
linear scan until it holds more than 12 members, then by a hash index (members
are `Hash + Clone`); the index never orders anything. It still preserves source
emission and membership, but insertion
order is not semantic identity. `DependencyIndex` orders subscriber, waiter,
reader, and unresolved-job waves with the World's typed job relation.
`ContributionMap` likewise orders every touched/next key wave before
joins can allocate. Losing owner order at any mutation boundary is sufficient
to move the first divergence downstream.

Two approaches that look like cures are not. Sorting needs a comparator that
does not itself depend on what is being minted; a Debug-text sort fails this,
because the text it sorts by already encodes the unstable ids it is meant to
fix. A global after-the-fact renumbering pass over the interner is worse: it
is a barrier that needs the whole arena, it invalidates `Ty` as a stable
handle for every memo keyed by it, and it leaves the work order
nondeterministic while making only the ids look stable — hiding the defect
instead of removing it.

The same rule holds inside one job, where job order says nothing: a loop that
interns as it goes numbers types in the order it visits. Such a loop runs over a
collection that keeps the program's own order:

- an executable's callsites are an `IndexMap` in the order the body walk reached
  them (`settled_callsites`, from `ActivationAnalysis::callsites`), and so is
  what each choosing callsite reads (`callsite_dispatch_demands`);
- the types a body's runtime demand is projected from are an `IndexSet` filled
  from its values in id order, then from its key slots, callsites and reached
  entries (`prepare_runtime_demand_type_inputs`);
- a spec's variables are a `BTreeMap` by the id each gets at its first
  occurrence, and its bounds, from `resolve_spec` to `ContractArrow::bounds`,
  a `BTreeMap` by variable id;
- a substitution, `Sigma`, is a `BTreeMap` by variable id: `merge_subst_union`
  interns a type for each variable two arguments share.

Three kinds of test hold this. `compiling_the_same_root_twice_runs_the_same_jobs_in_the_same_order`
is the causal one and names the first swapped pair;
`compiling_the_same_root_twice_publishes_byte_identical_backend_programs` is the
end state. The `*_the_same_ids_on_every_compile` tests beside them compare the
whole table of type ids over many compiles, one small program for each kind of
loop above. All compile repeatedly in ONE process, which is what exposes the hazard:
`RandomState` is seeded per `HashMap` instance, so the second compile's maps
iterate differently from the first's.

Activation-bearing identities have one owner-supplied total order.
`SemanticOrd<Types>` compares real fields and delegates activation arrows to
`Types::cmp_activation_ty`. That operation reuses the type store's structural
walk in activation mode: callable arguments, return, then literal; list
emptiness and addressed variable paths remain explicit, and named literals use
immutable owner-registered typed callable identities. It therefore distinguishes lattice
forms that display intentionally merges, including possibly-empty and
non-empty lists, without allocating or parsing presentation text.
`Job`, `FactKey`, `FactUse`, callsites, executables, completion reports,
settled-wait drains, terminal unresolved inventories, product fact waits, and
activation dump/fixture inventories all delegate to that relation. `FactKey` has no
raw `Ord`: only the owning `World` can interpret its World-local type handles.
The generic scheduler and dependency index accept one semantic context whose
`SemanticOrd` implementations own fact and job order; neither
accepts per-domain callbacks or falls back to type ids or hash iteration. Existing presentation
orders remain intact: diagnostics retain their variant-name order, readiness
is a tie-break after fact identity, and settled-wait draining uses that same
fact relation. Only activation-bearing payloads replace raw type ids with typed
structural comparison.

The type store memoizes each activation-order verdict by a normalized
`(low Ty, high Ty)` pair (`Types::cmp_activation_ty`, cached under
`ComparisonKey::ActivationArrowOrder`); asking in the reverse direction reuses
the inverse verdict rather than recomputing it. Descriptors and structural
addresses are immutable after interning, and callable identities must be
registered before comparison and cannot be renamed, so the entry lives for the
owning `Types`/`World` lifetime with no invalidation path. Hit/miss counters
(`Types::comparison_cache_stats`) exist for tests to assert on, not for
production use. ClauseOrder's private storage-canonical relation
remains distinct: it intentionally puts a closure literal before its surface to
group DNF clauses and must not determine activation order.

## The drive loop

```text
while let Some(job) = pop_runnable():
    effects = run(job)              # may return Err -> fatal
    step    = complete(job, effects)
        waiting?  extend reads/claims, dirty every owned claim
        else      replace reads/claims (retraction final)
        replace the job's waits
        classify each change: ascent -> wake; shift -> rebase + wake
        enqueue dependents and dirty their claims
```

`World::pop_runnable` is the one way a job leaves the agenda. A job whose
ground is gone (`jobs::has_lost_its_ground`, see Retirement) leaves it to
retire, whatever it waits on or is gated by. Every other job must pass its
own gates. When the drain queues a job because an input moved and a wait
cannot be met (`StartCause::DeadWait`), it has to run to discover which
dependencies still apply. For example, an edited macro can drop the call
whose return it was waiting for. Checking the old wait again would prevent
that repair from ever taking effect. This retry counts as a revision wake
and names the dead wait.

For ordinary starts, a job whose last
run read an answer at `Concluded` that is being derived again would find it
missing and wait for it (`World::answer_use`), and so would a job whose
standing `Concluded` wait no longer holds for it (`Scheduler::unheld_waits`:
the answering job is the reader's partner, or the fact has concluded for the
reader; a wake asks only the weaker group-blind question). Either waits for
that answer without running (`Scheduler::wait_without_running`) and is woken by
it like any other waiter. After an edit this lets callees answer before their callers walk.
An answer whose producer retired without it will never be published while the
producer's ground stays gone, so it does not hold a reader back
(`World::is_retired_without`, asking `Scheduler::retired_without_for`): the
reader runs and finds it gone.
A job whose run fails changed nothing. The drive stops with the failure, and
the job is set aside with the cause that queued it
(`Scheduler::set_aside_failed`). It runs again in one of two ways. Something
its last completed run read or waits for moves, and it is woken like any other
job. Or a later drive has nothing left to do and its question still stands on
the job (`World::retry_failed`, asking `Scheduler::retry_failed_beneath`), and
the job fails again under the same diagnostic if nothing was corrected. The
walk starts at the facts the drive's products wait for and follows each job's
waits, and its reads that are not quiet, down to the failed jobs. A drive with
no request (`Compiler2::drive`) asks about everything, so it retries them all.
Nothing else starts a failed job: a demand for its answer leaves it set aside
(`World::demand_producer_if_needed`). So a correction that stops reaching the
failed job is enough, and a job the program no longer needs never stops it.

A run that stops to wait reads the text it was walking as well as waiting
(`JobEffects::standing_on`): `ScopeCode` its prelude, `DefineModule` its
`ModuleIndexed`, `ExpandFunctionSource` its `FunctionSource`. The wait may name
something that will never exist, and only an edit to that text takes it away.

**Retirement.** A job whose ground is gone concludes without running its body
(`jobs::run`, `retire_ungrounded`). There are three grounds: a job about a
source text another has replaced (`Job::source_was_replaced`), a job on an
orphaned generated lambda, and an activation no caller claims (its `Activation`
fact is absent). The unclaimed activation's `AnalyzeActivation` retires. A job
about one of its executables (`DeriveExecutableFacts`, `DeriveRuntimeDemand`,
`DeriveTransportInputs`, `DeriveTransportReturn`, `DeriveTransportBody`, a
callee's `DeriveExecutableReach`) retires when the activation also needs a claim
(`Job::lacks_its_claim`, `World::needs_a_claim`): it has no input types of its
own, because its key leaves a slot to its cycle and no caller's evidence
supplies it. A key that names its inputs is the truth by itself, and its
executables stand without a caller. Whoever needs the executable facts of an
activation that waits for its claim asks for the claim before the analysis
(`derive_executable_facts_gates`, `World::awaits_its_seed`), so a stale reader
waits on the claim and does not ask the retired analysis to run again. The
completion goes through `World::complete_job` like any other, with
`JobEffects::retired` set.

A retirement is a known answer, not a silence. The engine records it
(`CompletionEffects::retired`, `DependencyIndex::is_retired`), and every fact
the retired job answers and does not publish is known not to exist
(`Scheduler::answered_absent`). A standing wait on such a fact is met, so the
waiters wake (`wake_waiters_on_retirement`, found by walking the blocked
jobs' waits for that answerer) and, about the same unclaimed executable,
retire in turn: the cone of transport jobs a retracted root left behind
unwinds. Absence follows the group rule a published answer does
(`Groups::withholds_from`): a member of the retired job's group hears it at
once, any other reader when the group closes, and the close releases it. A
conclusion that merely did not publish a fact has not answered it, since a
partner still climbing may publish it next. A retired runtime-demand job withdraws its demand
for transport and concludes `RuntimeDemandInputs` as asking nothing of any
input: nothing claims the activation, so that answer is known, and a demand
still waiting on it (one an edit has not yet re-derived) hears it instead of
waiting on a producer that never answers. It keeps a read of its activation so
a new caller can wake it. Readers can recompute against their current callees. A retired activation
analysis re-lists its standing claims and reads. A claim on a callee it no longer feeds leaves
(`JobEffects::withdrawn_activations`), and the callee, unclaimed in turn, is
retired when its wake arrives. A retirement is neither a derivation nor a read
served to a body: `JobCompletion::derivations` and `reads_handed` are 0 and
`retired` is true. Each one is reported once as `fz.compiler2.job.retired`,
carrying the job and its `reason` (`replaced_source`, `orphaned_lambda` or
`unclaimed_activation`).

### One drive per build

`product_drive::agenda::run` owns job execution, product selection and
quiescence for a standalone drive or a backend/native root request. A retained
root first applies queued source edits. A newly submitted root starts with its
entry product. Each product pull uses the memo for its scope. Macro roots use
their own backend sessions and schemas use the shared program session.

`Traversal` holds the current product, its wait frames and the index of the
next fact prerequisite. When a macro needs a helper's settled return, its
traversal can run a ready job or demand the fact's producer. If it is still
blocked, the session is released and the drive keeps the traversal. It can now
serve another root or schema. The cursor becomes runnable when the fact reaches
the requested readiness, the external product settles, or an observation in
the memo invalidates its wait frames. Resuming continues at that cursor.
When a recursive group publishes a parked intermediate owner before its
frame resumes, the traversal releases that owner as a completed member.
It checks the memo's current readiness first. Dirty owners still pull
normally, and the requested root still returns its product to its caller.

A first fact revision wakes each pending reader that observed the fact's
absence. The reader's own product remains unanswered, so pending dependents
can keep that observation until the product settles. A change to an observed
revision invalidates the reader and its pending dependents. When a reader
has both kinds of observation, invalidation takes precedence.

When jobs and product requests run dry, the drive demands the primary
traversal’s prerequisites before arbitrating. A demand may park a producer
on a settled question without queuing any job. The drive asks the graph about
the jobs' standing waits and the settled facts awaited by its traversals.
Readiness movement is published on `work_graph.quiesced`. A terminal stall
uses the traversals' fact waits to connect a waiting module definition through
its macro product to the blocked producer. A completed or failed request
unregisters the frames it owns and restores its retained sessions.

A need starts its producer the moment it is recorded, not when the agenda
happens to run dry. `World::demand_recorded_needs` is the one call site,
reached from `complete_job` right after a run's outputs are applied: it
demands the producer of every fact the completed job still waits on, and the
first analysis of every activation the completion published — root entry or
caller-discovered callee — that has never run (`Scheduler::has_run` skips a
key already run at least once, because the graph's own read/wait
subscriptions carry every later revision from there). `pop_runnable` demands
again for a job it pops before that job's own gates have landed
(`park_on_gates`), and the product pull's fact-wait loop demands its own
waits the same way. There is no drain-time sweep left that walks standing
demand on a timer; when the agenda drains, the drive serves queued requests
and demands the primary product's missing inputs before settling waits.
A demand can register a gate even when it starts zero jobs. For example,
`DeriveExecutableFacts` can park on `ActivationAnalyzed`. The drain must
see that gate so that settling the analysis can wake its producer.
`settle_quiescent_waits` only arbitrates facts that are already quiescent over quiesced ground — it starts
nothing. Demanding a blocked job starts nothing either: its own standing waits
wake it, and every wait it stands on demanded its producer when it was
recorded. The loop ends only when nothing more can be demanded: `Resolved`
(no waiters), or `Unresolved { waits }` (blocked facts with no mapped
producer). A job that returns an error ends the loop as `Fatal { job }`
instead.

Standing waits are kept in the order they were recorded, and the dependency
index does not guess their identity. `DependencyIndex::unresolved` uses the same typed semantic
context as the other fact boundaries. Producer pokes and
the terminal `Unresolved` result therefore inherit one structural order across
opposite type-mint histories. This inventory is only materialized at the
existing stall and terminal boundaries.

`World::unresolved_issue` matches every `FactKey`: waits a user's source can
cause (a module, struct, function, type) become the diagnostic that names it,
and every other kind becomes `internal/unresolved-wait`, so a stalled wait is
never dropped.

A job parked on several facts stays parked until all of them are answered,
so the standing waits include facts that have since been published. The
report skips those: only an unanswered fact is a stall.

A wait on a module or a function the source defines is the compiler's own
wait (`World::source_defines_what_is_awaited`): the thing is not missing, it
did not finish because something it needs did not. `main` calling a module
nothing defines reports that module, and not ``function `main/0` is not
defined``. The compiler's own waits are dropped whenever a wait the source
explains is in the frontier, and speak as `internal/unresolved-wait` only when
none is.

`resolve/unknown-module` is reported at the first recorded reference to the
module: an `import` or `require`, else a use as a struct, else a call that
lowering resolved into it (`World::unresolved_module_issue`).

Before that, the report looks for a module definition that waits on itself
(`definition_cycle.rs`). Code that runs while a module is being defined, such as
a macro its body invokes and everything that macro's compiled program needs,
can call into that module. `WaitForGraph` joins four records: the stalled
waits, the job that produces each fact (`World::fact_producer`), the facts
each suspended product traversal is waiting on
(the traversal’s current wait frame), and the work graph's own answer to why a
wait does not hold. For a `Concluded` or `Settled` wait,
`Scheduler::holding_back(reader, wait)` names the publishers that keep it from
holding for that reader, arm for arm as `wait_holds_for` and `satisfies` decide
it: publishers queued to re-run or paused, publishers whose open group withholds
the fact from the reader, and publishers reading a fact that can still move.
`Scheduler::unquiet_reads` names the reads that make a finished answer unfinal,
so the walk continues through a job that has finished but whose answer is not
final. Both answer in the storage's order, which is unspecified and differs from
run to run, so the walk reads each answer as a set and imposes no order. A
`Current` wait has no holder. A path from `DefineModule(M)` back to
itself is a definition cycle. `WaitForGraph::definition_cycle` walks outward
from `DefineModule(M)` one layer at a time, each layer being the jobs first
reached after that many steps; the layer where the walk first meets `M` again
is the same in any visiting order. The entry is the least job in that layer
that waits on a fact `M` produces, and the exit is the least of `M`'s own
waits that reach it by a shortest path, both by the semantic order `World`
owns (`Job` and `DependencyKey`). When several modules loop, the one reported
is the first in the frontier's order, which the sorted waits fix. The report
names it once, in Elixir's words:
``function `M.f/a` is undefined (function not available)``, at the call into `M`,
with a note naming the macro being expanded. Every other wait whose producer
reaches `DefineModule(M)` is stalled only because of the loop, so it is not
reported. The call's name, arity and span come from the reference recorded
when a call waits on a module that isn't defined yet
(`ModuleReferenceExpectation::call`). The expander records it for a remote
call, and activation analysis records it for a call it resolves to a function
of that module: a call through a capture, a computed module name, or `apply`.
With no recorded call, the report says ``module `M` is not available: it is
still being defined``.

**Errors are not facts.** A job returning `FatalError` aborts the whole drive;
the diagnostic goes out through telemetry. An edit moves one fact at a
time, so in a kept compiler a job can hold one edition's text against another
edition's definitions, and what it would refuse is in neither program. A job
that refuses a program for what it read therefore waits until each of those
facts is settled (`drive::unsettled_grounds`, `drive::refuse_when_settled`).
A field its struct does not declare, and a type a `@type`, `@spec` or
`@callback` names that cannot be resolved, are refused this way; other
refusals abort from whatever the job has read.
A disjoint call spec found during
activation analysis is held by that job until the agenda settles. A rerun
replaces its diagnostics and retiring the job withdraws them. The public
`fz.compiler2.refusal.held` and `withdrawn` events identify
the activation entering and leaving the set of claim holders. The agenda
(`product_drive/agenda.rs`) reports the standing refusals at one place,
`leave`, and `Stop::Product` and `Stop::Fatal` are constructible nowhere else
(the wrapper's field is private to the `exit` module). Quiescence, a failed
product pull, a failed job and either budget all leave through it. At a
`Final` exit (no queued job, no suspended request) the standing refusals are
reported and the stop is `Stop::Fatal` naming the first refused job, ahead of
the failure whose own diagnostic its site already emitted. At an `Unsettled`
exit (work remains) none is reported and the exit emits
`fz.compiler2.drive.failed_unsettled`. While queued source edits are
reconciled before a request (`AnotherPrograms`) the request's own drive
reports. A failed job leaves its own answer unknown, so a job failure is never
a final exit (`Exit::job_failed`): the answer it last published, with any
refusal that answer holds, is not the program's last word. An old activation
may still hold a claim after its caller selects a wider activation. A held
claim is a fault of the activation's own body (`Refusal::Body`) or the verdicts
of one callsite (`Refusal::Call`, one verdict per target the callsite reached).
Only claims supported by the requested root through calls whose every
alternative faults are eligible: a target any arrival of the call admits, a
possible answer that names no target, and a target chosen by narrowing the
call's argument (`CallTargetSummary.narrowed`) are never faults (see
semantic-fixpoint.md).
Closure never masks an error, and
there is no diagnostics fact family to reconcile.

Every drive that stops says why. Asking again without a correction reports the
same error again.

## Gates: starting only once a job's inputs exist

A handful of job kinds cannot conclude anything useful the moment they start —
their very first read is a fact that may not exist yet, and a run that finds
it missing has nothing to do but record a wait and return. `Job::missing_gates`
(`jobs/mod.rs`) names that fact up front, from the job's subject alone, before
the job has read anything. `World::pop_runnable` (`drive.rs`) is the one place
that decides whether a popped job may run: it checks `missing_gates` for
every job it pops and parks a job whose gate is missing instead of running it
(`park_on_gates`), demanding the gate's own producer in the same breath so the
gate's landing wakes the parked job the ordinary way, through
`demand_fact_producer`'s fact->producer map. `World::demand_producer_if_needed`
checks the same gates for a never-run job before it is even enqueued, so a
demand that would only enqueue something `pop_runnable` would immediately
park instead redirects straight to the gate's own producer and is tallied
under `GateExpansion` rather than the calling demand's own reason. Both call
sites consult the one `missing_gates` answer; neither keeps its own notion of
readiness.

Twenty trace kinds declare gates — `SeedRoot`, `DefineFunction`,
`ExpandFunctionSource`, `ScopeCode`, `DefineModule`, `CheckDeclarations`,
`CheckSubmissions`,
`DeriveInputDemand`, `DeriveRecursive`, `DeriveStaticReach`,
`DeriveExecutableReach`,
`DeriveRuntimeDemand`, `LowerFunction`, `DeriveFunctionContract`,
`DeriveStaticCallees`, `AnalyzeActivation`, `DeriveExecutableFacts`,
`DeriveTransportInputs`, `DeriveTransportReturn`, and `DeriveTransportBody` —
each in the `jobs/*.rs` module that owns its body. The three transport trace
kinds use `DeriveTransportLayout(executable, part)` in the scheduler, with
`Inputs`, `Return` and `Body` as distinct keys. They share `layout_gates`,
which names the dependencies for the requested part. Other gate functions
are named `<job>_gates` (`DeriveFunctionContract`'s gate is its function
definition, written in the match itself). An ungated job can start as soon
as something demands its output.

`DefineModule`'s gate is the scope an indexed module is defined in: its
file's `CodeScoped` for a top-level module, its parent's `ModuleDefined` for a
nested one. A module nothing has indexed yet has no gate; its first run asks
for its source (registering a runtime module's file) and waits for the index.
A run that defines the module reads `ModuleIndexed`, the index its definition
stands on, so a later index of the module defines it again. A module written in
a file's text is indexed by that file's `IndexCode` alone; `ScopeCode` indexes
only the modules a macro's expansion makes. A module defined by reading an
index that a still-waiting `ScopeCode` also claimed would wait on that scope,
and the scope waits on the module's definition.

`AnalyzeActivation`'s gate is its function's `FunctionDefined`, its
`EntryDispatch`, and -- for a non-extern, the only kind that gets one -- its
`LoweredBody`. Before this gate existed, a caller's own wait on an extern
callee's `LoweredBody` doubled as an accidental barrier that delayed
publishing the extern's activation until its `EntryDispatch` existed too;
removing that wait (an extern has no `LoweredBody` to wait on) let a called
extern's `AnalyzeActivation` start before its own `EntryDispatch`, block,
and change nothing. The gate holds the job back until all three inputs
exist, the same way `LowerFunction`'s gate holds it back from discovering a
missing `FunctionDefined` by running into it.

Once its own three inputs exist, `analyze_activation_gates` reads the
`LoweredBody` it is about to walk anyway for the direct callees it names
(`keying::direct_callees`, the same `static_edges` walk `DeriveStaticCallees`
runs) rather than deriving a `StaticCallees` fact just to find them. Any
callee whose own module is not yet defined -- not global, not a runtime
module, undefined, and carrying source still to process -- adds that
module's `ModuleDefined` as one more gate, so the caller is held back before
it ever starts rather than starting, discovering the callee's module
missing from inside its own run, and running again once it lands.

A gate is not the same thing as a wait a job's body discovers only while it
runs — a callee reached by walking a call graph, a macro found mid-expansion.
Those stay ordinary `JobEffects::waits`, returned from inside the job after it
has already done real work; a gate is nameable before the job runs at all, so
naming it lets the scheduler skip the run entirely rather than shortening it.

A gate must ask whether its fact is genuinely still missing, not merely name
the fact that would eventually produce it. `World::demand_function_scope`
names the scope fact (`ModuleDefined`, `CodeIndexed`, `CodeScoped`) that would
answer where a function's source comes from, but a module that is already
fully, finally defined without that function still names `ModuleDefined` —
even though the fact is already present and will never move again.
`ExpandFunctionSource`'s gate filters `demand_function_scope`'s answer down to
facts not yet present (`source.rs`'s `still_missing_scope`); once every named
fact is already settled, the gate reports ready, the job runs, and its own
body applies that same filter to fall back to waiting on its own source
directly — the terminal case an unresolvable reference produces, and the
standing wait the drive's unresolved-frontier diagnostics later read to
report the missing definition.

A caller that is not itself a job — the compiler's own entry points
(`submit_root`, `submit_code`, `Compiler2::demand`) and
`Compiler2::run_macro_on_source` — has no `JobEffects` of its own and so no
standing wait the drain's stall pass will keep re-demanding on its behalf.
`submit_code` and `demand` still sidestep gates: they enqueue their first job
directly, the ignition path every entry point used before gates existed,
because nothing else could ever start that job's very first run.
`submit_root` no longer does — a submitted root demands its own `RootEntry`
fact through the gate-checked path (`demand_fact_producer`) instead of
enqueuing `SeedRoot` directly, so "may this job start?" gets one answer no
matter how the job was queued. When the root's function is not yet defined,
that demand redirects through `SeedRoot`'s gate to `DefineFunction`, and, if
the source has not even been scoped yet, one hop further to
`ExpandFunctionSource` — the same chain any other demand for that root would
walk. That one demand call, made once from `submit_root` itself, is enough:
once `DefineFunction` or `ExpandFunctionSource` actually runs it is an
ordinary job with its own waits, and `demand_recorded_needs` carries the
chain the rest of the way to `SeedRoot` as each link's completion publishes
the next. There is no standing root frontier left to re-demand on a timer.
`run_macro_on_source` demands an ordinary gated
fact (`FactKey::FunctionDefined`), so a single demand call may only advance
one gate hop — the fact chain from source to expansion to definition can
cross several — and it repeats the demand after every drive until the
definition lands or a round demands nothing further.

## Product pulls for artifacts

Everything above this section is the scheduler: a push engine that reacts to
fact changes. Building an artifact — an interpreted run, a native binary — asks
a different question: "what is `RootBackendProduct(root)` right now?" That is
a pull, and it uses a separate, demand-driven subsystem layered on top of the
same `World`.

The interpreter artifact path is not a scheduler pass and it does not enqueue
follow-up jobs. `Compiler2::run_root_interp` asks the product driver for
`ProductKey::RootBackendProduct(root)`. Each product producer returns a
`ProductValue`, an exact set of waits, or an explicit `Failed(ProductFailure)`
outcome that the memo never installs.

### The pull driver and product keys

```text
ProductKey =
  RootBackendProduct(root)
  NativeProgram(root)
  BackendExecutable(E)
  AbiExecutable(E)
  ExecutableEffects(E)
  CallableConstruction(position)
  StructSchema(module)

PullWait = Product(ProductKey) | Fact(FactUse<FactKey>)
```

Before the pull stack expands an unordered wait set, product waits retain their
existing product-key order and fact waits use the World's semantic `FactUse`
key. Thus an activation-bearing fact cannot reverse product expansion merely
because its arrow received a different arena handle.

### Executable facts and runtime demand

`ExecutableFacts(E)` and `RuntimeDemand(E)` are direct facts.
`DeriveExecutableFacts(E)`
publishes its World-owned immutable value after settled reads of
`ActivationAnalyzed(E.activation)`, `ReturnType(E.activation)`,
`LoweredBody(E.function)`, `EntryDispatch(E.function)`. `DeriveRuntimeDemand(E)` waits for that fact's first settled value,
then subscribes to its Current content, its exact caller-owned input cell, and
the `RuntimeDemandInputs(target)` sub-facts named by direct or first-class
callable edges. `CallableConstructionTargets(owner, value, surfaces)` supplies the
exact first-class targets of every surface a callable is entered at, in one
answer, however many surfaces there are. Newly exposed local callables extend that finite
keyed read set until it stops growing; there is no function or executable scan.
For a callable with a parameter no visible call typed, the formula also waits
for `UnseenCaller(owner, value)`. `DeriveUnseenCaller` waits for the
`ExecutableFacts` of each executable its walk enters. It reads `RuntimeDemand`,
for the entries that hold a capture, and `ReturnReceivers` without waiting, so
it never waits for the formula that asked it.

When testing a parked job for a wake, the scheduler starts at the last unmet
wait and wraps around the list before admitting the job. A readiness check
that already requested a pending run needs no second admission. Popping or
retracting that entry allows another wake, and replacing the waits starts a
fresh search. Subscriber movements still attribute each changed read.

A job's standing waits are `StandingWaits`: each wait names the job that
answers it, resolved by `World::standing_waits` (`fact_producer`) at the moment
the wait is recorded (completion, `park_on_gates`, `pop_runnable`). The engine
answers which job waits on which from those stored edges: `waits_reach(from,
to)`, whether `from` waits on `to` directly or through the jobs it waits on, and
`Groups::wait_path`, the jobs on such a path (see *Groups*). A wait whose
fact has no single producer blocks and carries no edge. The waits are only ever
walked, never looked up by fact, so `StandingWaits` is a list in recorded order
with no index; building one debug-asserts that no wait appears twice, and the
pop's park builds its waits from `OrderedSet`s so the one fact it can name
twice merges in order.

A wait names who answers it (`Answerer`): a job (`Job`, an edge of the wait
graph), an owner outside the jobs (`External`, a product the pull driver
publishes), or nobody (`Nobody`, a fact with no single producing job).
`World::standing_waits` resolves it when the wait is recorded, for every path
that records one: completion, `park_on_gates` and `pop_runnable`.

A moved fact wakes its subscribers through the ready frontier
(`Scheduler::enqueue_dependents`, `is_ready`). A job is ready when every
standing wait is met. A subscriber that is not ready has its claims dirtied
and is not queued: the waiter path starts it once its waits are met, or a
demand does. A shift also marks its ground rebased, and the mark stays until
the job next concludes, so a blocked job can be rebased.

**A queued job's waits still hold.** A job queued on a `Concluded` wait leaves
the agenda when the fact stops being concluded: when `dirty_claims` flips a
fact from concluded to not, every queued job in the waiter index under
`Concluded(fact)` is removed (`Agenda::remove`; no scan). The job stays parked
on its wait, and the fact's next conclusion wakes it, a member of the
producer's group included. It is parked at that moment, not when it would have
popped (`Scheduler::retraction_waits`): on its standing waits that no longer
hold, then on the `Concluded` answers its last run read that no longer hold for
it and that one job publishes. Its edges in the wait graph therefore exist from
the moment the fact reopens, so whether a reader finds a partner does not
depend on which queued job pops first. The work ledger counts the removal as `retracted`:
`started = ran + reparked + retracted` once the agenda is drained.

**Deadness is decided once, at the drain.** A wait is dead when its answerer is
`Nobody`, or is a job that ended without publishing the fact
(`finished_without`), or is a job whose last run failed, or is a job that is not
queued and is itself blocked on a dead wait or on a cycle of waits
(`is_dead_edge`). An `External` wait is dead when its owner says it has stopped
too (`ExternalDependencyStates::answers_after_drain`). `ProductSessions` says
so: the drive drains only once every product request has stopped on a fact, so a
product moves again only after a job does. While any producer is queued an edge
can come alive again, so deadness is final only when the agenda is empty and
arbitration moved nothing. Then
`Scheduler::start_dead_waiters_ordered_with_external` starts every job that is
blocked, not queued, stands on a dead wait and whose ground moved since it last
ran, in semantic order, naming the dead wait as the cause. Ground moves when a
read the job holds moves (ascent or shift) or a wait it stands on becomes met;
the `moved` index records both, and a pop or a completion clears it, so one
movement starts a job at most once. A met wait matters because the job may take,
on re-running, a path that no longer needs the dead wait. Every candidate is
judged before any starts, so one start never makes another's edge live. During
that judgment all candidates share the dead/live result for each blocked
producer they reach. A new drain judges its current graph afresh. The candidates
are the `moved` jobs, filtered by `blocked` and not queued.

A standing wait can also give an outside reader a path back from its producer,
making them partners while the fact and group membership stay put. When a group
is open, the drain checks for readers parked on a withheld conclusion before
starting dead waits. A reader wakes if all its waits pass both the local wake
check and the same reader-specific check used at pop. A locally settled fact
can therefore wake a partner while an unrelated reader stays parked.

**Aftermath of a drain.** Assertions check what a drain leaves. At each silent
drain no blocked, unqueued job has every standing wait met
(`assert_no_ready_job_is_asleep`, in every build): such a job was never woken
and nothing will wake it. In debug builds the same check finds the publisher of
every dirty claim queued or blocked. The fact table keeps, in debug builds only,
the keys that have a dirty publisher (`FactTable::dirty_claims`), so the check
reads the dirty claims and not every fact: a drive drains silently thousands of
times on a large program. No blocked job stands on a producer that never ran
and is not queued (`assert_no_blocked_job_stands_on_an_unstarted_producer`):
recording a wait demands its producer, and nothing takes a demanded producer
off the agenda without running it. At the end of a drive every blocked job is listed in
the waiter index (`assert_every_blocked_job_is_waited`), so `unresolved` can
name what each waits on.

A callee's `RuntimeDemandInputs` is its answer: how much of each argument it
needs. `World::answer_use` says how a run may use it, as an `AnswerUse`. A
partner's answer, one whose producer is already waiting on this run
(`Scheduler::partnership`), is read `Current`, however unfinished: the two are one
fixpoint (`AnswerUse::Partner`). Any other answer is read only once it has
concluded for this reader (`Scheduler::is_concluded_for`; `AnswerUse::Concluded`; see *Groups*), and until then the run waits for it
(`AnswerUse::Wait`) and the callee is unanswered. `DeriveInputDemand` asks the
same question of its callees' `InputDemand` (see type-specialization.md). An unanswered callee is never read as bottom:

- A run with an unanswered callee is blocked. `DeriveRuntimeDemand` asserts
  that no run concludes without every callee's answer.
- The demand sent down to a callee is withheld while that call's returned value
  reaches an argument of an unanswered callee (`callsite_returns_reaching`). In
  `k(h(1))`, `h` hears from its caller only after `k` has answered.
- The run waits first on the unanswered callees it sent demand to
  (`callees_in_answer_order`). When every unanswered callee's result feeds
  another unanswered callee, they are one fixpoint: each is sent the lower
  bound, and the run waits on all of them while they climb. The caller folds
  the requests it can send into one table. Only a cycle with withheld calls
  needs a second pass to include those calls. With all answers in hand, the
  caller skips the search for calls to withhold.
- A waiting run's own answer joins the one standing
  (`World::extend_runtime_demand_inputs`), and only a concluding run replaces it
  (`World::conclude_runtime_demand_inputs`), the same rule its contributions
  follow (*Waiting extends, concluding replaces*). A re-derivation that waits
  never takes back what its readers already have.
- A call to itself is answered within the run (`derive_up_before_down`), so it
  is not a read. The call reads what the run has asked of such calls so far:
  nothing before the first evaluation's answer, then the join of every answer.
  The run stops at the first answer that asks nothing more, and publishes and
  sends down what that last evaluation computed. What was asked only climbs,
  so the run ends. An answer need not contain the one before it: a reading of
  more than `TUPLE_LANE_BUDGET` lanes is asked for `Whole` (see pipeline.md),
  and a body asked for its argument whole may read only its fields. In
  `f({p, q}, n), do: f({q, p}, n - 1)`, where another clause reads five fields
  of the first half, the swap carries that reading to the second half; ten
  lanes pass the budget, so the pair is asked for whole, and the next answer
  asks only for the two halves. What was asked spans the whole run: when the
  run's inputs grow (a callee's answer is loaded, a construction target is
  resolved) and the derivation is entered again, it starts from what was asked
  under the earlier inputs. It starts empty in every run, since a run never
  reads its own executable's standing answer (`CalleeAnswers::read`).

When different executable keys recur through each other, an unblocked member of an
open group joins its standing input demand into its conclusion. The input-demand
fact and the full runtime-demand fact publish that same vector. This lets two
specializations of one source function settle even when one alternates between
reading tuple fields and passing the whole value at the lane limit.

Stored input answers carry their code submission. If any member has an older
answer when a member runs, the group retracts its input and full demand answers
and resets the contributions its members made to each other's return demand.
The job reports the changed ground in its completion. Other publishers of a
retracted non-cumulative fact follow the usual scheduler admission and wait
rules. Readers can then discover a smaller answer from edited code. A group
that gains an older member through a merge can restart again in that submission.

On the chain `main -> f -> g -> h` that is two runs per caller and one for the
leaf, with no shift wake, and every demand fact settles as it is published
(`runtime_demand_answers_test.rs`). Peer-dependent capture and input
contributions still wait while an exact non-self target is absent. Product
producers read settled full `RuntimeDemand(E)` values through ordinary fact
dependencies; neither demand fact has a product memo entry or bridge.

A first-class closure retains every lexical capture completely, but that
retention joins an available exact target's capture demand in the same formula
step. An absent target input vector is unknown, not permission to publish a
generic callable escape. Available targets contribute without waiting for
other targets or settlement; their missing peers remain ordinary Current fact
dependencies. Retention does not feed Whole demand back into member input
contracts. Members execute only their demanded projections of the one retained
environment.

A retained capture is a value the closure holds, so it is asked for whole
before the boundary rule reads it (`retained_capture_demand`), and a retained
callable is a first-class one: it travels in a lane, built by a construction,
even when no member calls it. In
`fixtures/02498_a_closure_keeps_a_callable_it_captures_but_never_calls.fz`, `g`
captures `sum` and only hands it to a function that ignores it; `g` still holds
`sum`, so `sum` is constructed.

A closure call's runtime demand names its callees exactly. Each target that has
an activation is one `CallableTarget` in `CallableDemand.targets`: the surface it
is called at and the activation that serves it. That is the single record of
which closure meets which argument types. `CallableDemand.unnamed` holds only
the surfaces no target names: the surface of a target without an activation, the
joined actual-argument surface when some target is unnamed or the call has no
targets, and a boundary type's surfaces. `CallableDemand::surfaces()` is every
surface the value is called at: `unnamed` plus each target's surface.

A closure callsite reached down several rows of its caller can settle several
activations of one closure, one per row. `coalesce_call_emissions` keeps every
one of them as a target of the callsite's edge: the edge names each activation
whose `ReturnType` the walk read, so demand derived from the edge reaches all
the evidence the edge's return type was built from. Direct calls are told apart
by a dispatch on the argument types.

A construction's first-class surfaces are the `unnamed` surfaces recorded for it
plus the surfaces of the first-class targets that name it (the targets whose
function is the construction's and whose capture types contain the
construction's, from `callable_flow_edges_for_targets`: a target that two
closures of one function reach names the join of their captures). They join before `ground_dispatch_surfaces`
grounds templates. A construction's capture types are read through the fold its
target's key went through: `ExecutableFacts::folded_capture_types` holds each
local producer's captures folded under the producer's own lambda
(`Types::fold_closure_captures`), so a capture that nests a closure of the same
lambda matches the `fun` the key holds in its place. A construction's direct surfaces likewise include the
surfaces of its direct edges. A closure is therefore compiled only for the
argument types its call sites name: two `Enum.reduce` calls that share a seed
type give the wrapper closure two activations, one per site, and no
`SeedActivation` job, not one per pairing of a closure with another site's
accumulator
(`compiler2_two_reduces_sharing_a_seed_compile_the_two_calls_their_sites_enter`).

Executable-scoped producers ask for `ExecutableFacts(E)`, `RuntimeDemand(E)`,
and every position-owned semantic fact nameable from the key in the same
evaluation (`ActivationInputs` for an executable input; `ReturnType` for an
executable return or return payload). These stay distinct typed dependencies
and distinct readiness changes; the shared prerequisite boundary alone is
atomic.

### One producer per key, one causal trace

The pull driver is the only code that expands a product wait into its producer.
A producer may say "I need `AbiExecutable(E)`" or "I need settled
`ReturnType(A)`"; it may not schedule unrelated work under another name.
The public causal stream records these as distinct operations: `requested`
means the stack asked for a key, `evaluated` means its producer body ran and
names the exact waits it returned, `settled` means a memo value was published,
`recursive_group.published` identifies every actual member of a successfully
settled recursive group. A repeated evaluation retains its prior exact waits
and the positions of the fact movement, settlement/cache hit, displacement,
retraction, or other exact event that triggered it. Each product pull has a checked, nonzero
id allocated monotonically by its retained session, and the producer-running pull carries that same id on
`evaluated`. Exclusive driver ownership and the producer's context-only API
make overlapping pulls impossible; cache requests do not invent evaluations.
Recursive search inside a producer stays within that exact request boundary.
Causality is never inferred from an aggregate or merely adjacent log lines.

### Recursive product groups

Some products depend on themselves through a call cycle, and the pull driver
resolves that the same way for every producer that asks. Cyclic products use
one shared pending-product graph. `ExecutableEffects(E)` is
one ordinary formula over the settled World fact `MaterializedExecutable(E)` and the exact
`ExecutableEffects(callee)` products named by its local call edges. A pending
back-edge lets the generic group query identify the members; idempotent effect
union gives every member the join of the group's local and settled external
inputs without another traversal or fixpoint. Each member's borrowed-parameter
mask is read from its own body, and a parameter handed to a member of the same
group is not borrowed, so no cycle widens toward "borrowed". `RuntimeDemand(E)` is not a
product and never enters this graph; its exact World-fact dependencies converge
through ordinary content-changing wakes. Reach is a fact too, never a product:
`StaticReach(f)` is the set of functions `f` reaches over `StaticCallees`, and
`ExecutableReach(seed)` indexes settled typed calls and includes executable
resolutions carried as callable values. Constructing a function reference adds
its target to the inventory without adding a call edge. For a direct return,
gate discovery and layout evaluation consult reach when the typed-origin order
allows cutting the edge or when the executable return needs cycle membership
to choose its contract. A body position whose edge always stays can read the
callee's interface directly. When reach is needed, transport asks the root entry's graph first. A callable outside
that graph supplies its own seed. The producer reads each visited executable's
facts, so a changed edge reopens the graph. Direct queries omit closure-call
returns. All-call queries include them. The two views share the graph inventory. Component numbers are topologically ordered:
executables in a component reach one another and a later component cannot
reach an earlier one. For a forward one-way query the graph follows edges
until it finds the target component or exhausts the possible paths.

The transport layouts are facts of the same shape. `TransportInputs(E)` is
the layouts at `E`'s inputs, `TransportReturn(E)` the layout at its return, and
`TransportBody(E)` the layouts at every other position `E` owns
(`jobs/transport_layouts.rs`). The body enumerates
its positions from its pruned body and runtime demand. Materialization collects
the positions on both sides of a call when it connects the caller and callee.
It borrows the pruned body to read those layouts and copies the body when it
constructs the materialized executable. The ABI job takes those positioned
layouts from the materialized executable and reads transport facts for any
additional positions it needs. Materialization publishes its map as
`MaterializedExecutable.position_layouts`. The ABI job uses the available layouts
to request callable owners. Once layouts and owners are ready, it groups the
local positions by kind for `AbiReadyExecutable.transport`, preserving semantic
order within each group. To enumerate local call arguments or entry captures,
filter `abi.transport.position_layouts.positions()` by `abi.transport.executable`
and the `CallArg` or `EntryCapture` variant. Both layouts remain available by
position through `layout_at`.
The three jobs gate on
`ExecutableFacts(E)` and `RuntimeDemand(E)`, compute the positions their fact
publishes inline, and read another executable's input or return as one read of
the fact that publishes it, waiting when that has not settled. Returns wait on
each other along return edges that survive the cut. Inputs wait on each other
along the capture inputs of directly called closures, and never on a return; a
closure among its own capture surface is cut at that position, and the drain
names the fact of any wait that never settles. A re-entrant read of a position inside one job is a loud panic. A walk that meets an
edge fact not yet answered waits on it and runs again when it lands. The
input-demand solver's cycle test is a different question and not a reach
fact: `forwarding_reach` (`jobs/keying.rs`) follows only the calls that
forward an input, inside the `InputDemand` job, so it is a subset of
`StaticReach`. A cycle that rebuilds its arguments or closes through a lambda
is a static cycle but not a forwarding one. A
function is recursive exactly when its own `StaticReach` holds it;
`DeriveRecursive` starts once that fact exists. Recursive
`CallableConstruction(position)` products settle their position groups from
external anchors. The transport facts have no
group: they cut their own recursion at recipe construction by asking settled
`ExecutableFacts` call targets through `ExecutableReach` facts (the candidate
return's reach, asked whether it holds the position's own owner), so their
evaluation is a function of settled facts and of interfaces that can settle
without it. An
edge whose callee reaches the owner this way, and whose function id does not
rise, is cut; a grounded closure-call edge has no static edge of its own, so
it asks the same reachability question with every callsite included rather
than skipping it. The group query records the prospective
`current -> dependency` read before borrowing the dependency map, so no graph
copy precedes the one Tarjan traversal that both detects a cycle and returns
the component containing the dependency. It follows the dependencies
of freshly evaluated formulas that completed with unresolved waits and visits
each reachable product once. The current evaluation supplies its reads
directly; every non-current group member therefore has a pending snapshot by
construction. A displaced product's last settled dependencies are retained for
reproduction, not treated as evidence that its new formula is waiting in the
cycle. As an executable-effects formula records its direct callee reads, its
pending component can only grow; it stages the last detected group after the
complete local read set. Hash order may change visitation order, but not the
search counts or component selected from one graph. A settled product answers
a read with the value it already holds, so it waits on nothing and no cycle of
waits runs through it — and a settled product never depends on an unsettled
one, so nothing is missed by not stepping into it.

Graph traversal establishes component membership only. An ordinary producer
completes exactly its requested key; it cannot stage current peers. Its single
completion passes directly to publication without a one-element batch vector.
`ProductReadContext` can stage a recursive component from the current formula
and the other members' actual pending observations. `ProductMemo` typed-sorts,
validates and publishes that group atomically, never a batch across independent
pulls or fact settlements. The public trace reader still understands historical
ordinary `product.copublished` events, but current producers emit none. Each memo entry
carries its immutable value, generation, exact product generations, and exact
fact-use states. `pull.recursive_group.searched` reports the traversal as query work; successful
`pull.recursive_group.published` events separately report exact actual members.
Each successful group receives a fresh session-local settlement handle. Causal
replay joins those settlement handles within their session and compares the
canonical member multiset of each publication. Numeric allocation order is not
group identity; actual membership and publication multiplicity are.

### Equality, sharing, and retry

Large product answers are single-threaded `Rc` values: the producer, memo entry,
downstream product, direct consumer, and cache hit retain one immutable
allocation. `PullSession` and `World` already contain
`Rc`-owned facts and never cross a `Send` boundary, so `Arc` would add atomic
traffic without adding a valid ownership path. Each product member retains its
own immutable `Rc<ProductDependencies>`. A validation walk borrows that record's
ordered observation keys while complete nested proofs update memo readiness;
even positioned keys need no per-edge deep copy. Recursive members do not share
one dependency union. Equality remains structural: a separately allocated
equal answer preserves its product generation, while changed content advances
it. Same-handle comparisons short-circuit on typed pointer identity before the
structural fallback, so ordinary memo handoffs do not rescan payloads.
When a producer reconstructs equal content, settlement retains the memo's
existing allocation, so the direct pull result cannot replace it with an
equal-but-distinct handle. `ProductMemo` is also the typed settled inventory:
its ABI and backend point queries and iterators project
the stored key/value pairs directly. `PullSession` carries no parallel artifact
maps.

Group completion checks that duplicate external product and fact observations
agree; a mixed-generation or mixed-fact-state snapshot publishes nothing and
retries from fresh reads. This transient conflict check does not become a
retained shared observation record. Each member retains its own local reads
in actual first-observation order, including internal recursive edges stamped
with the group's final co-published generations. Current control therefore
validates before obsolete downstream work, even when control is an indirect
dirty selector or another recursive member. Product or fact movement, including dirtiness propagated
through a still-produced dependency, discards pending reader snapshots and
unregisters their edges before retry. Settled readers remain memoized and carry
that dirtiness lazily until requested. Equal reproduction preserves its
generation. Fact waits are satisfied at the Compiler2 front door by driving
only the direct fact producer needed for that exact fact, while deferring
forbidden root artifact jobs for the submitted root.

Reader changes propagate through one transient `ProductMutationWave`. Its
move-only `OrderedWorklist` orders typed product keys, then `Invalidate`, `Wake`, `Dirty`,
and `Refresh`; newly discovered smaller keys compete immediately. Admission is
wave-wide and exact for each product/strength pair. One product stays inline
with a four-bit mutation mask; a second distinct product moves that first key
into the single admission map. Further strengths reuse the existing map key.
The heap retains the original seed vector. Borrowed reader edges get an owned
heap key only after admission succeeds, while owned pending-reader escalation
moves its key. A completed mutation retains no scheduling permission beyond
that wave. A product commit with a changed value seeds `Wake` on its readers:
a pending reader loses its formula (`retracted`) and the wave goes no further,
because the pending readers above it recorded that reader as absent and its
own commit wakes them; this keeps the pending cycle evidence of a recursive
group intact while its members settle one by one. Fact movements and explicit
invalidation seed `Invalidate`, which also discards the formulas of every
pending reader above. One aggregate work report covers the whole wave, including duplicate
attempts, rather than attributing only validation-triggered refreshes.

### Product sessions and executable artifacts

A `PullSession` owns one scope's retained product memo and scheduling
relations. Most sessions are root sessions, living for that root's lifetime
in `Compiler2`; `ProductSessions` additionally keeps one program session,
whose `PullSession` has no root and lives for the compiler's lifetime. The
transport facts `TransportInputs(E)`, `TransportReturn(E)` and `TransportBody(E)` live in the
World, not the memo. ABI and effects readers read the World fact
`MaterializedExecutable(E)`. Its producer, `DeriveMaterializedExecutable(E)`,
gates on settled `ExecutableFacts(E)` and `RuntimeDemand(E)`, then on the
transport fact owning each position it selects. An equal publication keeps the
existing body allocation. When nothing claims `E`'s activation, or its function
is a lambda its owner no longer mints, the producer retires and releases the
body. Each body embeds the

positioned layout answers it consumed. A closure callee's carrier selects its
physical invocation: `ValueRef` uses the public wrapper, while `Absent` permits
one exact semantic target to refine directly. `AbiReadyExecutable` refines that
set and embeds each callable-construction answer with its position; and
`BackendExecutable` retains that ABI handle. Its producer reads the exact ABI
prerequisites named by return endpoints and construction members/captures, then
lowers one complete body and creates wrappers only for positioned owners whose
`construction` is present. Direct-only owners retain their layout and direct
callable facts with no construction, so lowering does not rejoin boundary
publications to recover first-class eligibility. A delivered resume looks up its layout in
the same return-endpoint index that lowering uses for calls. Its key pairs the
local executable with the entry's ID.

### Absence, omission, and ABI width

A value whose materialized layout is `Nothing` with an `Absent` carrier is
semantically absent. Its lexical capture metadata can still be consumed by a
callable wrapper. `BackendLowerer` reads this proof from
`AbiReadyExecutable::value_layouts`, the same table consumed by the runtimes.
That table includes clause parameters' semantic input layouts; lowering does
not derive a second table from transport positions. It also holds a layout for
every parameter a branch, receive outcome or handler entry is handed. A
`case` arm's parameter is laid out by its own demand, through a `Value`
position the transport plan answers from the subject the parameter aliases
(`TransportOrigin::OutcomeSubject`), so a rest the arm only walks is a cursor, a
rest it returns is one lane. A receive
outcome's or handler's parameter that the plan already lays out (a lambda
captures it) keeps that layout; any other arrives whole, in one lane
(`whole_value_layout`), because the receive matcher and a raise hand parameters
as built values. Native `entry_signature` and
`bind_entry_input`, the dispatch handoff, and the interpreter's `enter_entry`
read and write these parameters through that layout, the way captures are; an
outcome's arguments are in the target entry's parameter order, and both
runtimes stop with an internal error when they are not. A receive outcome and a
handler are filled by the runtime one lane per parameter, so native stops with
an internal error when one of their layouts is not a single lane. Every fresh construction step
(`Tuple`/`List`/`Map`/`Struct`/`Bitstring`/`FunctionRef`/`Lambda`)
and every projection (`FieldAccess`/`StructSlot`) goes through
`step_or_omitted_when_absent` and becomes `BackendStep::Omitted` when its own
value is proven absent. `MapUpdate` and `StructUpdate` are the exception: an
update also answers `ok`, which a decision reads to raise `KeyError`, so it
always runs — a closure the plan proves is never invoked
is never built, on any path. For example, a callback captured but proven dead
along every branch the planner keeps needs no wrapper allocated for it at all.
Runtime consumers therefore read an artifact that already carries no dead
construction. The proof is derived once, in lowering; the runtimes honor it
rather than re-derive it for constructions — an `Omitted` step binds an
explicit absent value in both runtimes.

ABI width is a separate question. `BackendValueLayout::publishes_no_lanes`
means its repr list is empty. `Nothing`/`Absent`, exact zero-capture callables,
and recursively zero-width tuples can all satisfy that rule; only `Nothing`
is a semantically absent shape. Call-argument encoding elides zero-lane
positions without reading operands. A return contract whose layout publishes
no lanes likewise needs no operand to encode
(`return_lane_vars` in `jobs/native.rs`, the `BackendTail::Value` arm in
`ir_interp/backend.rs`). When the interpreter has no return operand binding,
it decodes the zero-lane contract to retain any tuple or callable structure.

The interpreter environment supplies a third kind of evidence. Only a callee
ordinal absent from the sparse published semantic inputs is missing and permits
its exact direct target to run. `bind_executable_inputs` decodes every published
layout: `Nothing` becomes explicit `BackendBoundValue::Absent`, and zero-lane
tuples or callables retain their concrete `Transport` binding. Neither is a
missing input. `BackendStep::Omitted` likewise installs explicit absence.
Entry selection materializes only the inputs the plan records as read --
`PatternDispatchPlan::required_input`; unused structural inputs can
contain absent fields and stay decomposed for the body.

### Root membership and cycle repair

Root membership is a distinct dependency relation, not a read of every member's
value. Each backend producer commits its exact executable and schema membership
edges alongside its value. Pending attempts leave the committed membership
standing while preserving the current attempt's prospective membership for
recursive group handoff. Accepted members publish only their own membership.
`ProductMemo` keeps the forward edges, their reverse index, and a
rooted parent/child witness. Cutting a witness edge repairs support from the
remaining committed edges; an isolated recursive cycle cannot retain itself.
The witness stores reachability evidence, not a second copy of the graph.
Alternate selection uses its current child index: a witness leaf cannot contain
a distinct reached candidate, so repairing a leaf never walks the candidate's
ancestors. Self-candidates are rejected; non-leaves retain the exact parent-chain
cycle check. The typed minimum among valid candidates remains the selected
parent. No clearance cache exists, and no subtree scan
is substituted for the ancestor walk.
Its sparse dirty-path index advances through current owners before descendants;
the formula's actual rooted-read observation, not registration lifetime,
authorizes that demand. Complete member proofs can clear independently, but
nested root/value cycles remain in one fully checked proof before clearing.
An actual waiting observation retains its inline dependencies and originating
request identity in `PendingProduct`. Its optional oldest wait-frame position
routes retirement to the active drive; identity equality, not numeric ordering,
proves which attempt owns the frame. Cancellation truncates only that nested
suffix before obsolete work is requested. An undelivered observation whose
earlier controls delivered can retain its frame while current member gates
clear. Exact clearance and reparent events admit newly eligible branches into
the frame's existing move-only ordered wait inventory. Dirty-node request marks
deduplicate live admissions; failed and successful teardown release them.
Events are transient effects of the existing witness updates, not a retained
frontier or a second dependency graph. Complete group repair precedes event
consumption. A clear exact active prefix bounds admission checks along that
prefix; candidate-cycle checks and non-prefix admission paths are separate work.
The memo's derived readiness bit covers both value readers and rooted members.
Refresh recomputes it from those inputs; external notifications observe the
bit's transition through the ordinary mutation wave, not partially updated
membership state. An equal member can restore readiness without reevaluating
the root or its native and source consumers.

### The root artifact

A runtime root's producer first reads, at settled readiness, its `RootEntry`,
its entry's keying facts, and `SubmissionsChecked`. `CheckSubmissions`
publishes that fact once `DeclarationsChecked` holds of every submitted source
that no later one replaced. So no program is produced from a submission with a
declaration that cannot be checked, whether or not the program reaches it.
Once the check has run, every submission queues it again, so a retained product
answers for source submitted since. A macro root does not read it: it is
compiled while the submission that uses it is still scoping.

The root producer consumes changed member keys and owns one shared
`BackendProgram`. Its persistent ordered inventories retain executable,
wrapper, atom, and schema contributions while sharing untouched branches with
older snapshots. Each body extracts its atoms once and keeps `ExecutableKey`
call targets and `TransportPosition` construction references; membership changes
do not rewrite it. `StructSchema(module)` owns one settled `StructDefined`
projection. Exact ABI owners retain transport layouts and callable metadata;
there is no root transport aggregate or historical-memo census.
ABI inputs are selected by the settled runtime demand's physical and callable
axes together. Ignored inputs request no positioned products; lexical capture
layouts belong to their explicitly named source `Value` positions instead.
The ABI requests no generic callable owner when its structural layout contains
no callable nodes. Local callable-flow owners use the producer's shared selector
and retain metadata even without physical lanes. Every retained layout and
owner remains keyed by its own position, not by equality with another answer.
`DeriveRuntimeDemand(E)` publishes exact input-source contributions into
`IncomingInputSlot(slot)` facts. `ContributionMap` joins each slot's sources
with the scheduler's publisher frontier governing replacement and withdrawal.
The target formula claims empty own slots, making absence of incoming edges
an authoritative readable answer. Callable construction reads that one settled
fact directly and consumes its immutable, typed-sorted source slice. Its slot
and shape prerequisites are named together. Equal publication retains the
joined allocation and revision. `ReturnReceivers(E)` is contributed, joined and
withdrawn the same way.
`RuntimeDemand(E)` is an ordinary replacing World fact. Its formula records
current reads of exact direct and construction targets, then reads only those
targets' `RuntimeDemandInputs(E)` sub-facts. The sub-fact projects the input
vector from the same stored demand value while carrying its own revision, so a
return-only change cannot wake an input-only reader. Artifact products read the
full demand fact at settled readiness and use the normal fact-generation
dependency path for invalidation.

### Product sessions per root, and the one program session

`ProductSessions` retains one `PullSession` per root plus one program
session, keyed by `ProductScope` rather than by root alone. Each session's
memo emits a subscription change exactly when the first reader of a fact
appears or the last disappears. A `ProductSessions`-owned `FactKey -> scopes`
index routes each job-completion or quiescence movement only to the
subscribed scopes, root or program alike. Dormant sessions receive it
directly; scopes paused around a nested macro drive receive it once in an
active inbox. Repeated movements of one fact coalesce to the final
`FactState` before the next pull. This path scans neither roots, facts,
products, nor dependencies, and equal final state leaves readers settled.

A fact-only key such as `StructSchema(module)` is
program-scoped (`ProductKey::is_program_scoped`): every root asking for it resolves to the
same `ProductScope::Program` address (`ProductKey::scope`,
`ProductAddress::of`), so the program session evaluates it once no matter
how many roots read it. Publishing a change to a program-scoped product
raises `DependencyKey::Product` for that one program address; a root session
that has read the key holds only a local *membership* edge to it (the
rooted-membership witness that already tracks local dependencies), never a
second copy of the value. When `ProductSessions::publish` observes a change
on the program scope it calls `propagate_program_changes`, which, for each
other retained root, first calls `ProductMemo::mark_rooted_member_changed`
and then the ordinary `ProductMemo::invalidate_products` dirty pass — the
same path a locally produced dependency's change already takes through
`rooted_member_dirty`. The first call is the one that makes the change
*visible*: `rooted_member_dirty` alone clears the member's "current" bit, but
the owning `RootBackendProduct` only re-patches the members recorded in its
session's `RootedProducts::changes` set, and nothing populates that set for a
member whose value is never committed inside that root's own memo.
`mark_rooted_member_changed` is that missing counterpart to
`committed_rooted_member`, which performs the equivalent step for a
same-memo member at the moment its own commit reaches its own rooted
readers.

Root requests reconcile queued source work before reading retained products. An
empty agenda costs O(1); queued work follows ordinary FIFO execution and exact
wakes. A root first asked for after another root was built reconciles too. A
suspended product request no job asks for any more, because the source that used
it changed, ends there (`Requests::drop_unasked`). A request does not expand
unrelated standing activation demand. Fatal or timed-out reconciliation rejects
the request because edit visibility is incomplete.

Scheduler dependencies have two typed identities: World facts and root-owned
products. The dependency index owns reads, waits, and finality for both. Fact
slots store only World fact revisions; an external state provider reads product
generations and readiness directly from the retained ProductMemo. A product has
no scheduler publisher, fact slot, or synthetic job.

A source job expanding a macro reads RootBackendProduct of its hidden macro
root. Missing content becomes an exact product wait. Fact movement reaches only
subscribed root sessions. When it dirties a product with scheduler consumers,
the product movement makes those consumers unfinal through the ordinary
scheduler. The shared drive validates named product requests before fact
quiescence. Equal reproduction restores readiness without executing a Current
reader; changed generation reruns its exact source readers. The scheduler is
the sole owner of these read/wait edges; the product demand queue contains only
addresses to validate.

Retained sessions remain reachable while active. Short checked borrows end
before scheduler execution, so a nested macro root can read the same product
state authority without copying it or recursively borrowing an active drive.
Session activation identities persist across requests, while product request
ids advance. Before switching to a queued product and when finishing a selection, the drive
charges the change in the scheduler’s work ledger to the session it was serving.
Standalone intervals advance the cursor without charging a product session.

RootBackendProduct owns an Rc<BackendProgram>. ProductMemo retains the existing
allocation and generation when its answer reproduces equal. NativeProgram and
macro execution consume that same handle. A native failure installs no native
answer and restores the same retained session for retry.

Compiler2::retire_root_products removes the root-owned fact subscription edges
and drops its memo. For products with scheduler consumers it also publishes the
exact dependency withdrawal through the scheduler. Existing consumer demand
survives even when a never-produced product has no withdrawal movement: the
next drive re-observes the exact requested address in a fresh memo. Retirement
allocates no replacement session, and removing the consumer cancels its demand.
Pending product requests reuse the scheduler's deduplicating FIFO `Agenda`;
renewed demand cannot revive a duplicate stale queue entry.
World holds no backend or macro artifact
payload that could retain the allocation or substitute a second authority.

### Root-local struct schemas

Each pruned `MaterializedExecutable` carries the typed `ModuleId`s of structs
its surviving construction/assertion steps or retained runtime type surfaces
name. A struct is one map-DNF leaf whose `StructTag` and fields remain
conjunctive through every type operation. The tag carries the parsed
`ModuleName` for semantic identity and the `ModuleId` for World dependency
tracking. Consumers read that typed identity directly.
The artifact also drops `value_types`
for values removed by control pruning before it walks those surfaces, so dead
types cannot overpackage a schema.
A map can also be given its module under `__struct__` while the program
runs, so an executable of a runtime root adds the modules whose atoms the
program can hold without a type spelling them (`struct_candidates`): each
module whose atom its own body writes, and, for the runtime entry that makes
an atom from text (`fz_binary_to_atom`, behind `String.to_atom`), every module
a value can name (`FactKey::NameableModules`). A macro root adds neither: it
runs while its source is still being defined.
Producing a `BackendExecutable` waits on `ModuleDefined` for each module in that set that can be defined, meaning one that has source or is
a runtime module (`undefined_modules`). `StructDefined` is published no later
than `ModuleDefined`, so after that wait whether the module declares
a struct is decided. A module whose `StructDefined` has settled is decided
already and is not waited on, so code its own body runs can hold its struct. A name nothing defines is not a struct and is never
waited on. Waiting on `StructDefined` itself would never end for a module
without a struct. `RootBackendProduct` unions those sets across its exact
reachable executable closure, reads each `StructDefined(module)` through
`ProductReadContext`, and only then materializes the typed
`ModuleName`-to-fields map. A map that spells a struct therefore carries that
struct's schema whether or not any code builds one. The map remains the
single interpreter/native/AOT schema input, but its membership and invalidation
are root-local and fact-tracked. Native (`native_codegen/driver.rs`) and the
interpreter (`IrInterpRuntime::register_struct_schemas`) each register every
entry once, at load, so a map that spells a struct is named by it before any
code builds one. Building a struct or raising an exception looks its id up;
nothing registers a named schema at run time. No product snapshots `StructDefMap`, and a
struct reached only by another root cannot make retained and fresh calculations
disagree. `ModuleMap::reference` interns one `ModuleId` per parsed
`ModuleName`. The type tag and runtime schema compare that same typed source
name. Segment boundaries remain significant even when two names have the
same dotted display spelling; neither display text nor allocation order is
an identity authority.
Record-axis top ranges over plain maps and every struct family; `map_top` is the
distinct positive `Plain {}` leaf. Runtime test envelopes preserve a struct tag
while erasing its unobservable positive field predicates, so `not Foo` rejects
a registered `Foo` while admitting a plain map and other values. Shaped raw
negatives conservatively keep the untestable family residue. An explicit `Foo
| map` admits both.

The cofinite named-struct predicates remain complete for the values a root can
observe: spawned processes use the same root program, while macro roots execute
separately over quoted values. If runtime values later cross independently
compiled roots, that feature must explicitly compose their schema sets.

## Tiny walkthrough

Back to the `LowerFunction`/`AnalyzeActivation` pair from the top of this
document, worked through concretely. Say `AnalyzeActivation(a)` has already
run once, reading `LoweredBody(add)` at revision 3, and now `add`'s source
changes and `LowerFunction(add)` re-runs:

```text
LowerFunction(f) writes LoweredBody(f) @ rev 4
  FactTable: slot LoweredBody(f) value changed, rev -> 4
  deps.subscribers(LoweredBody(f)) = { AnalyzeActivation(a) }
  agenda.enqueue(AnalyzeActivation(a))      # it read LoweredBody(f) before
AnalyzeActivation(a) re-runs against the new body.
```

Nobody told `AnalyzeActivation(a)` to re-run; it re-ran because it had
subscribed to a fact that just moved. That is the whole engine, applied once.

## Ownership boundaries

- **Engine** (the `fz-engine` crate, `crates/fz-engine`; modules
  `scheduler`/`agenda`/`facts`/`deps`/`ordered_set`/`ordered_worklist`):
  generic fixpoint over `(J, F)`. No types, no telemetry, no fz; it depends
  on nothing in the compiler. The compiler implements the engine's
  `Publisher` and `SemanticOrd` traits (see `crates/fz-engine/README.md`).
- **`World`**: lifetime-free semantic state that owns the type interner and
  threads `&mut Types` into `complete` so the join can widen; owns the typed
  stores behind the facts. Semantic operations neither accept nor dispatch
  telemetry. A typed context may sequence observation after one of these
  operations, but mutation authority remains in `World`.
- **`ExecutionContext`**: a short-lived split borrow of `&mut World` and
  `&T` for the compiler's concrete `T: Telemetry`. It completes the scheduler
  mutation first, then emits activation-input and `AppliedStep` observations
  from raw borrows of the settled `World`. Thus handlers see the published
  fact and revision, and a `NullTelemetry` instantiation remains
  monomorphizable to no observation work. Its other observer wrappers follow
  the same rule: call one observer-free `World` semantic core, then emit from
  the returned decision and immutable `World` getters; the context never owns
  store mutation or invariants.

## AppliedStep: what a completion reports

`AppliedStep<J, F>` is `Scheduler::complete_ordered`'s report of one completion's
effect on the graph: `changed` (the `FactChange`s that resulted), `movements`
(the full post-wave state of every fact this completion or its cascade
touched), `wakes`, and `blocked` (the waits, if any, this completion left
standing). Published keys remain authoritative in the scheduler's per-job
claim ledger; completion does not rebuild them for observation.
`wakes: Vec<Wake<J, F>>` is
every wake this completion caused, in wake order; each `Wake` attributes one
`job` to the `cause: FactUse<F>` that moved it, carries `admission`
(`Started` — the job's real work start — or `AlreadyPending` — the job was
already queued) and `shift` (the same ground-shift-vs-ascent classification
`complete` computed for `cause`). A job can carry more than one `Wake` in one
`AppliedStep`: `enqueue_step` records one per cause, so a job found already
pending by two distinct causes in the same `complete` call gets two `Wake`s,
not one deduped entry — deduping a job's *evaluation* must not dedupe away
*why* it woke.

## Request counts at the door

`Scheduler::admit` is the one door every request to queue a job passes: a
wake (`enqueue_step`, reason `ChangedRevisionWake`) and a demand
(`Scheduler::enqueue`, the client's reason) alike. The door answers each
request with an `Admission` and charges it to the request's `WorkStart`
reason in a `WorkLedger`, read as `ledger.<count>[reason]`:

- `started`: the job was absent, so the request placed a new entry on the
  agenda and named its reason.
- `already_pending`: the job was already queued, so the request joined that
  entry and left its reason in place.
- `ran` (`record_run_start`): a started job was popped, found runnable and
  run. `Scheduler::work_start_tally` is this count.
- `reparked` (`record_reparked`): a started job was popped and the pop gate
  (`World::pop_runnable`: a missing gate, or a concluded answer being derived
  again) parked it again without running it. `parked` counts the same parks by
  `ParkCause` (`Gate`, `Read`, `StandingWait`) instead of by the reason that
  queued the job; `parked.total() = reparked.total()`.
- `retracted` (`Scheduler::dirty_claims`): a queued job was taken off the agenda
  because a `Concluded` wait it was queued on stopped holding; it is parked at
  once on the waits its pop would record.

Each agenda entry carries its `StartCause` (`Requested(reason)` or
`Woken(fact_use)`) from the request that placed it until the job is popped;
`Scheduler::pop` returns the job with that cause, and `record_run_start` and
`record_reparked` take it. A request that finds its job queued leaves the
entry's cause in place.

The identities are `requested = started + already_pending` and
`started = ran + reparked + retracted` once the agenda is drained; jobs still
queued are in none of them. `ran` is work; `already_pending` and
`reparked` are churn, and tests pin them apart. `started` can exceed what
completions' `Wake` records show, because wakes caused by external fact
changes between completions are requests too.
