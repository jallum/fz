# Performance Instrumentation

Compiler2 is meant to do the least work it can, only when something needs it,
and to keep the answers it already has. Cost should track the complexity of the
code being compiled. On a small program a compile measured in seconds does not
mean the work was hard; it means work was repeated, or was scoped to more of the
program than the change required.

This doc is about the instruments that answer *where the time went and why the
work started*. The bus those instruments ride on is
[`telemetry`](telemetry.md); the running scheduler's own events are
[`runtime-telemetry`](runtime-telemetry.md).

## The front-door switches

Both are global arguments and go **before** the subcommand:

```
fz2 --log-telemetry <path> interp prog.fz     # JSONL event stream
fz2 --emit=stats            interp prog.fz    # event counts by name, on exit
```

A built binary logs its own run through an environment variable, so one binary
runs with or without telemetry and its arguments stay untouched. The compile
events and the run's land in one file:

```
fz2 --log-telemetry t.jsonl build prog.fz -o prog && FZ_LOG_TELEMETRY=t.jsonl ./prog
```

`tools/distill-telemetry.exs` sums a stream's spans into where the time went:
by span name, by job kind, by job subject with functions named, by re-run
count, and by the fact that woke each re-run. The loop that uses it is
[Profile a Compilation](../strategies/profile-a-compilation.md).

`--dump <kind>=<path>` is per-command (`run`, `build`, `interp`) and writes a
stage artifact rather than a measurement: `activations`, `types`, `backend`,
`native`, `fnir`, `clif`.

`--log-telemetry` installs `JsonlBackend::new_public_file`, which filters to the
public compiler2 trace: `is_public_compiler2_trace_event` in
`telemetry/jsonl.rs` is the allowlist, and an event whose name is not on it does
not reach the file. Each emitter also needs an `install_raw_value` registration
for its payload type, or the event arrives with no fields. Both are required —
a new counter that appears empty in the JSONL is usually missing one of them.

## What the stream carries

**Job spans** — `fz.compiler2.job`, `span_start`/`span_stop`, carrying the job's
full identity (kind plus `root_id`/`function_id`/`arrow`/... as applicable) and
its start `cause` (the queue reason, and for a wake the `woken_by` fact use) on
start, and elapsed time on a payload-free stop. Pair them by `span_id` for a
per-formula time census. Both job-pop loops open these spans; product
evaluations have their own pull telemetry. The span
is the clock — `work_graph.applied` owns the completion payload and causal
record exactly once, and it fires on every completion.

**Job completions** — `fz.compiler2.work_graph.applied`, one per applied job,
carrying the completed formula's identity, the exact facts it changed with
before/after revision and settledness, the wakes it caused with their causes,
the full movement report, its blocked waits, and its read set. This is what an
investigation reads: which formula ran, on what evidence, and what it moved.

**Return ascents** — `fz.compiler2.return_type.defined` fires on every round
that moves an activation's return: its value moved, or a proof that it never
returns was withdrawn. It names the activation
(`root_id`/`function_id`/`arrow`) and projects the evidence standing after the
round. The compiler keeps no counter of the rounds: a handler that wants one
counts the events per activation.
`fz.compiler2.return_type.concluded` fires where a `MaterializedExecutable` is
produced, once for each, with the `ExecutableKey` and what its return was
concluded to be (`ConcludedReturn`: a value, a proof the activation stored, or a
call cycle with no base case). A producer that waits or fails says nothing.
`fz.compiler2.return_type.closed` fires for each proof that open paths never
answer more, with the activations the proof newly covers: every function of a
call cycle, with a way out or without one, and whoever passes one on. It names one of them
again only when a function a kept proof covers was analysed, or was queued to be, in between. Neither is in the public `--log-telemetry`
stream.
`fz.compiler2.type.clash_folded` fires where a type that repeated itself was
folded instead of climbing. No count of ascents stops a compile: a climb that
gains an atom or a constructor each round runs to its end, and the number of
`return_type.defined` events per activation is its length. The claims that
drive the ascent ride alongside:
`activation_analysis.defined` is the round that produced the evidence, carrying
its reachable clauses, entries, callsites and value count, and the type
equations that round stood on (`equations`, described in `telemetry.md`), and
`callsite.defined` is the edge that carries a callee's return back to its caller
and wakes the next round, carrying the callsite inside its activation and its
resolution (`unresolved` renders as itself; each resolved target carries
`narrowed`, true when the caller's argument is strictly wider than the target's
input, so the target was chosen by narrowing it). `tools/distill-telemetry.exs`
counts these per activation.

**Product settles** — `fz.compiler2.pull.product.settled`, carrying the
product's full identity (kind plus the executable/position it is filed under)
and its `ProductSettlement { generation, changed, group }`. There is no span, so
cost is attributed by taking the gap between an event and the one before it. A
product that settles a recursive group publishes its members atomically and
reports the group id on each.

**Product requests and evaluations** — `pull.product.requested` fires for
every stack pull, including requests answered from the memo;
`pull.product.evaluated` fires only when the producer body actually runs and
shares the request's session-owned `ProductRequestId`. The allocator remains
with a retained session, so ids increase across request activations. Exclusive driver
ownership and the producer's context-only API make overlapping pulls
impossible; cache requests have no evaluation. The evaluation
also carries its structured outcome plus exact product/fact waits. An ordinary
producer settles only its requested key. Successful recursive settlement emits `pull.recursive_group.published`
for every actual member, again with publisher and peer. Cache hits,
displacements, retractions, settlements, requests, evaluations, and
recursive-group membership are distinct observations over the same structured
`ProductKey` identity. The driver caches whether any typed causal subscriber is
present; without one these new hot-path events do no registry traversal or
payload construction, and no session id is minted.
The public reader still decodes historical ordinary `product.copublished`
records; current producers do not emit them.

**Drive spend.** The public `fz.compiler2.drive` span covers the fact jobs,
macro requests, shared schema requests and root product for one compilation
request. `pull.drive.finished` reports its requested product, the number of
producer pulls (including memo hits), and its product budget. Each
`pull.product.requested` accounts for one such pull. The distiller compile
test measures these events and the derivations and reads that job completions
report. Its ceilings combine the checked-in bases with each ticket's measured
delta in `tests/distill_telemetry/ceiling_moves`.

Materialization is counted in `work_graph.applied` under
`DeriveMaterializedExecutable`. Compare completions with distinct executable
keys (root, function, arrow, cycle entry, and need) to distinguish additional
bodies from repeated derivations of the same body.

Fixture `01868_a_cycle_of_functions_entered_with_many_argument_shapes_compiles_in_budget`
pins the request count of a 33-function cycle entered from 33 call sites with
`# assert.metric.pull.product.requested`, so a rise in the cost per
(function, entry) pair fails there before any program reaches the budget. The pin is exact:
a change that lowers the count lowers the pin with it.

**Retained product validation** — `pull.product.validation` reports the
product and `work`. `vertex_visits` counts dirty nodes entered into complete
proofs (distinct within each proof, summed when proofs are nested);
`edge_scans` counts ordinary observation inspections. `witness_visits` counts
rooted cursor and admission-branch positions inspected. `witness_updates` counts sparse node
creation/disposal, dirty and request-routing marker changes, witness-child link changes, and pruning
inspections; `cursor_rewinds` counts discarded active positions and successor
ascents. These include marking, branch repair and clearing, not just reads.
`mutation_admissions` counts attempted product/strength admissions across every
mutation wave. `mutation_pops` counts selected pairs. Wave-wide admission rejects
duplicates before selection, so each pop applies one distinct product/strength
mutation; admissions minus pops gives rejected attempts.
`mutation_edges` counts ordinary reverse-reader traversal, rooted-reader checks
before filtering, and Refresh's actual short-circuit dependency inspections.
It does not count dependency unlinking; the witness counters describe rooted
maintenance separately. `reparent_candidates` counts committed reverse-membership
candidates inspected for direct alternate support or detached entrance restoration,
before reachability filtering. `reparent_proof_nodes` counts witness-node inspections
for direct alternate cycle safety: one child-index inspection per selection with
a distinct reached candidate, plus each selected-parent node visited by the non-leaf fallback. A witness
leaf cannot contain a distinct reached candidate, so it needs no ancestor walk,
regardless of the candidate's depth. Self-candidates are always rejected. This
does not eliminate ancestor walks for non-leaves or count admission work again.
`ordering_comparisons` counts initial mutation ordering,
mutation-heap insertion/selection, and the live wait inventory's heap comparisons.
Each heap swap follows a counted
comparison; insertion/removal adds constant logical movement. Heap items move
without a Clone bound. A drive frame indexes its immutable original wait batch;
newly admitted product keys move into that same heap.

Each waiting observation moves its wait Vec into one shared batch allocation.
Its product-index heap allocates only for product waits; empty and fact-only
batches have no heap storage. Fact pumping borrows the original prefix rather
than building a second fact vector. The latest budget diagnostic shares the
batch and borrows its full contents on error, including after the frame drains.
Selection and `ProductDriver::pull` borrow positioned inputs. Only a selected
child borrowed from a batch that itself waits copies its key into an independent
owner; that batch holds no parent handle. Newly admitted owned children move.
Original Vec/input backing and weak batch lifetimes
are pinned at the drive seam and frame teardown. These tests establish sharing
and release, not a total allocator count: every wait still adds one shared
allocation, including an empty batch.

One mutation-wave report aggregates its scheduling and witness work using the
last owned key for attribution. Single-product waves keep their admission key
inline without a hash table; promotion moves that key into the one map. Distinct
strengths reuse it. Initial seeds retain their vector, and admitted borrowed
readers get one heap-owned key; rejected borrowed readers are not cloned. Keys
already constructed by seed and rooted-reader discovery still have their own
upstream copying costs. Clone/hash-counting admission tests and real positioned
backing tests pin these boundaries without an allocator probe.

Nested complete proofs contribute to one event at the actual validation/read
boundary. Publication, reseeding and retirement drain maintenance
for the witnesses they touch in that operation, using this same payload. Whole-request
measurements include those operation events from before invalidation through
completion. Drive-local admission/selection work emits at drive teardown,
including failure, after selected and queued routing marks are released.
Unchanged reads emit no event and allocate no checked-node table or wait frame.
These are operation counts, not total allocator calls or elapsed time; they
expose shared-path revisits and cycle cleanup that formula counts alone miss.

**Ownership work** — `fz.compiler2.lowered_body.ownership`, one per lowered
function, carrying its `function_id`, `steps_scanned` and `pairs_compared`.
`steps_scanned` is how many steps ownership construction read in sequence while
lowering it. The decisions themselves -- where a value is defined, whether a
use that can still happen wants it -- come from the body's tables, so the only
sequential reads are the two scans that find the list constructions and the
tuples, and the count stays at twice the body's step count however many
constructions the body holds. A count that grows with the constructions is a
pass that went back to searching the body.

`pairs_compared` is how many times ownership construction asked the exact
overlap question (`values_overlap`) or its retention form: a tuple item against a
later use, a call argument against another argument of its call, and a call
argument against a value its resume entry holds across the call. A storage-root
index (`StorageRootIndex`, built once per body and shared by both passes) offers
each value only the values that share a storage root with it, plus those whose
storage cannot be bounded; a value whose own storage cannot be bounded is set
against every candidate. A value defined after a tuple's step is not offered: it
reaches the item only through an operand, and that operand's use is already
offered. Doubling a body of tuple elements or of summed call results at most
doubles the count; a count that grows with the square is a pass that asked every
value about every other again.

**Entry walks** — `fz.compiler2.semantic.walk`, `fz.compiler2.runtime_demand.walk`
and `fz.compiler2.executable_facts.walk`, one per activation/executable per
walker, each carrying its `function_id` and `entries_walked`: how many
`(entry, input)` pairs that walker answered by walking them, each clause's own
entry among them and none answered from the walk's memo. The three walkers
count on one definition, `EntriesWalked` in `entry_walk.rs`, which
`walk_entries` counts as each visit answers, so the three counts of one body
read against each other. Type analysis keys a
shared entry by the scope delivered to it, runtime demand by the outgoing demand,
and executable facts by the outgoing need; a walk table local to the run
answers each key once and returns the cached answer on a repeat, so
`entries_walked` stays proportional to the entry graph and the distinct
scopes reaching it, not to how many branches arrive at a shared join. A
shared scope holds only the values that enter the entry (its input,
parameters and captures), each with its type and whether its content is still
unknown, so arms that differ only in a value already consumed deliver the same
scope. Doubling a chain of branches whose arms raise or call an unanalyzed
function at most doubles every walker's count, summed over all rounds.

`fz.compiler2.native.tails_read` is emitted each time native lowering reads
every tail of an executable's entries to learn which tails hand control to
which entry, carrying `entries_read`: how many entries that read covered. The
read happens once per executable lowered, when its `EntryFns` are built, and
answers both which entries are blocks of their function and which are handed
control by one tail alone; summed over a compile, the count grows with the
entries lowered. A count that grows with the square is lowering that went back
to reading every tail for each entry it lowers.

`fz.compiler2.semantic.walk` is a raw event of three parts: the `ActivationKey`
walked, the `ReturnEvidence` the run came to (one `PathResult`, or one for each
row of a function that answers row by row; see *What a path through the walk
answers* in [semantic fixpoint](semantic-fixpoint.md)), and its `WalkOutcome`:
the entries walked, the number of scope bindings visited and whether the
run reached something it has to wait for and
so publishes no `ReturnType` claim. The event is not in the public
`--log-telemetry` stream. A test reads it with `capture_semantic_walks`, which
names the kind and the reason of the answer.

`scope_bindings` counts the bindings copied for memo keys and the
binding positions checked for the type summary at entry. On a straight
chain with one starting path, each visit checks only its delivered input
and its own definitions. Keeping every earlier call result alive until a
final sum therefore adds no repeated scans of those results.

`fz.compiler2.unseen_caller.walk` is emitted once per answered
`DeriveUnseenCaller` run. `places` counts the values, inputs and returns the
walk visited, each once, and `may_enter` is `1` when a caller outside the
program can enter the callable. An answer of `1` stops the walk early.

`fz.compiler2.runtime_demand.walk` is emitted once per `DeriveRuntimeDemand` run,
after the run has also resolved which call results flow into which values, and
carries a second measurement, `sources_inspected`: how many values runtime
demand asked where they come from or whether they are called. Each such question
is answered from the body's definition table (`LoweredBody::value_definition`)
and `ValueSources`, built once per executable, so the count is one per value
asked. A body of closures held across their calls doubles it when the body
doubles; a count that grows with the square is a question that went back to
searching every step. A walk reports
`standing_demands_kept: 1` when joining the standing input vector of a recursive
group changes the conclusion it would otherwise publish. `return_requests`
counts requests folded into per-callee return demands in one run. Two calls
to the same target count twice, as do two retained references to it. A cycle
that requires reconsidering withheld requests counts every fold on both passes.
`demands_held` counts the
demands held by the answers it recorded. Only an entry with more than one way
in (deliveries plus branch edges, `BodyTables::ways_in`) records its answer,
because an entry with one way in is entered once and the memo is read only when
an entry is entered again. The answer holds what the entry asks of values
outside itself (its input, its captures and what it reads from enclosing
entries). A value leaves the walk at the step or tail that defines it, and a
straight run of calls has no entry with two ways in, so a body whose every call
result stays live until a final sum holds none; a count that grows with the
square is an answer recorded at an entry nothing enters twice. Those demands
are held in a sparse map per entry (`LiveDemands`), not a table over the body's
values, so the walk's memory follows the demands held, not the body's size
times the entries walked.

`demands_merged` counts the entries folded from one live map into another.
A branch contributes the size of each answer it combines. A value or call
with a single successor keeps the returned map, so even a straight line
with many values live at once contributes zero. This counts map transfers
only. A continuation reads its captures in the live map, upgrades callable
demand there, and joins each read into that entry’s own slot. An unread
capture still has an explicit slot. Two entries can share storage while
only one reads the value. A receive also joins the demands shared by its
outcomes. None of these slot updates transfers a live map.

**Backend requests and pull sessions** —
`fz.compiler2.backend_request.started` / `finished` bracket one request for a
root backend program. Both boundaries use one gate and one typed payload;
finish says either `success` with final population or `failure`, so partial
subscriptions and errors cannot leave the public lifecycle structurally
unbalanced. `pull.session.started` / `finished` carry the same exact
numeric session id; nested sessions therefore have balanced lifecycles without
erasing the outer session's replay history. Backend request, retained session,
and product request are separate identities: successive backend requests
reactivate the same root session id, while nested roots use different session
ids and product request ids never repeat within a retained session.
The finished session's producer-poke and work-start fields are activation-local
deltas. `ProductSessions` partitions the World's monotone work-start counters
across its nested activation stack and gives standalone `Compiler2::drive` its
own balanced owner boundary, so nested sessions neither overlap the standalone
prefix nor charge a later cache hit for work performed outside its request.
Root backend and native artifacts live in retained product memos. Their
`pull.product.settled` records identify the product, generation, and whether
its value changed. Scheduler consumers read the product through
`DependencyKey::Product(ProductAddress { scope, key })`; the address names
the owning session (a specific root, or the one shared program session for a
fact-only key such as `StructSchema`) and its product. Fact dependencies
retain their flat typed JSON identity; product dependencies carry a
`root_id` and a nested `product` identity. A program-scoped address writes
`root_id: null` rather than omitting the field, so every `Product`
dependency identity carries the same keys regardless of scope.

`work_graph.dependencies_moved` carries the one causal `AppliedStep` for
external product changes or readiness propagation. Its changes, movements,
wakes, and blocked dependencies use the same renderer as job completions and
quiescence. Equal product reproduction retains its allocation and generation,
so consumers see no value movement. Macro expansion reads
`RootBackendProduct(macro_root)` directly. Successful native production is measured by
`NativeProgram(root)` settlement and `native_program.list_retention`.

A failed direct product request returns `DriveOutcome::DependencyFailed`.
The drive stop identifies that exact dependency; it attributes no scheduler
job to a producer that never ran as a job.

**Work starts** — `fz.compiler2.pull.session.finished` carries the
`WorkStartTally` as a `work_starts` object with one count per reason, written
by iterating `WorkStartReason::TELEMETRY_ORDER` (`ignition`, `changed_revision_wake`,
`activation_published`, `gate_expansion`, `blocked_waiter_expansion`); the tally is read as `tally[reason.into()]` for a
compiler reason and `tally[WorkStart::ChangedRevisionWake]` for the engine's own. This is the
pull-only guard's evidence — every job that enters the agenda must name a
sanctioned reason, charged once per job per real run (`Scheduler::enqueue`
records the reason an agenda entry carries without charging anything;
`record_run_start` spends it, charging the tally only when `pop_runnable`
actually commits to running the job, so a job parked on a missing gate or
answer and later re-enqueued for the same eventual run is not charged
twice). `WorkStartTally::total()` sums every reason, equal to the number of
applied work steps.
An enqueue names its reason by construction (`Agenda::enqueue` takes one), so
no start goes unattributed. There is no drain-time scan or sweep left to instrument —
`World::demand_recorded_needs` demands every need at the moment it is
recorded (a job's own waits at completion, and the first analysis of every
activation a completion publishes), `pop_runnable` demands a never-run job's
missing gates the moment it is popped, and `activation_published` counts
exactly those first-analysis demands. The typed regression in
`work_start_reason_test` pins the exact combined-fixture count for the
current design; see that test for the live numbers rather than a figure
repeated here, since the eager-demand design means scheduling, not
discovery-sweep arithmetic, now decides most of them.

**Reparks** — `fz.compiler2.job.reparked` is one event per popped job the pop
gate parks without running, carrying `job`, its queue `cause` and `park` (`gate`,
`read` or `standing_wait`). `pull.session.finished` carries the same parks by
cause as the `park_causes` object, beside `requests.reparked` by queue reason.
A census of why jobs were parked reads these events; it needs no inference
from the wakes around them.

**Runtime-demand facts** — `work_graph.applied` names each
`DeriveRuntimeDemand(E)` completion, its exact reads, content movements,
readiness changes, and wakes. Its `runtime_demand_evaluations` counts actual
body walks: a prerequisite-only return counts zero, while locally discovering
further callable captures can require multiple walks. A construction target
and its available input demands enter the same snapshot update; the body runs
again only after that input grows, and only for a callable that captures: what
a target asks reaches the body through the callable's captures and no other way
(`CallableFlowPlan::hears_its_targets`). Scheduler completions and body walks are
different measures, carried by the same completion record and grouped by the
same typed executable identity. The count is not part of that identity.

**Transport-layout facts** — `work_graph.applied` names each
`DeriveTransportInputs(E)`, `DeriveTransportReturn(E)` and
`DeriveTransportBody(E)` completion with its exact reads. These trace names
identify the three parts of `DeriveTransportLayout(E, part)`. Each completion is
one derivation. An executable with no inputs has no inputs completion, so the
inputs column counts fewer executables than the return column. Every other layout read is a read of the fact that publishes
another executable's inputs or return. Measured by kind over a
`--log-telemetry` stream, as completions that published and the
`reads_handed` of every run of the kind:

| program | TransportInputs completions / reads | TransportReturn completions / reads | TransportBody completions / reads | ExecutableFacts completions |
| --- | ---: | ---: | ---: | ---: |
| `00420_enum_take_drop_split` | 269 / 807 | 271 / 1,250 | 240 / 1,842 | 271 |
| `tools/distill-telemetry.exs` | 1,229 / 3,765 | 1,245 / 6,018 | 1,113 / 8,966 | 1,263 |

The layout jobs' gates (`derive_transport_inputs_gates`,
`derive_transport_return_gates`, `derive_transport_body_gates`) are
re-evaluated at every scheduler pop.

The fresh peer-input map belongs to that one formula snapshot. Its immutable
input vectors move into the snapshot once rather than being cloned to make a
second working view; a formula read may grow the map with a newly available
target, but it never needs a duplicate of inputs it already owns.

`RuntimeDemandInputs(E)` is an independently revisioned view of the input
vector in the one stored demand value. For `00420_enum_take_drop_split`,
4,153 scheduler completions include 11 scope, 21 module and 1,241 RuntimeDemand
jobs; the demand jobs perform 1,239 body walks in the retained-request harness
and 1,236 through each fresh-process CLI observation. Changed-revision starts
split into 1,448 non-demand and 1,009 demand starts. Its three macro consumers
each resume on their function definition and retained content product. Blocked
expansion is 1,131 non-demand jobs plus 304 demand/construction formula keys.
The work-start regression verifies those exact edges. The shared two-process
CLI observations compare actual body walks, causal work and byte-identical
backend artifacts without compiling a second population just for counting.
Unchanged and unrelated retained requests perform zero demand body walks;
every non-initial demand job names changed content, not readiness alone.

The pre-deletion full-matrix census at exact old HEAD `7f2bcc2de` drove all 515
non-deferred fixture paths through run/interp/build serially. Its 1,708
`demand.cone.settled` events all reported `external_members=0`. The removed
external/displacement path therefore had no observed owner to preserve.
See the [census command and results](https://github.com/jallum/fz/blob/321411be7890554c9161e0559fba85d3e1fa707c/.agents/measurements/fz-kdt.4-external-members-census.txt).

**Positioned product obligations** — settlement values expose their structural
shape id and carrier separately. A carrier of `absent` does not imply a
`Nothing` structural shape. Callable-owner values also expose the existing
construction flag and callable/boundary fact counts; these are observations of
the immutable answer, not additional compiler state. Pair them with exact
requested/evaluated keys and the ABI's retained dependency inventory. The
positioned-owner regression classifies physical lanes through the World's
immutable shape descriptors and proves that scalar owners are never evaluated,
while direct-only metadata and first-class constructions remain distinct.

Cold interpreter requests, including nested definition-macro roots, report the
following positioned work. Each cell is requests / evaluations / settlements /
cache hits; a settlement is not necessarily a distinct final owner.

| fixture | CallableConstruction |
| --- | ---: |
| `fz_f98_range_map_converges` | 181 / 156 / 116 / 25 |
| `enum_predicate_search` | 566 / 481 / 315 / 85 |
| `00420_enum_take_drop_split` | 795 / 716 / 516 / 79 |

The take/drop final ABI inventory contains 38 construction owners and 427
metadata-only owners: 125 without physical lanes and 302 with lanes. It contains
no empty owner. The retained-input regression proves both directions of demand
replacement: ignored inputs make no positioned requests, a reached demand edit
creates the exact shape consumer, and withdrawal removes that consumer again.
A generic call-result owner likewise appears only while its callable obligation
exists. Unchanged and irrelevant requests use one retained root cache hit;
an independent callable owner and its shape keep their generation across the
reached input edit, and the owner keeps its allocation.

**Input-source relations** — `IncomingInputSlot(slot)` is a World fact,
not a product projection. `DeriveRuntimeDemand` completions name its exact
publisher, content revision, readiness movements, and changed source ownership.
Callable-construction product evaluations record the exact settled slot read.
Pair those records with the retained source allocation and the consumer's
generation: an equal publication preserves the fact allocation and revision,
while an unrelated edge names neither that slot nor its reader closure. There
is no root relation settlement count hiding a repeated inventory scan.

**Recursive-group searches** —
`fz.compiler2.pull.recursive_group.searched` carries the current product, the
prospective dependency, and one `RecursiveGroupSearch`. `candidate_inventory`
counts reachable products with freshly evaluated pending snapshots of the
publishing kind; `vertex_visits` counts all reached pending products, including
cross-kind bridges; and
`edge_scans` counts their pending dependency edges. `cycle_closed` says the
component contains the current product, and `group_members` counts only its
same-kind members. One dependency-rooted Tarjan traversal supplies all six
values. The prospective edge is recorded before borrowing the dependency map;
there is no graph copy, separate early-exit reachability pass, or repeated scan
per candidate. Displaced dependency history cannot participate in the search.
Causal replay compares both these totals and the exact current-graph
publisher/member identities. Search events are query work; successful
`pull.recursive_group.published` events separately report exact actual members.
Settlement group handles join actual members within their retained session.
The canonical report renders each publication as its sorted canonical member
multiset, preserving equivalent-member and repeated-publication multiplicity.
Session and group numbers do not enter that comparand: renumbering a group is
irrelevant, while splitting it, merging it, or replacing a singleton group with
an ordinary settlement changes the report. The cross-process fixture bundle
checks this partition alongside exact publisher/member edges without another
compiler invocation.

## In tests

`Capture` and `StatsHandler` (`telemetry/`) attach to a `ConfiguredTelemetry` in
process: `StatsHandler::counts()` for event totals, `Capture::last(&name)` for a
payload. `telemetry.attach_raw_event1::<PayloadType, _>(&name, closure)` reads a
typed payload directly, which is how a test asserts on a counter rather than on
elapsed time. `compiler2::telemetry_dump_test` holds two `#[ignore]`d harnesses
that dump a full JSONL trace for one-off analysis.

Prefer asserting a count, a round, or a work-start reason over asserting a
duration — the first three are properties of the program and the lattice, and
the last is a property of the machine.

A pinned number carries no history. Its comment, if it has one, is a single
present-tense sentence saying what it counts, and none when the test's name or
assertion message already says it. Why a pin moved, and who agreed to the
move, belong in the commit message and PR body that move it: `git log -L`
recovers them beside the line, and a changelog kept beside a shared pin is
where concurrent PRs collide.

Never infer identity or causality from counts. Two `AnalyzeActivation`
evaluations are not "the same job twice" because they share a kind, and an
evaluation is not caused by whatever happened to precede it. Both questions are
answered exactly, from the log, by `telemetry::causal` (below): identity comes
off the event, and causation is derived by replay.

## Causal replay (`telemetry::causal`)

`CausalReport::derive(&parse_public_trace(&log))` turns a public log into work
counts. Nothing else is needed — not a `World`, not the process that wrote it.

Per FORMULA (canonical job identity): evaluations, split into `initial`,
`content_caused`, `readiness_caused`, `concluded_caused`, `submission_caused` and `uncaused`; changed vs unchanged
outputs; wakes emitted; completions that ended blocked. Product rows retain the
raw structured `ProductKey`, so arena-distinct keys cannot overwrite each
other. `canonical_multiset()` is a separate projection which folds equivalent
raw rows only for cross-process comparison. Product rows count settlements,
the changed/unchanged split, cache hits, displacements (settled values thrown
away: rework), retractions (pending formulas dropped) and repeated evaluations
(runs of a still-pending product that returned the waits its prior run
recorded: work that told the driver nothing new). Session tallies are
summed from balanced finished lifecycles.

`CausalReport::derive_requests(events)` returns that vocabulary once per
backend request. Product rows additionally separate requests, producer
evaluations, first productions, retained cache hits, changed/equal
reproductions, recursive peer publications, and first-generation products
recomputed after an earlier request. Every evaluation also retains one exact
causal record: session, request id, raw product, prior waits, prior evaluation
position, matching trigger positions and kinds, cause class, and whether the
run repeated its prior waits. The enclosing
report supplies backend-request identity. Triggers are
fact movement, product settlement or cache-hit readiness, dependency or self
displacement, and dependency or self retraction; records, not aggregate counters, are authoritative. The
`requested` and `evaluated` events for a producer run share an exact
session-local request id. Exclusive driver ownership prevents overlapping
requests, while cache-only requests have no evaluation. Recursive searches
performed by a producer run are measured as work rather than misreported as
its cause. Each recursive-search record retains its structured product and
dependency identities and the enclosing evaluation's cause. Each successful request boundary
carries the final reachable executable and construction-wrapper population, so
a future root cache hit reports population without requiring a new settlement.

Reproduce the long-lived baselines with:

```
cargo test --lib target_fixture_reports_exercise_all_five_request_scenarios -- --nocapture
cargo test --test fz2_cli target_fixture_public_causal_and_backend_observations_are_reproducible -- --nocapture
```

The first command runs cold, unchanged, unreachable edit, reached-leaf edit,
and callee replacement for each of the three exact target fixtures. It proves
that all five request reports are separated and internally exact. The second
produces one immutable observation bundle per fixture, each containing two
separate-process public reports, runtime outputs, and canonical backend dumps.
One immutable observation spec is the authority for the front door, public
telemetry, backend dump, inherited environment, process invocation, and failure
context. A controlled child proves inherited environments preserve ambient
values while fixed environments clear them. Owned trace and dump paths remove
partial files on an early return.
Pure named ratchets fan over those same bundles to compare every canonical work
dimension with zero exclusions and prove byte-identical backend output. This
removes one duplicate three-fixture producer pass: three bundles and six
subprocess compilations replace six bundles and twelve subprocess compilations.
No command interprets elapsed time as correctness.

The 2026-09-04 combined-stack baseline makes the retained-work problem
explicit. Columns are producer evaluations / settlements / distinct demanded
products / unexplained producer evaluations; the final pair is reachable
executables + construction wrappers:

| fixture | cold | unchanged request | population |
| --- | ---: | ---: | ---: |
| `fz_f98_range_map_converges` | 2986 / 2147 / 2086 / 15 | 0 / 0 / 1 / 0 | 62 + 0 |
| `enum_predicate_search` | 7584 / 5430 / 5056 / 35 | 0 / 0 / 1 / 0 | 168 + 32 |
| `00420_enum_take_drop_split` | 16028 / 12309 / 11815 / 40 | 0 / 0 / 1 / 0 | 239 + 38 |

`ExecutableEffects(E)` is now an ordinary formula over its local materialized
effect and the exact `ExecutableEffects(callee)` products. That makes 62/123/187
additional cold producer evaluations and 4/10/9 additional demanded product
keys visible for the three fixtures above. The settlements, distinct
generations, first productions, formula evaluations, backend artifacts, and
runtime outputs do not change. Before this cutover, one effect producer hid a
transitive materialized-executable walk and a private SCC fixpoint behind a
single evaluation and co-published the other answers. Ordinary member
evaluations now perform their local joins over recorded dependency edges. The
evaluation that closes a recursive group joins the already-recorded member-local
and external inputs once, then publishes the group's common idempotent answer.

On `01817_enum_reduce_over_a_range_takes_an_operator_function_reference_as_its_reducer`,
`Range.reduce_cont/6` first waits on `Range.reduce_step/6`, which waits back on
`Range.reduce_cont/6`. The second reduce-cont evaluation closes and settles both
executable-effect products at generation 1 under one group id. Each member
already has one suspended request on the pull stack, so those requests resume as
one cache hit per member without another producer evaluation.
`the_drain_arbiter_publishes_readiness_only_movement_and_attributes_every_evaluation`
pins those hits by product identity. A reduce over a list does not reach this
cycle: `Enum.reduce/3` folds a list with `:lists.foldl/3`, which recurses on
itself.

The additional 3/5/13 unexplained product evaluations were recursive effect
members retried from an `ExecutableEffects(callee)` wait without an intervening
product movement. The replay now names such a run: a re-run of a still-pending
product to the waits it recorded is counted in `repeated_evaluations`, and its
cause is `Reentry` when nothing moved. On today's `interp` streams of the three
fixtures, none occurs.

The retained unchanged request does zero scheduler-formula evaluations, zero
product evaluations, zero settlements, and zero cross-request recomputations.
It makes one request for `RootBackendProduct`, records one retained cache hit,
and does not enter the scheduler drive or move the retained backend product. An unreachable
edit has the same product profile and zero displacements; only its two
source-processing formula evaluations run. Once that exact agenda drains, an
O(1) check of the activation-frontier and waiter indexes avoids cloning or
ordering either empty inventory. Reached edits evaluate only the displaced
dependency closure.

Cold, unchanged, and unreachable-edit requests have zero unexplained formula
evaluations on all three fixtures. Reached-leaf and callee-replacement requests
retain the exact unexplained formula counts 39/45, 90/122, and 156/185 in the
table order. They remain visible in both `FormulaWork.uncaused` and the exact
`CausalReport::uncaused` records, whose lengths the harness cross-checks. They
are not a cross-process exclusion or a cause inferred from nearby traffic.
Product evaluations have their own explicit unexplained class, reported in the
table above; no nearby settlement is invented as a cause.
Product identity is the structured key fields after removing JSONL renderer
metadata such as `opaque_type`; otherwise the same key nested in an outcome
wait would fail to match its top-level settlement solely because the renderer
annotates those two positions differently.

An evaluation is caused when a dependency MOVED in `[the formula's previous
conclusion, now)`, where the dependency set is the completion's `reads` UNION
the blocked-set its PREVIOUS completion recorded. `reads` alone is not enough —
`reads` and `waits` are separate maps, so a job re-run because a wait became
satisfiable has the fact only in `waits`.

`canonical_multiset()` is the comparand for two runs. Every count is keyed by
canonical identity, so two processes can be compared even though their arenas
renumber. It emits each canonical product/fact identity once, uses stable
dictionary ids in grouped evaluation/search signatures, and omits zero rows;
canonical text is report output, never replay authority. Typed owner-ordered completion waves make the complete causal
inventory reproducible: requests, evaluations, settlements, cache behavior,
recursive membership, grouped triggers, lifecycle/retraction and shift totals,
outputs, and population are all compared with no product-specific exception.

## Reading the numbers

Counts and per-unit costs answer different questions, and the interesting
failures show up in only one of them. A ladder of programs built from *n*
identical call sites separates them: complexity grows strictly linearly, so
anything that does not grow linearly is structural.

A product whose settle **count** grows with the program and whose **cost per
settle** stays flat is incremental — that is the shape to expect.
`abi_executable` holds flat per-settle costs across a 32x ladder.
`ExecutableFacts(E)` now appears in formula evaluation counts as the direct
`DeriveExecutableFacts(E)` job and in the fact publication/read ledger; it must
never appear in any per-product count. A product whose settle count is *constant* while its per-settle cost
grows is a pass wearing a product's clothes: its unit of work is the program,
not the key it is filed under.

`runtime_demand_facts_converge_across_independent_self_and_mutual_schedule_orders`
(`compiler2::drive_test`) perturbs root arrival while pinning the canonical
backend, runtime output, and exact `DeriveRuntimeDemand` work multiset.

## Hash tables

The compiler's hash tables come from `src/fast_hash.rs`: `HashMap`, `HashSet`
and `IndexMap` aliases over `foldhash::fast::RandomState`, which hashes a key
in a fraction of the instructions std's SipHash needs. Each table draws its
own random seed when built, so iteration order differs between two tables with
the same contents; code that depends on it fails run to run. A loop that interns
types depends on it, and runs over an ordered collection instead (see "Wake
order is not correctness" in [fact-engine.md](fact-engine.md)). Tables are built
with `default()` (or `with_capacity_and_hasher(n, Default::default())`) and
filled from `from_iter`, since a table with a non-std hasher has no `new`,
`with_capacity` or `from`. `clippy.toml` disallows `std::collections::HashMap`,
`HashSet`, `std::hash::RandomState` and `indexmap::IndexMap`; `fast_hash.rs`
is the one module that allows them. The runtime crate has its own
`clippy.toml` and stays on std. The `fz-engine` crate keeps its own private
`fast_hash` module (foldhash, same per-table seed) and its own `clippy.toml`;
the compiler does not import its hasher from the engine.

## Runtime probes against BEAM

`bench/maps/` holds map workloads measured three ways: compiled by fz, on BEAM, and on
hand-written arm64 sequences over the flat map layout. `bench/maps/probes.py build` writes and
builds them; `measure` prints instructions per iteration for each. `bench/maps/README.md` says
what each probe does and records the figures.

`bench/gc/` holds sixteen whole programs that each lean on one part of the collector, the heap
pool or message passing: off-heap binaries that die young or survive, gifts between processes,
rings and fan-in, list and map churn, a loop that allocates nothing, and `rhythm`, a loop that
builds and drops one list. Each prints one answer,
the same on Elixir and on `fz2 interp`, `run` and `build`. `bench/gc/README.md` lists them with
their answers and says how a built one is measured: cycles and page reclaims from
`/usr/bin/time -l`, in-use bytes from the `FZ_LOG_TELEMETRY` events.
`bench/gc/rhythm_sweep.py` runs a built `rhythm` across list lengths and prints, per length,
peak in-use and bytes copied as multiples of one list, which shows how much the collection
schedule depends on where its collections fall in the loop.

`bench/beam/` holds whole-program workloads (a tail loop, the README's quicksort, spawning and
parking processes), each one Elixir module run unchanged by fz and by Elixir. `bench/beam/compare.py
build` writes and builds them; `measure` prints cycles per unit of work for fz and for a BEAM with
one scheduler, and live bytes per parked process. `bench/beam/README.md` records the figures
the README points to.
