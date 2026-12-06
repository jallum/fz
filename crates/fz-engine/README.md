# fz-engine

The fact engine: a generic fixpoint over jobs and facts. A client names its
job and fact types; the engine owns the agenda of jobs waiting to run, the
table of facts and who publishes them, the standing waits of jobs, and the
wake of a job when a fact it read moves. The engine has no World, no types and
no telemetry, and depends on nothing in the compiler. Its only dependency is
`foldhash`, for its own private hash tables (`src/fast_hash.rs`).

The compiler's `compiler2` module is the engine's client. The engine is
described in full in `.agent/docs/fact-engine.md`.

## Modules

- `scheduler`: `Scheduler<P, F>`, the agenda plus fact table plus dependency
  index. `complete_ordered` records one job run (`CompletionEffects`) and
  returns an `AppliedStep` (changed facts, fact movements, `Wake`s, standing
  waits). `complete_with_ground_shifts` also reports retracted values. Other
  publishers of a shifted replacing fact derive it again through the normal
  wake path when their waits are met. `settle_quiescent_ordered` settles the facts it is given once nothing can
  still move them. `start_dead_waiters_ordered` is the drain's one decision
  about deadness: it starts each blocked, unqueued job whose ground moved and
  that stands on a dead wait. `unheld_waits` answers which of a popped job's
  standing waits do not hold for it. `assert_no_ready_job_is_asleep`,
  `assert_no_blocked_job_stands_on_an_unstarted_producer` and
  `assert_every_blocked_job_is_waited` are the debug checks of what a drain
  leaves. A dirty claim always has a queued or blocked publisher. Debug builds
  count dirty claims as publishers enter and leave the per-fact sets. Once the
  count reaches zero, the drain can check that invariant without visiting any fact slots.
  `DriveOutcome`, `FatalError`, `WorkStart` and `WorkStartTally` are the
  vocabulary a drive loop reports in. The engine originates one work-start
  reason itself, `WorkStart::ChangedRevisionWake` (a wake); every other
  reason is the client's, carried as `WorkStart::Client`. An agenda entry
  carries a `StartCause`: the requested reason, or for a wake the fact use that
  woke the job.
- `facts`: `FactTable`, `FactUse`, `FactChange`, `FactMovement`, `FactState`,
  `FactReadiness`, `FactReplace`, and the three client traits below.
- `deps`: `DependencyIndex` and `UnresolvedWait`: the reads and output claims
  of each publisher, the standing waits of each job, the blocked jobs, and the
  reverse indexes from a fact use to its readers and waiters. It answers `waits_reach` over the
  waits' answering jobs.
- `waits`: `StandingWaits`, the waits that stopped one run, each with the job
  the client names as its answerer (or none), kept in the order they were
  recorded and never indexed.
- `groups`: `Groups<J>`, the jobs whose answers conclude together. A group forms
  when `Scheduler::partnership` finds a producer waiting on its reader, from the
  reader, the producer and every job on the wait path (an existing group is one
  node on that path). The question changes nothing: it adds what it found to a
  `PartnerJoins`, and `Scheduler::join_partners` puts the union in one group
  once every question of a pop has been asked. It is open from formation and whenever a member is
  enqueued, and closes when a completion leaves no member queued or waiting,
  reporting the concluded facts its members publish and a job waits on in one
  more dispatch. `Scheduler::open_group_members(job)` exposes the current
  membership of an open group. In debug builds `Scheduler::assert_group_members`
  checks a client invariant against each group at a drain.
  `Scheduler::is_concluded_for(reader, fact)` asks local settledness of a member
  of the publisher's group; `Scheduler::is_concluded(fact)` asks, of any other
  reader, local settledness and every publisher's group closed.
- `agenda`: `Agenda<J, C>`, a job queue that holds each job at most once, each with the cause `C` of the request that queued it. `remove` takes a queued job off by hash delete; `pop` skips the slot it leaves.
- `ordered_set`, `ordered_worklist`: `OrderedSet` (registration-order set) and
  `OrderedWorklist` (a min-heap under a caller-supplied comparison).

## What a client implements

- `Publisher` (`Clone + Eq + Hash + Debug`): the identity of one answer. Its
  associated `Run` is the job whose run produces the answer; `run()` maps an
  answer to its job and `of_run()` maps a job to the publisher of its own
  answer. A job that answers one question per run is its own publisher. Its
  associated `Reason` is the client's own set of work-start reasons
  (`ClientReason`): `slot()` is the reason's position in `Counts`, a fixed
  `[u64; N]` array the `WorkStartTally` keeps for the client's reasons, and
  `name()` is its telemetry spelling. `Scheduler::enqueue` takes anything
  convertible to `WorkStart<P::Reason>`, so a client passes its own reason
  directly.
- `ClaimShape` on the fact key: `is_cumulative()` declares whether the fact's
  content is a monotone join (cumulative) or overwrites (replacing).
- `SemanticOrd<Ctx>` on publishers, runs and fact keys: `semantic_cmp(&self,
  other, ctx)` is a total order owned by the client's context. The `*_ordered`
  entry points take the context and compare in this order where order is
  observable (queued fact changes, readers and waiters, unresolved waits), so
  no result depends on hash order. The engine provides
  the `FactUse<F>` impl, ordering by fact and then by readiness.
- `ExternalDependencyStates<F>` (optional): answers `external_state(&F)` for
  facts whose state the client owns outside the table.
  `NoExternalDependencyStates` declares there are none.

A job run reports itself as `CompletionEffects<P, F>`: a list of
`DerivationEffects` (each the publisher, the facts it read, the facts it
owns, and which of those changed) plus the set of `FactUse` waits that stopped
the run. `CompletionEffects::single` builds the shape of a job that answers one
question per run.
