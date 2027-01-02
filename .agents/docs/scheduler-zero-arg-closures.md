# Scheduler Re-entry Is Zero-arg Closures

## Model

The scheduler does not need to understand why a process stopped. It needs one
thing: a closure it can run.

```text
scheduler runs process
process stops and leaves a closure behind
scheduler later calls closure()
process continues
```

The closure captures everything needed to continue. The scheduler passes no
message, timeout value, loop argument, continuation pointer, or resume token —
all of that is captured into the closure before the process goes back on the run
queue. So a `Process` carries just two scheduler-facing slots, one of them behind a
borrow:

- `runnable: Option<ClosureRef>` — the one re-entry verb. `ClosureRef` wraps a
  non-null pointer to a `(self)`-callable closure, so `Some` always names real
  work; `None` means nothing is queued.
- `delivery: DeliveryCell` — the receive-park snapshot (`WaitState`) and the
  in-queue of gifts, reachable only through a borrow (see [Delivery
  cell](#delivery-cell)). A matcher hit takes the park and moves the outcome
  closure into `runnable`.

`Process.state` (`ProcessState`: `New`, `Ready`, `Running`, `Blocked`, `Exited`)
names which case the process is in:

```text
Runnable (Ready) = a zero-arg closure sits in `runnable`
Blocked          = waiting for something that may later produce that closure
Exited           = no closure remains; `halt_value` is final
```

That gives one re-entry rule and one GC rule. In the JIT and AOT schedulers every
resume is `runnable()`, run through the single `fz_resume` shim. The runnable
closure is a GC root: if a process can resume after a scheduler boundary, its
live continuation state is reachable from that closure. The boundary's GC
(`Process::collect`) lists the closure among the process's roots, copies it and
everything it reaches, rewrites `runnable` to the to-space copy, and the
scheduler resumes the moved closure.

The interpreter is a parallel scheduler with the same shape but its own state. It
keeps re-entry as a `ResumeEntry` tuple (`FnId`, args, `SpecKey`,
`Vec<InterpContinuation>`) in a `resume` HashMap, driven by `pop_runnable` /
`take_resume`, and uses its own `ParkRecord` (`src/ir_interp/scheduler.rs`); it
never touches `Process.runnable` or `fz_resume`. The runnable/`fz_resume` model
below is the compiled-path model.

Compiler2's backend interpreter mirrors that idea with its own
`BackendResumeEntry` plus `Vec<BackendContinuation>` state. One quantum runs by
looping over explicit executable/entry transitions for that backend seam,
rather than re-entering through nested helper calls for each delivered resume
or local join.

## fz_resume: the one verb

`fz_resume(cont) -> i64` is a shim in the target's C convention, since the
scheduler holds its address in an `extern "C"` fn pointer. It reads the
closure's code pointer
(via `fz_closure_code_ref`) and tail-calls the body with the single argument
`(self)`. Bound values, loop args, and continuation state already live in the
closure's captures, so the shim signature is fixed regardless of what kind of
closure it resumes. Both the JIT `Runtime` and the AOT run-queue loop resume
every task through this one shim.

## Receive

A `receive` scans its mailbox when it is reached, oldest message first, and only
a miss parks. The park snapshot is a `WaitState` (alias for `ParkRecord`) stored
in `Process.delivery` once a miss must wait. It holds the receive's `site`, the
arrival's `frame`, and (if there is an `after`) the timeout state.

The site (`ReceiveSite`) is what the compiler knows about the receive: the
matcher, the `after` body's code, the pinned-value count and offset, the widest clause's
root count, and each clause's code, projector, root count and argument count. Codegen emits it once per receive as read-only
data. The frame is one closure built each time the receive is reached,
`[outer_cont, captures..., pinned...]`, and is never called. A receive of any
number of clauses builds one frame.

Receive lowering compiles the clause patterns into one matcher via the pattern
matrix and mints one continuation fn per clause body. The matcher is an IR
function (`lower_receive_matcher`, `jobs/native.rs`) whose parameters are the
message and the pinned values: the runtime hands it a pointer to where the
frame holds them (`ReceiveSite::pinned_offset`), its entry (`harness_matcher`)
loads each one's word and kind from there, and every path ends in `Term::ReceiveAnswer`,
which writes the roots and returns the clause. A bare
`receive do msg -> msg end` is just the degenerate case: its matcher always
matches and binds `msg`.

`fz_receive_park_matched` decides the receive in one step
(`sched::reach_receive`); generated code tail-calls whatever closure it returns,
exactly as `fz_resume` would, and returns the yield sentinel only when it parks.

```text
receive:
  build the frame ; WaitState = (site, frame)
  a message matches clause k -> splice it out, return the outcome closure (no yield)
  no match, `after 0`        -> build and return the after body closure (no yield)
  no match otherwise         -> park = WaitState ; arm the after-timer ; Blocked ; yield
```

A process with a park has therefore already searched its whole mailbox, so
a sender tests only its own message.

When a message matches, `ParkRecord::outcome_closure` turns the winning clause
template into a runnable zero-arg frame, which `materialize_outcome_frame` pushes
onto the process's continuation region in the parked frame's place (see
"The continuation region" below). The template env is
`[outer_cont, cap0, …]`; the outcome env splices the clause's arguments in
after the outer continuation: `[outer_cont, arg0, …, cap0, …]`. The matcher
writes the clause's *roots*, the outermost argument subjects reached through
tuple fields, struct fields, list heads and list tails (a bitstring field or a
map value ends a path and is its own root), so roots never lie inside one
another. A clause whose roots are its arguments in order resumes over the roots
directly. Any other clause has a projector beside its matcher: an IR function
(`lower_receive_projector`) whose parameters are the roots, read from the
buffer by its entry (`harness_projector`), and which reads each argument out of
them by the same projections the plan names and answers with
`Term::ReceiveAnswer`. `ParkRecord::outcome_closure` runs it, under the
receiver, before building the closure. A scan hit
returns that closure to the receive that is running. A sender-side hit is
delivered in two halves: the sender runs the matcher (`ParkRecord::try_match`
with the sender as the allocating process, which the matcher uses for allocation
only: a guard's `self()` is a pinned value the receiver took at park time, see
[pattern-matching](pattern-matching.md#receive-guards-run-on-the-sender)), cancels the after-timer and calls
`sched::gift_match`, which copies each root once into
a gift on the sender's heap (`sched::gift_copy` over `Stored` values: measure,
then copy into one block of the measured size; no record of what was copied is
kept; a root that is a number, atom or pid measures zero) and queues a `Gift { segment,
payload: GiftPayload::Match { clause_idx, roots } }` on the receiver's
`in_queue`; a miss calls `sched::gift_message`, which gifts the whole message
as a `GiftPayload::Message`. These two functions are the only implementation of
"gift and queue": `sched::probe_sender` (JIT and AOT) and the interpreter's
`probe_parked_receive` differ only in which matcher runs and which record holds
the after-timer. A copy that allocates nothing gifts nothing: `gift_copy` of no
values, or of values that cross as they are (a number, an atom, a pid, the empty
list, a pointer the sender does not own), measures zero and returns `GiftSegment::empty()` without
opening a window, and grafting it is a no-op. The receiver's dispatch drains its in-queue: a matched
receive's segment is grafted, the park record is taken, and the outcome closure
is materialized (`sched::deliver_in_queue`); a message's segment waits in the
receiver's `Mailbox` until a receive takes the message, and grafts then. The queued
entry is the partial closure: a clause index and the gifted roots, no new
heap object type.

This is outcome-closure delivery, not mailbox delivery. A sender-side hit does
not enqueue the message and does not wake the receiver for a second mailbox
scan. The matcher projects only the winning arm's useful payload, the sender
copies only that projected capture set, and the receiver resumes from an
outcome closure built on its own heap. Mailbox traffic is the miss path only: a
rejected message is gifted whole as `GiftPayload::Message` and joins the
mailbox, with its segment and outside the receiver's heap, when the receiver
next drains its queue. A sender never writes into a
receiver's heap, and a receiver whose receive is already matched is not probed
again; its later arrivals are misses.

For compiler2-native codegen, that resumed clause body is just another
continuation boundary. The parked outcome closure publishes the argument
projection; if the resumed native body then tailcalls a callee whose published
return lane differs from the body's own published return lane, codegen must
insert a compiler-generated boundary adapter closure and pass that adapter as
the callee's continuation. Passing the receiver's outer continuation straight
through would let the callee deliver on the wrong ABI lane and corrupt the
resumed receive path.

The parked frame always resumes clause/after bodies through an explicit
continuation closure for the post-`receive` join. There is one receive-join
contract now: outcome code hands the joined value off explicitly instead of
relying on an alternate `outer_cont` mode.

```text
message arrives for a waiting receive and matches clause k:
  outcome = wait.outcome_closure(k, roots)   # clause k's code over [outer_cont, args projected from roots..., captures...]
  wait = None ; runnable = outcome
  core.make_runnable(pid, &mut state)   # Blocked -> Ready, queued once
```

The scheduler never passes the message to the closure. The message is already
consumed and its useful parts captured. Two entry points drive this:
`reach_receive` walks the mailbox in arrival order when the receive is reached
(rejected messages stay in the mailbox — Erlang save-queue semantics), and
`probe_sender(sender, receiver, msg)` runs the matcher on `send` arrival for a
process that is already waiting and bypasses the mailbox entirely on a hit. The
JIT `Runtime` and the AOT scheduler deliver every send through `probe_sender`;
the interpreter runs the same shape with its own matcher
(`IrInterpRuntime::probe_parked_receive`). Every path drains the receiver's
`in_queue` as the first act of a dispatch, before the runnable closure or resume
entry is taken: `deliver_in_queue` in `run_until_idle` (JIT) and
`dispatch_quantum` (AOT), `IrInterpRuntime::deliver_in_queue` in
`drive_backend_until_idle`. A receiver that exits with gifts still queued drops
them with its `Process`, as it does the segments of messages still waiting in its
mailbox; each un-grafted segment returns its block to the pool.

## Delivery cell

A send and a receive contest three things: the park record, the in-queue and
the walk of the mailbox that decides whether the receive parks at all. They
live in one `Delivery` (`runtime/src/delivery.rs`) inside one `RefCell`
in `Process.delivery`, and a `&mut Delivery` can only come from its borrow. The
mailbox stays outside the cell: only the owning process touches it, and only
after a drain. Each critical section holds the borrow from its first read to its
last write:

- `sched::reach_receive` holds it across the mailbox walk and the park install.
  If the walk and the install were separate sections, a delivery between the
  end of the walk and the install would find no park to probe while the walk
  had already passed the mailbox, and nobody would probe the message. Under the
  borrow the delivery runs only after the install and is probed against the park.
  A hit or an `after 0` miss returns without installing a park.
- `sched::probe_sender` (and the interpreter's `probe_parked_receive`, whose
  caller takes the borrow) holds it across reading the park, checking for a
  pending match, running the matcher on the sender, queueing the gift and
  cancelling the after-timer. The first hit decides the receive. A later sender
  finds the match queued (`Delivery::undecided_park` is `None`) and gifts a
  plain miss without running the matcher.
- `sched::fire_after_timer` (and the interpreter's `wake_receive_after`) takes
  the park under the same borrow, so a timer and a hit win or lose the same way:
  the loser finds no park, or a park whose timer id is not its own. The
  stale-timer check in each scheduler's `wake_expired` is the fallback for a
  timer that fires after the hit cancelled it.
- `sched::drain_in_queue` pops each entry under its own borrow, so the answer to
  an exit signal, which ends the process and takes its park, runs without it;
  `deliver_in_queue` takes the park for a matched receive under a fresh borrow.
  The process is the only one that drains its queue, so nothing is queued
  between the pops that the borrow would have kept out.

The matcher a sender runs executes with the receiver's borrow held, so a nested borrow
of the same receiver panics; matchers never send.
The interpreter keeps its own park record in `IrInterpRuntime.backend_parked`
rather than in `Delivery`; its probe, timer and delivery paths still take the
receiver's borrow for the pending-match decision and the in-queue.

`delivery` is declared before `heap` in `Process`, so a process dropped with
gifts still queued drops them first: each `GiftSegment` returns its block to
the pool (a block below or within the table) or the allocator (an exact block above it) and releases its stubs. A receiver left parked
when the run ends is torn down this way, and `fz.runtime.run_ended` reports that
the pool got every block back ([runtime telemetry](runtime-telemetry.md)).

A scheduler runs on one OS thread (`src/exec/runtime.rs`), so the borrow is never contended.

## Timeout

An `after` clause is a second closure to run if the timer wins. Receive lowering
mints the after-clause body alongside the message-clause bodies, and the site
records its code. The after closure is built from the frame when the timer wins.

```text
receive ... after 500 -> :timeout:
  scheduling core schedule_timer(pid, 500ms) -> TimerId
  WaitState.after_timer_id   = TimerId
  state = Blocked
```

The timer wheel entry holds only `(id, deadline, pid)` — not the closure. When it
fires, `fire_after_timer` checks the parked task still holds that exact timer id,
then builds the after closure from the frame into `runnable`; the scheduler makes the task runnable
through its core. If a message matches first, the matcher-hit path cancels the
timer via `timer_cancel` and schedules the matched outcome instead. Either way
the runnable result has the same shape: `runnable()`.

## The Scheduling Core

`SchedulingCore` (`runtime/src/sched_core.rs`) owns the run queue and the timer
wheel. The JIT `Runtime`, the AOT `AotScheduler`, and the interpreter's
`BackendSchedulerAdapter` each hold one and implement `Scheduler`: `core()`
exposes it, `wake_expired(pid, timer)` says how an expired timer wakes that
path's process (`fire_after_timer` for JIT and AOT; the interpreter queues the
parked receive's `after` entry), `observe(event)` receives every runtime event the core reports (see
[runtime telemetry](runtime-telemetry.md)), and
`run_destructor(process, closure, payload)` (the payload a `Stored` word and kind) runs one resource destructor closure
as fz code (see [`end_quantum`](#the-step-after-a-quantum)), and
`retire(process)` frees what the scheduler holds for a process that has exited
(see [The process table](#the-process-table)).

`SchedulingCore::make_runnable(pid, &mut state)` is the one way a process
becomes Ready. It takes the process's state word, moves New, Running or Blocked
to Ready and pushes the pid once, and returns whether this call made the process
runnable; a process that is already Ready is in the queue and is not pushed
again, and an Exited one never runs. Spawn, send, yield and timer wakes on all
three paths go through it, so `Ready` and "in the run queue" are the same fact.
`probe_sender` and `fire_after_timer` only report their decision; the caller
hands it to the core.

`next_runnable` is the single loop and the single definition of idle:

```text
loop:
  if a timer is pending:   read the clock and wake every process whose timer expired
                           (observe(TimerFired) for each, then each scheduler makes
                           the woken one runnable through its core)
  if a process is runnable: return it
  if a timer is pending:   observe(SchedulerSlept(wait)); wait on the clock until its deadline
  else:                    return None   # idle
```

The clock is read only when a timer is pending, so a program that arms no
timer never asks the time.

### The loop's machine-code boundaries

The release build inlines freely across the runtime, so a run-queue loop and
everything it calls can compile into one machine function with one register
allocation. A change to any helper inlined there, even on a path the loop never
takes, then moves the loop's registers and its cost. `runtime/src/loop_boundary.rs`
holds every function the loop calls that must stay out of line, and nothing
outside it marks one:

- `run_queue_loop` puts the AOT loop apart from the setup and teardown in
  `fz_aot_run_main`.
- `deliver_queued` is a non-empty in-queue's delivery. `deliver_in_queue`
  checks `Delivery::has_gifts` first, so a dispatch with nothing queued only
  reads the in-queue.
- `wake_expired_timers` and `sleep_until_next_deadline` are `next_runnable`'s
  timer and idle arms.

What is left in the AOT loop's machine function is the loop itself: the
process-table lookup, the budget reset, the in-queue check, the take of the
runnable closure, the resume call, `next_runnable`'s run-queue pop and the
requeue. A release build's inline remarks (`cargo rustc -p fz-runtime
--crate-type staticlib --release -- -C remark=inline`) show what each machine
function holds.

A program is idle only when nothing is runnable and no timer is pending. The
JIT's `run_until_idle`, `aot_run_queue_loop` and the interpreter's
`drive_backend_until_idle` all loop on it. The core also records the program's
end (`halt`, `process_ended`), after which `next_runnable` returns `None`
whatever is still runnable. `process_ended` keeps the main process's final
value (`main_value`), because the process itself is cleaned away at its exit. `halt_hook::<S>()` is the `ExecCtx::halt` hook. `timer_schedule_hook::<S>()` and
`timer_cancel_hook::<S>()` give the one pair of `ExecCtx` timer hooks,
instantiated per scheduler type.

The interpreter arms a timer for a receive with a positive timeout through the
same `ExecCtx` hooks and records its id on the `BackendParkRecord`; a matching
send cancels it, and an expired one queues the receive's `after` entry. The
interpreter's macro path (`keepalive_pid`) leaves its finished process Blocked
(off the queue, holding no timer) until the next entry queues it, so the core
reports idle once only that process remains.


### The step after a quantum

`sched_core::end_quantum(scheduler, process)` is the one step that follows every
quantum on the JIT and AOT paths, in every state. It reads how the quantum ended off the
process (`Process::quantum_end`, a `Disposition`: runnable means `Requeue`, `Blocked`
means `Parked`, anything else means `Exited`) and branches on it once. A process
that runs on goes through `end_live_quantum`, which collects when `Heap::should_gc`
holds and clears the quantum's yield reasons. A halted process goes through
`end_exited`, which clears the yield reasons, marks it `Exited` without collecting
it and releases every object on its off-heap chain with
`Heap::release_resources_at_exit`, since nothing is live. `end_exited` is `#[cold]`
and never inlined: a process exits once and ends many quanta, and the path a
parked or requeued process takes holds no test of whether it exited. Nothing a
collection would forward is read after the exit, so the heap is released as it
stands. BinRefs and Resource stubs share one chain per generation (`off_heap_head`,
`off_heap_old_head`), told apart by the kind tag of each link. The sweep (`off_heap::sweep`) decides each stub, once, the same way
after a collection and at exit: a survivor is relinked, a dead BinRef releases
its SharedBin, and a dead Resource whose last reference this was queues
`(destructor, payload)` on `heap.pending_dtors`: the destructor is the literal
closure word the `Resource` holds, outside every heap, and the payload is the
raw `u64`, so the queue holds no heap word and nothing is forwarded for it.
`GcStats::stub_visits` counts the chain links the one sweep followed; it is not
published on `fz.runtime.gc`.

Both paths then drain `pending_dtors` oldest first, handing each payload as
an integer's word and `ValueKind::INT` to
`Scheduler::run_destructor` (no box is made for it) and counting it in
`Process::dtors_dispatched`. A destructor runs to completion under a fresh
reduction budget; one that yielded would overwrite the process's own
continuation and is a fault. The JIT enters `fz_drain_dtor_entry` through
`target::call3`, the AOT scheduler does the same through the address
`fz_aot_set_drain_dtor_entry` registered, and the interpreter interprets the
closure. It returns the `Disposition` (`Requeue`, `Parked`, `Exited`) the driver acts on,
and reports what it did through `Scheduler::observe`: the `Collection` it
performed, right after collecting and before any destructor runs, and the
exited process, after its destructors have run so `dtors_dispatched` counts the
ones the exit dispatched. An exit ends with `Scheduler::retire(process)`; the
process is not read after it. The interpreter calls it too, after a park or an exit; it
never yields. A parked receive's environment and continuations live in the
interpreter, so `Scheduler::collect_heap` (default: `Process::collect` with no
transient roots) is overridden to pass their heap refs as the transient roots
and write the forwarded refs back. A process a caller lends the interpreter
(`run_backend_entry_on_process`) is not cleaned at its exit: its caller holds
refs into its heap, so it is returned whole.

### The process table

`ProcTable` (`runtime/src/proc_table.rs`) holds the live processes of one
scheduler. The JIT `Runtime`, the AOT `AotScheduler` and the interpreter's
`IrInterpRuntime` each own one, and each `Scheduler::retire` is
`ProcTable::retire`. It is an array of pointers to `Process` indexed by slot, as
Erlang's process table is: every process lives in a shell of a chunk that is
never moved, so none moves when the array doubles, and the `*mut Process` that compiled code holds stays
valid for the process's whole life. The array starts with 8 slots and doubles
when every slot is in use, up to 2^20.

A pid packs `generation << 20 | slot` into the `u32` a pid ref carries. Twenty
bits of slot allow 2^20 live processes, Erlang's default limit; the twelve bits
of generation count the exits from a slot, and the free slots are reused oldest
first so a slot's generation advances only after every other free slot has
been used. Slot 0 is never used, so no process has pid 0 and the first process of
a table is `MAIN_PID` (1). A generation wraps from 4095 to 0; a pid 4096 exits
old names the slot's occupant again. `#PID<0.N.S>` prints the slot as `N` and
the generation as `S`.

`get_ptr(pid)` is a mask, a load and a compare of the whole pid with the pid the
occupant carries, so a pid whose process has exited, or that never named one,
finds nothing. A send to it returns without touching anything, and a timer
that fires for it is dropped, even when a later process holds the slot.

An exit is cleaned while its heap is hot. `end_quantum` observes the exit and
calls `retire`, which runs `Process::vacate` (every heap block returns to the
pool, the off-heap chain is released, the queued gifts, the mailbox and the
handlers are dropped), frees the slot with the next generation, and puts the
shell on the one idle-shell list (`free_shells`). The shell keeps the buffers it
grew, emptied: the gift queue, the mailbox and the handler stack. `spawn` takes
the oldest free slot and the newest idle shell. When the list is empty the
table refills it with a slab (8 shells, doubling to 256, one allocation each),
so a spawn pays for a shell's memory a slab at a time and a process spawned
after warm-up makes no allocation of its own. A slab holds its shells in an
array, then, from the next `REGION_CHUNK_BYTES` boundary, one continuation
region chunk for each shell: the chunk is the region's first, so a process's
first frame costs no allocation either. A slab's shells are uninitialized
until a spawn carves one. `Process::with_node` builds a process
and `Process::reuse` resets a shell in place; both name every field, so a new
field fails the build until both set it. `Process::new` and `Heap::new`, each
on a node of its own that counts memory, exist only for tests: they build under
`cfg(test)` or fz-runtime's `test-support` feature, which fz's dev-dependency
turns on. `ProcTable::take` returns only a lent
process; a spawned process is retired, not taken. The program's end drops the
live processes and the carved idle shells, then frees the slabs.

A process's gift queue (`DeliveryCell`'s `in_queue`) and mailbox queue are
`SlotQueue`s (`runtime/src/slot_queue.rs`): the oldest entry sits inline and
later entries spill to a `VecDeque`, so a process that receives one message at
a time allocates no queue storage.

Nothing reads an exited process: what the program needs from the main process
at its end is the core's `halted` status and `main_value`, and an observer of
`process_exited` reads the process before it is retired. A process a caller
lends the table (`lend`) is not cleaned and keeps its slot until `take` hands it
back.

## Mid-flight Reduction Yield

A back-edge yield is not a different shape. The process is mid-loop, and the live
state is the next loop iteration plus the current continuation. The compiled back
edge spends one reduction and yields when the budget is gone:

```text
reductions_remaining -= 1
if reductions_remaining <= 0:
  k = closure capturing the loop roots
  fz_yield_mid_flight_report(k, remaining, YIELD_REASON_REDUCTIONS)
  return YIELD_PTR
else:
  tail_call loop(next_loop_args)
```

`fz_yield_mid_flight_report` stores `k` into `runnable` (`set_runnable_closure`),
banks the burned reductions, and returns the `YIELD_PTR` sentinel so the trampoline
hands control back to the scheduler. `k` is then a GC root, forwarded to its
to-space copy at the boundary if GC runs, and restart is `k()`.

The budget mechanism is in [`reduction-yielding`](reduction-yielding.md). The
yield closure is built only on the exhausted-budget branch; the continuation a
non-tail call leaves behind is built every time, as described next.

## A continuation is a heap object built and read by inline code

Every continuation a non-tail call leaves behind (`Term::Call`,
`Term::CallClosure`, and the `NativeEntryAbi::Continuation` delivery) is a
one-argument closure on the process heap. `build_cont_closure`
(`src/compiler2/native_codegen/closure.rs`) emits the whole construction as CLIF.
The placement is `emit_place` (`native_codegen/place.rs`), the one inline bump:

```text
top, end = heap.bump_top, heap.block_end           one paired load
heap.bump_top = top + frame size                   the claim, before the compare
if heap.bump_top > end:                            tip block full (cold)
  heap.bump_top = top                              the claim is put back
  fz_heap_room(process, size)                      the runtime climbs or parks; clobbers no register
  top = process.cold_answer                        the address it found
placed:                                            both paths join
  the allocation site's counter += 1
[top+0..16] = head image                          header, code address: ldr q; str q
[top+16 ...]        = ref words, then stored pairs, then raw words
```

A continuation frame stores no kind bytes. Each slot is held as the code that
builds and resumes it holds the value (`native_codegen/frame_shape.rs`,
`FrameShape`): a value held as a ref (`ValueRef`) is a whole ref word; a
value held as a word and a kind (`Stored`, and a destination) is a pair, the
word and then its kind as a full word; an int, float or atom the code holds
bare is a raw word. The words are laid out by class in that order, each class
keeping the order the code names its slots, so the frame's header counts
`refs` and `pairs` (6 bits each, in the arity field) and its word count, and
nothing else. Slot 0, the outer continuation, is the first ref. A shape the
header cannot count (64 refs or pairs, or 8192 words) is a builder's defect for
a frame and a refusal for a shared body frame.

The yield closure of an exhausted budget is placed the same way. The header
and code address are written by `emit_closure` (`native_codegen/inline_object.rs`),
which also writes them for a program's closures with captures, counted under
`closure` instead of `continuation`. Both words are constants of the site, so
they are copied from a read-only 16-byte head image that the module holds once
per distinct header and function (`native_codegen/closure_head.rs`).

`heap::INLINE_ALLOC_LAYOUT` and `process_abi::PROCESS_HEAP_OFFSET` give the field
offsets, and a heap test pins them against the real fields. Because the placement
counts its own allocation after the join, `System.alloc_stats()` (with memory counting on) reports every
continuation in its own `continuation_allocs` / `continuation_bytes` row (the
total includes it); the `closure` rows count only closures a program makes. The
stats map holds 34 entries, past `MAP_FLAT_MAX` (32). A capture does not mark a list shared: whether a cell a
continuation holds may be rewritten in place is the compiler's call-site
ownership decision, and an argument that a retained alias may reach is published
before the call.

Slots are read by inline loads (`load_slot`: one load for a ref or raw word,
two for a pair, converted to the representation the code wants), and a
continuation is delivered with `return_call` / `return_call_indirect`, so a chain
of pending continuations lives in the process's continuation region rather than
the native stack.

A continuation function is compiled for one frame shape, so every slot's offset
and the frame's size are constants of the code: a read takes no count from the
frame's header, and the frame's end is its address plus the shape's size. The
collector alone reads the header: it follows the `refs` ref words as it follows
a root, each of the `pairs` as a word under its kind word, and never reads a raw
word. The runtime builds frames of the same layout (`ContinuationShape`) for a
receive's clause, after and arrival bodies and for the handler a raise delivers:
an argument the runtime delivers is a pair, a capture keeps the class it had.

A continuation is resumed at most once (the rule is written on
`fz_ir::Cont`). At entry a continuation function reads every slot and its
outer continuation into registers, then `release_resumed_frame` stores the
frame's address into the region's top (`region_top = F`), which drops the frame
and every frame made after it. No ref names a slot of a frame (a ref word is
held whole, and a pair or raw word read as a ref is boxed), so a frame is dead
once its slots are read. The mid-flight yield continuation body releases its
frame the same way before it calls the callee. The back-edge yield stores a raw
int, float or atom straight into the frame's raw word, and the body reads that
word bare. Only a capture whose type is an integer, a float or an atom is raw
(`AbiValueRepr::for_ty`); an `any` or `int | float` capture is a `ValueRef`.

### The continuation region

A pending call's frame is pushed onto the process's own continuation region
(`runtime/src/region.rs`, `Process::region`), not the heap. The region is a list
of chunks, each `REGION_CHUNK_BYTES` (512 bytes) long and aligned to that size, filled
in order. A chunk starts with a 48-byte header that links it to its neighbours,
holds where its frames end and holds the region's ledger (chunk count, windows
held, and the peaks), and the frames follow it. The process holds only `top`, a
single word: the chunk it lies in is `top` with its low bits cleared. `top`, the end of the newest live frame, is the word of the process at
`PROCESS_REGION_TOP_OFFSET`. A push (`native_codegen/region.rs`) loads `top`,
adds the frame's size and tests whether the two addresses lie in the same
`REGION_CHUNK_BYTES` window with one exclusive-or and shift; if they do, it stores
the new top, and if not it calls the cold entry `fz_region_room`, which moves
`top` to the start of the next chunk (a chunk already held, else a new one) and
answers the address. The room test reads nothing but the pointer. A frame always
ends at least 16 bytes before its window's end, so a frame never ends on the next
window's first byte, and a frame wider than a window gets a chunk of its own,
rounded up to a whole number of windows with 16 bytes to spare (the widest frame, 8191 words, takes 66,048 bytes). A window past the first of such a chunk is not a
chunk start, so the `top` after its frame stands in the chunk's last 8 bytes, an
address that is 8 modulo 16 (no frame ends there), and the chunk writes its own
address into that word; the next push finds `top` past its window and the runtime
reads the chunk from the word.

A process starts on the first chunk of its slab (`Region::on_embedded_chunk`):
its header is marked `embedded`, so the region never frees it and its first
frame costs no allocation. A region built without a shell of a table (`Region::new`)
has `REGION_EMPTY_TOP`, which fails the room test for every size, and takes its
first chunk from the block pool at its first push. A frame wider than the first
chunk's window takes an oversize chunk after the first chunk, which stays
the first of the list. A chunk left behind
by a release stays linked, so crossing the same boundary again allocates nothing.
A push that does not fit `top`'s window starts the chunk `top` is in over when
nothing in it is live and the frame fits it; otherwise the frame goes to the next
chunk, which is replaced by a larger one when it is too short. A push never gives
back the chunk `top` is in (`Region::chunk_for_frame`), so a frame released just
before a push is whole until the push returns.
When a process parks, is collected or exits, the region keeps the chunk its top
is in and the next one and returns the rest (`Region::trim`); a quantum that ends
in a plain yield leaves the region as it is, so a process that went deep once and
then only yields keeps those chunks until it parks, collects or exits. A process shell that ends its life keeps its
first chunk (`Region::retire`), as a heap keeps a block, with `top` at the start of its frames, so
the next life on the shell pushes its first frame without an allocation.

Frames are released newest first, so the frame an entry releases is always the
newest live one; a raise abandons the frames made since its `try` and a release
below them drops those too. The region holds the compiled pending-call frames, a
mid-flight yield's frame (an ordinary region frame held in `Process::runnable`), a
receive's parked frame, the frame a receive's outcome or `after` resumes in, and
the frame a raise delivers to its handler. The heap keeps the frames the region
cannot hold: a shared body frame (every continuation of its body writes it in
place and none releases it), the entry thunk's frame, the main process's inner
frame and the static halt continuations. A frame's slot 0 may name a frame of
either kind, so a chain of pending calls runs through both.

The runtime builds the frames it makes with `materialize_outcome_frame`. A
receive's outcome takes the parked frame's place: the parked frame is the
newest frame of its process's region, so the runtime releases it and pushes
the outcome (the clause's arguments, then the frame's kept pairs, then its
raws). When the outcome fits where the parked frame was, it lands at the same
address, and the copy moves the raws first, then the kept pairs, then writes the
arguments, so no word is read after it is overwritten. When it does not fit, it
goes to the start of the next chunk and is copied from the parked frame, which
that push did not give back. A raise's
handler frame is built from the handler record's image: when the record's
outer continuation is a frame of the region, the raise first releases everything
above that frame, and the handler's frame is built there; otherwise nothing says
how much of the region the raise abandoned and the handler's frame goes on top.

Every chunk but a process's first is a block of the heap's block pool and lies in
the heap's range: a one-window chunk is of the pool's region class (batches of
`REGION_BATCH_CHUNKS` chunks claimed aligned to `REGION_CHUNK_BYTES`, kept on the
thread's free list and, at thread exit, the spill list), and an oversize chunk is
an aligned exact span. In debug builds a chunk given back to the pool is filled
with `UNWRITTEN_BYTE` (`region_chunk_give`), so a frame read after its chunk was
given back sees an implausible value. A region that crosses a chunk boundary calls the system
allocator only when the free list's own storage grows. The age table marks the
span of every chunk `REGION`. The bytes a batch's claim skips to reach its
alignment are fresh and unmarked; when their length is the span of a pooled class
(always, for a 512-byte window) they rest on that class's free list as an idle
block, counted in `idle_bytes` by the class's capacity, with no lock and no span
list entry, and any other length joins the span list. The class is not trimmed: a chunk is smaller than
a page, so idle chunks keep their pages.

The chunks are counted in the memory figures: `in_use_bytes` and
`peak_in_use_bytes` of the block pool include every chunk a region holds, in
`block_bytes` when a region takes it and in `idle_bytes` when it rests in the
pool (`embedded_chunk_allocated` and `embedded_chunk_freed` count a shell's own
first chunk), whether its frames are live or it is retained for the next push.

A collection never moves a region frame. `Process::collect` walks the frames of
every chunk, from each chunk's base to where the pushes of that chunk ended and
below `top` in the newest, with `continuation_for_each_edge`, forwarding each slot
in place. A region pointer is a third class to the forwarders: untagged, as a heap
pointer is, but in a chunk the age table marks `REGION` (or, for a process's
first chunk, outside the heap range). The trace of data never meets one, so
`FromSpace::moves` asks only the literal bit and the age table, and a minor
collection leaves a chunk because it is not young; the roots and the
slots of a frame, which may hold one, ask the heap range and, in a major
collection, the region mark first (`Tracer::forward_root`, `forward_frame_slot`). A debug build checks that every pointer the
collector classifies is a literal, in a heap block, or in a chunk of some region,
and that no heap data object's edge points into a chunk. A frame does not count
toward the heap's young bytes, so a program's collections follow what its data
holds. Its bytes do count in the work a minor collection does, which sizes the
next young budget, and in the live bytes a collection leaves
(`Heap::live_total`), which the choice of a major collection reads, so every
collection asks the region for its live bytes
(`Region::live_bytes`). Each chunk's header keeps the live bytes of the chunks
older than it. A push that enters a chunk (`Region::push_slow`) marks that
count stale, because the older
frames may have changed while `top` was below it; `live_bytes` counts up from
the newest chunk whose count still stands, recording each count on the way. So
the count costs the chunks entered since the last one, not the depth of the
stack. Deep copy still refuses a frame.

The region's figures are on the `process_exited` event: `region_peak_chunks`,
`region_peak_bytes` and `region_live_bytes` (frames still held at the exit: zero
for a process that returned through every frame). `continuation_allocs` and
`continuation_bytes` count the frames compiled code builds.

### Shared body frames

A body that calls many times is cut into one continuation per call, and each
resume would otherwise carry every value still live across it, so the code and
the frames grow with the square of the calls. `native_body_frame::frame_bodies`
instead lets a chain of continuations share one heap frame. A continuation joins
a chain when it is built at exactly one site, by another continuation of the
chain, nothing else enters it (a direct call, closure, protocol, `try` handler
or `receive` does), and at least `MIN_CHAIN` (16) continuations precede it.
The chain's root is built with a slot for every value the chain holds
(`BodyFrame { role: Root, lanes }`); each member (`role: Member`) is handed the
frame itself: its builder writes the values new at the site with
`Prim::FrameStore`, clears the boxed slots whose values die there
(`Prim::FrameClear`), points the frame's code at the member
(`frame_resume_at`), and the member reads what it uses with `Prim::FrameLoad`.

One value has one slot. The IR names a value by whichever block parameter holds
it: the clause-body block that makes a call receives the chain's values under
different variables than the continuation's entry block does. A site's capture
resolves through `carried_values` to the value every jump into its block passes
it before the frame looks for the slot, so a value the frame holds is never
stored again and a root's slots grow with the values the body makes, not with
the square of its calls (two hundred closures called in one body take 370
slots).

A frame's counts are those of its root's closure header: at most 63 refs, 63
pairs and 8191 words (`ContinuationShape::fits`). A root placed wider than that is
refused after placement: it and its members get no frame, the chain keeps a
continuation per call, and `[fz, compiler2, native_program, frame_refused]`
reports the root and its slot count. A header never states counts other than
the ones it was given: `ContinuationShape::header_word` refuses a shape past them.

A body frame is never released at a resume: later members still read it, so the
entry harness skips `release_resumed_frame` (the store to the region's top, and the
poison under `poison_dead_frames`) for every continuation that runs in one. A collection
reclaims the frame once the chain is done. The poison fixtures include two long
bodies (01253, 01255) so a release of a shared frame fails loudly.

A frame a collection kept lives in an old block, and a store into it that names a
younger object would be invisible to the next minor collection. Every frame
store and clear therefore first tests the frame's literal bit and then the age
table (`CodegenFn::frame_young_or_copy`, using `emit_is_young`), and calls
`fz_frame_for_write` only for a frame that is literal or old; it only copies, to
the tip, and the store goes to the copy, which the rest of the step uses. A young
frame outside the tip (one too large for the tip is parked alone in a young block)
is written where it is. `Heap::old_targets_copied` counts the copies of old frames
and the `process_exited` event reports it as `old_targets_copied`. A clear overwrites
a dead slot with nil in the form the slot holds a value, so the frame does not
keep the value reachable and every slot always holds a value the collector reads.

The `poison_dead_frames` cargo feature builds a compiler whose release goes
through the runtime (`fz_region_release_poisoning`), which fills the released
frame and everything above it with `0xDEAD000000000008` before it stores the
top, and `FZ_POISON_LATE_OUTER_READ` makes it read the outer continuation after
the release. `cargo test --features poison_dead_frames --test poison_dead_frames`
runs the native paths of representative fixtures under poison and checks that
the late read fails. CI runs that command as its own pull-request step
(`.github/workflows/ci.yml`); the workspace step and the coverage run do not
pass `--all-features`, because the feature replaces the one-store release with a
runtime call. The local gate does not run it.

## Spawn: a fresh task is still just a closure

A fresh task has no continuation yet, so spawn builds one. Its `runnable` is an
**entry thunk**: a one-capture closure whose code is `fz_entry_thunk` and whose
capture[0] is the task's *inner* closure (`mint_entry_thunk`). On first resume the
thunk reads the inner closure, picks the halt continuation matching the inner
closure's `halt_kind`, and tail-calls the inner body `(inner, halt_cl)`.

The inner closure is one of two things:

- a spawned user closure, deep-copied from the sender's heap into the new task's
  heap by `sched::spawn_copying_closure` (`spawn_copying` for the interpreter's
  argument lanes), the one spawn copy of the AOT, JIT and interpreter
  schedulers. The child starts with the normal first block (`FIRST_BLOCK_BYTES`, 256 bytes) and the copy
  grows it by the heap's usual chain; the child has not run yet, so nothing
  else reaches its heap and the copy needs no gift; or
- a synthetic main-style entry. A `main` function has a raw `(cont)` body, so
  `mint_main_inner` wraps the raw fn pointer in a raw-int capture (GC never treats
  it as a heap reference) behind the fixed `fz_main_trampoline` body, which reads
  the pointer and tail-calls `main(cont)`. The inner closure's `halt_kind` is set
  from the entry fn's computed halt seam, the same way on the JIT spawn path and
  the AOT `fz_aot_run_main` path.

Either way the spawned task's `runnable` is a closure, resumed through `fz_resume`
exactly like a continuation. The entry thunk and inner are scheduler scaffolding
prepared before the task runs, so spawn resets the heap's alloc stats afterward —
alloc telemetry then measures only the task's own execution.

## Halt continuations

When a resumed body finishes, it calls a halt continuation that records the final
value into the process. There are five per program, one per return repr kind:
`0=ValueRef`, `1=RawInt`, `2=RawF64`, `3=RawAtom`, `4=Stored`. Each is a zero-capture closure
whose code pointer is the matching `fz_halt_cont_body_*` Cranelift body. Codegen
emits them once, as read-only data objects (`fz_halt_cont_strict`,
`fz_halt_cont_i64`, `fz_halt_cont_f64`, `fz_halt_cont_atom`, `fz_halt_cont_stored`),
and code takes their address directly. The stored body takes the value's word and
kind and records both. The closure header packs `halt_kind` into its flags (low 13
bits = capture count, high 3 bits = halt kind), which is how `fz_entry_thunk` selects
the right halt continuation for the inner body.

A thin function reference (a `MakeFnRef`, a function value with no captures) is
the same kind of object: one read-only data object per zero-capture callable
boundary (`fz_static_closure_<boundary id>`), emitted once, whose code pointer is
the boundary's function. Every process of the program, on the JIT and under AOT,
holds the same address. The interpreter's equivalent is `Node::static_closure`:
one 16-byte object per (denotation, arity, `FnId`), owned by the `Node` for the
run, laid out as a heap closure with no captures (header word, `FnId` as the
code word), referenced through a literal ref. Materializing the same function
twice answers the same word.

These objects are not in any process heap. The collector and deep copy
recognize them by the literal bit every reference to one carries (see
`any-value.md`, "The literal bit"): a literal passes through by pointer and is
never written. A write to one faults. They are not heap allocations, so they never appear in
heap alloc stats.

A halt continuation is declared `(value, self)`: it takes one word. The kind
comes from the one lane the bound body returns, which is why the root's return is
a one-word boundary (see [`externs`](externs.md), "One-word boundaries") and why
binding a root that returns any other number of lanes is a codegen error.

## What the scheduler owns vs. what closures carry

The scheduler's entire vocabulary:

```text
enqueue runnable closure
block on wait state
run closure (fz_resume)
exit process
```

Everything else — message matching, timeout firing, loop-root capture, spawn
setup — belongs to compiler-generated closure construction or to runtime event
handlers that produce a closure. There is no separate "pending resume" vs.
"parked continuation" concept and no side-band argument slab: a resume never
passes arguments into a helper, because the closure already carries its own state.
The roots the boundary GC traces are the `runnable` closure, the `delivered`
handler slot (a raise's handler, resumed inside the quantum that raised it, see
[exceptions](exceptions.md)), the park record's frame, the handlers of the `try` bodies the process is inside, the
`mailbox`, and the caller's transient values, all gathered by
`Process::collect`; the process `heap` is the arena being collected, not a root.

## Proof Gates

- `cargo test --test fixture_matrix enum_reduce_suspend` — a runtime-value suspend
  (`Enumerable.reduce` returning `{:suspended, acc, fn () -> … end}`) stays a real
  heap closure across all four paths, never optimized away. Every path pins
  `closure_allocs = 1` (`closure_bytes = 48`).
- `cargo test --test fixture_matrix receive_selective_refs` — selective receive
  with `^`-pinned matchers and an `after` timeout resumes through the closure entry
  across all four paths.
- `cargo test --test fixture_matrix a_send_probes_on_the_sender_and_gifts_its_result_through_the_receivers_in_queue`
  — fixtures 00901 and 00902 on the `run`, `interp` and `build` paths: a miss gifts the
  whole message in one block (800032 bytes for the 50000-element log), a hit gifts the clause's one root (48 bytes for `[1, 2, 3]`),
  the receiver is woken once, and the run's `runtime::copy_list_cell` site
  counts exactly the cells those gifts carry (50003 and 2), so no cell is
  copied a second time on the receiver's side.
- `runtime/src/sched_core_test.rs` (`end_quantum` tests) — a resource freed by a
  collection has its destructor closure dispatched at the same boundary, and a
  queued raw payload is boxed as an integer only at dispatch; a held resource is left alone; a halted process dispatches every
  destructor without collecting; a claimed resource dispatches none; a
  destructor that yields is a fault.
- `cargo test --test fixture_matrix a_resource_freed_by_a_collection_runs_its_destructor_once_on_every_path`
  — fixtures 00906 and 00907: `process_exited` reports one dispatched destructor
  for the resource dropped mid-run and three for the resources held at exit, on
  `run` and `interp`; both fixtures run on all three paths for output parity.
- `runtime/src/sched_test.rs` — the probe, drain and delivery primitives: a hit
  leaves the receiver's heap untouched until it runs, two bindings of one cell
  copy it once, a second sender does not re-probe a matched receive, a dropped
  receiver returns its queued gifts to the pool and releases their binaries. The
  lock scope is pinned there too: a hit and a timer decide one park once in
  either order, a sender's matcher runs with the receiver's lock held, and a
  delivery cannot take the lock during the receive-entry walk and is probed
  against the installed park afterwards.
- `cargo test --test fixture_matrix a_receiver_left_parked_with_queued_gifts_drops_them_at_teardown`
  — fixture 00903: three messages gifted to a receiver that stays parked, on
  `run` and `interp`, each one block of exactly its measured bytes; the run ends with them still queued and `run_ended` shows
  the pool's outstanding count back at its starting value. The fixture runs on
  all three paths for output parity.
- `cargo test --test fixture_matrix many_senders_into_one_guarded_receive_gift_one_message_each_and_leave_the_misses_queued`
  — fixture 00910, on `run` and `interp`: a hundred senders into a guarded
  receive; fifty misses, the one hit, forty-nine misses, each miss one 80-byte
  block and the hit 32 bytes, with the same gift bytes on both paths and the
  pool census back at its starting value.
- `cargo test --test fixture_matrix a_large_list_passed_back_and_forth_crosses_as_one_gift_per_message_on_every_path`
  — fixture 00911, on `run` and `interp`: a 20000-element list passed for four
  rounds; every message is a hit gifting 320000 bytes in one block. Both
  fixtures run on all three paths for output parity.
- `cargo test --test fixture_matrix spawn_with_captures` — a spawned task is
  resumed as an entry thunk through `fz_resume`, the same verb a continuation
  uses.
- `reduction_budget_resets_and_spends` / `reset_reduction_budget_clears_yield_reasons`
  (`runtime/src/process_test.rs`) — budget reset/spend and yield-reason clearing.
- `coexistence` (`src/ir_interp/tests/coexistence.rs`) — two interpreters run on
  one thread without clobbering each other, proving no ambient current-process.
