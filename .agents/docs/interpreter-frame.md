# Interpreter Frame

The interpreter (`src/ir_interp`) runs a `BackendProgram` one control entry at a
time. Everything a running executable holds is a `Frame`: a table with one slot
per value id, `Vec<Option<BackendBoundValue>>`. A frame moves from step to step
instead of being rebuilt, and a call hands it to the continuation that resumes
after the call.

## Sizing

Value ids are allocated by the lowerer's `fresh_value`, counting up from zero
per function body. `Lowerer` records that count on the `LoweredBody`
(`with_value_count`); `prune_lowered_body` carries it over when a body is
trimmed for one executable, and `BackendExecutable::value_count` copies it. Ids
are not dense: trimming removes the ids of unreachable clauses and entries, so
a frame has gaps, but every id the body names is below the count.
`step_backend_executable` builds `Frame::sized(executable.value_count)`.

`Frame::insert` panics, naming the id and the frame length, when an id is out of
range. There is no growth path, so a count that is too small fails at the first
write rather than corrupting a run. Hand-built test executables carry
`BackendExecutable::TEST_VALUE_COUNT`, and their tests build frames of that size.

## Entering an entry

`enter_entry` prepares the frame for a target entry in place: it encodes the
values the entry is handed (a decision hands each subject in the form it holds,
a cursor included, and hands nothing for a parameter laid out in no lanes; a
subject read out of a value that holds no lanes, whichever projection reads it, holds none either) into the lanes of the parameters' layouts, binds each
parameter by decoding its layout from those lanes, and, for a `DeliveredResume` origin, binds the value
the call returned. Entries reached by a branch, a `Deliver` destination, a
receive match or a receive `after` continue in the current frame. A return
pops the continuation and enters its entry with the returned value.

A function clause is entered the same way. `step_backend_executable` runs the
executable's entry dispatch (`select_clause`), which reads the subject of every
clause argument, and `enter_entry` hands the winning clause's entry
the values the deciding run already holds (`Decided::subject_handed`). The
frame holds the executable's inputs as the clause's parameters before the entry
runs, and the entry's parameters are the arguments; no clause evaluates a
projection of its own.

## Calls and retention

A frame lists the slots written since it was last emptied, beside the slots
themselves. A slot is unwritten (`None`), written and holding a value, or
written and since taken; a written slot stays listed until the frame is
emptied, so no id is listed twice. Emptying the frame (`Frame::clear`) and
walking what it holds (`Frame::for_each_value_mut`) visit only the listed
slots: they cost what the frame holds since it was last emptied, never the
size of the executable.

A non-tail call parks the caller's frame in a `BackendContinuation` behind the
callee, as `Parked::Resume`. `retain_continuation_captures` first reduces the
frame to what the target entry reads: it takes the entry's `captures` and
`physical_captures` out of the frame, empties it, and puts the captures back. A
capture the frame does not hold is an error naming the value.

A `try` parks its handler as `Parked::Handler`, holding a copy of each of the
handler entry's captures (`handler_captures`) and nothing else: its body keeps
running in the current frame, and most bodies complete without raising, so the
handler's own frame is built (`HandlerCaptures::into_frame`) only when a raise
reaches it. The program's bottom handler is the same with no captures. A value
reaching a handler is an error, and a try body that completes pops its
handler. `Frame` is not `Clone`; no path copies a whole frame. A raise pops
continuations down to the handler and enters the handler entry in its frame
with the raise's kind, value and exception name as its parameters.

The trim is load-bearing for collection. `BackendParkRecord`, as a `Roots`, forwards
every value in a parked process's frame, in each continuation's frame and in
each handler's captures, so a dead value left in a frame would stay alive
across a park. The trimmed frame roots exactly the target entries' captures.

## Lanes

`Lanes` is `SmallVec<[AnyValue; 4]>`. The words of a call's arguments, an
encoded value and a macro entry's inputs are built in a `Lanes`, so a call of up
to four words allocates nothing for them. `BoundValue::Transport` stores
its lanes as a `Vec`, so a transport value converts with `into_vec`.
