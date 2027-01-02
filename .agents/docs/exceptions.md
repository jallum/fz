# Exceptions

A raise takes one route on every execution path: `raise` in
`runtime/src/failure.rs`, entered through `fz_panic`, `fz_throw`, `fz_exit`,
`fz_reraise`, `fz_raise_undefined_function` or `fz_raise_bad_call`. This doc covers
that route end to end: the primitive and the three kinds of raise, the handler
stack a `try` pushes, how a raise reaches the nearest handler on each path,
what `try` with `rescue` and `catch` lowers to, what the compiler knows a
handler can receive, the line an uncaught raise prints, how each driver ends a
failed process, and the exit status that follows.

## The primitive

`Kernel.panic/1`, `Kernel.throw/1` and `Kernel.exit/1` are the raise
primitives, one per kind; `:erlang.error/1` is `panic/1` after `Exception.__normalize__/1` (below). Each wraps an `extern "fz" defp ... :: none` whose
physical export is `fz_runtime::failure::fz_panic(process, value_word, value_kind)`,
`fz_throw(process, value_word, value_kind)` or `fz_exit(process, value_word,
value_kind)`: the raised value arrives as a `Stored` pair, so a number is never
boxed to be raised, and each is `raise` with its fixed kind (`error`, `throw`, `exit`). Nothing in Kernel takes a kind
from a program. The compiler continues a raise a handler was delivered through
`fz_reraise(process, kind_ref, value_word, value_kind)`, which reads the kind
from the atom the handler received and is `raise` with it; a kind the runtime never delivers
panics, as a fault in the compiler.
`raise_exception(process, name, fields)` builds a struct of the exception
module `name` and is `raise` with kind `error`. It allocates in the layout of
the module's registered schema, takes every field the module declares but
`__exception__` (which it sets to `true`), and panics if the schema is not
registered or a field is not given. There is one route behind all of them,
which:

1. reports the raise to the execution context's raise observer, `ExecCtx.raise`
   (kind, exception name, handler depth);
2. pops the top handler, if any, and delivers the raise to it (below);
3. with no handler, records the exit status, renders the raise as its failure
   line, if it has one, sets `Process.failed = true`, and hands the line to the
   fault sink `ExecCtx.fault`;
4. returns.

The export returns so each caller can continue the way its path continues
after a call that cannot return. Nothing after a panic runs in the raising
code.

`Kernel.raise/1` and `Kernel.raise/2` are Elixir's macros, written in
`lib/kernel.fz`, and every one of their forms is a `panic` of an exception
struct:

| written | expands to |
|---|---|
| `raise "text"` | `panic(%RuntimeError{message: "text"})` |
| `raise Mod` | `panic(Mod.exception([]))` |
| `raise %Mod{...}` | `panic(%Mod{...})` |
| `raise value`, any other expression | `panic(Kernel.to_exception(value))` |
| `raise Mod, attributes` | `panic(Mod.exception(attributes))` |

`Kernel.to_exception/1` decides at run time what the macro could not read off
the source: a binary is a `RuntimeError`, an exception is itself, an atom is
`module.exception([])`, and anything else is the `ArgumentError` Elixir raises
for it. Both macros are imported into every namespace by `lib/runtime.fz`,
beside `panic/1`. The library calls `panic/1`
with a value that is no exception only where Elixir itself raises a raw Erlang
error (`JSON.encode!/1` of an invalid UTF-8 binary).

An exception the compiler raises itself (a decision that runs out of clauses,
below) is built by the compiled code as a struct, with the prim a
`%Mod{...}` literal uses, and raised through `fz_panic`.

`Kernel.inspect/1` renders a value as `dbg` does, as a `utf8` binary, for the messages
that show one; a map prints as `%{a: 1}`, as in Elixir. `Kernel.inspect/2`
checks its options in fz source, where `raise/2` can fail the process: an
extern that returns a value cannot, because the caller would carry on past the
failure.

A decision that runs out of clauses raises through the same route (below), so a
clause miss inside a `try` is rescuable like any other raise.

## The kinds

A raise has a kind, `error`, `throw` or `exit`, a runtime enum
(`RaiseKind`) delivered to handlers as its atom. It enters through the primitive
that raised:

| source | kind |
|---|---|
| `raise/1,2`, `panic/1`, `reraise/2`, a decision that runs out of clauses | `error` |
| `throw(value)` | `throw` |
| `exit(reason)` | `exit` |
| a `try` that no clause matches, or an `after` | the kind the raise arrived with |

`throw/1` and `exit/1` are plain fz code in `lib/kernel.fz`: `throw(v)` is
`fz_throw(v)` and `exit(r)` is `fz_exit(r)`, each over a fixed-kind extern.
`reraise(exception, stacktrace)` is `panic(exception)`: fz carries no
stacktraces, so the second argument is accepted and ignored. A `try` whose
handler matches nothing, and an `after`, continue the raise with `fz_reraise`
(below), which is how the original kind survives; no function a program can
call takes a kind.

## The handler stack

`Process.handlers: HandlerStack` (`runtime/src/handler_stack.rs`) is the
stack of handlers a raise can reach, innermost on top. A `try` pushes one
record on entry and pops it when its body completes; a raise delivers to the
innermost record and pops it. Records live in a word stack the process owns,
so entering a `try` builds nothing on the heap. The stack allocates nothing
until the first record is pushed: a process that never enters a `try` holds
null `top` and `end`, and the first push (`fz_handler_reserve`) allocates
the slots needed, and each later growth takes the larger of the slots needed and twice its length. A growth
moves the records, so a record's address is valid only until the next push.
The storage is 16-byte slots and every record is whole slots, so every record
starts on a 16-byte boundary and the 16-byte store of a compiled record's head
never crosses a cache line. Each record ends in a trailer slot whose last word
holds the record's size in bytes, trailer included
(`handler_stack::handler_record_bytes`), so the innermost record is found from
the stack's `top` alone.

The stack is a GC root beside `runnable` and the mailbox: a boundary
collection forwards every heap value a compiled record captures and writes it
back into the record in place (`Process::collect` through
`HandlerStack::forward_captures`), and the `delivered` slot below.

Every handler receives the same three values: the kind atom (`:error`,
`:throw` or `:exit`), the raised value, and the exception's name atom (`nil`
when the value is not an exception map, which a throw or an exit's value never
is by kind, whatever it holds).

- A compiled record is the image of the handler's continuation, laid out as a
  continuation frame is (`[outer_cont, captures...]`: ref words, then stored
  pairs, then raw words, with no kind bytes; `native_codegen/frame_shape.rs`),
  followed by the trailer. Its header and code address are copied from the same
  read-only head image a continuation frame copies (`native_codegen/closure_head.rs`).
  `emit_try` (`native_codegen/terminator.rs`) writes it in
  place on the stack through `push_handler_record` (`native_codegen/closure.rs`):
  it reads the stack's `top` and `end` through `PROCESS_HANDLER_TOP_OFFSET` and
  `PROCESS_HANDLER_END_OFFSET` (`runtime/src/process_abi.rs`), bumps `top`
  inline while the record fits, and calls `fz_handler_reserve` to grow the
  stack only when it is full. `Prim::PopHandler`, where the body's continuation
  begins, pops inline with `pop_handler_record`: `top` falls by the trailer's
  size. Delivery materializes the image with the three values, each a `Stored`
  pair, as its bound values (`materialize_outcome_frame`, the receive-outcome
  machinery) in the process's continuation region, pops the record, and stores
  the result in `Process::delivered`. When the record's outer continuation (its
  slot 0) is a frame of the region, delivery first releases every frame above
  it, which the raise abandons, and the handler's frame is pushed there; a
  handler whose outer continuation is not a region frame (a shared body frame,
  the halt continuation, the fallback handler's cleared continuation) is built at
  the region's current top. That slot is not
  `runnable`: `runnable` means queued for the scheduler, `delivered` means a
  handler the current quantum is about to run.
- An interpreter record is the trailer slot alone. The interpreter keeps a
  `BackendContinuation` with `handler: true` on its continuation stack and
  pushes this record beside it (`Process::push_interpreter_handler`); delivery
  leaves the three values in `Process::raised`, each a `Stored` pair, for the
  interpreter to take when the panicking extern returns. A raise is not a
  collector root: it is taken at once, and `Process::collect` asserts none is
  pending.

Both kinds share the one stack, so a raise reaches the innermost `try`
whichever path entered it.

`raise` marks the raised value and its reason shared before it delivers them, as
a value stored into a construction is marked: the handler becomes a second
holder of what the raising code still names, so neither holder updates it in
place.

`Process::counters.raises_delivered` counts the raises a handler took.

## Reaching the handler

- **Native code (run and build).** After a call to a `none` extern,
  `lower_extern_generic` emits `continue_after_raise`
  (`native_codegen/prim.rs`); `Term::Raise`, which lowering emits at a decision's
  arm of last resort after a `Prim::MakeStruct` of the exception, calls
  `fz_panic` with that struct, and then the same; `Term::Reraise`, which lowering emits
  at a handler's arm of last resort, calls `fz_reraise` with the plan's first
  two inputs and then the same. A raised value reaches either call as
  `stored_parts`, never a box.
  The raising frame returns 0, as a yield does, and every frame above it
  returns that 0 to the quantum entry: the machine frames between the `try` and
  the raise are gone before the handler runs, so a loop that raises on every
  iteration uses the same stack for each: its raises are delivered at the entry
  path's depth, the resumed-handler path's depth and the resumed-yield paths'
  depths, and never deeper as the iterations go (`stack_bytes` on the raise
  event shows it). The entry is `Process::run_quantum`,
  which both the JIT driver (`CompiledModule::run_quantum`) and the AOT driver
  (`dispatch_quantum`) call. When the code unwinds, `run_quantum` takes
  `Process::delivered` and, if a handler is there, resumes it at once in the same
  quantum: it does not pass through the scheduler's run queue and does not reset
  the reduction budget, so a loop that raises and rescues every iteration still
  yields through its ordinary back edges. Every other way out of a quantum (a
  reduction or explicit yield, a receive park, process end, a failure) leaves
  `delivered` empty and hands the process back to the scheduler. With no
  handler the process has failed and the scheduler finds no runnable closure
  and marks the process exited. A process that neither failed nor has a
  delivered handler was ended by an extern that broke its `none` contract,
  which traps.
- **Interpreter.** A `none` extern answers `ExternCallValue::ProcessFailed`
  when the process has diverged (`Process::diverged`: failed, or a raise is
  waiting), and an error naming the broken contract when it has not.
  A decision's arm of last resort calls `raise_last_resort`, which raises the
  plan's exception through `failure::raise_exception` with the fields of its
  struct, after registering the struct's schema with the process's heap
  (`register_exception`), and continues in `after_panic`. `after_panic` (`ir_interp/backend.rs`) takes `Process::raised`, pops the
  continuation frames above the handler frame, and runs the handler entry with
  the three values as its params. With no raise waiting, the raise route has
  already failed the process: the step becomes `BackendRunStep::Failed`, and
  the drive loop's `end_quantum` (`runtime/src/sched_core.rs`) reads that off
  the process and exits it. A value reaching a handler
  frame is a contract violation: the try body pops its frame first.

## A function body as a `try`

A `def`, `defp` or `defmacro` clause whose body carries `rescue`,
`catch`, `else` or `after` beside its `do` is a `try` around that body, as
Elixir reads it (`elixir_def.erl`, `def_to_clauses`). Each clause wraps only its
own body; its arguments and guard stay outside the protection.

- The front door reads every definition's `do ... end` block, sections
  included, with `frontdoor.rs::parse_do_block`; `defmacro` reaches it through
  `parse_defmacro_body`.
- `quoted_surface.rs::is_function_body_keyword` admits a body of `do` plus those
  sections. Any other key is refused (`parse/invalid-function-definition`).
- `jobs/source.rs::expand_function_clause` expands every section
  (`is_function_body_section`), not only `do`.
- `quoted_function.rs::decode_function_body` decodes a body of `do` alone as that
  expression, and any other body through `decode_try`. So an implicit `try` is
  judged as a written one is.

`Expr::Try` carries a `TryForm` naming what wrote it. Where Elixir names the
definition instead of `try`, fz does too: a `catch` or `else` section that is not
`->` clauses (`expected -> clauses for :catch in "defp"`), and the `else`-only
warning. Like Elixir, a repeated section and the clause-head refusals still
name `try`.

## What `try` lowers to

`Expr::Try { body, rescue, catch, else_clauses, after, form }` (`src/ast/mod.rs`)
lowers in `jobs/body.rs::lower_try`. `rescue` and `catch` together are one
`ExprStep::Try` (`lower_handled`); `after` and `else` are built from that step
and from the dispatch step, below. A `try` with `rescue` or `catch` has:

- the body block, which pops its handler (`ExprStep::PopHandler`) as soon as the
  body completes and delivers the body's value to the join;
- the handler block: a pattern dispatch over the three params `(kind, value,
  name)`, and a fourth subject, the reason, when a catch clause reads it
  (below): first the rescue rows, one row per exception a clause names, then one
  row per catch clause, in source order within each (`handler_arms`, as Elixir
  orders `Rescue ++ Catch`). Rescue rows match kind `error` only, so a throw or
  an exit never matches one. A rescue row is `[:error, binding, name]` and does no conversion: the
  value it receives was made an exception where it was raised. A catch row is
  `[kind pattern, _, _, value pattern]` (the value pattern sits on the reason
  subject) when some catch clause reads the reason, and `[kind pattern, value
  pattern, _]` otherwise, with the clause's guard as the row's guard; a clause
  written with one head is a clause for throws, so its kind pattern is the atom
  `:throw`. The dispatch has no miss row:
  its last resort is `LastResort::Reraise`, which continues the delivered kind
  and value (the plan's first two inputs) to the next handler out by the route
  it arrived by, so a throw stays a throw;
- one join, typed as the union of the body and the arms.

Body calls are non-tail by construction (their continuation pops the handler),
and body bindings do not reach the join. A raise inside a rescue arm runs after
the try's own handler was popped, so the same try never catches it. The
`BackendTail::Try { body, handler }` tail and `ControlEntryOrigin::Handler`
carry this to the backend; `Term::Try { handler, captures, body }` and
`Prim::PopHandler` carry it to native code. The function that pushes the record
continues into the body as a block; the handler is the one function a `try`
adds, since only the runtime reaches it (see the pipeline doc's entry homes).

## What a handler can receive

A handler's three params cross the raise route, so their types are not read
off the `try` body. The compiler keeps one fact about each program instead:
`FactKey::Raisable(root)`, held as a `Raisable` (`src/compiler2/identity.rs`)
per root, which records for each `RaiseKind` the exception shapes a raise of
that kind can hand over, the exception modules whose declared exception it can
hand over, and whether it can also hand over any other value. A
program is a root: the one the CLI runs, or a macro's compiled program, which
runs while other modules are being defined. A raise reaches only the handlers
of the program that makes it, so a macro's handlers never wait on the program
that expands the macro. The fact only grows. `World::raisable_ty(root, kind)`
reads it as a type: `None` while the program raises nothing of that kind, the union of the shapes
noted and of each declared exception, or `any` once some raise of that kind hands over a value that is not
surely an exception. A shape is a struct of one exception module holding
`__exception__: true` and each key the raise proves present, every other key's
value as `any`. A raise is noted only when what a handler is already handed
does not cover it, because only then does it change what a handler reads, and
only then is it news that re-runs the handlers' analyses. A declared
exception compares as its declaration's shape once that has published; until
then it covers nothing, and only a shape that covers every exception of its
module covers it. The type's union
absorbs a shape that another of the same module contains, so two raises of one
module that prove different keys give the shape with the keys both prove (a
key is known only where every raise proves it).

Each activation's analysis publishes what it can raise (`raises_of`,
`src/compiler2/jobs/semantic.rs`) into its own root's fact, through
`World::note_raisable`:

| the activation | raises |
|---|---|
| has a decision the types leave able to fail, or a protocol call that can miss | `error`, the plan's `LastResort` exception as its module declares it |
| has a call on a module value that can reach no function | `error`, `UndefinedFunctionError` and `ArgumentError`, each as declared |
| is an extern declared `raises: Mod` | `error`, `Mod` as declared |
| is an extern declared `delivers: kind` (`fz_panic`, `fz_throw`, `fz_exit`) | `kind`, what the type of its first argument says (`World::raised_by`) |

A raise of the first three rows hands over the exception its module's
`defexception` declares, so it is recorded as the module alone
(`Raised::Declared`), and its shape is read off the published definition only
where a handler's clause binds it (`World::declared_exception`: the declared
fields and `__exception__`, closed). Lowering records on the `try` tail which
exceptions some clause binds (`LoweredTail::Try::binds`, a `HandlerBinds`,
`jobs/body.rs::handler_binds`): a bare `rescue e` binds every exception,
`rescue e in [A, B]` binds `A` and `B`, `rescue A` binds none (it tests the
name and binds nothing), and a `catch kind, reason` clause binds none either: its
row matches the reason subject, which an error hands over as `any` (`catch
:error, r` after a no-clause call gets `:function_clause`, as in Elixir), never
the exception. The handler's analysis asks
`World::raisable_declarations(root, kind, binds)` and waits on
`FactKey::StructDefined(module)` for each of those whose definition has not
published, the same read-or-wait a `%Mod{..}` literal's lowering makes
(`record_struct_reference`); a kind still waiting is answered as awaited, so
the `try` publishes no return until the shape is known.
`World::raisable_ty(root, kind, binds)` then types a declared exception a
clause binds by its declaration, and one no clause binds by its module's
identity alone (`__exception__: true`, open): it passes the handler unread, on
to the next handler out, which reads the program's fact for itself. The shape a
clause binds is the same whichever order the module and the raise were reached
in, and a program defines a runtime-raised exception's module only where a
clause binds it. An exception module that never publishes a `defexception`
leaves the wait at the terminal frontier, where it is reported as for a literal
(`World::unresolved_struct_issue`).
`a_rescued_function_clause_error_holds_its_declared_fields_whatever_the_order`,
its `MatchError` and `UndefinedFunctionError` siblings,
`only_a_clause_that_binds_a_runtime_exception_defines_its_module` and
`a_rescued_runtime_exception_whose_module_declares_none_is_refused`
(`src/compiler2/drive_test.rs`) pin it.

`World::raised_by` reads an argument type through `Types::listed_structs`: a
type that is surely one of some structs, each flagged `__exception__: true`,
raises those exceptions, each with the keys the type proves present; any other
type raises anything. A key's value is not kept, because a field can hold
another exception; the key is, so `e.message` after `raise(ArgumentError, "x")`
reads a key that is there, and after a raise of an `ArgumentError` that lost
`:message` through `Map.delete` it finds the key missing (fixture 02485). `fz_reraise` adds nothing: it
continues a raise that an entry above already recorded.

`World::note_raisable` also makes an exception's module one a value can name
(`FactKey::NameableModules`, see [modules](modules.md)), because an exception
is asked for its message through its module.

`LoweredTail::Try` is analysed against its root's fact. The handler entry is
analysed once for each kind the fact holds, with its params typed `(the kind's
atom, World::raisable_ty(root, kind), any)`, and the results join the body's. A kind the
program never raises is not analysed, so a `try` in a program that raises
nothing is its body alone, and a clause for `:error` costs nothing in a program
that only throws. The analysis reads `FactKey::Raisable(root)`, so a raise
published later in the same program re-runs it.

`Drive::program_entry` (`src/compiler2/drive_harness.rs`) roots a test at the
entry the CLI runs. `a_program_that_raises_nothing_compiles_no_handler`,
`a_program_that_only_throws_compiles_no_error_handling` and
`the_uncaught_banner_calls_only_the_exceptions_the_program_can_raise`
(`src/compiler2/drive_test.rs`) pin the three cases.

## `after` and `else`

Neither adds a runtime concept. Both are written in the vocabulary above, in the
nesting Erlang's `try` compiles to (`v3_core`):

```text
try do B rescue R else E after A end
  =>
Try#outer {                      handler: A ; dispatch (no rows) -> reraise
  body: Try#inner {              handler: dispatch over R
          body: B ; PopHandler ; case value of E
        }
        PopHandler
}
A                                (success path, after the join)
```

- `after` is the outermost layer, so `try ... rescue ... after` is two nested
  `Try` steps and `try ... after` alone is one. The outer handler
  runs the after body, then a dispatch over its first two params (kind and
  value) with no rows, whose last resort is the same re-raise the handler miss
  uses, so the original exception continues outward by the route it arrived by: a raise through an `after` is
  two `fz.runtime.raise` events, the original at the full handler depth and the
  re-raise one frame shallower. The success path runs the after body once, right
  after the outer join; its value is dropped, so the try's value is the body's
  (or the rescue's, or the `else`'s). The after body is lowered once per way
  out, so the code it holds, a closure included, appears twice in the body. An
  exception raised in the after body on either path leaves the outer handler
  already popped, so it replaces the one in flight.
- `else` clauses are a case over the body's value placed after the inner
  `PopHandler`, still inside the body block, so a rescue arm's value never
  reaches them and a raise in an `else` arm or in the miss is outside the
  `rescue`. It is inside the `after` layer, so `after` still runs. A value no
  clause matches reaches the plan's `LastResort`, like any other decision (below):
  it raises `TryClauseError` with the full banner as its `message` and the value
  in `e.term`.
- A `try` with `else` and none of `rescue`, `catch` and `after` has no handler
  to push: it lowers as the case it is, and carries Elixir's warning
  `"else" shouldn't be used as the only clause in "try", use "case" instead`
  (`lower/try-else-only`).
- Bindings made in the body or the after body do not reach what follows the
  `try`; reading one is `lower/unbound`.
- An `after` runs when a raise or a return leaves the body. A process ended by
  an exit signal (`Process.exit/2` or the end of a linked process, see [process exit](process-exit.md#exit-signals))
  leaves no handler and runs no `after`, as `System.halt/1` does not.

The `else` section must be `->` clauses (`expected -> clauses for :else in
"try"`) and `after` and `else`, like `rescue`, may appear once.

## The catch head

`decode_catch_clauses` (`src/compiler2/quoted_function.rs`) reads each clause's
heads the way Elixir's `elixir_erl_try` does: one head is a throw, two are
`kind, value`, and a trailing `when guard` belongs to the clause. The front door
reads a `catch` section's clauses with parameter-style heads (`ClauseKind::Params`
in `frontdoor.rs`, the heads `fn` takes), so `a, b when g -> body` parses; every
other section keeps single-pattern heads. Misuse carries Elixir's text
(`parse/invalid-try`):

```text
expected one or two args for :catch clauses (->) in "try"
expected -> clauses for :catch in "try"
```

The first is a clause with no head or three or more, the second a `catch`
section that is not `->` clauses (an empty `catch` included). A repeated `catch`
section is `duplicate "catch" clauses given for "try"`.

## What a catch binds

`:erlang.error(term)` and `:erlang.raise(:error, term, stacktrace)` raise the
exception `Exception.__normalize__(term)` (`lib/exception.fz`) makes, Elixir's
`ErlangError.normalize/2`: an exception is itself, an Erlang reason that names
an exception (`:badarg`, `{:badmatch, term}`, `:badarith`, `:cond_clause`,
`{:badmap, term}`, `{:badbool, op, term}`, `{:badkey, key}`,
`{:badkey, key, term}`, `{:case_clause, term}`, `{:else_clause, term}`,
`{:try_clause, term}`, `:undef`, `:function_clause`) is that exception, and any
other term is `%ErlangError{original: term}`. A `rescue` clause converts
nothing: it receives the exception the raise made.

A raise has a kind, a value, an exception name for `rescue`, and a reason for
`catch`. The reason is the Erlang reason the raise carries beside its
exception, and the value itself for a raise that carries none. The handler
receives them as four params, kind, value, reason and name, in
`DELIVERED_SUBJECTS` order (`src/compiler2/jobs/body.rs`). A `rescue` row
matches the value and the name; a `catch kind, reason` row matches the kind and
the reason. A `catch` therefore reads what Elixir binds, and calls nothing to
get it.

Who attaches a reason:

- A last resort that fails for a reason Erlang names declares it
  (`LastResort::Exception { reason }`, `ReasonTerm` in
  `src/dispatch_matrix/pattern/last_resort.rs`): `:function_clause`,
  `{:badmatch, subject}`, `{:case_clause, subject}`, `{:else_clause, subject}`,
  `{:try_clause, subject}`, `:cond_clause`, `{:badbool, operator, subject}`,
  `:badarg`, `:undef` for an undefined function. `Term::Raise { reason }`
  carries it to the runtime's `fz_panic_reason`, and the interpreter builds it
  in `raise_last_resort`.
- An extern declares it with `raises: Exception, reason: :badarith,
  message: "..."` (`ExternRaises::reason`); every arithmetic extern in `Kernel`
  and `:erlang` does.
- A definition declares it with `raises: Exception, reason: :badarg` on the
  clause that states its domain (see "A built-in function's bad argument").
- Library code that raises an exception struct for an Erlang reason writes
  `__raise__(exception, reason)`, a form the compiler lowers where it stands
  (`RaisingForm::Raise`, `lower_raising_form` in `src/compiler2/jobs/body.rs`).
  It names no function and has no definition: it is a dispatch with no clause
  whose last resort is `LastResort::Raise`, which raises input 0 as the value
  and input 1, any term, as the reason. Neither the exception nor the reason
  keys a specialisation. `Map` and `Maps` use it for `{:badmap, term}` and
  `{:badkey, key}`, `:erlang.error/1` and `:erlang.raise/3` for the term they
  were given, and a declared failure's last clause for its reason. In a guard
  helper the form is the guard failing (`GuardCallee::Raise`).
- `__reraise__()` is the second form. Inside a `catch` or `rescue` clause it
  continues the raise the clause was delivered, with its kind, value and reason
  as they arrived, through `LastResort::Reraise` over the handler's delivered
  subjects; nothing is normalised. Anywhere else it is a compile error.
  `Enum.into/2,3` and the `for ... into:` desugar tell the collector `:halt`
  and then `__reraise__()`.
- `raise`, `reraise` and `Kernel.panic/1` carry none: a program's own
  `raise ArgumentError` reaches `catch` as the struct, as in Elixir.

A re-raise from a handler's last resort (`LastResort::Reraise`) continues with
the kind, the value and the reason it was delivered.

Known deviations from Elixir, shown in fixture `01914`:

- `%KeyError{}` raised by `Map.fetch!` carries `{:badkey, key}`; Elixir's
  `map.key` gives `{:badkey, key, map}`.
- `:badfun`, `:badarity` and `:system_limit` normalise to `ErlangError`: the
  library has no `BadFunctionError`, `BadArityError` or `SystemLimitError`. A
  `rescue` of a bad call sees `%ErlangError{original: {:badfun, value}}`, and
  a `catch :error` sees the reason Elixir's does (see "A call through a value
  that is no function").
- A user re-raise `:erlang.raise(kind, reason, __STACKTRACE__)` raises the
  normalised reason. fz carries no stacktrace, so `FunctionClauseError` loses
  its `module`, `function` and `arity` and `KeyError` its `term`, which Elixir
  restores from the stacktrace.

## A call through a value that is no function

One fact decides whether a call through a value can fail this way:
`CalleeCheck` (`fz_ir`), computed once per call by `compiler2::semantic::callee_check`
from the callee's type and recorded on the call (`ClosureCallEdge::Seam { check }`,
`Term::CallClosure { check }`). Raisability, struct registration and codegen
all read that one value:

| `CalleeCheck` | the callee's type | what a call tests |
| --- | --- | --- |
| `Proven` | only closures of exactly the call's arity (observed closures, not declared arrows), or empty | nothing |
| `Arity` | only functions, of an arity not proven to be the call's | the arity |
| `KindAndArity` | anything else, including `any` | the kind, then the arity |

A `Proven` callee needs no test, no raisable `ErlangError` and no struct
registration, even when it is reached through a seam. Only a call whose check
`can_fail` makes `raises_of` add `Elixir.ErlangError` to what an activation
raises (`calls_a_value_that_can_fail`) and makes the backend register the struct
(`collect_bad_call_atoms`). A callee that is one target but whose check can fail
is not lowered as a direct call (`closure_call_form`): the runtime-demand pass
marks it opaque so it keeps a public word to test. A `Dead` edge (a
callsite that names no target and whose callee is no public word) lowers to the
indirect call with a `Proven` check, publishes no word, registers nothing and
raises nothing: native lowering refuses it and the interpreter stops with a
`judge_call` contradiction, both as compiler errors. Codegen asserts that the
held value is consistent with the check and reports a compiler error when it is
not.

A callee whose every function is a closure of another arity than the call's
(`callee_takes_no_call_of_arity`, beside `callee_check`) settles the call as a
raise whether or not the closures' parameter types are ground: the activation
raises `ErlangError`, the call's return is the empty type, and the check is
`Arity` or `KindAndArity` as the callee's type says. The callee keeps a word to
test. A producer's first-class surfaces are grounded among the surfaces of its
own arity only (`plan_callable_flows`), so a call of another arity neither
removes the producer's own-arity surface nor adds a surface the producer cannot
take; the producer is constructed at its own arity, the arity test fails
against its header, and the `{:badarity, {function, args}}` a handler receives
holds that word, which answers a call at its own arity. Native lowering refuses
a callable that travels as a word and has no construction.

| callee | raises (`kind` `:error`) |
| --- | --- |
| anything that is no closure | `{:badfun, callee}` |
| a closure whose arity is not the count of arguments | `{:badarity, {callee, args}}`, `args` in call order |

Both are `ErlangError` with `original` set to that term and the term as the
reason, so `catch :error, {:badfun, v}` and `catch :error, {:badarity, {f,
args}}` bind what Elixir's do and an uncaught one prints
`** (ErlangError) Erlang error: {:badfun, 12}`.

Native codegen (`native_codegen/callee_check.rs`, `checked_callee`) emits the
test once for the tail and non-tail terminators, as the check says: `Proven`
emits none; `Arity` reads the header's bits from `CLOSURE_LAYOUT_ARITY_SHIFT`;
`KindAndArity` tests the closure kind first. A callee held as a number, an atom
or a known non-closure kind raises with no load. A failed test branches to a
cold block that calls `fz_raise_bad_call` and ends as any raise does
(`continue_after_raise`). The interpreter makes the same test before it selects
a construction member (`ir_interp::backend::raise_bad_call`) and calls
`failure::raise_bad_call`.

The paths that call a function value from the runtime rather than from
compiled code (a spawn of a non-closure, a scheduler thunk) do not make this
test.

## A built-in function's bad argument

A built-in function is an fz `def` whose head states the arguments it accepts
as guard tests, and a call outside the head raises as OTP's does: `catch` sees
`:badarg` and `rescue` an `ArgumentError` whose message lists each argument that
failed. The definition says so in its keyword tail:

```elixir
def atom_to_binary(atom, encoding) when is_atom(atom) and is_encoding(encoding),
  raises: ArgumentError, reason: :badarg,
  do: encoded_name(atom, encoding)
```

`decode_declared_failure` (`src/compiler2/quoted_function.rs`) reads the tail,
and `failure_clause` (`src/compiler2/bad_arguments.rs`) adds a last clause to
the function that raises `Exception` with `reason` through `__raise__/2`. A
function can also state the failure as a separate final catch-all after one
guarded definition. The catch-all supplies the admission spec and the guarded
definition supplies the argument tests and names.

```elixir
@spec copy(binary(), integer()) :: binary()
def copy(subject, n) when is_binary(subject) and is_integer(n) and n >= 0,
  do: fz_binary_copy(subject, n)

@spec copy(any(), any()) :: no_return()
def copy(_, _), raises: ArgumentError, reason: :badarg
```

An explicit `any()` fallback accepts calls outside the successful domain.
A generated failure for a guarded `raises:` declaration adds no input spec.
Only one declaration can provide the failure, and the compiler derives the
message from the guard. The guard's
conjuncts are the failure's wording: a call to a test of one argument gives
that argument the wording of the one table `WORDINGS`, and any other conjunct
is a range, judged once the tests of the arguments it names have passed. The
first range to fail names the first argument it mentions, which reads "out of
range". `Exception.__bad_arguments_message__/2` renders the heading and one
line per failed argument.

A declared definition's failure is a synthesized final clause, not a dispatch
last resort: the clause builds the message from the call's arguments, and a
last resort (`LastResort::declared`) carries only fixed text, which cannot say
which argument failed which test. Only an authored spec widens the domain. A call outside every declared
input domain is still refused at compile time.
`send/2` tests `is_destination`, its own test, because "invalid destination"
is true of no other test.

A failure that is no test of the head, such as `binary_to_integer("zz")`
(`not a textual representation of an integer`), raises through the same
mechanism with `Kernel.__badarg__(wording)`, which blames the 1st argument.
`String.to_atom/1` (`invalid UTF8 encoding`), `:unicode.characters_to_binary/1`
(`not valid character data (an iodata term)`) and `System.halt/1` of a negative
status (`invalid status`) are worded this way, since no test of their head
carries the wording.

A BIF whose Elixir message is the bare `argument error`, as `:erlang.not/1`,
`and/2`, `or/2` and `++/2` give, writes
`__raise__(%ArgumentError{message: "argument error"}, :badarg)`: a declared
failure would derive the longer message. A failure the compiler raises, as a
binary construction of the wrong kind
(`Kernel.__construction_failed__/1`), carries `:badarg` the same way.

Not every `ArgumentError` is a BIF's: one that Elixir raises as a struct (for
example `String.pad_leading/3` given a non-binary pad, `raise 1`, `unquote` of
invalid AST) is written with `raise` and reaches `catch` as the struct. The
`:string` functions that fail with `error({:badarg, binary})` as OTP does keep
that reason. Fixture `02068` shows both.

## The rescue head

`decode_rescue_head` (`src/compiler2/quoted_function.rs`) accepts exactly
Elixir's five shapes and nothing else:

| head | binding | exceptions |
|---|---|---|
| `e` | `e` | every exception |
| `Alias` | none | `Alias` |
| `[A, B]` | none | `A`, `B` |
| `e in Alias` | `e` | `Alias` |
| `e in [A, B]` | `e` | `A`, `B` |

Source sugar rewrites `in` to `Enum.member?` before decoding and stamps the
call with the operator it came from; the decoder reads the stamp, so a rescue
head spelled with `in` is seen as `in`. Any other head is Elixir's diagnostic
(`parse/invalid-try`):

```text
invalid "rescue" clause. The clause should match on an alias, a variable or be in the "var in [alias]" format. Got: %{}
```

Each name a clause takes keeps the span it was written at
(`RescueClause::exceptions`), and is a reference to that module's struct:
`collect_local_dispatch_requirements` records it with
`record_struct_reference`, with no fields, as it does a struct literal. A
clause that names a module nothing defines is `resolve/unknown-module`, and
one that names a module with no struct is `resolve/not-a-struct`, each under
the name (fixtures `01315`, `01316`). Elixir warns for both; fz compiles the
whole program at once, so such a clause can never match and is refused. A
struct that is not an exception is accepted, as in Elixir. Matching itself is
on the name's atom (`rescue_arms`). A clause that binds `e in Mod` matches the bound
value against the pattern `%Mod{}` as well, so `e` has the type of `Mod`, not the
union of every exception the program can raise. A struct pattern's type is
`World::struct_pattern_ty`: `__struct__` is the module, which is all `%Mod{}`
tests at run time, so it proves no declared field; each field a pattern writes
is a map-key question of its own (`pattern-matching.md`).

A `try` with only a `do` block is `missing :catch/:rescue/:after option in
"try"`; a repeated section is `duplicate "rescue" clauses given for "try"`; a
`rescue` section that is not clauses is `invalid "rescue" block in "try", it
expects "pattern -> expr" clauses`.

## `__STACKTRACE__`

`__STACKTRACE__` is a variable a rescue or catch clause binds. fz carries no
stacktraces, so the clause binds it to the empty list, where Elixir's holds the
frames of the raise. `lower_handler_arm` (`src/compiler2/jobs/body.rs`) binds
it in the clause's environment through `bind_stacktrace_where_read`, and only
when the clause body reads the name, so a clause that does not read it lowers
to the steps it had without it. Because it is a binding, everything inside the
clause reads it the way it reads any variable: a closure captures it, and a
nested `try` body inside the clause sees it.

It is a special form and not a hygienic variable. `decode_expr`
(`src/compiler2/quoted_function.rs`) gives the name the user context wherever
it is written, so a macro whose quote holds `__STACKTRACE__` reads the clause
the macro expands in.

Read anywhere else, the body of the `try` itself included, it is Elixir's
diagnostic (`lower/unbound`):

```text
__STACKTRACE__ is available only inside catch and rescue clauses of try expressions
```

No pattern can bind it, so nothing outside a clause can make the name
readable. `decode_pattern` refuses it (`parse/stacktrace-pattern`):

```text
invalid pattern in match, __STACKTRACE__ is not allowed in matches
```

`reraise(exception, __STACKTRACE__)` is Elixir's idiom and compiles; `reraise/2`
ignores its second argument.

## The line

An uncaught raise prints what Elixir prints for it, without the stacktrace.

An error is caught before it is uncaught. The function a program starts in is
`__entry__/0`, published with the program's source (`build_program_entry`,
`src/compiler2/source_publish.rs`). Another process has no `try` of its own;
the runtime delivers it this same handler when a raise finds none (see
[process-exit](process-exit.md)):

```fz
def __entry__() do
  try do
    main()
  rescue
    exception -> Exception.__uncaught__(exception)
  end
end
```

`Exception.__uncaught__/1` (`lib/exception.fz`) words the line in fz. An
exception is asked for its message through its own module, a value that is no
exception (only `Kernel.panic/1` raises one) is shown as an `ErlangError`, and the line
`** (Name) message` goes to `fz_end_uncaught`, which ends the process with
the error's exit reason and hands the line to the fault sink. A throw and an exit pass the clause, reach
no handler, and are worded by the runtime.

With no handler at all, `failure_line` (`runtime/src/failure.rs`) words the
raise. An error reaches it only where no entry wraps the code: a macro
expansion, which the interpreter runs directly.

| kind and value | line |
|---|---|
| `error`, a map with `__exception__: true`, an atom `__struct__` and a byte-aligned binary `message` | `** (Name) message` |
| `error`, anything else | `** (ErlangError) Erlang error: <value>` |
| `throw` | `** (throw) <value>` |
| `exit`, a reason that is not a shutdown | `** (exit) <reason>` |
| `exit`, a shutdown reason (below) | no line |

`Name`, `<value>` and `<reason>` use `inspect`, so a module name prints as its alias
(`ArgumentError`, not `:"Elixir.ArgumentError"`). A map whose keys are atoms may
list them in another order than Elixir, which orders atom keys by the atom
table; the fixtures avoid such maps. A reason atom such as
`:badarg` prints as `** (ErlangError) Erlang error: :badarg`, as
`:erlang.error(:badarg)` would in Elixir. `:erlang.error/1`
normalizes the reasons Elixir normalizes (see "What a catch binds"), so
`:erlang.error(:badarith)` is an `ArithmeticError`; `Kernel.panic/1` does not,
and a bare `rescue e` binds what `panic(:reason)` raised, the raw `:reason`.

An exception that shows a value (a decision's miss, below) carries the value
in `term`, and its module's `message/1` renders it.

## Declaring an exception

`defexception fields` (`Kernel`, `lib/kernel.fz`) is a macro that declares the
module's struct as `[__exception__: true] ++ fields` and defines, in the
module:

| function | does |
|---|---|
| `exception(fields)`, a list | `struct!(__MODULE__, fields)` |
| `exception(message)`, a binary, when `fields` has `:message` | `%__MODULE__{message: message}` |
| `message(exception)`, when `fields` has `:message` | the `message` field, by the clause `message(%{message: message})`; a second clause, `message(_)`, answers `nil` so the function is total over every exception struct |

Both are marked `defoverridable`, so a `def` of the same name and arity
further down the module replaces the default, and the replaced default is
compiled only when the replacement calls it as `super`. `raise Mod, "text"` with a `Mod` that declares `:message`
raises a map of that struct's module, so `rescue e in Mod` takes it and
`e.message` reads it.

`Exception.message/1` (`lib/exception.fz`) binds
`%module{__exception__: _} = exception` and calls `module.message(exception)`,
a call on a module value. The modules it can reach are the ones `exception`'s
type names, so on an `e` bound by `rescue e in Mod` it is `Mod.message(e)`. A
bare `rescue e` gives `e` what the program can raise as an error (above): the
call reaches those exceptions' modules, or every module a value can name when
some raise hands over a value that is not surely an exception. `module` is
`exception`'s own `__struct__`, so each `X.message/1` is analysed on the `%X{}`
of that union alone ([modules](modules.md#a-call-on-a-module-value)), and a
failure one module's `message/1` could have on another's struct is never
caught and fed back into the union.

`is_exception/1` (`Kernel`) is true for a map whose `__struct__` is an atom
and whose `__exception__` is `true`. Its clauses are a map pattern and a
catch-all, so it is a guard. `inspect` does not print the `__exception__`
field of a struct.

Fixture `00882` agrees with Elixir on interp, run and build.

## The library's exceptions

The built-in exceptions are library modules, one file each under
`lib/exceptions/`, declared with `defexception` and carrying the fields
Elixir's carry. Each words its own `message/1`; the ones that show a value
share `Exception.__format_message_with_term__/2`. A module is defined when
something names it, so a program compiles the exceptions it can raise and none
of the others (`a_program_defines_only_the_exception_modules_it_can_raise`).

Every library failure raises the exception, with the message, Elixir does. A
clause that cannot match is left to the decision's own `FunctionClauseError`.

| failure | prints |
|---|---|
| `bit_size/1`, `byte_size/1`, `tuple_size/1`, `length/1`, `elem/2` of the wrong kind (`elem/2` of a non-tuple at a negative index names both arguments, as `:erlang.element/2` does); `put_elem/3` and `:erlang.setelement/3` of a non-tuple or an index outside it (the message lists every argument at fault); `abs/1`, `round/1`, `trunc/1`, `floor/1`, `ceil/1` of a non-number; `hd/1`, `tl/1` of anything but a non-empty list (an argument the compiler proves is `[]` or a non-list is a compile-time `spec/violation` instead, and one it cannot see through raises at run time); `binary_part/3` (and `:erlang.binary_part/3`) of a part outside the binary | `** (ArgumentError) errors were found at the given arguments:` then the argument and what is wrong with it |
| `map_size/1` of a non-map | `** (BadMapError) expected a map, got:` then the value |
| `elem/2` or `put_elem/3` with a non-number index | `** (ArithmeticError) bad argument in arithmetic expression`, as Elixir adds one to the index |
| `elem/2` or `put_elem/3` with a float index known only at run time | `** (ArgumentError) errors were found at the given arguments:` then `* 1st argument: not an integer`: the index plus one is a float, and `:erlang.element/2` refuses it. A literal float is a compile-time `spec/violation`, as are a literal non-tuple for `elem/2`, `put_elem/3`, `tuple_size/1`, `:erlang.element/2` and `:erlang.setelement/3`, since their `@spec`s are Elixir's and Erlang's own |
| `abs/1` of the minimum integer; `round/1`, `trunc/1`, `floor/1`, `ceil/1` of a float outside the 64-bit range (Elixir answers a bignum) | `** (ArithmeticError) bad argument in arithmetic expression` |
| a `<<...>>` construction or `<>` given a field of the wrong kind, a size that is no non-negative integer, a too-short binary or a value that is no Unicode scalar | `** (ArgumentError) construction of binary failed: segment N of type 'T':` then what the segment expected, naming the segment the BEAM names |
| `div/2`, `rem/2`, `/` and the other arithmetic that fails | `** (ArithmeticError) bad argument in arithmetic expression` |
| `Map.fetch!/2`, `Map.update!/3`, `Map.replace!/3`, `Keyword.fetch!/2`, `struct!/2` on a struct | `** (KeyError) key <key> not found in:` then the collection |
| `struct!/2` on a module, naming a key its struct does not declare | `** (KeyError) key <key> not found` |
| `struct!/2` on a module, given another module as `:__struct__` | `** (ArgumentError) expected struct name returned by <module>.__struct__/1 to be <module>, got: <other>` |
| `%{map \| k: v}` naming a key `map` lacks | `** (KeyError) key <key> not found`, the first such key in the order written |
| `%{map \| k: v}` of a `map` that is no map | `** (BadMapError) expected a map, got:` then the value |
| `m.a` of a map `m` without `:a` | `** (KeyError) key :a not found in:` then the map, with reason `{:badkey, :a, m}` |
| `v.a` of a `v` that is no map | `** (BadMapError) expected a map, got:` then the value |
| `v[k]` of a `v` that is a list and a non-atom `k` | `** (ArgumentError) the Access module supports only keyword lists (with atom keys), got: <k>`, or for an integer `k` `the Access module does not support accessing lists by index, got: <k>` |
| `v[k]` of a `v` that is no map, no list and not `nil` | `** (FunctionClauseError) no function clause matching in Access.get/3` |
| `Enum.max/1` and the other empty reductions | `** (Enum.EmptyError) empty error` |
| `Enum.fetch!/2` | `** (Enum.OutOfBoundsError) out of bounds error at position <n> when traversing enumerable <enumerable>` |
| `Enum.map_every/3`, `take_every/2`, `drop_every/2` with a negative step | `** (FunctionClauseError) no function clause matching in Enum.map_every/3` |
| `String.to_integer/1`, `String.to_float/1` | `** (ArgumentError) errors were found at the given arguments:` then `not a textual representation of an integer` / `of a float` |
| `JSON.decode!/1` | `** (JSON.DecodeError) invalid byte <n> at position (byte offset) <at>`, `unexpected end of JSON binary at ...` or `unexpected sequence <bytes> at ...` |
| `JSON.encode!/1` of a value or key with no encoding | `** (Protocol.UndefinedError)` for `JSON.Encoder`, or for `String.Chars` on a key |
| `JSON.encode!/1` of an invalid UTF-8 binary | `** (ErlangError) Erlang error: {:invalid_byte, <byte>}` or `:unexpected_end` |
| `JSON.encode!/1` of a bitstring that is not a binary | `** (FunctionClauseError) no function clause matching in :elixir_json.encode_binary/1` |
| `to_string/1` of a bitstring that is not a binary | `** (Protocol.UndefinedError) protocol String.Chars not implemented for BitString, cannot convert a bitstring to a string` |
| `List.to_string/1` of a list that is not chardata | `** (ArgumentError) cannot convert the given list to a string.` (fz: `inspect/2 does not support option :charlists` while the message's `inspect(list, charlists: :as_lists)` is unsupported) |
| `List.to_string/1` of a list with an invalid code point or UTF-8 sequence, or one that ends inside a character | `** (UnicodeConversionError) invalid code point <n>`, `invalid encoding starting at <bytes>` or `incomplete encoding starting at <bytes>` |
| `:unicode.characters_to_binary/1` of data that is not chardata | `** (ArgumentError) errors were found at the given arguments:` then `1st argument: not valid character data (an iodata term)` |
| `File` bang functions | `** (File.Error)`, `File.CopyError`, `File.RenameError` or `File.LinkError`, with reason `I/O error` |

An update is Elixir's `put_map_exact`. It lowers to a dispatch on the pattern
`%{}` over the base, the same plan `case base do %{} -> ... end` makes: the map
arm is the update and its key check, and any other base goes to
`Map.update_failure/2`, which raises `BadMapError` for it. A base whose type is a
map folds the dispatch away and pays no kind test, and its dead miss arm
requests no module: the arm names `Map.update_failure/2` through the atom
`Elixir.Map` (`push_library_call`, a `DirectCallee::ModuleValue`), which the
semantic walk resolves only on reaching the call, so a program that only
updates maps it knows are maps never loads `Map`. What the compiler claims about a base is
a verdict (`base_verdict`, `src/compiler2/map_base.rs`) over two things: what the
base's type admits at the update or field read (`MapReach`: holds a map, holds a non-map, is
`any`), and what it admitted where it entered the function, before any clause
head, guard or `if` arm narrowed it:

| base entered as | at the site | result |
| --- | --- | --- |
| no map in it | holds a non-map | compile error `type/not-a-map` |
| a known type with a map and a non-map | holds a non-map | warning `type/maybe-not-a-map`, then `BadMapError` when that path runs |
| `any` (earned, or declared in a `@spec`) | anything | nothing, and Elixir's result |
| anything | a map only | nothing |

The entry type is what the caller passed. A function is typed once per input
row, and a clause head such as `def f(%{context: _} = env)` splits an `any`
argument into a map clause and a non-map clause; the value that the later clause
passes on is typed as a non-map, and its callee's row holds a base that is never
a map, yet no caller sent one, so the verdict reads the entry. The activation row
carries it (`ActivationInputRow::entry`, joined whenever rows merge and kept out
of the row's identity); a call contributes it as the join, over every scope that
reaches the callsite, of what its arguments entered as (`passed`), so an `if`
whose arms hand a callee a map and an integer is one call passing `map | integer`.
A narrowed value remembers what it entered as (`SemanticValues::narrow`), and a
value defined in the body entered as its own type.

The verdict is the walk's last word. The semantic walk reaches a site (an update
or a field read) once per scope, and a base that is a map on one scope and an
integer on another is neither, so each visit joins into one observation per site
and input row
(`EntryWalkTable::observe_map_base`), and `judge_map_bases` decides them when the
activation's walk ends. A definitely invalid base becomes a refusal claim. A
possibly invalid base becomes a warning owned by that activation. Its next
analysis replaces the warnings, and retirement withdraws them. Interpreter,
JIT and native builds select warnings from the same settled backend program,
including callables reached through runtime demand. The drive emits each
distinct code, message and source span once per request. Fixture 02304 covers
a transient map-or-integer input that widens to `any`.

A field read `v.a` and an index read `v[k]` are two expressions from the front
door on (`Expr::Field` and `Expr::Index`), and each lowers to the same dispatch
on a pattern over its base. The decision of a field read is `%{a: v}`, the key
match `Map.fetch!/2` makes: its one lookup tests the key and binds the value,
which the arm answers. The decision of an index read is `%{}`. A field read's
decision has a second row, `%{}`, whose arm raises the `KeyError` naming the
field for a map lacking it (`LastResort::missing_field`, reason
`{:badkey, field, map}`), and its own last resort raises the `BadMapError` for a
base that is no map (`LastResort::bad_map`, reason `{:badmap, base}`). Both are
raises of the plan, so a field read calls no library function. A base whose type holds the key
folds the dispatch away. The type of a field read is the type of the value the
key holds, with no `nil`; an index read keeps the `nil`. A field
read of a struct the types name reads the declared slot, and one of a value its
type fixes entirely holds no lanes (the interpreter answers it `Absent`). A field read carries the same `map_base` site
(`MapBaseSite`, access `MapAccess::FieldRead`) as an update, so it gets the same
verdict through the same `base_verdict` and the same deferred observation: a base
that entered holding no map is `type/not-a-map` (Elixir only warns there; fz
proves the fault), one that entered a map and a non-map is
`type/maybe-not-a-map`, and an `any` base is silent; the last two still reach
the miss arm and raise `BadMapError` when the read runs. The one field of a
resource, `value`, reads without a raise: its read has a second arm for a
resource (a second decision row that tests the runtime kind resource), so
`r.value` reads the payload of a resource and a base that is neither still
raises. That dispatch carries no site, because a resource base is no fault. An
index read carries no site either: its miss arm is `Access.get/3`, which answers
for `nil` and for lists, so a base that holds no map is no proven fault. The arm of an index read is the inline map read,
and the miss calls `Access.get/3` (`lib/access.fz`) with `nil` as the default:
`nil` answers `nil`, a list is searched for an atom key and refuses any other
key with `ArgumentError`, and any other value finds no clause of `Access.get/3`
and raises `FunctionClauseError`. Each miss arm names its callee through
`push_library_call`, so a read of a base the types prove a map loads neither
`Map` nor `Access`; a read of an unproven base loads them, and `Access.get/3`'s
messages `inspect` a key of unproven type, which brings `Enum`, `Range` and
`Enumerable` with it. `:lists.keyfind/3`'s `elem(tuple, n - 1)` is a checked
subtraction, so the read can also raise `ArithmeticError`. Both reads share the backends' contract
that the arm's base is a map (or, for `.value`, a resource): the interpreter's
`MapGet` of a value that is no map is an internal error, as native code's is an
assertion. Fixtures `01843` and `01844` show each path, `01845`, `01847`-`01850` the verdicts of a field read and
`01854`-`01858` the `KeyError` of a key the map lacks; they differ
from Elixir where `s[:a]` of a struct reads the field (Elixir raises
`UndefinedFunctionError`) and where `:foo.a` reads a field (Elixir calls
`:foo.a()`).

The update may only replace keys the map has.
A put naming a key its base lacks leaves the update with no destination, and
its freeze then answers the miss sentinel instead of a map; the lowering tests that answer
(`ok`, as a `cond`-shaped decision on `true`) and its miss arm calls
`Map.update_failure/2`, which finds the missing key and raises. When the
base's type proves every updated key is present (`Types::can_miss` answers no for each key),
`ok` is typed `true`, the decision's miss arm is trimmed, and the program
compiles no KeyError path. Otherwise a program whose keys are all present pays
one test. The raise runs even when the updated map is unused
(`_ = %{m | z: 1}`). Elixir names whichever missing key
the BEAM meets first in its own internal order; fz names the first missing key
in the order the update writes them, so the two agree whenever one key is
missing.

## Decisions that run out of clauses

Every decision is a dispatch plan, and a plan that can fail carries the
exception its arm of last resort raises: `PatternDispatchPlan.last_resort`, a
`LastResort` (`src/dispatch_matrix/pattern/last_resort.rs`) set when the plan's
rows are built (`SourcePatternRows::raising`). `=` is a decision like the others:
its pattern is a one-row plan. `LastResort::Exception` names the exception's
module and lists the fields the failure sets with what each holds (`FieldTerm`:
the plan's subject, or a `LiteralTerm`: a value written out in full).
`LastResort::struct_fields` completes it against the module's declaration:
every declared field in order, holding what the failure sets or the field's
default, `__exception__` among them; a failure that sets a field the module
does not declare is an error that names the field. The declaration reaches the
backends in the program's schema: `BackendSchema` carries each field's default
(`BackendProgram::struct_defaults`), and `produce_backend_executable_product`
waits for `StructDefined` of every exception module its code raises (each
failing plan's, an extern's declared failure, and `UndefinedFunctionError` and
`ArgumentError` for a call that can find no function) and includes that
module's `StructSchema`. Reaching the plan's fail builds that struct and
raises it: native code with `Prim::MakeStruct` and `Term::Raise` (`emit_raise`,
`src/compiler2/jobs/native.rs`), the interpreter through
`fz_runtime::failure::raise_exception`. The raised value is the same struct a
`%Mod{...}` literal builds on each path, so it inspects as `%Mod{...}`
(fixture `01311`). The raise goes to the nearest handler, a `rescue` around the decision
catches it, and uncaught it prints the line its module words and ends the
process as any error does.

| decision | prints |
|---|---|
| a function's clauses | `** (FunctionClauseError) no function clause matching in M.f/1` |
| an extern's one typed clause, for an argument outside a parameter's type | `** (FunctionClauseError) no function clause matching in fz_op_add_ii/2` |
| an anonymous function's clauses | `** (FunctionClauseError) no function clause matching in anonymous fn/1 in M.g/0` |
| `pattern = value` | `** (MatchError) no match of right hand side value:` then the value |
| `case` | `** (CaseClauseError) no case clause matching:` then the value |
| `cond` | `** (CondClauseError) no cond clause evaluated to a truthy value` |
| `with`'s `else` | `** (WithClauseError) no with clause matching:` then the value |
| `try`'s `else` | `** (TryClauseError) no try clause matching:` then the value |
| `and` / `or` on a non-boolean | `** (BadBooleanError) expected a boolean on left-side of "and", got:` then the value |
| `not` on a non-boolean | `** (ArgumentError) argument error` |

A message that shows a value is Elixir's multi-line form: the lead, a blank
line, and the value rendered by `inspect` and indented four spaces
(`Exception.__format_message_with_term__/2`), and the exception carries the
value itself in its `term` field, as Elixir's `CaseClauseError`, `MatchError`,
`WithClauseError`, `TryClauseError` and `BadBooleanError` do. The value is the
plan's input 0.

A `with` whose binding fails without an `else`, and a `receive`, have no last
resort: the first yields the value, the second waits for another message.

A call on a module value that reaches no function raises
`UndefinedFunctionError`, or `ArgumentError` when the value is no atom
(`failure::raise_undefined_function`). It is a target of the call and not a
last resort; `modules.md` has the wording for each case.

A fail that no plan can reach is not a raise. An entry with no clause to run, a
call dispatch with no matching callee, and a construction-selection miss end in
`Term::Unreachable` in native code, which traps, and in an `internal error`
from the interpreter.

## The fault sink

`FaultHook` (`runtime/src/scheduler_hooks.rs`) is a line sink:
`fn(context, line_ptr, line_len)`. The line carries no newline. Two sinks exist:

- `failure::STDERR_FAULT_HOOK` writes the line and a newline to stderr. The JIT
  runtime, the AOT shim and the interpreter's program runs install it.
- the interpreter's `macro_fault_hook` records the line as the run's callback
  error. A macro expansion runs with it, so a panic during expansion is a
  compile error carrying the failure line, never a program exit.

Other processes keep running while main does: a failed spawned process prints
its line, behind the logger header Elixir prints, and ends, and the scheduler
carries on until main ends, a process halts (see "How a program ends"), or the
run goes idle. A spawned process that exits prints nothing, as in Elixir (see
[process-exit](process-exit.md)).

## How a program ends

A program ends when it halts, and its status is the halt's. The scheduler owns
the end: `SchedulingCore` (`sched_core.rs`) records the first `halt(status)`, and
`next_runnable` hands out nothing after it, so every driver's loop stops at the
same place. Two things halt:

- `System.halt/0,1` calls the extern `fz_system_halt(process, status)`
  (`failure.rs`). It reports the status through the `ExecCtx::halt` hook
  (`halt_hook::<S>()`, one instantiation per scheduler type) and ends the calling
  process with `:normal`, the status being the halt's, with no failure line and
  no handler search. The raise unwinding
  then runs as for any failed process, so no `catch` or `after` sees a halt.
  `halt(-1)` raises `ArgumentError` in `lib/system.fz` before reaching the extern.
- The main process (`MAIN_PID`) ending, normally or by an uncaught raise, records
  a halt with its `exit_status` through `SchedulingCore::process_ended`. Processes
  still running or waiting when main ends are stopped, as an Elixir script halts
  the VM at its end.

A run that goes idle without a halt, with main blocked forever on a `receive`,
ends with status 0. Every driver then calls `OutputSink::flush`, so a final
partial line reaches stdout on a built binary as well.

## Exit status

The main process decides the program's exit status. A raise no handler takes
ends its process with an exit reason, and `Process::exit_status` is a function
of it (`exit_status` in `failure.rs`, see [process-exit](process-exit.md)),
following Elixir's CLI (`Kernel.CLI.exec_fun`):

| uncaught | status | prints |
|---|---|---|
| `raise`, `panic`, a decision with no matching clause, or any `error` | 1 | the `** (...)` line |
| `throw(value)` | 1 | `** (throw) value` |
| `exit(:normal)`, `exit(:shutdown)` | 0 | nothing |
| `exit({:shutdown, n})`, `n` an integer | `n` | nothing |
| `exit({:shutdown, other})` | 0 | nothing |
| `exit(reason)`, any other reason | 1 | `** (exit) reason` |

A status is what the operating system makes of it, so `n` is taken modulo 256.
The code after an `exit` never runs, whatever the status.

- `Compiler2::run_root_jit` and `run_root_interp` end the run with
  `RunFailure::from_main_status(status)`, `status` being the recorded halt (0 for
  a run that never halted): `Ok` for status 0,
  `Err(RunFailure::MainFailed)` for 1 and `Err(RunFailure::MainExited(n))` for
  any other. `RunFailure::Error(message)` is reserved for runs that could not
  complete (a compile failure, an interpreter contract violation).
- The CLI maps `MainFailed` to exit 1 and `MainExited(n)` to exit `n`, with
  nothing more to print: the failure line, if any, is already on stderr. `Error`
  prints `fz2 <command>: <message>` and exits 1, or 75 for an interpreter path
  that is not yet supported.
- `fz_aot_run_main` returns the status its scheduler's core recorded.

The fixture matrix pins what it can: an `expect: abort` fixture must exit exactly
1, and a success fixture 0, which covers `exit(:normal)` and `exit(:shutdown)`
(`00810`, `00811`). The other statuses are pinned in `exec/runtime_test.rs`
(`run` and `interp`, through `RunFailure` and the exit record) and in
`tests/fz2_cli.rs` (the process exit status and stderr of `fz2 run`,
`fz2 interp` and a program built by `fz2 build`).

## Observing

The raise route reports every raise, caught or not, as `fz.runtime.raise`
carrying a `Raise { kind, exception, handler_depth, stack_bytes }`
(`runtime/src/telemetry.rs`): the kind is `error`, `throw` or `exit`, the
exception name is empty for a throw and an exit, depth zero is an uncaught
raise, and `stack_bytes` is the machine stack between the quantum's entry and
the raise. `Process::ended_in_failure` and
`raises_delivered` are projected into `fz.runtime.process_exited` as
`ExitRecord.failed` and `ExitRecord.raises_delivered`. See
[runtime telemetry](runtime-telemetry.md).
`exec/runtime_test.rs` observes both on the `run` and `interp` paths.

## What exceptions cost a compile

`tests/exception_cost_test.rs` counts `compiler2.job` spans over programs that
differ in one thing. A function that neither raises nor handles costs what it
costs in a program with no raise. A raise site costs 17 jobs and a handler 18.
The handler reads its argument, so its executable lays out its inputs; the
raise site's function ignores its argument, nothing reads its inputs, and it
lays out none.

An exception type that is declared and raised once costs 43. Each of its three
functions is one executable, and each executable owns one
`DeriveTransportReturn` and one `DeriveTransportBody` job, and one
`DeriveTransportInputs` job where its inputs are read; those are counted in its
row:

| what | jobs |
|---|---|
| the function that raises it (five `AnalyzeActivation` jobs; no inputs job) | 18 |
| its `exception/1` | 10 |
| its `message/1` (one `AnalyzeActivation` job) | 14 |
| its module's definition | 1 |

`message/1` is analysed from its caller's row and is never seeded wide, and
`Exception.message/1`, which dispatches to every type's `message/1`, is
analysed once, not again for each type. The per-job breakdown is the
`compiler2.job` spans that a second type adds to the program
`exception_types(1)` in `tests/exception_cost_test.rs` builds, matched to their
functions through `compiler2.canon.function`.

However many types follow, a further type costs no job beyond its own.
`Kernel.panic/1` is keyed `(map)` and keeps one input row per exception type
raised into it, each analysed on its own. Each row is a struct whose
`__exception__` field is the literal `true`, so it is not ground and keys the
extern `fz_panic/1` as `map`: every type shares that one activation
(`many_exception_types_cost_no_job_more_for_the_union_raised`, at 16 and 26
types).

## Where it lives

- `runtime/src/failure.rs` — `RaiseKind`, `EXCEPTION_FIELD`, `failure_line`,
  `exit_status`, `fz_panic`, `fz_throw`, `fz_exit`, `fz_end_uncaught`, `fz_register_fallback_handler`, `reraise`,
  `fz_reraise`, `raise_exception`, `raise_undefined_function`,
  `fz_raise_undefined_function`, `raise_bad_call`, `fz_raise_bad_call`,
  `STDERR_FAULT_HOOK`.
- `lib/exception.fz` — `Exception.message/1`, `__uncaught__/1`,
  `__normalize__/1`, `__format_message_with_term__/2`; `lib/exceptions/` — the built-in exception
  modules.
- `src/compiler2/source_publish.rs` — `PROGRAM_ENTRY`, `build_program_entry`.
- `src/compiler2/bad_arguments.rs` — `failure_clause`, the wording table.
- `src/compiler2/identity.rs` — `Raisable`, `Raised`; `src/compiler2/world.rs`
  — `note_raisable`, `raisable_ty`, `raised_by`;
  `src/compiler2/jobs/semantic.rs` — `raises_of` and the `LoweredTail::Try`
  analysis.
- `src/dispatch_matrix/pattern/last_resort.rs` — `LastResort`.
- `runtime/src/process.rs` — `Raised`, `handlers`, `raised`,
  `delivered`, `counters`, `exit_status`, `push_interpreter_handler`,
  `pop_handler`, `deliver_handler`, `run_quantum`, `diverged`.
- `runtime/src/handler_stack.rs` — `HandlerStack`, `Innermost`.
- `runtime/src/ir_runtime.rs` — `fz_handler_reserve`.
- `runtime/src/process_abi.rs` — `PROCESS_UNWINDING_OFFSET`, read by
  `continue_after_raise` (through `process_is_unwinding`); `PROCESS_HANDLER_TOP_OFFSET` and
  `PROCESS_HANDLER_END_OFFSET`, read and written by `emit_try` and
  `Prim::PopHandler`.
- `lib/kernel.fz` — `panic/1`, `raise/1`, `raise/2`, `to_exception/1`,
  `defexception/1`, `inspect/1`, `throw/1`, `exit/1`, `reraise/2`;
  `lib/runtime.fz` lists the raise functions for auto-import.
- `src/ast/mod.rs` — `Expr::Try`, `RescueClause`, `CatchClause`, `STACKTRACE`.
- `src/compiler2/quoted_function.rs` — `decode_try`, `decode_rescue_head`,
  `decode_catch_clauses`; `decode_expr` and `decode_pattern` for
  `__STACKTRACE__`.
- `src/compiler2/frontdoor.rs` — `parse_do_section` (`ClauseKind::Params` for
  `catch`).
- `src/compiler2/source_sugar.rs` — the `in` rewrite and its operator stamp.
- `src/compiler2/jobs/body.rs` — `lower_try`, `lower_handled`, `handler_arms`, `rescue_arms`, `lower_handler_arm`, `bind_stacktrace_where_read`, `push_try_else`.
- `src/compiler2/jobs/native.rs` — `raise_last_resort` (emits `Term::Raise` and `Term::Reraise`),
  `raise_undefined_function` (emits `Term::RaiseUndefined`).
- `src/compiler2/native_codegen/terminator.rs` — `emit_try`, `emit_raise`, `emit_raise_undefined`.
- `src/compiler2/native_codegen/callee_check.rs` — `checked_callee`, the kind
  and arity test of a call through a value.
- `src/compiler2/native_codegen/prim.rs` — `continue_after_raise`,
  `Prim::PopHandler`.
- `src/ir_interp/backend.rs` — `after_panic`, `raise_last_resort`,
  `BackendRunStep`, `BackendRun`, `macro_fault_hook`.
- `src/compiler2/compiler.rs` — `RunFailure`.
- `fixtures/00815` through `fixtures/00831` — the rescue shapes, nesting,
  re-raise, the uncaught raise, a try in a spawned process, the raising loop,
  the allocating try body, and the refused `try` forms.
- `fixtures/00832` through `fixtures/00840`, with `fixtures/00800` through
  `fixtures/00806` — `after` and `else`.
- `fixtures/00841` through `fixtures/00847` and
  `fixtures/00807` through `fixtures/00814` — `throw`, `exit`, `catch`,
  `reraise/2`, the uncaught lines and statuses, and the refused `catch` forms.
- `fixtures/00885` through `fixtures/00889` — `__STACKTRACE__`: read in a
  rescue clause, a catch clause and a closure, passed to `reraise/2`, its value,
  the two refusals, and a macro that quotes it.
- `fixtures/00848` and `fixtures/00850` — a rescued decision's exception name,
  `term` and message.
- `fixtures/01150` through `fixtures/01152` — the forms of `raise`, the fields
  the library's exceptions carry, and a program that names one exception.
- `fixtures/00890` through `fixtures/00892` — a program that only throws, an
  uncaught library exception worded by its module, and one handler receiving
  each kind.

### A call that can only reach a declared argument failure

`type/always-raises` is a warning. For example, a call to the two-clause
`copy/2` above through the library wrapper `def copy(b), do: copy(b, 1)` with the argument
`:oops` points at that atom. It shows the successful guard, the fallback
and the forwarding step. This warning applies inside a matching local handler. An unhandled proven failure is a compile error.

`world/failure_warnings.rs` checks the executable activations of each source
call. They must agree on a single reachable declared failure and an argument
disjoint from the successful domain. An unanswered call, a recursive cycle,
a `no_return()` annotation or an ordinary raise supplies no such proof.
A wrapper can pass blame back to its caller when it forwards a parameter
unchanged in a direct tail call with only constants and parameters.
