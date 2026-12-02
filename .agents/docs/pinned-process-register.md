# Pinned Process Register

Every running fz task is a `Process`. Code that runs under a task needs to name
"my process" to spend its reduction budget, allocate on its heap, and pass it to
runtime helpers. There is no ambient global for this. Instead each engine carries
the current `Process*` explicitly, and the two engines carry it differently:

- **Compiled code** keeps the `Process*` in a Cranelift **pinned register**, a
  general-purpose register that Cranelift removes from normal allocation so its
  value stays put for the whole function invocation.
- **The interpreter** holds the `Process*` in a per-instance field
  (`IrInterpRuntime::current_proc`, set per quantum, read via `cur_proc`).

Both replace what would otherwise be a thread-local "current process". Threading
the process explicitly — never through a process-wide global — is what lets two
schedulers (or two interpreters) be live at once on one worker thread without
clobbering each other.

This doc covers the compiled half: the register, the offset ABI codegen reads
through it, and the host wrappers that install it at the engine boundary.

## The register

`enable_pinned_reg` is set on the shared host-ISA builder (`host_isa_for` in
`src/compiler2/native_codegen/clif.rs`), which both engines use: the JIT builds it for
`CodeHome::ThisProcess`, AOT for `CodeHome::Executable`. With the flag on, CLIF may use
`get_pinned_reg` / `set_pinned_reg`, and Cranelift drops the register from its
allocatable set. Which register it is, is architecture-selected by Cranelift, not
chosen here:

- x64: `r15`
- aarch64: `x21`

Each processor's `target::Target::PINNED_REGISTER` (`runtime/src/target`) names
the register its assembly installs the process in. The test in
`src/compiler2/target/pinned_register_test.rs` JIT-compiles a function that
returns `get_pinned_reg`, calls it through `target::call1` with a known
pointer and asserts the pointer comes back, and that the compiled code reads
the register the target names.

## Process ABI surface

Codegen depends on a small, explicit offset contract — never on the whole Rust
`Process` layout. `runtime/src/process_abi.rs` owns it: one `PROCESS_*_OFFSET`
constant per field compiled code reads or writes in place, for example

```rust
pub const PROCESS_REDUCTIONS_REMAINING_OFFSET: i32 = offset_of!(Process, reductions_remaining) as i32;
```

`reductions_remaining` is an `i32` (the per-quantum budget). Each offset has a
test (`process_abi_test.rs`) asserting the constant equals the field's real byte
offset (`field_addr - base_addr`) in a live `Process`. Only fields exported by
this module are fair game for direct CLIF access.

### The layout is the declaration

`Process` and `Heap` are laid out in the order their members are declared
(`repr(C)`), so an offset changes only when someone moves a member. `Process`
is declared through `stated_layout!` (`runtime/src/stated_layout.rs`); `Heap`
is plain `repr(C)`.

The order of `Process`: the words compiled code and the scheduler read on
every call, send and quantum (the reduction budget, `cold_answer`, the atom
tables, the handler stack, `pid`, `unwinding` and the other one-byte members,
`ctx`, `node`, `runnable`, `delivered`, `stack_base`, and the continuation
region, whose first word `top` compiled code pushes and releases frames through)
fill the first 144 bytes; the mailbox follows, then the heap, then what a process touches rarely.
`Heap` begins with the members compiled code reaches (`block_start`, the tip,
`age_bias`, `old_targets_copied`, `binaries_shared`).

Two rules come from what an aarch64 instruction can encode, and the build
fails when either is broken:

| aarch64 access   | Offsets it encodes           |
|------------------|------------------------------|
| one word         | multiples of 8 up to 32,760  |
| a pair of words  | multiples of 8 up to 504     |
| a 16-byte pair   | multiples of 16 up to 1,008  |
| one 16-byte load | multiples of 16 up to 65,520 |

- A member of `Process` of 16 bytes or more starts on a multiple of 16
  (`stated_layout!` checks each member). Such a member is moved two words at a
  time; off a multiple of 16 the move needs its address computed first.
- The heap's tip lies within 504 bytes of the process (`process_abi.rs`). A
  compiled allocation loads its top and end as one pair of words
  (`native_codegen/place.rs`).
- The region's `top` is one word of the process (`PROCESS_REGION_TOP_OFFSET`).
  A frame's push loads it and stores it back, and a frame's release is one store
  of the frame's address into it (`native_codegen/region.rs`); neither copies the
  process register.

No member's drop depends on another's: a queued gift and an unread message
each own their block and their off-heap chain, so a process dropped with either
gives everything back whatever the order (`process_test.rs`).

Every one of these offsets is an input to the runtime's layout fingerprint
(`runtime/src/layout_fingerprint.rs`). An AOT program carries the fingerprint of
the runtime it was compiled against and refuses to start against a runtime
archive whose fingerprint differs; see "Native codegen contract" in
[`pipeline.md`](pipeline.md).

## Reads in generated code, install at the host boundary

Generated code only ever *reads* the pinned register; it never installs one.
`set_pinned_reg` appears only in codegen tests — no production CLIF emits it.

Inside a function body, codegen reads the register through `CodegenFn::process_arg`
(`src/compiler2/native_codegen/fn_ctx.rs`), which emits one `get_pinned_reg(I64)` per block and
memoizes it. The register value is constant for the whole invocation, so keying
the memo by block keeps each use dominated by its definition without a cross-block
dominance argument. Runtime helper functions (BIFs) called from generated code
take the process as their leading argument; `call1_p` / `call_p` prepend
`process_arg()` to the BIF's args. (Halt-cont bodies read `get_pinned_reg`
directly for the same purpose.)

Installing the register is the host's job. The Rust-side wrappers
`call1` to `call4` (`runtime/src/target`, whose assembly lives in each
processor's file) save the host's pinned
register, install the `Process*` the scheduler is dispatching, call the generated
entry, then restore the host's register before returning to Rust:

```text
save  host_pinned_reg            # spill to the stack
host_pinned_reg = process_ptr    # mov: now visible to generated code + BIF args
call  fz_entry(...)
restore host_pinned_reg          # reload from the stack
```

The save/restore is hand-written `asm!`, not Cranelift's `set_pinned_reg`. On x64
the host value is spilled to the stack (`mov [rsp], r15` / `mov r15, [rsp]`) and
the process is moved in with `mov`; on aarch64 it is `str x21` / `ldr x21` around
a `mov x21`. A portable fallback (other arches) calls the function directly and
cannot pin a process, so callers that need the register are unsupported there.

Because the wrapper preserves Rust's caller state at the boundary
(`clobber_abi("C")`) and restores the host register on return, the pinned register
survives ordinary runtime-helper calls made from within generated code.

## Entry coverage

The scheduler reaches generated fz code through exactly two C→Tail-CC shims,
each entered through a `target::call*` wrapper so the register is set before
control transfers. The host holds their addresses in `extern "C"` fn pointers,
so both are built with `Module::make_signature` — the convention the target
names for C:

- `fz_resume(cont)` — the one re-entry verb, entered via `call1`. Whatever sits
  in `Process.runnable` (a continuation from a receive hit, after-timer fire, or
  mid-flight yield; or a fresh-task entry thunk, which is how a spawned task and
  `main` both start) is resumed through it. There is no separate main or spawn
  entry shim.
- `fz_drain_dtor_entry(closure, payload_word, payload_kind)` — entered via
  `call3`. It runs a resource destructor closure (generated fz code) under the
  process, handing it the payload as a stored word and kind through the
  closure's stored-pair entry; no box or reference is made for the integer.

Both shims exist on the JIT path (`compiled.rs`, `src/exec/runtime.rs`) and the
AOT path (`runtime/src/aot_shim.rs`).

A receive's matcher is the third thing Rust enters. It is not a shim: it is an
IR function (`NativeEntryAbi::Matcher`) compiled with the
`Module::make_signature` convention (`receive_matcher_signature`) that returns
to its caller, and it reads its process from the pinned register. `ParkRecord::try_match`
(`runtime/src/park.rs`) is its one call site and the one user of
`target::call4`. The process installed is the one running the match: the
sender inside `fz_send`, the receiver in its own mailbox scan.

A clause's projector is the fourth, and is the same kind of thing: an IR
function (`NativeEntryAbi::Projector`, `receive_projector_signature`) that
`ParkRecord::outcome_closure` enters through `target::call2` under the
receiver, whose heap holds the roots it reads.

## Back-edge spending

With the base pinned, a loop back edge spends one reduction by touching
`reductions_remaining` directly through the register plus the ABI offset
(`emit_back_edge_yield_check` in `src/compiler2/native_codegen/terminator.rs`).
The offset is the load's and store's own, so each is one instruction at
`p + offset`:

```text
p         = get_pinned_reg.i64
remaining = load.i32  p+PROCESS_REDUCTIONS_REMAINING_OFFSET
remaining = remaining - 1
store        remaining, p+PROCESS_REDUCTIONS_REMAINING_OFFSET
brif remaining <= 0, yield, proceed
```

On aarch64, Cranelift lowers each `get_pinned_reg` to `mov xN, x21`, so the
load and store address through that copy, not through `x21` itself.

On the fast path it falls through to the normal tail call. On exhaustion it
tail-calls the yield stub for the back edge's key. The `p` it reads is the
block's memoized `process_arg`, not a fresh `get_pinned_reg`.

The yield stub (`define_back_edge_yield_stub`) is its own `CallConv::Tail`
function: it takes the next-iteration native args plus the remaining count, calls
`fz_yield_slow_path_begin`, builds the scheduler-runnable continuation closure
over the key's resume continuation, and returns `fz_yield_mid_flight_report`'s
result to the scheduler. There is one stub per mid-flight continuation key
`(callee_sid, arg shapes)`, declared beside the key's resume continuation
(`MidFlightFns`), so every back edge to the same callee with the same shapes
reaches the same stub. Keeping the runtime calls out of the looping function
leaves nothing on the hot path live across a call, so the looping function
saves no callee-saved registers for them.

The counter lives in memory, not in a register, because the runtime writes it
(`Process::reset_reduction_budget` at dispatch, and
`Process::end_quantum_when_binaries_due`, which zeroes it) and reads it
(`sched::probe_sender`); a register copy would have to be reconciled at every
one of those.

`Process.reductions_remaining` and `Process.yield_reasons` are the sole authority
for the budget on every engine. See
[`reduction-yielding.md`](reduction-yielding.md) for how the budget is spent and
accounted.
