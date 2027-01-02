# Agent Docs Index

These docs are compact memory for current subsystem mental models. Use them
before touching an area where the shape of the system matters.

Read:

- [agent-docs](docs/agent-docs.md) — writing or revising `.agents/docs` guidance.
- [guides](docs/guides.md) — writing user-facing `guides/*.html`: voice, shape, callouts, and the compact contract each leaves the reader.
- [northstar](../northstar.html) — the current world model: lazy `runtime.fz` bootstrap, namespace savepoints, local interned `Types`/`Ty`, joined activation facts, product-keyed pull artifacts, and the worked quicksort / `Enum.reduce` examples.
- [fact engine](docs/fact-engine.md) — the domain-free fixpoint spine: jobs as rules, reads/waits/owned outputs, the deduped agenda, value-based fact slots with revisions, and the drive loop.
- [semantic fixpoint](docs/semantic-fixpoint.md) — activation inputs as joined facts, executable demand from local semantic analysis, the key/value split, and the `Recursive`/`InputDemand` keying facts consumed by product roots.
- [pipeline](docs/pipeline.md) — source→artifact across direct facts and product keys: demand from a root, lazy runtime code, product-local artifact derivation, final root packaging, and retraction by fact ownership.
- [canonical form](docs/canonical-form.md) — the id-free comparison form for types and artifacts: why an interned id is never a comparand, the three determinism properties and their three comparands, the type normalization that makes one rendering per type, and the `--dump backend` output.
- [type world](docs/type-world.md) — the World-owned interned type kernel: `Ty` as an id, one threaded `Types`, and why cheap id-equality lets facts detect change without hashing.
- [type naming](docs/type-naming.md) — source type names resolve through namespaces to `TypeName` identities, then to hard `Ty` through `TypeDefined` facts.
- [quoted source](docs/quoted-source.md) — compiler2's Fz-shaped quoted-source substrate: `{heap, root}` keys, fast-fail `semantically_eq` comparison with `Horizon` depth, Elixir-shaped AST tuples, private metadata keys, and `ScopeSnapshot`-based `__MODULE__` / `__ENV__` projection.
- [set-theoretic types](docs/set-theoretic-types.md) — types as sets of values: axes/DNF, the interned kernel and shared type traits, schemes, brands/opaques, and the typing-vs-runtime predicate split.
- [addressed arrow](docs/addressed-arrow.md) — the one interned arrow language for every function surface: variables as structural addresses, addressing+interning as canonical-by-construction, the two binders, the dispatch-key collapse vs. evidence split, and the `match_arrow` trichotomy calculator.
- [type specialization](docs/type-specialization.md) — how compiler2 types one activation (value-flow over lowered steps, return as a union over reachable clauses) and why specialization stays finite.
- [specs](docs/specs.md) — the `@spec` contract engine: overload sets, scheme matching, application by narrowing a call to each clause's domain, higher-order callback evidence, and the upper-bound check.
- [protocols](docs/protocols.md) — protocols as owned facts: callback surface + domain type, impl registration, and receiver-subtype dispatch (`resolve_protocol_call`) with lazy runtime-impl loading.
- [modules](docs/modules.md) — modules and namespaces: identity-on-reference, the Placeholder→Indexed→Scoped→Defined lifecycle, the namespace savepoint chain, two-pass scoping, a module name as an atom value, and lazy runtime-library/prelude loading.
- [externs](docs/externs.md) — the FFI door: the two ABIs (`"C"` vs `"fz"`, the implicit process argument, what `binary` means), the `ExternTy` wire alphabet, marshal classes + auto-resolution, borrow-only args, C-vs-fz return ABI, runtime variadic dispatchers + symbol resolution, and resource typing.
- [telemetry](docs/telemetry.md) — compile-time telemetry internals plus the emission contract, trace harness, and test-observability guidance.
- [performance instrumentation](docs/performance-instrumentation.md) — finding where compile time goes and why work started: the `--log-telemetry` / `--emit=stats` switches, causal job/product/work-start records, and reading settle counts against per-settle cost.
- [machine floor](docs/machine-floor.md) — `tools/floor`: instructions per iteration for a run-time operation on fz and the BEAM, beside the hand-written arm64 it should compile to; one command, `tools/floor/report.sh`.
- [standing corpus](docs/standing-corpus.md) — `tools/corpus`: 400 generated valid programs judged against Elixir; two counts (unfinished within a CPU cap, not Elixir's output) that fold work must lower and never raise; one command, `corpus.py run`.
- [runtime telemetry](docs/runtime-telemetry.md) — the runtime events (exit, `send.probe`, `run_ended`) and semantic output sink contracts, and how tests observe a run without poking process internals.
- [parser syntax](docs/parser-syntax.md) — source front-door boundary: `src/parser` is lexer-only; compiler2 parses tokens to quoted source in `compiler2/frontdoor.rs`.
- [dispatch matrix](docs/dispatch-matrix.md) — the shared `DispatchMatrix`/`DispatchGraph` model behind function heads, `case`, receive, guard helpers, and protocol dispatch.
- [pattern matching](docs/pattern-matching.md) — one decision model (`SourcePatternRows`→`PatternDispatchPlan`): test-first/project-second, payloads, and guards.
- [semantic authorities](docs/semantic-authorities.md) — who owns each semantic question (truthiness, equality, ordering, arithmetic, runtime type tests, bitstring matching, map key identity, binary representation, storage choice, foreign symbol lookup), which per-door fast paths are allowed beside it, and the divergences that came from a second answer.
- [any value](docs/any-value.md) — the one-word runtime value model (`AnyValueRef`): tags, container storage (including the map's flat SORTED array up to 32 entries, the hash trie above it, the term hash, and the order-agrees-with-equality invariant), codegen value lanes, GC, and the send copy policy (self-send pushes, cross-process send gifts).
- [charlists](docs/charlists.md) — fz has no charlist type; integer lists stay lists, text is a binary, how atoms render (module names as their alias), and where rendering differs from Elixir.
- [pinned process register](docs/pinned-process-register.md) — how compiled code carries the current `Process*` and spends its reduction budget.
- [scheduler zero-arg closures](docs/scheduler-zero-arg-closures.md) — scheduler re-entry is one verb (run a closure): receive, timeout, spawn, and halt continuations, plus the shared scheduling core (run queue, timer wheel, the one idle definition, `make_runnable` as the one Blocked-to-Ready transition), and the send path: the receiver's matcher runs on the sender, the sender gifts a segment to the receiver's in-queue, the receiver grafts it at dispatch, and the delivery lock's scope.
- [interpreter frame](docs/interpreter-frame.md) — the interpreter's environment as a table indexed by value id: how its size comes from the lowerer, how entering an entry writes in place, and the retention trim that keeps a parked frame to the target entry's captures.
- [reduction yielding](docs/reduction-yielding.md) — the per-process reduction budget that drives scheduler fairness while a due collection waits for a natural boundary, and the gift window: gift segments, how grafted blocks join the heap's parked blocks, and how `should_gc` and to-space sizing count them.
- [process-exit](docs/process-exit.md) — how a process ends: the exit reason per way of ending, the status as a function of it, the uncaught report through the program's bottom handler in every process, and what is printed for main and for others.
- [exceptions](docs/exceptions.md) — the one raise route: `panic`/`raise`, the handler stack a `try` pushes, how a raise reaches the nearest handler on each path, what `try`/`rescue` lowers to, the `** (Name) message` line of an uncaught raise, and the exit status from main.
- [fixtures](docs/fixtures.md) — the compiler2 fixture matrix: frontmatter, goldens, the Elixir oracle, and compiler-shape signals.
