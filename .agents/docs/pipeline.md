# Pipeline: From Source To Artifact

The compiler turns submitted source plus a root request into a frozen,
backend-ready program — and touches only what the root reaches. This doc traces
that journey across direct fact producers and product-keyed artifact pulls. The
engine underneath is `fact-engine`; the semantic core is `semantic-fixpoint`.

## Identity first, work on demand

Referencing a module or an MFA allocates a stable id (`ModuleId`, `FunctionId`)
immediately; defining it later fills the slot behind that id. A function can be
*defined* without being *lowered*, *typed*, or *emitted*. Nothing past
definition happens unless a root reaches it, so an uncalled function stays a cold
definition fact and never grows an activation.

Source work follows the same typed split: source jobs are keyed by stable
`SourceOwner`, while spans point to exact immutable `SourceVersion` entries.
Cold runtime sources reserve only an owner. The authoritative model, including
mixed macro provenance, is in [`quoted-source`](quoted-source.md#source-identity-and-provenance).

## Fact and product families

Fact families share one agenda; "stratum" is a write boundary, not a pass. The
artifact path for interpreter execution is product-keyed and root-local:
product producers return `ProductValue` or exact `PullWait`s, and the product
driver is the only code that expands product waits.

```text
source    IndexCode, ScopeCode, DefineModule, ExpandFunctionSource, DefineFunction
            parse/read quoted source, apply Fz.Compiler publication, stage demanded function bodies,
            define modules/functions -> *Defined facts
body      LowerFunction
            one demanded function -> LoweredBody (+ generated lambda defs)
            after this boundary compiler2 carries callable identity as FunctionId:
            unresolved local runtime names are fatal, while exact remote references
            survive only as interface-backed FunctionId expectations
dispatch  ReifyGuardDispatch, PlanEntryDispatch
            guard-pure helpers and clause matching -> GuardDispatch/EntryDispatch
            PlanEntryDispatch asks for FunctionDefined plus the exact TypeDefined,
            StructDefined and helper GuardDispatch facts its clause heads name;
            never the owning ModuleDefined aggregate, whose value it never reads
macro     source expansion reads RootBackendProduct(hidden macro root)
            exact product waits drive the retained RootBackendProduct
keying    DeriveStaticCallees, DeriveStaticReach, DeriveRecursive, DeriveInputDemand
            one body -> StaticCallees, the call graph's out-edges for that function
            stable per-function facts used to canonicalize activation keys:
            DeriveStaticReach(f) walks the StaticCallees fact of every function f
            reaches, reads each one, and publishes StaticReach(f); DeriveRecursive
            starts once StaticReach(f) exists and publishes Recursive(f): true
            exactly when f is in its own reach
semantic  SeedRoot, SeedActivation, AnalyzeActivation
            root entry facts, activation evidence, return types,
            callsite summaries, and executable demand
          DeriveExecutableFacts(E)
            one World-owned immutable projection of settled analysis, body,
            entry dispatch, callsite summaries, origins, and demand type inputs
          DeriveExecutableReach(seed)
            one typed call graph from a root entry or a disconnected callee;
            callable resolutions join its inventory, while only actual calls
            add edges. Direct and All queries share the settled graph.
          DeriveRuntimeDemand(E)
            one reactive executable demand fact plus exact caller-owned target
            contributions; peer propagation reads only exact target
            RuntimeDemandInputs sub-facts
product   RootBackendProduct(root)
            closed shared backend inventory for a root
          BackendExecutable(E)
            one immutable interpreter-ready backend executable
          StructSchema(module)
            one reachable module's name and fields from StructDefined(module)
          AbiExecutable(E)
            ABI lanes, return delivery, entry captures, resumes, and callable entries
            for one executable
          ExecutableEffects(E)
            local materialized effects joined with exact callee effect products
          CallableConstruction(position)
            position-owned callable construction facts
```

Both ABI and effects read the settled World fact `MaterializedExecutable(E)`.
It holds the pruned body, selected call edges, return and value types, and
the local transport positions. Transport layouts are facts too: `TransportInputs(E)` holds the
layout of each of `E`'s inputs, `TransportReturn(E)` the layout of its return,
and `TransportBody(E)` the layout of every other position `E` owns.


The product inventory is not a root projection stack. A demanded executable forms
the product chain below, and each product can name only its exact product/fact
prerequisites:

```text
BackendExecutable(E)
  <- AbiExecutable(E)
     <- Settled(MaterializedExecutable(E))
     <- ExecutableEffects(E)
     <- Settled(TransportInputs(E)) when E has inputs, Settled(TransportReturn(E)), Settled(TransportBody(E)), TransportInputs and TransportReturn of each callee named by E
     <- CallableConstruction positions named by E
     <- Settled(RuntimeDemand(E)), Settled(IncomingInputSlot(slot))
```

`RuntimeDemand(E)` is a World fact produced by `DeriveRuntimeDemand(E)`.
The formula waits for executable facts once and then subscribes to their
Current content, the Current exact caller contribution, and Current exact
`RuntimeDemandInputs(target)` sub-facts. Direct edges name their executable;
the first-class surfaces of a callable name one exact
`CallableConstructionTargets(owner, value, surfaces)` fact. A loaded target can
expose another captured local callable, so the formula follows only those keys
until the local read set stops growing. A callee's answer is read only once it
has concluded, unless the callee is already waiting on this formula, in which
case the two are one fixpoint and its present answer is read. Otherwise the
formula waits: a callee that has not answered is never read as bottom (see
`fact-engine.md`, "Executable facts and runtime demand"). Peer-dependent
capture/input contributions wait until every non-self target is present. Equal answers move no revision and wake no reader. The input sub-fact
is a revisioned view of the one stored `ExecutableRuntimeDemand`, not a cloned
value or a second producer.
A binary has a demand of its own, `Matched`, above `Whole` (`Ignore` <
`TupleFields` < `Whole` < `Matched`, `Matched` absorbing). It says the binary is
taken apart by a match, or measured through a `binary_cursor` extern parameter
(`byte_size` is `fz_bitstring_byte_extent`, declared with it, and computed in place by its row of `RECIPES`), and lowers to `ShapeDescr::Cursor`: a source lane and a raw
bit-position lane. A value that is not a proven binary, and any consumer with no
cursor to offer, reads `Matched` as `Whole`. A bit read at a runtime position
that is a whole number of bytes past the cursor is the inline
`Prim::BitReadByteIntAt`; other offsets read through the runtime. A bitstring region holds a rest it matched, when a later question or the
winning outcome reads it, as a `ShapeDescr::Cursor` value in the dispatch state
on both backends, in the store's `binary_cursor` shape. A later bit question
reads it from its position, and a question that needs the bytes builds the
binary once, leaving the cursor in place. An outcome argument is handed to its
arm in the layout of the arm's parameter: a cursor parameter takes the cursor's
two lanes and nothing is built, a parameter read whole takes one lane built
once; an argument the arm never reads is not handed at all.
Tuple-field demand may stop at its highest observed index. Transport applies
that prefix to the exact tuple type and emits `Nothing` for omitted trailing
positions, so a partial four-tuple remains a four-field structural layout
instead of being mistaken for a different tuple shape and boxed.
A tuple built from other values takes which items it carries from its own
demand and how each carried item travels from the item's layout: an item whose
field the demand ignores is `Nothing` in the tuple's layout, even when the item
has a lane of its own for another reader, such as a call that took it as an
argument. Runtime demand keeps an item live for the construction by the same
per-item demand (`RuntimeDemand::of_tuple_items`), so a continuation that
builds the tuple captures exactly the items the construction reads.
`TransportInputs(E)`, `TransportReturn(E)`, `TransportBody(E)`, `CallableConstruction(...)`,
and `MaterializedExecutable(E)` read `Settled(ExecutableFacts(E))` directly.
World fact values are not copied into `ProductMemo` and therefore have no
product settlement, displacement, retraction, cache-hit, or re-entry lifecycle.

Retained product validation follows each formula's product observations in
read order. A selector is refreshed before a later child that the selector may
remove; an equal selector keeps its readers' allocation and generation without
evaluating them. Fact observations are reconciled World snapshots, so changed
local facts already identify their owning formula for reproduction.
Recursive publication preserves each member's own local and recursive reads,
with internal edges stamped with the members' final generations. All members
publish before external readers are notified. Each member has one immutable
dependency owner, allowing validation to borrow even positioned observation
keys while updating readiness. A successful validation checks
the whole reachable dirty cycle before clearing its dirtiness together.
Pending producer attempts replace their observations because the producer
starts its formula again; current prospective membership remains available to
recursive group handoff but publishes only on accepted completion.
A rooted membership read records its position among the formula's ordinary
observations. Both retained answers and waiting attempts validate the preceding
controls before using that witness. A registered old seed alone cannot authorize
demand. An undelivered waiting observation whose earlier reads actually
delivered can finish prerequisites before the formula is evaluated again;
ordinary reverse-edge invalidation revokes that continuation. Delivered data
or changed readiness cannot authorize a later obsolete suffix. Reading does
not consume membership changes: accepted publication acknowledges its delivered
observation before new same-completion changes. Waiting, failure and rejected
completion retain changes. A successful formula with no rooted observation
retires only its own old witness.

`RootBackendProduct(root)` owns one shared `BackendProgram`. Each
`BackendExecutable` contributes typed membership edges for its local calls,
positioned callable targets, and reachable `StructSchema` products. The memo
maintains root membership over those committed edges and supplies changed keys
to root packaging. The program's persistent ordered inventories share untouched
branches with prior snapshots; packaging does not rediscover the root closure.
The root's existing parent witness also orders validation: a dirty owner must
validate before its children can be demanded. Equal owners expose still-needed
children; replacement can withdraw obsolete children first. A failed retained
validation stops that traversal, because its provisional cycle checks cannot
authorize a later sibling. Immediately missing independent members can share
one live wait frame. Its existing wait inventory is a move-only semantic
min-heap: newly exposed children compete with remaining owners before the next
pull. The exact pending attempt owns that frame through its originating
request identity. Retiring the observation cancels its nested wait suffix
before further product requests or fact prerequisites; retrying a nested owner
preserves its still-live admission in the outer frame. Gate clearance and
alternate reparenting feed only the affected branches to that same frame,
after complete publication and witness repair. Request marks in dirty nodes
prevent duplicate admission and are released on frame teardown. They are
routing state, not another membership or value authority.
The frame and the last budget diagnostic share one immutable `ProductWaitBatch`:
its owner and original sorted waits remain available even after the frame drains.
The heap selects batch indices or newly admitted owned keys; the fact pump borrows
the original fact prefix. Product pulls borrow selected keys. A child borrowed
from a batch that itself waits gets one independent owner copy, so its new batch
cannot retain parent batches. Newly admitted owned children move into their batch.
Completed owners move into a later waiting observation. The diagnostic borrows
the last full observation only when the budget is exhausted.
A sparse index over dirty members and their actual witness
ancestors replaces a flat dirty inventory. Its first-live-child cursor advances
only after authoritative clearing; local reparenting preserves the unaffected
active prefix. An independently complete member proof is cleared before later
unrelated missing members are visited, so equal cycles do not repeat for every
waiting owner. Nested root/value obligations remain in that same complete
proof, never in a retained provisional-permission cache.

Each materialized executable drops value types removed with pruned control,
then carries the typed `ModuleId` set named by its surviving struct steps and
runtime-facing `Ty` surfaces. `StructSchema(module)` reads exactly
`StructDefined(module)` and owns the qualified name and field list. The root
never inventories World structs or decodes rendered types. Transport layouts
remain on their exact ABI and materialized owners, not a root-wide aggregate.

A callable target keeps its exact private return layout. A first-class callable
wrapper publishes one uniform contract: `Diverges`, `Absent`, or one `Stored`
(a word and its kind) for every nonempty returning result. Native lowering
decodes the private target layout and materializes the stored word once; no consumer derives a second
return contract from semantic types or target enumeration.

The planning artifact `../pull-based.html` documents the pull-based design
and remains available as a reference; this doc and `northstar.html` are the
durable source of truth for the pull artifact path as built.

`RootEntry.kind` decides where a root is allowed to go:

- `RootKind::Runtime` is a user/runtime entry request. It uses the submitted
  entry arity, rejects macro entry functions, and the interpreter front door
  pulls `RootBackendProduct(root)`.
- `RootKind::Macro` is a hidden compile-time entry request created only by
  source expansion. It uses the macro ABI input vector
  `__CALLER__ + captures + quoted args`, uses the same retained backend product path,
  and supplies the retained content handle directly to the macro expander.

## A file's top-level expressions are its `main/0`

A submitted file's top-level scope (`current_module.is_global()` and not a
prelude owner; `ScopeSession::is_script_scope`) records every item that is not
a definition as a statement, in walk order:

- a `ScopeForm::Statement` (a top-level literal);
- a call-shaped item whose head is bound to no macro
  (`ExpandedScopeFragment::NotAMacro`), for example `Distill.main(argv)` or
  `x = 1`;
- the non-definition forms a macro's expansion returns, wherever the macro is
  defined. Each is applied like any item, so a definition defines, a macro
  call expands further and anything else is a statement.

At the end of `ScopeSession::publish`, after every definition is published and
before module info, `publish_script_main` turns the statements into
`def main()`: one statement is the body as written, several are one `__block__`,
and the function's span runs from the first statement to the last. It is
published through `define_source_function` like any other function, so no new
job exists and interp, run and build see an ordinary `main/0`. The body is
expanded in the scope's final namespace, so a statement can call a function or
module defined later in the file. Bindings flow from one statement to the next;
a `def` body cannot see them.

A file with statements and its own `main/0` is the error
`resolve/script-and-main`: the primary span is the first statement and the
secondary span is the `def main`. A file with only `def main()` records no
statements and synthesizes nothing. In any other scope (a module body, a
prelude, the library) a non-macro item, and a macro expansion that is not a
definition, runs at definition time through `evaluate_at_definition`
(`Evaluation::Run`, see `macro-expansion.md` "A definition-time expression
runs once") and its value is dropped, as in Elixir. A script's statements run
in `main/0` after every module body has run.

## A root's journey

```text
submit_root(main/0)
  SeedRoot(root)
    publishes RootEntry, and once main is defined + key facts exist:
      Activation(root, main, []) , Executable(...)
  ProductDriver pulls RootBackendProduct(root)
    waits on settled RootEntry(root), and -- unless main's activation is
    self-keyed (no type variables, already its own convergence class) --
    Recursive(main), InputDemand(main)
    pulls BackendExecutable(entry E)
      pulls AbiExecutable(E)
        reads settled MaterializedExecutable(E)
          gates on settled ExecutableFacts(E) and RuntimeDemand(E)
          gates on TransportInputs(E) (when E has inputs), TransportReturn(E), TransportBody(E), and the transport fact owning each selected call-edge position

        pulls ExecutableEffects(E)
        pulls EntryCapture (one per owned capture), resume, input, return, and callable-boundary transport products
      reads exact ABI prerequisites for return endpoints and construction members/captures
      lowers one interpreter-ready backend executable
      records typed executable/schema membership and extracts local atoms
    applies memo membership/content deltas and publishes shared BackendProgram(root)
  Compiler2 retains this session and exact dependency graph for the root's next request
```

Each fact wait names the exact prerequisite: `LowerFunction` /
`PlanEntryDispatch` / `DeriveRecursive` / `DeriveInputDemand` run
because a
product asked for a fact that requires them. New artifact producers must not
self-schedule or smuggle broad follow-up work into that path.

Root submission is not a source-publication phase. `submit_root` creates the
root query and enqueues `SeedRoot(root)` only. If the entry function is not
defined yet, `DefineFunction(entry)` waits on `FunctionSource(entry)` and
demands the code contribution whose indexed source surface can actually publish
that function. That source `ScopeCode` may wait on the runtime prelude's
`CodeScoped` fact, but the root never broadcasts `ScopeCode` across every known
source owner. Unrelated submitted code therefore stays indexed-but-unscoped unless a
root, explicit demand, or active late-code path actually asks for its surface.

Macro executable readiness uses a hidden macro root and pulls the backend
product:

```text
expand inc(41)
  waits for FunctionDefined(inc/1)
  creates macro root input [%Macro.Env{}(__CALLER__), Any(x)]
  waits on RootBackendProduct(macro_root)
  the shared product driver settles that exact root
  the source job resumes and executes the memo-owned backend handle
```

The macro root requests `RootBackendProduct(macro_root)`; compile-time
macro execution uses the backend interpreter over the quoted source heap.
Typed product telemetry asserts that no `NativeProgram(macro_root)` is
evaluated.
The source job records a typed product dependency. Its generation and readiness
come directly from the retained memo; scheduler product reads and waits share
the ordinary dependency index and finality propagation with World fact reads.

`Fz.Compiler.define(source_root, __ENV__)` is the source-tier publication point
for definitions. It receives compiler-shaped quoted AST on the active source
heap and applies that root through the live `ScopeSession` in source order.
`FunctionSource(function)` facts are saved there as raw grouped quoted source;
downstream `DefineFunction` reads `ExpandedFunctionSource(function)` and does
not need to know whether the source root came from literal code or macro
expansion.

Names inside compiler-defined fragments are resolved through that same live
namespace. `defimpl` does not keep a second "local protocol names" side table;
its protocol and `for:` target references both resolve against the namespace
bindings already established by source-order publication.

Source publication expands only scope-shaping source: item macros and sibling
definitions that can change what exists in the surrounding scope. Ordinary
function bodies stay raw in `FunctionSource(function)`. When a caller later
demands that function, `ExpandFunctionSource(function)` recursively expands
body-local macros and normalizes source-only sugar on the same quoted heap
before `DefineFunction(function)` decodes the body. Function heads establish
identity and are not expression positions. Local macros, imported macros, and
required remote macros all converge on the same retained macro-root content
product. An `import` or `require` waits during scoping for the interface of the
module it names, which defines that module and compiles none of its bodies. Only
the prelude's `import Kernel, only: [...]` does not wait, because `Kernel` is
defined on top of it: it records a module-interface expectation and binds a
`Callable` placeholder for each name. `require` also binds module-path visibility for the required name, but remote macro
permission is a separate namespace entry per selected macro `FunctionId` (or any
import binding from the macro's module); an alias or other visible module
binding does not authorize expansion by itself.
For dotted required paths, the spelled full path is visible through its leading
segment, and the short final segment is not implicitly aliased. A later job
waits only if it needs more than that placeholder. In practice that means
`ExpandFunctionSource(function)` waits on `FactKey::ModuleInterface(module)`
when such a placeholder must be classified as macro vs ordinary function; once
the interface settles, expansion either invokes the macro path or leaves the
call alone as runtime code. `define_module` / `define_module_interface` prove
the prelude's expectations when the interface settles. Any other import or
require of a name its module does not export is refused where it is written.

The recursive quoted-tree rewrite itself is single-sourced in
`src/compiler2/quoted_expander.rs`. Scope publication and
`ExpandFunctionSource(function)` choose different entry roots and different
post-expansion handling, but they do not carry separate walkers anymore.

Item macro calls are source-order work, not body-lowering work. The macro call
expands through the retained macro-root content, the returned compiler-shaped root
is read as a source fragment, and any function source inside that fragment is
published through `Fz.Compiler.define` with a projected `__ENV__`. Literal functions,
protocol callbacks, synthesized module-info functions, and explicit compiler
services all use that same publication event; module indexing does not have a
raw function-body capture side path.

## Runtime and built-ins are ordinary, lazy code

`Enum`, `Kernel`, and friends are not a special class and not a prelude phase.
The first reachable reference pulls the owning runtime module's source through
`ensure_runtime_module`, which submits it as ordinary code; the same
`IndexCode`/`ScopeCode`/`DefineModule` jobs index it. Unreached runtime
functions are never lowered. The prelude itself is just a namespace head saved
after bootstrap bindings — visibility, not a stage.

## Function-local control is an entry graph

`LoweredBlock { steps, result }` was enough for straight-line code plus a
special-cased `if`, but it was too weak for `case`, `with`, and `receive`.
Compiler2 lowers one function body as:

- `LoweredClause`: the function's inputs as `params`, the `OutcomeArgument`s its
  entry plan's outcome hands it (one per name its head binds to a projection of
  an input that the body reads) plus the `ControlEntryId` where the clause body
  starts. A name its head binds to an input is that input's `params` value and
  is handed nothing. The clause's entry takes the arguments as its parameters. The body's
  `entry_plan` is the function's `EntryDispatch` plan, which owns the subjects the
  arguments name (`SubjectOwner::Clause`)
- `LoweredEntry`: one reusable local control node with `captures`, straight-line
  `steps`, and one `LoweredTail`
- `EntryCapture` holds a value and its layout owner together. If A passes x
  to B and B alone reaches C, C inherits the owner B already holds for x.
  A clause start or an entry with several predecessors owns its captures.
  Two edges from the same predecessor still count as one predecessor.
  `capture_owners::install` computes reads and physical retentions together.
  Children finish first so a parent can use their live values. After sharing
  retentions across receive outcomes, installation consumes each plan in
  reverse finish order. Parents now have final rows when children need them.
  `backend_entry_captures` uses the owner's entry ID and slot to
  look up transport layout and runtime demand. Each input capture produces
  one backend row in the same order, so the backend reserves the full list
  once. A missing layout fails the entry instead of skipping a row.
- Ground constants: a constant has no effect, so lowering defines it where it
  is used: ahead of the first step that reads it, or, when a call splits the
  block and does not read it, in the entry that resumes after the call
  (`Unplaced` in `jobs/body.rs`). A constant read on both sides of a call keeps
  its one definition before the call and is captured like any other value
- `LoweredTail`: the only place control can branch, call, or return
- `ControlDestination`: either `Return` or `Deliver(next_entry)`
- `BodyTables`: which step defines each value, which values each step and tail
  name as operands, which list steps retain a source, which entry makes
  each call, and how many ways lead into each entry (`WaysIn`: the tails that
  deliver to it and the branch edges that enter it). Editing entries rebuilds
  the tables; `adopt_trimmed_plans` narrows which edges a dispatch takes
  without rebuilding, which leaves a count that is too high and never too low

That makes local control explicit instead of positional.

Planning (`Lowerer::plan_block` in `jobs/body.rs`) takes a block's straight
steps up to the control step that ends them (`plan_segment`), and the rest of
the block, when something follows, is the next block in the same loop. The
chain is then finished from its last block back: each block's control step is
given the entry of the block after it as its destination, the blocks nested in
the step (arms, a `try` body and handler) are planned against that
destination, and only then does the block's own entry get its id. So entry ids
run from a chain's end to its start, and the planner's stack grows with how
deeply blocks nest, never with how many calls a body makes in a row.

A walk that answers an entry from the answers of the entries it enters runs on
`walk_entries` (`entry_walk.rs`): the walk says how to start an entry
(`EntryWalk::enter`, which answers at once from the walk's memo or starts a
visit) and how to go on once an entry it entered has answered
(`EntryWalk::resume`), and `walk_entries` keeps the visits part-way through on
a stack of its own. It also counts, in `EntriesWalked`, every entry a visit
answers, the clause's own entry among them: the one definition behind each
walk's `entries_walked` telemetry. The semantic entry walk (`jobs/semantic_entry_walk.rs`),
the callsite needs walk (`callsite_needs.rs`) and the runtime demand walk
(`DemandWalk` in `jobs/runtime_demand.rs`) run on it; the last two visit a
branching tail's entries in `LoweredTail::branch` order, and the semantic walk
visits only the arms a decision can reach. A body's
chain of calls, and a chain of `if`s whose joins continue the body, cost that
stack heap, never the compiler's own stack.

In the runtime demand walk, a value or call has one destination.
`DemandWalk::delivery` takes the successor's live map, removes the demand
on its input, and joins that demand at the value handed to it. The same
value can also be read independently below the delivery, so both reads
matter. Only a branching tail combines entire maps.

`LoweredBody::clauses` is the only way to build a clause body, and it records
the tables from the steps it is handed, so no body exists whose tables disagree
with its steps and no later pass rebuilds them. Ownership construction reads
them instead of searching the body: deciding one tuple field or call argument
costs a lookup and a position comparison rather than a walk over the clauses and
entries. Later edits to a step change its ownership modes or its list
rewrite permission, never the values it defines or names; a list retention is
the one edit that adds a use, and `LoweredBody::retain_list_source` writes the
step and the table together. The tables are a function of the steps, so body
identity ignores them and an equal reproduction stays equal.

A call site's arguments (`LoweredBody::call_args`), input mode
(`call_input_mode`) and return origin (`callsite_return_origin`) are read from
the entry the call table names, and `calls` lists every call. Building the table
refuses a body in which two entries name one call site. The table is indexed by
call-site number, so a call site whose call was proved unreachable answers
`None`.

Value origins (`collect_value_origins`) and delivered-value joins
(`delivered_value_joins`) are read from the entries the analysis proved
reachable (`ActivationAnalysis::reachable_entries`), as return origins are. A
value defined in an unreachable entry is not published by the pruned body, so
no origin of a reachable value names it: a bracket read whose base cannot be a
map joins only the `Access.get/3` call's return. Lowering-time readers have no
analysis yet and read every entry.

The entries control reaches are the walked entries plus the entry of each
reached clause (`ActivationAnalysis::reached_entries`). Pruning
(`pruned_body::prune_lowered_body`) keeps those and, as stubs, the unreached
entries they name: the stub keeps its inputs, its steps are emptied, and its
tail is `Unreachable`.

An entry keeps the id lowering gave it. A tail, a capture's owner, a runtime
demand, a transport position and a backend dump all name an entry by that one
id, so nothing translates between two numberings. The kept entries are an
`EntryMap` (`id_map.rs`), in the `PrunedBody` and in the `BackendBody` lowered
from it. A dropped entry is absent from the map: a walk over the entries passes
over it, `len` does not count it, and indexing by its id is a fault, so no later
step can make a block or a continuation for it. A body whose lowering made
entries 0, 1, 2 and 3 and whose analysis reached 1 and 3 has the entries `e1`
and `e3`.

Nothing arrives at an entry control
never enters, so the analysis types each input of an unreached entry `none`
(`pruned_body::type_unreached_inputs`) as it publishes `value_types`. An input it
shares with a reached entry, such as a capture, keeps its type there. A value of
a reached entry that the walk could not answer stays absent: it is unknown, not
`none`. So readers of a pruned body's inputs index `value_types`, and a missing
type is a fault, not a value to invent `any` for.

The runtime demand walk reads the same set, which `ExecutableFacts::reached_entries`
holds. It sees an unreached entry as the pruned body's stub: one function,
`pruned_body::as_run`, says how an entry runs for both of them, so a
value that only unreached code reads asks for nothing, and a callable that only
unreached code calls is not called there. In
`fixtures/00562_mailbox_closure_each.fz`, `Enum.each([], double)` hands its
lambda to `:lists.foldl` over an empty list. The `[h | t]` entry that would call
the lambda is unreached, so the lambda is never laid out as a value.

- `ControlEntryOrigin::Clause` is a clause body entry.
- `ControlEntryOrigin::Branch` is a compiler-made join/arm entry.
- `ControlEntryOrigin::DeliveredResume { value }` is where a continuation-owned
  delivery seam resumes local work. Non-tail calls use it, and so does
  post-`receive` work once an outcome closure hands a value back into the entry
  graph.
  A delivered-resume entry can be structurally required by a reachable native
  call even when its lowered body is specialized away. Transport still publishes
  the resume payload ABI for that call target; backend may specialize the body
  to `Unreachable`, but it preserves the delivered-resume origin so native can build a
  well-typed continuation descriptor. If the callee provably never returns,
  settled executable projection closes the analysis-time absence into the empty
  type, so that descriptor remains typed even though no runtime value can reach
  it.
  The structural shape of a delivered DATA payload is owned by the PRODUCER: the
  callee's settled `ExecutableReturn` ABI. A destination-passing callee writes
  every field of its return into the caller's continuation, so the resume's shape
  is unioned with the callee return position and a field this caller ignores is
  never erased — the caller's value-demand may select the callable-boundary lane
  for a callable return, but it never drops delivered data structure.
  An entry can be delivered to by several calls and local values at once: the
  arms of an `if`, a `case`, or a `try` body and its `rescue` arms all deliver
  to the entry after them. Each delivered-resume entry has exactly one payload
  position, `TransportPosition::ResumePayload { executable, entry }`, and its
  layout is built from the payload value's origin (`value_origin`): the one
  source when one thing delivers there, and the join of every source
  `delivered_value_joins` lists otherwise. So a join an atom and a raw-int call
  both reach is one boxed payload, and each deliverer converts into it.
- `ControlEntryOrigin::ReceiveOutcome` is a `receive` clause's body, handed its
  bindings by the runtime matcher.
- `ControlEntryOrigin::Handler` is entered by a raise under its `try`, with the
  raise's kind, value and exception name as params.

So a non-tail direct call is not "call, then keep walking the remaining steps."
It is:

```text
entry N:
  steps...
  tail = DirectCall { ..., dest: Deliver(resume_k) }

entry resume_k:
  origin = DeliveredResume { value: v }
  captures = [...]
  steps...
  tail = ...
```

The backend products preserve this shape mechanically. A place in the code is
a machine function only if something outside its function can arrive there: a
call from elsewhere, a call's return, or the runtime. Everything else is a
Cranelift block of the function that reaches it. Native lowering decides, once
per executable, where each entry lives (`EntryFns::for_executable` in
`src/compiler2/jobs/native.rs`, reading `BackendTail::transfers`):

- An entry every transfer to which is a direct transfer from one and the same
  function -- an `if` arm, a decision's outcome or miss, a clause body reached
  from the executable's dispatch, a join that several arms deliver to, or the
  entry a machine call resumes in its caller (below) -- is a block of that function. The
  transfer is a `Goto` carrying the same arguments a call would; the block's
  parameters follow the entry's signature, and the entry's steps and tail are
  lowered into it before that function is finished. An entry with several
  direct predecessors is one block with several incoming `Goto`s, so a join in
  tail position builds no continuation. A dispatch graph that reaches one
  outcome from several leaves reaches the same block. The function an entry
  belongs to is the function of its predecessors (`EntryHomes`): the executable
  function for its dispatch and clause bodies, otherwise the function of the
  entry that holds the transfer. Direct transfers never form a cycle; the one
  loop inside a function is a tail call to the function itself, which jumps to
  its head block. The same one read of the transfers records which entries
  exactly one tail hands control to: such an entry's block is reached by one
  `Goto` alone, so its parameters take what is known of the lanes that `Goto`
  carries (`NativeFnCtx::inherit_sole_goto`).
- A clause body is such an entry: the executable's function evaluates its
  dispatch, each outcome is a `Goto` carrying the function's input lanes and then
  the values its clause's arguments name, encoded in the layouts of the clause
  entry's parameters, to the clause's block. A parameter laid out in no lanes is handed nothing, and its
  subject is not read. A function with several clauses is one machine function.
- A `try` body is such an entry: the function that pushes the handler record
  (`Term::Try`) continues into the body's block, so the body builds no function.
  The handler is a function of its own, because only a raise, which the runtime
  delivers, reaches it (`EntryTransfer::Runtime`). A join the body and the
  handler both deliver to is reached from two functions, so it stays a function.
- A delivered direct call whose every callee is frame-free is a machine call. An
  executable is frame-free when nothing outside a function holding it could
  arrive in it: none of its entries reaches a `receive`, a `try`, a closure
  call, a call across a provider boundary, an indirect call, or a call into a
  call cycle, and every executable it calls is frame-free, including one it
  calls and never returns from. An extern is frame-free, with or without an
  entry dispatch; a callee nothing defines counts as frame-free, because the
  call raises where it stands. `FrameFree::of` in
  `src/compiler2/jobs/frame_free.rs` answers this once per program by a
  depth-first walk in which an executable met again while its own answer is
  pending is in a cycle; one rule (`delivered_call_continues_here`,
  `tail_call_continues_here`) decides both the table and each call site. A
  dispatch call edge is a machine call only when every arm is.
  A frame-free executable of clauses is lowered once, as a machine function
  (`NativeEntryAbi::Machine`, `NativeLowerer::lower_machine_fn`): it takes the
  executable's input lanes and no continuation, its dispatch, clause bodies and
  entries are its blocks, and a return is `Term::ReturnLanes`, which returns
  the lanes of the executable's return layout in registers. The function the
  executable's continuation-passing callers reach it by
  (`lower_machine_entry`) calls the machine function and returns its lanes
  through the continuation. The call site is `Prim::MachineCall`
  (`NativeLowerer::lower_machine_call`): a Cranelift `call` to the machine
  function on the call's lanes, then, when the callee may raise, a check of the
  process's `unwinding` word (`failed || delivered.is_some()`, one byte the
  runtime keeps in step in `Process::fail`, `deliver_handler` and
  `run_quantum`), which returns from the caller too when the callee raised
  (`return_if_raised`: one load and one branch; a continuation function returns
  0, a machine function returns a zero in each of its lanes, and the raise
  propagates a frame at a time to the quantum entry). A callee may raise when
  it has a raise terminator, calls an extern declared to fail, or calls
  something that may raise (`raising_machines` in
  `src/compiler2/native_codegen/raises.rs`, a fixpoint over the machine
  functions); a call to any other callee has no check. The caller then binds
  the returned lanes to the resume entry's input and transfers to it. A callee
  whose copied size is within `COPY_LIMIT` is not called: its blocks are
  lowered into the caller (`lower_call_copied`). The copied size of an
  executable is one, plus its entries, plus the copied size of each callee it
  calls (one for a callee past the limit); a forwarder, whose body is only a
  call it returns, costs what its callee does. So a caller's code is bounded by
  its own calls, not by the depth of what they call. An executable's own
  functions are lowered only when something refers to them: the program's
  entry, a construction wrapper's member, or a call or closure call that does
  not copy it (`NativeLowerer::refer_to`). A callee copied into every caller
  has no function and no `executable_entries` row. A cold block, such as an
  integer add's overflow path, reads the process register again after a
  runtime call rather than carrying a copy over it: a value held over a call
  takes a callee-saved register, which the function then saves in its prologue
  on every call, because Cranelift does not shrink-wrap. A cold entry is the
  exception: a helper reached only from cold blocks (`fz_heap_room`, which an
  inline placement calls when the tip is full, and `fz_value_cmp_cold`, which
  an ordering asks for a pair that is not two integers) is declared `preserve_all`, so
  nothing is held in a callee-saved register on its account
  (`runtime_call.rs`, `cold_entry_call!`). A function that makes
  no call that returns to it (it only computes, or it ends in a tail call) has
  no frame record on aarch64: `isa_flags` sets `preserve_frame_pointers` only
  for x86-64 (`CodeTarget::FRAME_RECORD_IN_EVERY_FUNCTION`), whose tail call is written
  against a saved frame pointer and whose backend saves one in every function
  either way. The call builds no continuation
  and names no continuation function, and the resume entry is reached by a
  direct transfer, so `EntryFns::for_executable` counts the call's transfer as
  `EntryTransfer::Direct`. A tail call inside a machine function to another
  frame-free executable returns that callee's value as its own and is a
  `return_call` to its machine function; a call that never returns is a
  machine call followed by a trap. An extern callee is the extern call itself,
  made where control is (`lower_extern_call_here`, `lower_extern_here`, the same
  code the extern's own function runs, so a declared failure raises from the
  caller). Code size is linear in the program: a callee is compiled once and
  each call site is a constant, or a copy bounded by `COPY_LIMIT`. Collection runs only between quanta, so values
  a caller holds across the call are never moved, and a frame-free callee has no
  back edge, so it never yields. A machine call uses the process's machine stack
  to the depth of the longest acyclic chain of calls; that stack is the
  thread's own, which no code here sizes. `n + 1` over integers is such a call,
  and so is a call to a multi-clause helper that branches and calls other such
  helpers. A call in tail position from a function that is not a machine function
  stays a tail call. Machine calls are a native lowering choice; the backend
  program and the interpreter, which runs it as it stands, are unchanged.
  Fixture 01880 pins which calls build a continuation, and fixtures 01994 to
  01996 run a chain of a thousand machine calls, a raise through five of them,
  and results of several lanes.
- Every other entry is a function of its own: a join whose arms are in
  different functions, the entry a call's return resumes, and the entries the runtime enters from a
  `receive` (its outcomes, its timeout, and the entry its value continues in).
  Only these functions carry the entry-function parameter markings (physical
  parameters and captures, unread delivered lanes).

Entry functions are allocated only when a lowered control edge references
them. A typed entry-to-function map queues each first reference; draining that
queue discovers further functions without rebuilding unused backend entries.
Repeated and recursive references reuse the same function. Thus a no-return
call's unused delivery destination and a dispatch graph's unselected arms
produce no native function, block, body facts, or codegen work.
The ABI for resume entries, clause-entry helpers, and continuations comes from the same entry
graph instead of rebuilding hidden CPS structure from "tail position" guesses.
The backend interpreter preserves the same distinction: tail calls can park on
`receive`, and blocked tasks keep an explicit backend continuation stack so a
woken callee can still deliver into the caller's resume entry later. For the
compiler2 backend executable/entry seam, it drives transitions from that
explicit resume state in a loop instead of re-entering through nested helper
calls.

Selective receive reuses the same delivered-resume model. A parked outcome
closure publishes whether the resumed body reaches the post-`receive` join
through its `outer_cont` or through an explicit continuation handoff, and
native codegen consumes that contract directly when it builds the parked clause
templates. That choice is derived from the reachable receive-outcome entry
graph, not from the first tail in the clause body, so branches and local
resumes cannot silently reclassify the join seam.

## The artifact boundary is product-keyed

`MaterializedExecutable(E)` is a World fact, the first one the backend reads.
Its producer gates on settled `ExecutableFacts(E)`, `RuntimeDemand(E)`, and
the transport layouts required by that local body. `DeriveExecutableFacts`
obtains the settled return for the activation. Materialization reads that
return from `ExecutableFacts(E)`, so it needs no separate gate on `ReturnType`.

It clones and prunes one body, freezes that executable's live callsites to
selected call edges, and records symbolic callee edges for later product pulls.
It cannot ask a new type question or discover a callee except through the
settled callsite summaries for the activation it is materializing.

Typed dispatch plans are immutable retained inputs, not per-product payload
copies. A body, materialized call edge, backend executable, and callable
construction wrapper carry `Rc<PatternDispatchPlan<Ty>>`; the one allocation
the producer made survives every artifact projection that needs it. The native
receive boundary is the one intentional conversion: it maps the typed plan once
to runtime predicates and retains that runtime plan in the cross-thread receive
term.

- A missing local prerequisite parks the producer on the exact fact.
- If a settled callsite is genuinely unresolvable, it is a fatal
  `incomplete-semantic-plan` diagnostic.

So semantic facts settle locally, then products consume those facts by key.
Growth across that line is represented by another named product/fact wait, not
by a root pass.

### Local and provider call targets

`FunctionId` names a callable; it does not promise that this compiler owns a
body for it. Semantic summaries therefore distinguish local functions from
`SelectedCallee::ProviderBoundary`. Artifact and backend call edges preserve
the same distinction in `CallTarget<T>`: local targets point into the demanded
executable frontier, while provider targets retain their `FunctionId` until
native lowering projects the corresponding `Mfa`.

A provider boundary contributes a resolved call summary and import edge without
waiting for local definition, activation, dispatch, or recursion facts. Runtime
demand crosses it through the settled boundary input surface because there is
no local body to inspect. Final raw IR represents the choice directly with
`DirectCallTarget::Local(FnId)` or `DirectCallTarget::ProviderBoundary(Mfa)`;
import-edge metadata is derived from those term targets rather than from a
parallel side table or synthetic stub body.

Backend-required transport positions wait for the settled transport fact that
holds them: `TransportInputs(E)` for an input, `TransportReturn(E)` for the
return, `TransportBody(E)` for every other position. Backend and ABI products consume layouts, so their
waits test the exact owner's fact.
The input inventory comes from `RuntimeDemand::is_ignore()`: an input with
neither physical nor callable demand has no ABI position. An ignored transport
recipe produces its zero-lane contract without reading its origins.
Lexical captures are a different obligation. A first-class closure demands each
lexical capture's complete value, including fields unused by its executable
body and the complete environments of captured callables. The local callable
flow names those `Value` positions in the source function's fixed capture
order. Direct-only calls may still project the smaller ABI they consume.
Product entries retain exact product generations and fact-use states. Producers
record dependencies at the read site; waits name those reads without restamping
or rereading the world. Scheduler movements are reconciled to their final exact
states before the next pull.

Input-source ownership is exact and root-local. `DeriveRuntimeDemand(E)`
contributes each call argument or callable capture to its destination
`IncomingInputSlot(slot)` fact through the ordinary contribution ledger.
The executable identity includes the root. Each target formula also claims
its own empty input slots, so an input with no sources has a settled answer.
The scheduler owns the publisher frontier: waiting preserves unrefuted
contributions; concluding replacement withdraws only that publisher's obsolete
edges. Callable construction reads the exact settled slot fact directly,
alongside its position's layout fact, and consumes the fact's typed-sorted
source allocation. Equal publication preserves allocation and revision;
unrelated edges cannot invalidate the slot. There is no relation product or
root-wide relation inventory.

`ReturnReceivers(E)` is the same record for returns: who gets what `E` returns,
as the result value of a call or through a callable that can enter `E`. The
same run publishes both, and every executable claims its own empty entry.
`UnseenCaller(owner, value)` follows both records to say who enters the callable
`owner` builds at `value`: code outside the program, or only the calls in it (see
[semantic fixpoint](semantic-fixpoint.md#who-enters-a-function-that-travels-as-a-value)).

Each executable owns three transport facts, all scoped to its root. Its
interface is the positions another executable reads, and it is two facts:
`TransportInputs(E)` holds the layouts at `ExecutableInput` and
`TransportReturn(E)` the layout at `ExecutableReturn`. They are separate
because they stand on different things. An input is stated outright from its
type and demand, and a callable input from the capture inputs of its targets;
no input stands on a return. A return stands on the returns of the calls it
passes on. So a return that waits on a recursion never holds up an input: a
function that returns through a closure it hands to another function has that
function read the closure's capture inputs while the closure's return still
waits (fixture `02407`). The body, `TransportBody(E)`, holds every other
position `E` owns, its member set derived from `E`'s facts (call edges, entry
captures, resumes, local backend positions and every value its pruned body
retains). A job computes the positions its fact publishes inline, with the body
positions they stand on, each from the owner's `ExecutableFacts`, settled
`RuntimeDemand`, and the positions the normalized origin names, memoized for
the run; an input or return another fact publishes -- another executable's, or
the job's own executable's -- is one read of that fact, and a read of a fact
that has not settled waits for it. The job's gates name exactly the published
layouts its positions read (`layout_gates`): a body waits for its own inputs or
return only where a body position stands on one, and an executable with no
inputs has no `TransportInputs(E)`, because nothing reads it. A fact reports `changed` only when its
layouts differ. `ExecutableFacts` distinguishes direct call returns from
public callable returns before transport: direct returns refine from the
selected target position, while public returns project every nonempty result to
`ValueRef`. Recursion is cut out of the recipe before it is evaluated, from
settled facts alone: an edge naming the return of a direct callee that reaches
the position's owner (the callee's `ExecutableReach(callee, Direct)` fact, which
skips call sites whose return arrives through a closure call) and whose function
orders at or below the owner's by typed origin (`return_edge_is_cut`) is
replaced by a cut, so what remains strictly climbs and is acyclic. A callable
input reads the capture inputs of the targets its demand names
(`direct_callable_descr`), so input facts wait on one another along capture
inputs, and the job's gates name them (`demanded_capture_positions`). Several
activations of one closure combine what they ask of each capture part by part;
a capture that one asks for as a word and another as its parts travels as the
word, and the call into the second opens it (`combine_capture_requirements`;
fixtures `02400`, `02402`). A closure
standing among its own capture surface is cut at that one
position (`&capture == position`), and a longer chain cannot close a cycle
because a closure's captures exist before the closure does. Lambdas that
capture one another's calls settle (fixture `01299`). A GROUNDED CLOSURE-CALL edge
reaches its callee through a value, so a closure built outside a recursion
and threaded back through it leaves caller and lambda statically unrelated
while their returns still cycle. That edge is cut exactly when its target
reaches the owner in the `ExecutableReach(callee, All)` fact, which follows every
settled `ExecutableFacts` call target; when it does not, the edge adds no
reachability the graph did not already have, and keeping it is what preserves
one authority for an
exact-carrier closure call. A cut contributes no evidence about the position's form, and a
form the readable arms agree on is believed only while it still carries the
position's whole analyzed type; otherwise the position falls back to the
CONTRACT -- the form its type and demand describe, reading a whole-value demand
on an exact tuple type as the per-field demand it stands for, so both ends of a
cut invent the same one. An executable return whose recipe named an in-component
return at all -- cut or kept -- publishes that contract outright, whatever its
own arms saw: the cut runs one way round a recursion cycle, so its members do
not all read each other, and only a form each derives from its own type and
demand is the same on every view of one calling convention. That is what makes a
recursive call a TAIL call, since `CallReturnFlow` asks the callee return, the
caller return and the caller's `ReturnPayload` to name one physical layout (see
below); deriving them apart cost about a quarter of the runtime of a
30,000-element `Enum.split_while`. Evaluation therefore reads no scheduler state and no
product group, and the published layouts do not move under a re-ordered pull.
Evaluating a recipe reports every unready child it can name in that round: a
tuple or alternatives recipe collects all of its unready children into one
wait set, and a direct callable collects all of its unready captures, so a fact
job runs once to discover its waits and once to resume. The reach facts the cut
asks for are waited on together, before any return is read, so one
return job takes up to three runs. A tuple stops at its first cut, so a
field beyond a cut is never read, while an unready field before it is waited on
first. A closure-call return reads its callee's layout before it can name the
target's recipe, so that callee stays a separate, earlier wait.
`CallableConstruction(position)` uses the same position-owned
layout and carries direct callable and boundary facts independently of wrapper
authority. A direct-only local producer owns `construction: None`; a first-class
producer owns `Some` with at least one exact executable member. A direct-only
callable has no word: a backend asked to turn one into a value, alone or inside
a tuple, refuses by name on every path, captures or not. There is no root
solve, component inventory, or absence-provenance side channel.
The ABI uses the same local-producer selector as callable construction. These
local flow owners retain lexical metadata independently of their physical
layout. The ABI requests a generic owner only when the settled structural layout
contains a callable node: a scalar or callable-free tuple cannot publish
callable or boundary facts. The position's layout fact remains the ABI's exact
dependency; equal layouts do not combine owners or dependencies.

Unlike the transport facts, callable construction still settles a recursive product
GROUP: a callable threaded through a mutual recursion reaches its own owner, and
the group is how the cycle closes. What the group shares is EVIDENCE -- the
members' own facts plus the facts of every product they read from outside the
group. It does not share an answer. Each member projects that evidence through
its OWN layout, analyzed type and runtime demand, derived from its own position
by `generic_owner_ty_and_demand`, so the group's facts stay per-position: a
boundary publication names the one position that publishes it, and no member
speaks for a group-mate. Which member's job happens to close the cycle therefore
cannot change what any member says.

Closure-call materialization asks ONE question of the callee's positioned
layout: can this caller supply every capture input the target declares?
`callee_supplies_target_captures` answers it, and `closure_call_form` folds that
answer, the callee's carrier and the callsite summary into the single
three-valued `ClosureCallEdge` the artifact edge records: `Direct` with the
target and the number of captures the caller hands it, `Seam`, or `Dead`. Every
consumer reads the recorded form — native emits the captures it promised, and
the interpreter calls the recorded target the same way instead of re-deriving a
route from the runtime value. The closure-call return claim is the one place
that asks `callee_supplies_target_captures` for itself, because it runs first:
the claim settles the callee return layout the form is later minted from.

The caller supplies captures out of the lanes it holds, so a value travelling as
one public word supplies none: only the seam opens it, and target cardinality
cannot turn a transported value back into a private call. `layout_is_one_public_word`
names that form — a `ValueRef` carrier, or a bare structural lane whose ABI form
is `ValueRef`, which is what a callable with no raw representation comes to. A
DECOMPOSED callable is never that word however wide it is: a direct callable
whose single capture happens to be boxed still hands the caller that capture.
The rustdoc on `callee_supplies_target_captures` owns how the answer is derived
from the callee's descriptor. A callee that is neither — no word to call
through and no captures to supply — is `Dead` when the callsite names nothing
either, and otherwise cannot come from a program: the callsite summary and the
transport layout describe one value, so that state is a contradiction between
two authorities and stops the compiler as an internal error inside the
calculator. Callable-construction ownership remains the authority for
wrapper construction and packaging, not for rediscovering how the call is made.
Public delivery names the caller-owned `ReturnPayload` as its source and adapts
it into the separate delivered-resume destination.

Only two positions carry the caller's own return type:
the executable's `ExecutableReturn` and the `ReturnPayload` of a call in tail
position (`transport::position_aliases_caller_return` is the one authority;
`position_ty`, `asks_the_cut` and `position_fact_settled` all ask it). The
`ReturnPayload` of a delivered call and a `ResumePayload` carry the type of the
one value delivered, so an executable that never returns still lays them out
from that value. `diverges` is a fact of the executable's own return alone:
`BackendReturnLayout { layout, diverges }` is `AbiReadyExecutable::return_layout`
(and a construction member's `target_return`), while
`AbiReadyExecutable::return_endpoints` hold plain `BackendValueLayout`s for the
payload and resume positions, which exist only because a callee returned.
Whether a call in return position is a tail call is decided once, where the
call edge is minted (`call_return_flow` in `jobs/artifact.rs`): the flow is
`Tail` when the call is not public and `same_physical_layout`
(`compiler2/artifact.rs`) holds between the callee's return and the caller's
return, and between the callee's return and the call's `ReturnPayload`;
otherwise it is `Continue`, whose continuation decodes the callee's lanes and
re-encodes them in the caller's layout. Two layouts are the same physical layout
when they have the same carrier kind, the same tree of tuples and unions (field
counts, variant tags and arities, in order) and the same `AbiValueRepr` in every
lane. A lane's type is not compared, so a callee whose return type is narrower
than its caller's, and travels in the same lanes, returns without a
continuation (fixture 02327 pins that its allocations equal those of a callee
whose return type is the caller's). Callable shapes agree only when they are the same shape. Native
codegen reads only the reprs of the callee's and the caller's returns when it
emits a tail call. `resolve_return_flow` does not decide again: for a `Tail` it
refuses unless the reprs, the carrier kind and `ReturnEndpoints::diverges` agree,
and for any flow it asks whether a source position is a diverging executable
return (`ReturnEndpoints::diverges`). A refusal is a `ReturnFlowRefusal` naming
the check, the position and the flow; `lower_backend_tail` reports it
through `incomplete_backend_program` as a diagnostic, and `lower_backend_entry`
propagates the error.

That decision is carried by the emitted call form itself. A
`BackendTail::ClosureCall` carries the `ClosureCallEdge` its artifact edge was
minted with, and that one value is what every consumer reads. Native lowers
`Direct` to a `Call`/`TailCall` direct edge to the named executable, and `Seam`
or `Dead` to a `CallClosure`/`TailCallClosure` term, which is indirect by
construction and always dispatches through the callee value's published callable
boundary. The backend interpreter reads the same field the same way: `Direct` is
called with the captures decoded out of the callee value's own callable lanes,
and the other two materialize the word and go through the construction wrapper.
It does not ask whether the function it finds at runtime happens to have a
wrapper. Neither door re-derives where the target's captures end either:
`capture_count` is the count `World::activation_capture_count` gave when the
form was minted, and it is also where the surface arguments begin. The
boxed-apply contract reads the same form — only a `Seam` call records a
requirement, because a direct edge never meets the seam and a dead one never
happens. There is no per-FnId closure-target surface registry and no
consumer-side re-derivation of a direct target from an indirect call, on any
door.

World movements arrive from the scheduler as borrowed `FactMovement` values,
one exact final `FactState` per moved key. Product generations and reader edges
invalidate only products that consumed a changed fact or product. A
Compiler2-owned reverse index routes each movement to exactly the retained
roots whose memos read it, including dormant and nested-active roots; first/last
reader transitions update that index without a dependency census. Equal
reproduction preserves generations, and unrelated products remain valid.

Closure construction likewise separates identity from representation. A backend
wrapper carries `FunctionId::denotation()` from its source callable; the native
boundary, static singleton, and interpreter materialization retain that same
typed word. Neither a transport position nor a specialized code entry mints a
new denotation. The closure's own kind bytes describe capture storage without a
schema registration. Internal scheduler continuations use a distinct typed
sentinel, never a user function identity.

Runtime demand is what makes that line precise for *representation*. A semantic
fact — an activation, a callsite summary, an exact callable surface — is
evidence about what the program *means*; it is never an obligation to
materialize a runtime value. Representation is derived from
`RuntimeDemand(E)`: a value earns an ABI lane, a tuple earns field lanes, and a
callable earns a first-class boundary *only* when a settled demand fact asks
for one. One shared boundary-transport model governs every runtime-carried
value — inputs, executable returns, delivered resumes, and closure captures all
draw their shape from the same demand-derived recursive layout family, so a
return can never collapse to a narrower vocabulary than an input.

A callable travels direct only where every reader knows it is a callable. A
position whose type also admits something else (a closure or an integer, say)
has a reader that must tell the two apart, and only a boxed callable carries
the tag it reads. So a callable demand at such a position is escaped, field by
field through a tuple (`read_against_type`). "Admits something else" is
`Types::admits_non_callable`: the type has a part known not to be a callable.
A type variable is not known to be anything, so a variable does not make a
position mixed, and a value with no recorded type is left alone. The rule reads the type of
the position the demand is recorded at, and it is applied in two places,
because two kinds of position exist. A value's demand is read against the
value's own type as the backward walk records it (`note_live_demand`), which
also carries the escape back to the callable's construction. An executable
input's demand is read against the activation's joined input types
(`read_input_demands_against`, with `World::activation_input_types`): the types
its callers pass, not the key's columns, which hold no type at a slot its
call cycle supplies (`KeySlot::Supplied`; `activation_input_types` is `None`
there until rows exist).
An extern reads its key's columns, which its wire signature fixes. A clause
narrows its parameter value, so the input is the only place the input's whole
type is seen. Every value type, every executable key column and `any` has a
runtime-demand type projection made with the executable's facts; the demand job
makes the projection of any joined input type that still lacks one
(`project_missing_runtime_demand_types`), because the joined inputs can move
without the facts being derived again. A projection is a function of its type
alone, so the memo never goes stale.

A dispatch is the other reader that holds a callable without calling it. When
a pattern or guard reads a callable input at run time -- a guard residual that
hands `f` to an extern -- the input's dispatch projection asks for the callable
first-class (`CallableDemand::escaped()`), naming no surface, because the
dispatch never calls it. A question the input's type already answers reads
nothing, so it asks nothing: `is_function(f, 2)` is the `Arity(2)` question, which
an arrow of two arguments answers, so it never reads `f`.

Demand narrows a value only where the narrowing reaches whatever produces it,
and the **boxed apply seam** is where that rule has to be applied from both
sides at once. A callable whose members are reached first-class mints a
construction wrapper. The wrapper's public return form is derived from those
members' own return layouts, so the members are the single authority for what
crosses the seam — and no callsite past the seam can narrow them, because it
names none of them (a mailbox callable names no target at all). Two rules
follow, and they are two halves of one convention:

- The construction owner contributes
  `runtime_demand_for_executable_need(member.need)` to every first-class
  member through the ordinary return-demand map. That exact contract joins
  with any observed return demand, including a non-bottom partial tuple
  demand, and retracts with its owning construction. This is the one place
  the seam's existence is a local fact, and it stops a grounded sibling
  callsite from erasing data the wrapper still hands back.
- A call through the seam reads back one stored word and kind, whatever the
  caller does with the result, and passes each argument the same way. The
  call's return position carries the recipe `ClosureCallReturn`, and when the
  caller cannot supply the target's captures that recipe resolves to the public
  callable return (`public_callable_return_layout`): the result's own layout
  when it has one, and one whole value when the result is discarded, with its
  carrier lane typed `any`, so the lane is `Stored` for every callee. Whether a call goes
  through the seam is a property of the callee VALUE as transport sees it, not
  of the callsite and not of this body's demand: a callsite that names an
  exact target is still a boxed call when the same lambda is handed out of the
  function two lines later, a closure taken out of a tuple another function
  returned arrives already boxed, and `closure_call_form` mints a `Direct`
  edge only while the caller can still supply that target's captures. Runtime
  demand is not consulted for this: a discarded result keeps its `ignore`
  demand, and the room for the word is made where the call form is decided.

  What the demand pass does decide is whether the call names one owned
  target (`CallSiteSummary::single_owned_target`, the predicate transport
  reads too). A closure call that does not -- a callee value of two types
  splits into two member targets -- is opaque, and it asks for the callee's
  first-class demand like every other consumer of an opaque callable, so the
  construction wrapper and the capture layout the seam needs exist.

A callee the caller can supply needs no rule at all: its result
aliases the named target executable's own return fact, so caller and callee
read one shape by construction. So a callable **no** seam ever boxes builds no
wrapper, and a discarded call through it really does reach zero lanes on both
sides. `Enum.each/2` shows all three at once — its step calls the mapper for
the effect and returns the accumulator — compiling to zero delivered lanes for
a lambda named where it is used, and one boxed lane for the same lambda once a
mailbox round trip has erased the name (`static_closure_each`, `a_mixed`).

Getting either half alone is never a diagnostic on its own. Where the lane
COUNTS differ the program dies at the first call — the wrapper writes its
returned value into the register the continuation reads as its own closure
pointer, and it aborts in `fz_closure_get_capture_atom`. Where the counts agree
and the LANES do not, nothing dies: the caller reads the seam's stored word as a
raw integer and prints an address. So each backend body records its boxed-call
argument arities and the exact reprs its destination expects, a tail call
through the seam recording its own return reprs because that is what its caller
will read back. `BoxedContracts` indexes those requirements and the reprs
wrapper publications hand back (`BackendCallableReturn::return_reprs`) by arity,
retaining an exact mismatch witness when they disagree. Root packaging checks
that witness without scanning every body and wrapper.

The exact callable surfaces demand reads originate in
`CallSiteSummary.targets[*].surface_inputs`: that is the authority for which
callable shape a call actually uses, and it is small and executable-origin-aware
by construction — it names the surfaces a body proves, not every surface a type
permits. One World-owned memo maps each immutable interned `Ty` to its canonical
runtime-demand projection; executable construction fills it and every formula
borrows the same `Rc` value. `ExecutableFacts(E)` retains only the `any` identity
and callable surfaces its body proved, not a second projection cache.
For a multi-target receiver, demand joins every target's supplied receiver
surface as a set. Target order is not an authority, a target with no surface
does not widen a concrete sibling to `any`, and `any` is used only when no
target supplies a receiver surface.
First-class local resolution is a pure projection of the formula's settled
executable facts and already-keyed callable surface. Recursive
transport (nested captures, tuple fields, direct-callable producers) is not
stored on the callsite witness; it is derived downstream from settled demand
into the transport facts and the related callable/boundary products.
Actual call-argument values also inherit the selected callee input demand during
transport projection, so recursive calls do not omit a local argument value just
because the caller's own `call_arg_demands` are temporarily bottom.
That inheritance uses the lowered call form, not arity alone: direct calls bind
explicit arg 0 to callee semantic input 0, while closure calls bind explicit
args after the callee capture prefix. `DeriveRuntimeDemand(E)` records Current
reads of exact target input sub-facts, so a changed callee input vector wakes
only formulas that read it; return/value-only movement does not wake them.

A callable demand yields the exact direct-callable layout at every depth: a
tuple field holding a lambda that is called publishes the lambda's identity and
capture lanes exactly as a whole position does, because both ask the same
function for it. That reaches the field because the demand does: a
`ShapeDemand::TupleFields` vector is a PREFIX, so two consumers of one tuple —
one reading field 0, one reading field 1 — join by padding the shorter with
`ignore` and joining field by field, rather than coarsening to `Whole` and
taking the field's callable axis down with it. Read as a prefix, the vector can
also be longer than a given layout's arity, where a value spans tuple arities
and one clause reads further than another. `ShapeDemand::field_prefix` is the
one place a demand vector is fitted to a layout's arity: it pads what the
vector does not name with `ignore` and drops the surplus, which describes a
tuple this layout is not and names no lane in it. Every reader that fits a
demand vector to an arity goes through it — layout derivation, native's
ignored-lane marking, how a tuple construction divides its demand among its
items, what a destination-passing return delivers — so they cannot disagree.
The owner-fact walks in `project_generic_owner_node` and
`record_generic_owner_facts` are not fitting: they visit the fields a demand
actually named, and padding to arity there would mint empty callable drafts
for fields nobody reads. A trailing `ignore` says what saying nothing says, so
the normal form trims them and one demand is one value for equality, hashing
and keying.

A tuple travels field by field only while that fits `TUPLE_LANE_BUDGET` lanes
(eight, in `semantic.rs`); a wider one travels as one reference to the built
tuple. The bound sits in two places that agree by reading the same constant.
`ShapeDemand::normalize` turns a field reading that asks for more lanes than
the budget into `Whole`, so a producer is never told it may leave a field of a
tuple that travels whole unbuilt. `decomposed_field_tys` in `jobs/transport.rs`
answers for a `Whole` demand on an exact tuple type: the tuple's field types
when its lanes, nested tuples included, fit the budget, and nothing when they
do not, in which case the layout is one value lane. A tuple read by a few
fields keeps those fields however wide it is, and a callable demand keeps its
decomposition. The budget is one constant for every target, so a layout does
not depend on the machine the compiler runs on; an executable asks for a
tuple input as `ExecutableNeed::TupleFields` only inside the budget.

## An executable can build into an open field

`ExecutableNeed` has a third answer next to `Value` and `TupleFields`:
`Into(FieldRecipe)`. A callsite asks for it when the call's result is used only
as one field of a constructor that is then returned, and when every callee is a
body of this compiler (not an extern or a provider boundary) and the field can
be named by a destination (`FieldRecipe::fits`). `FieldRecipe` is `ListTail`,
`TupleField { arity, index }` or `StructField { module, ordinal }`; a map value
is never asked for, and a closure call is never asked. The walk is
`callsite_needs.rs`; a resume entry with more than one delivery in its `WaysIn`
is not the continuation of one call and is never an `Into` site.

An executable that is asked to return `Into` takes the destination as one more
input after its activation's inputs. `ExecutableKey::input_len` counts it
(`extra_inputs`), and every place that sizes an executable's inputs asks it. The
destination is a declared parameter of type `destination`, one word of kind
`DESTINATION`; it is never a subject of the dispatch plan and is appended to the
call's arguments after dispatch. A call's surface inputs name what the call
sends and stay the same whatever its need; the inputs it hands a target under
its need are `CallTargetSummary::call_inputs`, the surface and then the need's
destination. Runtime demand reads each argument's type from there.

`into_body.rs` derives the body from the activation's own: each return of `v`
becomes a `Fill` of the destination with `v`, a call returned under another need
is filled where its result arrives, and a returned constructor whose field is a
call becomes an `Open` of the constructor with that field open, a `Fill` of this
executable's destination with it, and the call made under `Into` with the new
hole. The caller of an `Into` executable builds the outer constructor with the
field open, calls the `Into` variant, and returns the constructor: one
continuation per outer call, however deep the recursion goes. An open
constructor travels as one reference to itself (`TransportRecipe::WholeValue`),
because its open field cannot be read out into lanes.

For a call such as `[h | Walk.walk(t)]`, the compiler checks each resolved
target. A target can fill the open tail when it is the caller itself, when its
static calls lead back to the caller, or when its own body repeats directly
into the same field shape. A call that never returns fills no field.
A tail call inside an `Into` body passes the destination on.

A protocol callback is a leaf in the static graph. Its implementation can
still call back through the protocol. So absence from `StaticReach` cannot
prove that waiting on the target's executable is safe. The field decision
uses the target's settled activation (including its callsite summaries) and
lowered body to see whether it repeats. Neither executable needs the other's
`ExecutableFacts` to make that decision.

A destination travels in `ArgRepr::Destination` and is held in a body frame
as `FrameLane::Destination`, so the collector rebases it wherever it is saved.

`Fill` has the semantics of `Heap::fill_destination`. The interpreter runs that
method. Native code fills a struct or tuple field with the struct store (sharing
a heap value first) and a list tail with a link store.

A tuple travels field by field when its type's values are all tuples of one
arity (`Types::exact_tuple_arity`), or when its type is a lane union
(`Types::lane_union`): every value is a tuple whose field 0 is a literal atom or
a bare atom, no two members share that atom, the members come in at least two
shapes (a bare atom is a shape of its own), and the lanes fit
`TUPLE_LANE_BUDGET`. `{:ok, v, rest} | {:error, reason} | nil` is one. A pid or
a reference is a runtime kind of its own with no lane, so a type that holds one
beside its tuples is neither form and travels as one value: both answers read
the opaque kinds from the one place the runtime predicate does
(`runtime_type_predicate_opaques`; fixture `02409`). A lane
union travels in a `ShapeDescr::Union`: a member table (tag and arity) and a
tuple-shaped field list. Field 0 holds the tag, the atom itself for a bare
atom; field `i` holds the `i`th field of whichever member the tag names. A
lane's type is the join over the members that have that field only. A member
without the field stores a filler chosen by each physical lane's kind (the nil
word, `0`, `0.0`, the `nil` atom; a cursor's source and position are filled the
same way). The interpreter's lanes are untyped words, so it stores `nil` in
every physical lane of the field's layout (`fill_absent_field`), a field laid
out as a nested tuple included. Every reader -- native encode, re-lay and materialize, native
dispatch, the interpreter's materialize, encode and dispatch -- tests the tag
before it reads any field past it. Since the filler is not in the lane's type,
an integer field stays a raw integer and a binary rest that is matched stays a
cursor. `ShapeDescr::lane_fields` answers the field list of a `Tuple` and of a
`Union` alike; `tuple_arity` answers `None` for a union, so no reader takes the
field count for the arity.

A union travels in lanes only where its demand reads it field by field
(`lane_union_field_tys`): a union asked for whole is one reference, and so is
the union at a boundary, which crosses as the one value it is. A held union
that escapes into a list, a map or a message is built where it escapes, from
the member its tag names (`materialize_union_lanes`). The other way, a value
held whole that is handed to a union's lanes (`encode_union_lanes`) is one
member where its own type says which, a tuple of one arity or nothing but
atoms; any other whole value is asked at run time, member by member, whatever
its type, so a callable wrapper's argument typed `any` is asked too. That type
is the one the caller holds the value at. A consumer's clause
dispatch on such a value compares lane 0 against the clause's atom, so
`{:ok, v, r}` has `v` and `r` in registers already. The entry dispatch demand
is read against the settled input types (`RuntimeDemandFormulaInput::joined_inputs`),
not the activation key, so a consumer fed by a cycle lays out what its callers
deliver.

A clause that hands a lane union back unchanged, such as `item(other, _), do:
other`, uses it whole, and another clause reads its fields. The two uses of an
input, in the clause join of `derive_executable_runtime_demand` and in an
inline dispatch (`inline_dispatch_input_demands`), are joined by
`RuntimeDemandFacts::join_input_demand`: for a lane union
(`Lanes::Union` in the type projection) a whole use beside a field reading asks
for every lane whole (`RuntimeDemand::join_assign_in_lanes`), so the union
stays in lanes and a field read as a cursor stays a cursor. For every other
type the join is the plain one, and a whole use beside a field reading is
`Whole`.

A union that holds itself (`Types::is_recursive_member`), such as the tree
`t = {:num, integer} | {:add, t, t}`, is no lane union. Its lanes would nest a
copy of themselves in every field that holds the union, so a call that walks a
subtree would pass the subtree's fields, its children's fields and their kinds
as loose words. The tree is built before it is walked, so passing the one
reference costs one argument at any depth. A union that only carries a
recursive value in a field, such as `{:ok, t, rest} | :error`, keeps its lanes,
with that field as one reference.

Any other value, such as `{integer, integer} | {integer, integer, integer}`
(field 0 is no atom) or `{integer, integer} | nil`, travels as one reference to the
built value, and a built value has every field. Reading a demand against its
value's type (`read_against_type`) therefore turns a field reading of such a
value into `Whole`, so the producers of the tuples that flow into it, whether
returned by a call or met at a join, build every field. The runtime-demand type
projection's `lanes` and transport's `decomposed_field_tys` both answer from
`exact_tuple_arity` and `lane_union`, so demand and layout agree on which values
travel field by field.

A value read out of a list cell, a map or a struct is one word there already.
When its reader's demand is `Whole`, its layout is that one value lane, whatever
its type, so a tuple a `case` arm takes from a list and stores is the tuple
that was in the list. A reader that asks for fields gets the fields' lanes.

A tuple value can cross several positions whose exact layouts retain different
fields. The producer layout remains the authority for the lanes already in
hand; the consumer layout says which positions it needs. When both layouts are
tuples of the same arity, backend and native encoding split the value with the
producer's field spans, discard destination `Nothing` fields, and recursively
encode each remaining positional pair. They do not materialize the outer tuple
or unify the layouts. A required destination field still fails if its source
field is absent. An explicit outer `ValueRef` carrier is different: it requires
a genuinely whole materializable tuple and produces one value lane.

Tuple fields and the tuple itself have separate, self-contained layouts. A
`ValueRef(LaneId)` carrier records the typed physical lane beside its structural
shape; tuple shapes recursively retain each field's whole layout, and callable
descriptors do the same for captures. A carried field therefore stays one lane
without losing the callable or nested-tuple contract needed to interpret it,
and it does not give the parent tuple a carrier. `Whole` retains every field
layout without boxing; a public, opaque, or first-class boundary attaches the
outer carrier separately.
Encoding and decoding obey the carrier before the structure: a carrier consumes
one typed value lane, while an absent carrier walks the recursive layout. Thus
an unboxed tuple remains decomposed even when one child is boxed, and field
projection interprets that child later without rebuilding the parent. A single
`ValueRef` lane can therefore be a callable's capture, not its outer carrier;
wrapper adapters read the layout, never infer semantic form from ABI width. ABI
physical-layout contracts retain this provenance, so a carrier lane takes the form its type gives
(`AbiValueRepr::for_ty`), as a structural lane does; the public return of a
callable wrapper is typed `any`, so it is `Stored`. A callable boundary keeps
surface argument layouts and its callable descriptor keeps capture layouts.
Construction stores one complete runtime value per lexical capture. Wrappers
project those values to the member's exact layouts through the existing
semantic input mappings. A zero-lane empty tuple remains a concrete value:
decoding consults its tuple shape, rather than treating zero lanes as absence.

Entry dispatch reads a parameter in the form it arrived in. A tuple delivered as
lanes is decided from those lanes on all three doors: the arity is answered from
the transport shape without a runtime test, a field question is a view over a
lane already in hand, and a type test is answered one position at a time through
`RuntimeTypePredicate::tuple_positions`, the same decomposition the boxed matcher
makes. So clause heads that destructure the parameter and clause heads that
annotate it both decide without building anything, and the winning clause is
called with the entry lanes as they came. A runtime value is built only for a
question no decomposition reaches -- a pinned equality, a guard, or a map, list
or bitstring region -- and then at that question rather than on entry.
Both doors hold a value the same three ways -- one runtime word, the lanes of a
transport shape, or explicit absence -- so they hold it in one `BoundValue<W>`
over the door's own word type, named `NativeBoundValue` and
`BackendBoundValue`. `TransportInterners::field_spans` is the one calculator
both use to say which lanes a field occupies: a tuple's fields and a callable's
captures alike, since both are the same sequence of layouts laid end to end.
Whether a callable may answer for a TUPLE is a different question, and
`tuple_arity` is the one place it is asked, so a reader that needs a tuple
guards on the arity and then reads the fields.

A callable surface that publishes a transport boundary names a runtime dispatch
site, so it must be **ground**: type variables are an inference-phase concept and
never reach a boundary. Two predicates on `Types` say what "carries a variable"
means. `has_vars` is syntactic: the type mentions a variable anywhere, including
the argument and result variables of a closure literal's arrow (`closure_lit`
mints them fresh, and they belong to that closure). `has_open_vars` is the
evidence question: a type is open when a variable remains that analysis still has
to solve. It skips the argument and result slots of a closure-literal arrow and
always walks the closure's captures. A closure carried as a value (a list
element, a tuple field, a map value) is therefore not open, and `key_has_open_vars`
lifts the predicate over an input vector; `ground_dispatch_surfaces` reads it.
`is_pure_callable` says every value of a type is a callable, the one position
where a closure's own arrow is what a contract refines. A first-class callable that escapes through a generic
parameter slot (e.g. `Enum.reduce`'s reducer, or the `Enum.with_index` mapper
threading through the recursive `with_index_list/3`) is analyzed against the
polymorphic template that slot is typed at *and* the concrete arrow a real call
instantiates — the template is not a distinct dispatch, so publishing a boundary
per surface would put several boundaries on one boxed value, which has exactly one
entry. `semantic::ground_dispatch_surfaces` keeps the ground shapes the runtime
invokes and drops the templates beside them; a genuinely polymorphic escape, with
no ground surface in the same set, keeps its templates. It adds no surface: every
call of a construction is already in the set, found by the walk in
[semantic-fixpoint.md](semantic-fixpoint.md#who-enters-a-function-that-travels-as-a-value).
It is the authoritative surface-set
operation, applied at the demand→representation seam — `CallableFlowFact`
first-class surfaces at construction and every callable axis at demand
finalization (`ExecutableRuntimeDemand::ground_callable_surfaces`) — so transport
never re-derives or relitigates the choice. The five distinctions this model
keeps separate — omitted lanes, tuple-field transport,
direct-callable transport, first-class materialization, and callable-entry
publication — stay individually observable through the settled `RuntimeDemand`
fact and the per-position transport products pinned in
`transport_contract_test.rs`.

A closure callsite's result is the producer fact
`TransportOrigin::ClosureCallReturn { callsite, callee }` — which callsite, and
which value is called; no judgment is baked in at collection. The claim is
decided at transport-recipe evaluation from the callee VALUE's own carrier —
the same fact `closure_call_form` mints the call form from — so claim and call
share one authority (fz-9i4.4.5). An exact (non-`ValueRef`)
callee carrier with a settled singleton compiler-owned target lowers as a
direct edge, and the result aliases that target's own `ExecutableReturn`:
caller and callee read one fact and agree on the exact return lanes by
construction (three-level currying returns its nested closure as capture
lanes, no boxing). A `ValueRef` callee dispatches through its construction
wrapper, whose return is the public boxed contract
(`BackendCallableReturn::ValueRef`), and the claim stays public with it. Both
the callee-value shape and, when present, the singleton target's return fact
are recorded as position dependencies, so replacement or withdrawal of either
re-settles the claim.

The carrier is also what decides whether a constructed tuple becomes a heap
object. A tuple step whose value layout carries `ValueRef` materializes one
runtime value; any other carrier binds the tuple as its fields' lanes, and the
object is built later only if something genuinely asks for one. Native codegen
and the backend interpreter both read that layout rather than each deciding for
themselves, so the two agree on how many value objects a program allocates — which is
what makes the value rows of `System.alloc_stats` mean the same thing on every path (when memory counting is on; otherwise they read `:disabled`)
(the `continuation` row counts frames only native code builds, so the totals differ by it). A
protocol envelope like `Enumerable.reduce/3`'s `{:cont, acc}`, consumed lane-wise
the moment it arrives, therefore costs nothing on any backend.

A transport `ShapeId` is a faithful, total description of *physical runtime
layout* and nothing else. A boxed first-class callable's VALUE shape is
therefore one `ValueRef` value lane — the boxed pointer — and its width is a
single stable fact read identically by every carrier (function entry, closure
capture, continuation capture). The invocation contract (the observed surfaces)
is a property of the BOUNDARY the value is published through, not of the value's
identity: it lives on `BoundaryId` facts, not on the value shape, so two boxed
callables of the same value-lane repr share one shape regardless of surface and
dispatch by position + type. Fusing the contract into the value identity instead
fragments layout-identical pointers and forces out-of-band lane patching at each
carrier — the defect class behind a first-class callable captured by a non-tail
continuation arriving with zero lanes.

## Product inventory and fact taxonomy

`MaterializedExecutable(E)` is a World-owned executable fact. It is
allowed to carry only local facts already proven by semantics:

- one pruned lowered body
- selected call edges
- return types and per-value types
- effect summaries
- frozen extern marshal classes

Transport planning owns physical layout before packaging:
`TransportPosition -> TransportLayout`, lane facts, callable and boundary
facts, and call-result payload positions. One
`TransportLayout` contains both structural shape and carrier presence; later
stages do not derive either component by rescanning semantic types or lowered
bodies.

One executable's settled layouts are one `TransportLayouts` value: a map keyed
by `TransportPosition` that also iterates in semantic position order. It is
built once, where the layout products are read, and a layout is found by its
position without visiting any other position. The per-kind position lists on
`MaterializedExecutableTransport` are filtered from that order, so they need no
second sort.

`CallableFlowFact` is the semantic authority for one producer construction. It
keeps the producer's function and captures correlated with direct and
first-class surfaces, resolved members, and semantic input mappings. Transport
projects these facts and never recovers them from callable types or callsite
scans.

The next products narrow the contract:

- `ExecutableEffects(E)` joins the local effect already materialized for `E`
  with the exact `ExecutableEffects(callee)` products named by its symbolic
  call edges, and carries the `ParamSet` of the parameters `E` only
  reads (see [any value](any-value.md#a-call-argument-whose-callee-only-reads-it)).
- `AbiExecutable(E)` reads `MaterializedExecutable(E)`,
  `ExecutableEffects(E)`, and the exact transport products for executable
  inputs, returns, entry captures, resumes, local backend values, and callable
  boundaries. Only the entry that owns a capture has an `EntryCapture` product
  for it; every entry holding that value reads the owner's layout, so a body of
  N sequential calls whose results stay live requests 2N+6 entry captures,
  not N^2/2. It retains the published materialized body: local effects
  and the pre-ABI transport view remain on that materialized input, while the
  ABI product owns settled/transitive effects, completed ABI transport,
  layouts, and edges. It does not derive movement from root-wide demand state.
- `BackendExecutable(E)` reads `AbiExecutable(E)` and the exact ABI products
  named by its return endpoints and construction members/captures. It lowers one
  interpreter-ready body with `ExecutableKey` call targets and
  `TransportPosition` construction references. Its ABI handle retains the
  materialized input; metadata is read from those owners rather than copied.
- `RootBackendProduct(root)` applies the memo's exact rooted contribution
  changes to shared executable, wrapper, atom, and schema inventories. Backend
  bodies extract their own atoms once; retained root snapshots share collection
  paths and immutable payloads.
- `NativeProgram(root)` reads that root product and carries direct
  executable bodies, continuations, construction wrappers,
  native body return contracts, and extern-marshal facts instead of rebuilt
  `ModulePlan`, `PlannedProgram`, or `AbiFacts`.

Runtime consumers and macro expansion clone the `Rc<BackendProgram>`, not the
program tree. Equal product reproduction retains the existing allocation and
generation. `NativeProgram` also lives only in the memo and returns an
`Rc<NativeProgram>`; World owns no backend, macro, or native artifact mirror.
World's macro-invocation memo owns only quoted call/output roots and a weak
backend handle, so it cannot extend a retained product's lifetime. Retiring a
macro root removes its invocation entries immediately. Otherwise the memo has
one replaceable entry per submitted quoted invocation and caller scope; backend
changes replace that entry, and blocked retries do not grow it.

An external backend/native request owns one retained root-session activation.
It applies queued edits before reading products. Native requests pull
NativeProgram directly through RootBackendProduct. The
same retained product driver handles exact product waits from source jobs,
including hidden macro roots. Active sessions remain addressable through short
checked borrows that end before scheduler jobs run. Every failure restores the
same session, and failed native lowering installs no cached native answer.

`ProductMemo` owns the settled ABI and backend executable products. Typed iterators project those entries without collecting
or cloning them; `PullSession` has no artifact mirrors or mirror invalidation.
`BackendProgram` owns a private entry key and persistent ordered inventories of
shared members. Semantic key comparison supplies lookup and order; subtree
counts supply ordinal projection at consumer boundaries. Body references remain
typed keys even when membership order changes. Interpreter continuations and
parked receives retain their body allocation, so local execution does not look
it up again. Consumers do not scan a retained memo's historical products to
rediscover the current root closure.

`RootBackendProduct(root)` preserves one `BackendConstructionWrapper` per
positioned owner whose exact product contains a first-class construction. It
does not reconstruct eligibility from the materialized publication-boundary
inventory. Boundary publication follows first-class callable surfaces,
independently of whether any member returns. The wrapper owns all
resolved members, retained captures, semantic input mappings, private member
layouts, member selection, and one public return form: `Diverges`, `Absent`, or
`Stored`. Every nonempty returning member adapts to that one stored word and kind;
mixed empty and nonempty returning members are invalid. The public form is not
copied from one private member or reconstructed from a semantic return type.
The construction owner contributes every member's exact return contract.
`BoxedContracts` requires callers and nondiverging wrappers of the same arity
to agree on delivered lanes. A seam call that delivers or continues demands
its destination's lanes, a tail seam call demands its own body's return lanes,
and a seam call that never returns (`NoReturn`) reads nothing back and demands
nothing. Caller requirements are extracted once per backend
body; exact caller and wrapper changes update only their arity buckets. Equal
contributions leave those buckets alone. Packaging rejects a retained mismatch
witness, preserving the calling-convention check without a whole-root scan.

`MakeFnRef` or `MakeClosure` selects the producer wrapper at construction. The
runtime value retains its typed source denotation and one complete immutable
environment; the code pointer selects execution. Generic calls carry no
parallel construction ID or per-variable boundary table. Exact calls may
bypass the public object and use a member's private ABI.

Each construction retains its source function and ordered capture annotations.
`NativeCallableBoundary` records their runtime predicate (`shape`) separately
from the physical descriptor (`callable`): function, source arity, and ordered
capture layouts. Different annotations can share that descriptor. A runtime
callable test compares a value's code word against the
addresses of the wrappers whose shape it names. `Prim::ClosureCapture` reads
one lexical slot through its runtime kind byte, independently of the wrapper
or specialization that stored it. The same capture value then projects to
the requested ABI; there is no construction-set lookup or duplicated payload.

Packaged call flow is `NoReturn`, `Tail`, `Continue { source }`, or
`Deliver { source, entry }`. Every settled-empty callsite or exact target
publishes `NoReturn` before physical packaging, including public indirect
calls. A local target's executable return must independently agree that it
diverges. `Continue` and `Deliver` carry the resolved source `BackendValueLayout`; a
divergent target carries no delivery layout and creates no continuation. Native
callable wrappers likewise tail-call divergent members while returning members,
including returning zero-lane members, retain their return adapters. The caller
executable or destination entry already owns its layout. Native adapters
consume those contracts directly and never scan endpoints, positions, types, or
`World` to rebuild them. The backend interpreter follows the selected target's
`ControlDestination` only if that target returns.

Things that belong in Compiler2 artifact facts:

- selected call edges
- return delivery
- extern marshal classes
- effect summaries
- callable-boundary obligations
- settled clause-entry dispatch
- stable emission inventory
- native-codegen handoff facts derived from `BackendProgram`

Things that do not belong there:

- semantic registries or planner-local identity
- root-wide ABI inventories
- backend-specific callable wrapper signatures
- formatted telemetry payloads

Interpreter work should consume `BackendProgram`, and native work should
consume `NativeProgram`. Neither consumer derives semantic state while wiring
JIT or AOT entry points.

Backend-facing product work has one hard rule after
`MaterializedExecutable(E)`: it may read only exact prerequisites named by the
requested product.

- `MaterializedExecutable(E)` may consume only settled local semantic facts for
  `E`, `RuntimeDemand(E)`, and the transport facts owning each selected position.
- `ExecutableEffects(E)` may consume only `MaterializedExecutable(E)` and the
  exact `ExecutableEffects(callee)` products its local symbolic call edges name.
- `AbiExecutable(E)` may consume only `MaterializedExecutable(E)`,
  `ExecutableEffects(E)`, exact transport facts, and the world-owned type
  store.
- `BackendExecutable(E)` consumes its own `AbiExecutable(E)`, its embedded
  positioned transport answers, and exact ABI prerequisites for return
  endpoints and construction members/captures.
- `RootBackendProduct(root)` may consume only `RootEntry(root)`/entry key facts
  and exact `BackendExecutable(E)` products reached through their typed call
  edges and positioned callable owners, plus the `StructDefined` facts named
  by their reachable schema obligations.

If backend code needs to ask semantic, reachability, callee-selection, or
type-inference questions after that line, the product contract is incomplete or
the consumer is violating it. The fix is to publish or pull the missing named
fact/product, not to scan semantic state.

Executable-effect freshness is ordinary product dependency tracking. A moved
materialized executable re-evaluates its local formula; a changed effect value
invalidates only recorded readers, while an equal value retains its generation
and leaves them quiet. Re-evaluation replaces the formula's callee reads, so a
removed edge stops later movement of that former callee at the removed reader.
Finishing a pull session does not recompute cached effects.

## Native codegen contract

`NativeProgram(root)` is the last Compiler2-owned artifact before JIT/AOT
consumption. Native codegen is allowed to ask only backend-consumption
questions at that rung:

`fz2 build` links generated object code against the `fz-runtime` static library
built into the compiler binary configuration by `build.rs`. Ordinary builds use
the exact archive recorded from the isolated Cargo `OUT_DIR`; they do not invoke
Cargo or scan dependency archives. `FZ_AOT_RUNTIME_STATICLIB` may name an
absolute, existing prebuilt archive for packaging outside that build tree.

The compiler bakes `fz_runtime::layout_fingerprint::RUNTIME_LAYOUT_FINGERPRINT`
into every AOT program, and the program's C `main` calls `fz_aot_check_layout`
with it before any other runtime call. The fingerprint is a hash over every size
and offset of the runtime that compiled code depends on: the `process_abi.rs`
offsets, `heap::INLINE_ALLOC_LAYOUT` and `AGE_GRANULE_SHIFT`, `region::REGION_CHUNK_SHIFT`, the sizes of
`Process` and `Heap`, and the sizes and field offsets of `ListCons`, `Stored`,
`FzBsField`, `ReceiveSite` and `ReceiveClause`, and then the bit layout of a
struct's header word (`STRUCT_HEADER_LAYOUT`: the schema id and field count
shifts, the count width, and the shared and named bits). A program linked with an archive
whose fingerprint differs prints both fingerprints and the runtime's source
directory, then exits 70. An archive that differs only in function bodies has
the same fingerprint and links as before. A size or offset that codegen starts
to read joins `BAKED_LAYOUT` in that module; a header bit it starts to read
joins `STRUCT_HEADER_LAYOUT`.

The compiler records only the embedded archive's path, not its bytes. Rebuilding
the tree rewrites the archive at that path, so a copy of `fz2` taken from a tree
links the tree's current archive; the layout check refuses it when the layout
has moved since the copy was built.

Building the same program twice gives the same bytes, whatever the output is
called and wherever it is written. On macOS the linker would fold the output's
file name into the image's UUID and use it as the ad-hoc signature's
identifier, so the link passes `-Wl,-final_output,fz-program`, which gives the
linker that fixed name for both, whatever `-o` says. Every built program's
signature identifier is therefore `fz-program`.
`a_program_built_under_two_file_names_is_the_same_bytes` in `tests/fz2_cli.rs`
holds this. Nor does the runtime archive's location reach the bytes: ld64's
debug map would name each archive member that carries debug info (the
runtime's own objects, and the std objects Rust ships with line tables) by the
archive's absolute path, so the link passes `-Wl,-S` to leave the debug map
out. The symbol table stays, so a debugger or backtrace in a built program
names runtime and std frames, without file:line for them.
`byte_identical_runtime_archives_in_different_directories_build_byte_identical_programs`
in `tests/fz2_cli.rs` holds this.

Every table whose iteration order reaches a declared symbol, a defined body or a
data object is ordered by the program: a `Vec`, a `BTreeMap`/`BTreeSet`, or an
`IndexMap`/`IndexSet` filled in program order (the back-edge continuation keys
and their shims, in `native_codegen/driver.rs`). A `HashMap` there is
lookup-only. `three_builds_of_a_program_with_several_back_edge_loops_are_byte_identical`
in `tests/fz2_cli.rs` holds this.

`build.rs` runs that Cargo build from the workspace under the same profile as
the compiler, so `[profile.release.package.fz-runtime] codegen-units = 1` in the
root `Cargo.toml` makes the runtime one codegen unit both in the archive and in
the runtime linked into `fz2` itself (JIT and interpreter). Dev and test builds
keep Cargo's default partition.

Every JIT module, the native backend's (`JitBackend::new`) and the
interpreter's variadic trampolines alike, comes from `jit_builder()`
(`src/compiler2/native_codegen/clif.rs`). It places the module's code and data
inside one reservation of `JIT_ARENA_BYTES` (2 GiB) through cranelift's
`ArenaMemoryProvider`. JIT code addresses its own data with a signed 32-bit
pc-relative distance, so everything inside one such span is in reach. The system
allocator, left to place each function and data object on its own, puts a
large function gigabytes away from its data. The reservation is address space
only; pages are committed as the module writes them. A module's JIT memory is
never freed.

| Native-codegen question | Published answer |
| --- | --- |
| lowered module | `NativeProgram.module` |
| semantic executable / physical entry inventory | `NativeProgram.executable_entries` plus `NativeProgram.entry` and `bodies[*].fn_id` / `origin` |
| body result and effects | `NativeBody.return_ty`, `return_reprs`, and `effects` |
| value type queries | `NativeBody.value_types`, one type per `Var` |
| callable entries | `NativeProgram.callable_boundaries` |
| callable-boundary lookup | `MakeFnRef` / `MakeClosure` `identity_fn` resolved against `NativeProgram.callable_boundaries` |
| extern decls plus wire classes | `NativeProgram.module.externs` plus `NativeBody.extern_marshals` |
| continuation / entry ABI classification | `NativeBody.entry_abi` and `NativeBodyOrigin::Continuation` |
| runtime type-membership questions | explicit `RuntimeTypePredicate` facts |

Questions that are illegal after `NativeProgram(root)`:

- asking reachability, callee-selection, or semantic-closure questions
- re-deriving callable-entry obligations, return lanes, extern marshal classes,
  or runtime predicates from semantic state

Runtime type-membership questions cross the handoff through explicit
`RuntimeTypePredicate` facts: compiler2 keeps rich semantic `Ty` facts for
dispatch/refinement above the seam, then projects them into the
runtime-observable predicate model the runtime can answer below it.

Shared `ExternDecl` carries only ABI-facing metadata after `NativeProgram(root)`.
Semantic extern facts stay in compiler2-owned structures: `LoweredExtern`,
backend program facts, and `NativeBody.extern_marshals`.

The native projection also owns the final semantic-to-physical distinction.
`NativeProgram.executable_entries` preserves every settled `ExecutableKey` but
allows equivalent sibling keys to name one physical `FnId`. Lowering reaches a
fixed point over complete executable/clause/continuation graphs before codegen:
programs with no sibling semantic entries do no sharing work; otherwise each
pass indexes the remaining body inventory once, then compares siblings by
their canonical ownership roles (executable root, clause index, and
completed-IR continuation path). The path is derived from deterministic IR
control-edge order, so helper allocation and inventory order never become
semantic identity. A graph containing an owned continuation that is not
reachable through those edges is ineligible for sharing. This is a structural
integrity check: the sharing pass neither guesses a role nor hides detached
owned bodies. Native helper emission itself is reference-driven. This makes
comparison order and work deterministic without repeatedly scanning every body
for each candidate pair.
It alpha-renames only graph-owned function IDs, diagnostic names, and
same-source callsite allocation identities. External direct targets,
construction identities, ABI and representation facts, effects, captures, and
codegen-relevant value types compare exactly. The sole type normalization is a
`ValueRef` variable proven by an exhaustive IR-use census to occur only as the
callee operand of an indirect closure call. This keeps direct specialization
and construction identity observable while preventing codegen from compiling
identical boxed-call CPS graphs more than once (fz-kdt.163).
The executable-entry map participates in native-program equality: a
recomputation that changes semantic-to-physical routing is content movement
and wakes `NativeProgram(root)` dependents even when the normalized physical
module is otherwise identical.

The same rule applies to native return delivery. `NativeBody.return_reprs` is
the published result contract for a native body. Native lowering consumes the
packaged `BackendReturnFlow`; `NoReturn` emits a tail call without a
continuation, while `Continue` and `Deliver` carry their resolved source layout and
the caller executable or destination entry owns the other side of the adapter.
Codegen does not rediscover ABI at individual tailcall or callable entry sites.

## Front doors consume published artifacts

`Compiler2::compile_root_jit`, `run_root_jit`, and `compile_root_aot` consume
`NativeProgram(root)` through the native product boundary and share the
world-owned type store. `run_root_interp` consumes `BackendProgram(root)`
without requesting `NativeProgram(root)`.

`fz2 run`, `fz2 interp`, and `fz2 build` submit source, request `main/0`, and
invoke those artifact consumers. `fz2 test` submits the same source but requests
one root per discovered `test(:name) do ... end` item and runs each root in its
own subprocess.

## Redefinition retracts by ownership

Redefinition is not a special path; it falls out of owned-output replacement.

```text
redefine main to drop the qsort call
  FunctionDefined(main) changes -> LowerFunction(main) -> LoweredBody(main)
  AnalyzeActivation(main) re-runs, stops contributing Activation(qsort,...)
    qsort had only main as caller -> slot empties -> Activation(qsort) retracts
    AnalyzeActivation(qsort) wakes, no input -> drops its outputs
      Activation(partition), Activation(append) lose their owners -> retract
  the next RootBackendProduct(root) pull asks only for products still reachable
    through the new settled local call edges
```

The blast radius is exactly the dependency chain, propagated by fact ownership.
A function that was defined but never reached is untouched: redefining it changes
its definition fact and wakes no semantic work for that root.

The pruning rides the REBASE. `LoweredBody(main)` is a replacing fact, so its
change is a ground shift: `AnalyzeActivation(main)` re-runs rebased and its
omission of `Activation(qsort,...)` is a withdrawal. A rerun that is not rebased
keeps the claims it could not re-derive — see *Absence is bottom; rebasing is
the narrowing path* in [`fact-engine`](fact-engine.md).
