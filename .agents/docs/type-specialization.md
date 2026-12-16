# Type Specialization

This is how compiler2 settles the types inside one activation, and why the set
of activations stays finite. It is the inference half of the semantic stratum;
[`semantic-fixpoint`](semantic-fixpoint.md) is the orchestration half (how
activations are discovered, keyed, and settled). Read that first — this doc
assumes activations and the keying facts.

## Model

An activation is `(root, function, input)`. Inference settles its return type by
typing the function's **dispatch-reachable clauses** under those inputs:

```text
inputs             = the activation's joined input types
entry reachability = reachable clauses plus whether failure remains reachable
return             = union over reachable clauses of each clause's body type
```

`compiler2/dispatch_reachability.rs` owns that first calculation. Its branch
state contains the input-root `Ty` row and subject-indexed empty/cons list-shape
evidence; the graph node and this full state form the visited key.
Every tested plan-owned `SubjectId`'s type is projected fresh from those roots
through its `SubjectSource` recipe; exact tuple-field, named-struct-field and list-head
constraints lift back through the full projection path before intersecting the
match root or subtracting the miss root. This keeps sibling fields correlated
instead of caching independently widened projected types. A list-head
constraint lifts to the non-empty lists whose first cell is the constraint and
whose other cells and terminator are unconstrained (`cons(constraint, any_list)`).
So a guard on a head narrows the whole list it was bound to -- in
`def f([c | _] = l) when is_integer(c)`, `l` holds an integer head in the clause
body -- and the lists that fail the guard are the difference by that list, which
is exact: the next clause sees the head without the guarded type, cells and
terminator as they were. Predicates and
projections not settled by root types or list-shape evidence retain both branches.

A `StructField` projects the field's atom key from its tagged-record type.
Refinement keeps the source module tag and lifts the field constraint through
any enclosing exact tuple or struct path. Plain maps and other struct families
fail the preceding typed discriminator before field evidence is considered.

The reachable clauses stay in the activation-analysis fact as an
`EntryReachability` value, and the entry's dispatch plan is the plan trimmed to
what the activation's types leave (`TrimmedPlans`). A trimmed entry plan that
is a direct outcome asks nothing: the executable keeps the plan, whose outcome
hands the clause its values, and native and the interpreter enter the clause
without a runtime test (`ExecutableDispatch::asks_anything`). Any other trimmed
plan is the executable's dispatch graph.

List head/tail observations are positional. A `ListSig` keeps the type of the
first cell (`head`) apart from the type of every cell (`elem`), so the head
projection reads `Types::list_head_type`. Head, tail and terminator reads all go
through the one split of the (head, tail) pair, so each is exact after
subtractions. Summarized tails share `elem`. A constructed cell retains its tail type by identity. The calculator may select an already-correlated list alternative
whose projected head is proved inside or outside a region, but an ambiguous
head never narrows the whole list element type. Thus observing one head cannot
silently constrain a later element.

A function entry pattern such as `[:array, saved | rest]` inspects two cells.
The entry dispatch plan records the deepest suffix shape test per input.
When the caller constructs the argument, analysis rebuilds the inspected cells
from the operand types in that caller row. For `[:array, saved | stack]`, the
two pops recover `stack`, including an improper tail when one was supplied.

An explicit extension of a known finite proper-list spine keeps one copy
of the incoming suffix, including when it is a choice of constructed lists.
For example, the tail of `[:saved | suffix]` is still
`[:a, :left] | [:b, :right]` when that was the type of `suffix`.
The type interner records finite spines from their immediate tails. A
one-cell list containing a recursive tree still has length one. A cycle
reachable by following tails permits unbounded length. A finite choice
may include an empty branch. At a cycle seat, where a recursive
call supplies rebuilt arguments, the constructor keeps a single known spine.
It also keeps the whole suffix when adding one cell to a choice whose positive
clauses each describe a finite nonempty spine. Signed exclusions can remove
some of those lists while preserving the finite bound. For example, prefixing
a binary key to either of two positional object frames keeps the saved
accumulator in both. When adding two cells to a signed tail whose positive
clauses still bound its length, the constructor uses those positions directly.
For example, excluding object frames from a finite suffix still lets an object
marker and its saved accumulator occupy two distinct cells in front of that
suffix. Outside a cycle seat, a constructed suffix can also describe
a repeating frame. If prepending the
new cells produces a type already covered by that suffix, the cells retain
their exact tail. For example, pushing another array frame onto a stack of
array frames preserves both the marker and the saved accumulator. A single cell prepended to an empty
suffix still uses the element summary unless a callee inspects it.

When a pattern tests a constructed tail, analysis can apply the test to
the original list: lists satisfying a tail constraint `T` are cells with
any head and a tail of type `T`. Intersecting or subtracting that shape
keeps each key paired with its value through a forwarding call. If a
positionally known tail retains a signed exclusion, closing a recursive
back edge reads the enclosing equation through that tail's head and emptiness
constraints. For example, a tail that excludes an array marker does not regain
that marker from an unrelated array frame in the enclosing equation. Unbounded
list summaries still use the existing projection rules.

There is no separate inference IR and no per-cell solver lattice. `AnalyzeActivation`
walks the clause bodies once, threading a `ValueMap<Ty>` of the values seen so far, and
the cross-activation fixpoint lives entirely in the fact graph: a call reads its
callee's `ReturnType` fact through `World::answer_use` (`prepare_function_call`).
A partner — the caller itself, or a callee already waiting on the caller —
reads it current and re-runs on every widen, the two forming one fixpoint. Any
other callee is read once it concludes; until then the call is `CallReturn::Awaited`,
the caller's own return withholds instead of publishing from an incomplete walk,
and the caller re-runs once, when the wait resolves, not once per intermediate
revision.

A table over the values of one body is a `ValueMap<V>`: a vector indexed by
`ValueId`, in `compiler2/value_map.rs`. Like a `ValueSet`, it is made once at
its body's size (`ValueMap::for_values(value_count)`) and never grows; an id
past the count panics. It holds a slot for every value of the body, so it
belongs to work done once per body. What lives per entry, per visit or per
call (an entry's environment in native lowering, the needs walk's wanted
values, the peers of one call's arguments) is a `BTreeMap<ValueId, _>` holding
only what it binds: a table over the body there would cost the body once for
each, quadratic over a long body. A set of values is a `ValueSet`
(`compiler2/value_set.rs`): one bit per id, sized once from the body's
`value_count` and never grown (marking an id past the count panics). The words
are one `SmallVec<[u64; 2]>`, so a set over a body of up to 128 values lives in
its own 24 bytes and allocates nothing, and a difference is a zip over two word
slices. `LoweredBody::value_count` is set before captures are constructed and
raised where that construction mints a value.
`Lowerer::fresh_value` numbers a body's values from zero, so the ids of one body
are a small range and a slot per id replaces a hash. Iteration follows the id,
not a per-process hash seed. A table that spans several bodies, or whose key
is a composite such as `ProductKey` or `TransportPosition`, stays a hash table.

## Typing a body

`apply_step` types each `LoweredStep` directly against the `Types` algebra
(`world.types_mut()`), writing the result into `values`:

```text
Const          literal_term_ty(literal)          (a scalar, or a tuple/list/map of constants)
Tuple / List   tuple(elems) / list_ty(...)        from the element value types
FunctionRef    fn_ref_lit(target, arity)
Lambda         closure_ty(function, captures)     captures typed from `values`
BinaryOp       binop_ty(op, l, r)                 arithmetic -> int/float, cmp -> bool
UnaryOp        unop_ty(op, x)
DirectCall /   resolve_*_call -> callee activation + its ReturnType via
ClosureCall      answer_use (current if partner, concluded otherwise, else
                 CallReturn::Awaited; closure target read from the callee
                 value's closure-lit type)
MapIndex /     any()                              not value-tracked
NamedFunctionRef
```

Operators are typed inline by `binop_ty`/`unop_ty` — there is no
`Kernel.<op>/2` spec lookup and no declared-spec backstop in inference. An
extern body types its return as `any()`.

Control flow refines the environment instead of producing a new value:

```text
If              clone `values` into each branch, type both, union the results
Dispatch        each reachable outcome types its arm with the inputs the
                plan's questions narrowed (calculate_dispatch_reachability)
```

`=` is a decision like `case`, so `{:ok, handle} = result` narrows `result` to
its `:ok` tuple alternative on the way into its one outcome, and `handle` is
typed from that narrowed input.

`If` clones the value map per branch so a narrowing in one arm does not leak into
the other, then unions the arm results — the same shape `union` gives any branch.
The clause-level dispatch already proved the head shape and read the values it
binds, so a clause's entry parameters are typed by projecting its arguments'
subjects.

### Cross-activation flow

A call does not recurse into the callee's body. `resolve_function_call` computes
the callee activation key (reading `Recursive`/`InputDemand`, see
[`semantic-fixpoint`](semantic-fixpoint.md)), contributes the callee's input
types to its `Activation` fact, and asks `World::answer_use` how to read its
`ReturnType`. The key is built from the argument types the caller observed.
A ground argument is keyed as observed, `any` included, so a callee called with
`any` keeps its dispatch plan's arm of last resort; only an argument still
carrying type variables is instantiated from the callee's `@spec`
(`instantiate_open_inputs`, see [`specs`](specs.md)). A partner reads it current and re-runs and
re-unions on every later widen. Any other callee is read once concluded; until then the call
returns `CallReturn::Awaited`, the value it would have delivered is marked
unknown, and that mark propagates through every value computed from it
(`SemanticValues::any_unknown`) to the activation's own return: an unknown
reaching a reachable path absorbs the whole return, so the run publishes no
`ReturnType`, and the previous claim, if any, stands until a run that
finishes every path comes back. Every moving part is monotone: return
evidence joins upward, equivalent type representatives are quiet, an
`AnalyzeActivation` publisher preserves its prior activation-input evidence
and `Activation` claims within an epoch instead of retracting a callsite
whose targets are temporarily unnamed, and a callsite edge that resolves
nothing this round republishes as `Unresolved` — the lattice bottom, which
never overwrites a resolved answer ([`semantic-fixpoint`](semantic-fixpoint.md)).
The cross-activation loop therefore settles without downstream phases
reconstructing semantic decisions, and without ever publishing a return built
from a subset of its call sites while the rest are still waited for.

## Specialization stays finite

The danger is a recursive function forking a fresh activation for every precise
input shape — an accumulator's `[] ⊔ [x] ⊔ [x,y] ⊔ …` cartesian product — and
any function forking one per literal it is called with. Three mechanisms bound
it, all via the activation **key** (`canonical_activation_key`):

- **Literal erasure.** A position of the key keeps an identity-bearing literal
  (an atom, `true`, `false` and `nil` included, at any depth) iff some use can
  tell it from another literal of its kind; everywhere else the literal widens
  to `atom` and the structure stays exactly as it was. `Types::widen_literals`
  is the one widening, memoised, idempotent and monotone. It applies on BOTH
  key paths, a recursive body's and a non-recursive body's. Two callers that
  differ only in a literal no use reads share one activation and one analysis.
  `Types::activation_key_arrow` is memoised on its whole question (arrow,
  recursion, the three demand masks, callable identity): the same key is asked
  of many evidence rows and callers, and the answer is a pure function of the
  question.
  The evidence rows keep the exact literals, so each row is still analysed on
  its own and the key is only the identity they share.

- **The convergence collapse.** Each UNDEMANDED input slot is keyed by its
  convergence class — the whole list family, including `[] | [t]` joins, folds
  to one class, while disjoint families (`int` vs a tagged tuple) stay
  distinct. So many call shapes map to one key (the "balloon"), and the slot's
  actual type is recovered as the union join of the contributing inputs. Both
  key paths take it (`KeyCollapse::Recursive`, `KeyCollapse::NonRecursive`).
  Only a recursive key bounds what the ascent could grow: there a callable
  collapses to an address variable and a returned position to its class. A
  non-recursive key keeps a callable's shape (its brand is then erased or kept
  by the rule below) and keeps a returned position as the evidence states it.
  An address variable there would only join the evidence of every caller
  sharing the key, so a callable a body captures into a closure it builds would
  be typed by every caller's arguments at once. Three `Stream.map` pipelines,
  one over file lines, would share `Stream.compose/2`'s `funs`, and the
  compiler would reject `fn x -> x + 1 end` for a `binary` argument that the
  program never passes.
- **The input demand.** The collapse is shaped by `InputDemand::forwarded_dispatch`
  (`FactKey::InputDemand`, `jobs::keying::derive_input_demand`). `Whole`
  preserves an input, tuple-field demand preserves only the demanded fields, and
  `ListShape(elem_demand)` preserves demanded element information from the whole
  list-family descriptor while converging empty-vs-cons shape on both key
  paths. That keeps recursive list walkers from splitting the initial cons call
  from the possibly-empty tail, even when the input surface is already a joined
  list family, while still letting body evidence decide which clauses are
  reachable.

### Demand is transitive, and that is what a key must name

An activation's published return may depend only on what its key names. A body's
OWN entry dispatch is not that: `List.reduce_step/3` asks about its accumulator
tag and nothing else, yet it FORWARDS its list to `List.reduce_cont/3`, whose
key IS ground in the element. The element therefore decides which callee
activation the forward reaches, and so decides what comes back. Keyed on the
local mask alone, one `reduce_step/3` activation stood for every `Enum.reduce/3`
user in a program and published the JOIN of their returns (fz-kdt.183,
fz-kdt.122).

So the fact is a least fixpoint over the `DispatchDemand` lattice:

```text
demand(f, i) = local(f, i) ⊔ uses(f, i) ⊔ ⨆ { lift(demand(g, j)) : f forwards i to g@j }
```

`uses` classifies EVERY use an input-derived value has, not only the entry
dispatch. A value read by a comparison or arithmetic operand, or as a literal
map key, is `Class`; read by an `if` condition, a closure call's argument, the module of a call on a module value (`m.f(a)`) or one of that call's arguments, a pinned or prepared dispatch binding, a bitstring
field or a map base, it is `Whole`; the closure a call calls is asked nothing, because which closure it is has its own question (brand erasure, below); read by a body-local `case` it is what that
plan asks; returned, it contributes nothing here, because the returned axis below
asks. A lambda's captures are its leading inputs, so a captured value is asked what the lambda asks of it. A value held inside a construction (`{tag, x}`, `[x | acc]`, a struct) is
asked what the holder is asked, taken inside the position that holds it. A
direct call's argument is asked what the callee asks of that input, and `lift`
carries it back along the path from the slot to the argument (and, for a
construction passed as the argument, down the position the value sits at). An
`Ignore` callee demand stays `Ignore` however deep the path, so structure that
nothing reads still collapses. Lifting deepens a demand, and an edge on a
forwarding cycle that deepens its callee's demand would deepen its own input
again on every pass, so the solve asks `Whole` of that slot instead; every lift
left on a cycle keeps a demand's depth, a depth bounded by the deepest seed, so
the iteration ends. A construction that feeds itself (`acc = [x | acc]`)
is cut the same way while a body's uses are collected: a value reached again by
a different path is asked whole. No literal depth bounds either. The returned
axis rides only the edges that pass a slot on as it is (empty path, empty
descent): a projection or construction hands on a value the caller's return is
not built from.

A body with no lowered fz body asks nothing of its inputs: an extern's result is
typed by its declaration, never by which literal it was handed, so its
forwarded answer is `Ignore` per slot while its entry-plan answer stays empty,
which keeps every brand it is handed.

A second axis rides the same walk. A dispatched position answers "which callee
activation does this reach"; a RETURNED position answers "what does this
activation publish", and an activation publishes ONE return, so two callers
that share a key share one answer. `InputDemand::returned` names the positions
the body's return IS, CONTAINS, or is a PROJECTION of, solved by the same Kleene
iteration over the same cone:

```text
returned(f, i) = ret(f, i) ⊔ ⨆ { returned(g, j) : f forwards i to g@j }
```

`ret` reads the lowered body: every tail that RETURNS rather than delivers, the
constructions its value is assembled from opened, and each leaf traced back
through projection steps to an input position. A call result is opaque and
needs no rule -- the forwarding edge above already carries the callee's whole
demand, this axis included.

The two axes never join into one mask, because they ask for two collapses. On
the dispatch axis `Whole` means a question reads the value itself and the key
keeps it VERBATIM. On the returned axis it means the value is the answer, and
the key keeps its addressed convergence CLASS: list families normalise to
`list(elem)` with the element kept at every depth -- the same bounded collapse
fz-kdt.183 gives a demanded list -- and a pure callable is kept with its brand,
its literals widened (`ClassReach::Returned`). That class is a recursive key's;
a non-recursive key has no ascent to bound and keeps a returned position as the
evidence states it. The return carries that callable
out, so a key that dropped its identity would publish, to every caller, one
return holding every callable that reached it. `Types::convergence_class_at`
carries no depth bound of its own: a list, tuple, map or resource nest at a
returned position recurses on the type that arrives, and what stops a nest from
growing is the clash fold ([the clash rule](#the-clash-rule)), which cuts the
type that repeats itself before it reaches the key. Folding the two axes would
have to raise a returned position to `Whole`, which has no collapse at all.

Positions the call CYCLE supplies are found as a LEAST FIXPOINT, once per
function, and published as `BodyKeying::cycle_supplied`, one bit per whole input
slot, on its `Recursive` fact. The cycle of a function is its `static_reach`
members that reach it back (`cycle_members`, `jobs/keying.rs`); a self-recursive
function is the cycle of one. `derive_recursive` waits for the `LoweredBody` of
every member and reads each direct call among them. A position (function, slot,
path) is supplied when a call hands it a value held nowhere, or held only at
positions that are themselves supplied. A value that is not a tuple built at the
call supplies its position at every depth; a tuple built at the call supplies
its own position and hands each field over in turn, so a field it passes on
unchanged is still carried.

A supplied position ascends within ONE entry into the cycle (`[]`, then
`list(int)`), and those denotations intern apart, so keying each call from the
type it hands over would mint one activation per ascent state and k
accumulators their product (three accumulators each handed to a call would key
`go/4` 8 times, six accumulators 64). One rule prevents that, and it is the
whole of the rule (`call_key`, `jobs/semantic.rs`):

- A call none of whose arguments carries a constructor (`Types::any_carries_constructors`)
  is keyed from its arguments and asks nothing more: only a value built from
  constructors can be a rung of an ascent.
- A slot carrying no tuple, list, resource, or map remains an argument of the key
  when the callee's local dispatch asks about it. For example, one recursive
  call can dispatch on a binary and another on a list while both receive the
  same tuple in a second argument. The binary caller keeps its own return.
- The call keys the remaining slots the callee's cycle supplies from the cycle's
  ENTRY, when the caller runs inside the callee's cycle (the callee reaches the
  caller back). The entry is the activation that entered the cycle, carried on
  every other member's key as the `entry` of its `ActivationKey::seat`. A call back to the entry's
  function keeps the entry's own column at each supplied slot; a call to
  another member records the supplied slots in its seat (`CycleSeat::supplied`)
  and its key holds no type there: the arrow keeps the slot's address variable,
  and `ActivationKey::slot` reads it as `KeySlot::Supplied`. What the slot
  carries is the activation's joined input rows. The type the call hands over is not dropped: the argument joins the activation's
  input evidence as the ascent state, and the clash fold ends the ascent.
- Every other slot keys from its argument.

The receive-side clash fold also reads the cycle's lowered input flow. A
cycle that passes only fixed literals, input values, or their projections
keeps the call's type as input evidence. A finite cursor is also bounded
when its lowering starts at the tuple's last field with an empty list,
prepends one indexed field per decrement, and only returns the
accumulator. Give a tuple with n fields weight n + 1 plus the sum of the
field weights, each cons weight one plus head and tail, and the empty list
weight zero. The cursor then produces a smaller value even when it reads
every field. The proof follows only resolved direct cycle edges and does
not claim unknown or dynamic inputs. Unavailable proof facts leave the
usual fold available and reawaken the reader when published.

A call back to the entry function can instead select a disjoint domain at a
nonsupplied slot of its key. The selected activation carries the original
cycle seat, just as a call to a different member does. A scanner entered in
`:enter_a` can call itself later in `:halt` without sharing that result with
a caller that started in `:halt` or with the cycle started in `:enter_b`.
A widening such as `binary` to `bitstring` still uses the ordinary re-entry
key because both domains admit binaries.

The seat (entry and supplied slots) is part of the identity of a non-entry member (`SemanticOrd` of
`ActivationKey` and `ExecutableSymbol`, `ActivationSymbol`, the transport
resolution filter, and the public trace's activation identity). It keeps two
entries into one cycle apart without any table shared between jobs, so the
result does not depend on job order: `Enum.reduce` with three seeds of three
shapes keys `List.reduce_step/3` three times, one per entry. When the
nonsupplied slots stay fixed, a cycle compiles one activation per member
for each entry. Calls back into the entry share its key, and each other
activation carries the entry.

`World::require_call_key_facts` asks `Recursive(callee)` beside the keying facts
for exactly the calls whose arguments carry a constructor, so a callee whose
recursion verdict nothing asked before is asked by such a call (a `Range`
argument asks for `Enumerable.Range.count/1`'s verdict). Roots and calls with
no constructor argument ask nothing new.

`go/4` settles two activations, the outside caller's `non_empty_list(int)`
literal and the cycle's `list(int)`, and so does the six-accumulator form: they
differ at the list the recursion walks, not at an accumulator. Two outside
callers that seed an accumulator with different element types reach two
activations whose returns stay apart, whether the accumulator is returned
through a call (`01076`) or directly (`01078`).

The fixpoint is what makes that rule sound, and the eager form is not.
"The caller did not hold this value at this same position" misreads a
PERMUTATION: `go(n - 1, b, a)` hands each slot the value held at the other, and
the eager test marks both supplied, so a call would keep its entry's column at
slots that hold what the caller had at the other. Under the fixpoint the
permutation's handoffs never discharge and the set settles empty (`01352`). A
position the cycle only carries is constant along the ascent, and two keys there
are two callers: `loop(n, junk)`'s junk, the slots `go/3` permutes, and the
payload of `walk({:go, acc}, n - 1)`, which the rebuilt tuple hands on unchanged.

A forward is an edge from an input POSITION -- a slot and a path into it -- to
a callee input, through zero or more construction steps. A parameter passed on
as it is, a projection (`f(elem)`) and a construction (`[head | acc]`) are all
edges; a closure call's argument reads the value whole; a lambda capture is an edge to the lambda's own inputs.
The returned axis rides the same edges. A `LoweredTail::DirectCall`'s `dest`
is not an edge.

A protocol callback has no body: it is a name dispatch resolves to an
implementation. Its own question is which implementation to reach, answered
from the receiver's type, so its published demand is on the receiver and
`Ignore` elsewhere, with no forwards. Its returned axis is `Whole` on every
slot but the receiver: the implementation may hand an accumulator back, and
the callback does not consult implementations to say otherwise, so a landing
implementation never revises the answer. A returned callable keeps its
brand, so a reducer handed to `Enumerable.reduce_while/3` keys its caller
once per lambda, though no implementation returns the reducer. The receiver is `Class` when no
implementation's target can tell one literal from another -- the receiver's
literals then pick no implementation -- and `Whole` otherwise; the job reads
`ProtocolImplProviders` and each target's `StructDefined`, so an implementation
that lands later revises the answer. What an implementation asks of its inputs
is asked where it is called: `resolve_protocol_call` picks the implementation
from the receiver's type and keys its activation through
`prepare_function_call` with the implementation's own demand, not the
callback's.

One job (`Job::DeriveInputDemand`) builds the demand from its callees'
answers (`ForwardingWalk` in `jobs/keying.rs`). A callee's concluded
`InputDemand` already is the join over everything that callee forwards to, so
it enters the graph as a leaf and its body is never read. So is a partner's
answer that already exists (`World::answer_use`). A callee that is already
waiting on this job and has no answer yet is one fixpoint with it, so the job
walks the partner's body itself and the Kleene iteration solves the cycle in
one run. Any other callee is waited for, and the
job publishes nothing until every answer it needs has concluded. On a chain
`main -> f -> g -> h`, `f` runs once to learn it needs `g`'s answer and once
more to read it.
`convergence_class_at` then keeps the element wherever demand reached the list's
shape, at every depth; a list demand never reached is freight and collapses to
one addressed class per position exactly as before.

`InputDemand` carries all three. The forwarded demand and the returned axis
shape the key collapse; the LOCAL mask -- the entry plan's own question, none
of `uses` -- is what closure-brand erasure reads
(fz-6gb), because "does a clause of THIS body test this slot" is a different
question from "does anything downstream read it", and a forwarder that only
transports a callable must still key one activation for two same-shape lambdas.
A slot the returned axis keeps is the one exception: its brands survive on both
key paths (`reads_closure_identity`), because the forwarder hands that callable
back and each caller must get back its own.

Three limits are known and stated rather than argued away. A `Whole` slot has NO
collapse, and forwarding can hand a `Whole` up from a callee that tests a
literal -- or from a closure call, a branch or a capture that reads the value
whole -- so fz-y6w's termination argument does not cover such a slot.
The returned axis widens it only for a pure callable, which it keeps with its
brand. Every input is folded before the key is derived (`fold_arrow_params`),
so a kept callable cannot nest inside itself without bound. And a
recursion routed through a generated lambda (`00032_lambda_recursion`) is not
local to a body, so it still keys its ascent.

So the rule "an activation's published return may depend only on what its key
names" holds for every shape the keying laws state, and is NOT proven in
general. Two named gaps remain, both cost or missed cure rather than
unsoundness, because a key that names MORE than the return depends on is only
wasteful. Measured corpus-wide at fz-kdt.199 (604 fixtures, 475 backend dumps):
of the executables the axis adds on functions whose key count grew, 36 land on
a function that gains a distinct published return and 91 do not — the 91
dominated by `List.reduce_cont/3` (21), `List.reduce_while_cont/3` (18),
`Range.reduce_while_cont/6` (9) and `List.reduce_while_step/3` (6) minting
`empty_list()`/`list(τ)` ascent rungs across a mutual cycle the self-only
subtraction cannot see (fz-kdt.213). And a call whose result is delivered and discarded
still forwards its arguments (fz-kdt.214).

Termination is a theorem, not a property of lucky inputs. Four facts carry it:
numeric literal chains cannot exist (the lattice has no numeric singletons —
see [`set-theoretic-types`](set-theoretic-types.md)); atom chains are bounded
by the program's finite atom set; and structural deepening is cut where it
repeats ([the clash rule](#the-clash-rule)). Nothing counts the ascents of a
return: a ladder no ancestor covers is climbed rung by rung to its end
(fixtures `02420`-`02422` are such ladders, of 17, 40 and 20 rungs), and the
only stop behind the clash rule is the drive limit, which ends the compile
without writing a type. The fourth fact covers the callable slot, which the others
do not reach: no activation key holds a closure of a lambda inside the captures
of a closure of the same lambda (`Types::fold_self_nested_closures`, applied
first in `derive_activation_key_arrow` to every slot, `Whole` included). Where
one would, the inner closure is `fun`, the callable top, which holds every
closure of every nesting, so the widening only adds values. A program has
finitely many lambdas and each appears at most once on any path from a key's
root, so closure nesting in a key is bounded by the lambda count however deeply
the running program nests. A stream over a stream over an `any` enumerable
re-wraps its reducer once per lap; the key sees `L(R)`, then `L(fun)`, and
stays there. The input evidence rows contributed under a key fold the same way
(`World::normalize_contributions`, through the same
`Types::fold_self_nested_closures_in_inputs` the key's fold calls), so the rows
of one key never grow the tower the key has cut. Values keep their exact types;
only keys and the evidence rows stored under them fold. A closure construction
is matched to the targets its key produced through the same fold: its captures
are folded under its own lambda (`Types::fold_closure_captures`) before
`callable_flow_edges_for_targets` asks whether a target's captures contain them. The fact is about
closures: a tuple names no builder, so a tuple ladder is not cut by it. The key ops
live in [`type-world`](type-world.md).

What the ladder costs is measured rather than assumed, and **which driver does
the measuring decides the answer**. `Compiler2::drive()` alone is a shorter
calculation than any door takes, because every door pulls the root's
`BackendProgram` product — the stage `run_root_interp` and `run_root_jit` reach
before executing anything — and the pull reaches activations the standalone
drive does not, whose evidence flows into returns they share. That is why a
number taken from the standalone drive describes no door, and why
`PublicTrace::compile` — which drives the standalone path — says so in its own
documentation.

`return_ladders_are_pinned_per_activation` in `drive_test.rs` is the pin. It
pulls two fixtures through that product path and compares, per activation, every
return revised more than five times against a table of (function label,
revisions). The table is empty for both fixtures: no activation of either
climbs past the ceiling.

`return_tuple_ladder.fz` is the bare reproducer: `def build(n), do: {n,
build(n - 1)}` has one activation, analyzed 6 times, with a return revised 3
times; the third rung repeats the tuple the first holds, the clash rule folds it,
and the ladder ends there.
`compiler2_tuple_return_ladder_cost_does_not_depend_on_the_ladders_length`
compiles the program recursing to 3 and to 9 and finds the same counts. Its
caller does not climb: `main/0` is re-analyzed 5 times, once when `build/1`'s
concluded return moves, and its own return moves once.

`json_roundtrip.fz` is the goal program: no activation of it climbs past the
ceiling. The other four `json_*` fixtures share its decode loop, so pinning the
goal program pins them too.

Two companions approach it from opposite ends. `fixtures/01595_recursive_typedef.fz`
declares the type the ladder is reaching for, `@type t :: :start | {integer, t}`,
which resolves to `μt. :start | {int, t}` (see
[`type-naming`](type-naming.md#types-that-name-themselves)).
`fixtures/01603_return_tuple_accumulator.fz` grows the same nesting in an argument
instead, so each rung would key a new activation with a fresh budget; the
evidence row of each rung repeats the standing row's tuple, the clash rule folds
the accumulator column where it grew, and the program compiles and runs.

These counts are whole-compile totals on one cold compile. A rebase starts an
activation's climb again, and every revision in the new epoch still fires
`return_type.defined`, so a warm or re-driven world counts the epochs together.

```text
fib(0,0,1), fib(1,0,1), fib(10,0,1), fib(20,0,1)
  n is a dispatch slot (matched 0,1); a,b are accumulators
  recursive -> a,b undemanded, keyed by convergence_class; n kept precise (already int —
  numeric literals are not types)
  one activation (root, fib, [int,int,int]); reachable clauses unioned -> int
```

## Not-computed is not `none`, and `none` is not `any`

Three states stay distinct, and conflating them poisons the fixpoint:

- **Not computed yet** — the callee's return EVIDENCE is absent
  (`world.activation_return` yields `None`). Absence never becomes a type: the
  walk's path results are `Option<Ty>` and an evidence-less path contributes
  the join identity (`jobs/semantic.rs`), while the caller's subscription to
  the `ReturnType` fact — current if it is a partner, otherwise a wait that
  re-wakes it once the callee concludes — re-runs it when evidence arrives. At
  the settled
  fixpoint, still-absent evidence IS the fact "provably never returns" and
  only there converts to `none` (`CallTargetSummary::settled_return`,
  the materializer).
- **`none`** — a settled empty type: the value set is uninhabited (a callee that
  always diverges, or a call with an empty argument type). It stays `none`.
- **`any`** — a real top fact (an untracked value, a named-ref call), not a stand-in
  for missing proof.

Because evidence only ascends between ground shifts (the return store joins by
union; descent requires a rebased publisher — see
[`fact-engine`](fact-engine.md)), a transient low read can never freeze or
flap a caller's return: re-derivations join upward and equal joins are quiet.

### The clash rule

A function that wraps its argument and calls itself (`f(x) = f({x})`) hands the
analysis a type one level deeper on every pass. `Types::clash_fold(old, new)`
(`crates/fz-types/src/kernel/clash.rs`) is the widening that ends it, the clash rule of Van Hentenryck,
Cortesi and Le Charlier (PLDI'94): compare the previous iterate with the new one
slot by slot, and turn the slot that gained a constructor one of its own
ancestors already has into a back edge to that ancestor. The answer is a
recursive type: `build(n) = {n, build(n - 1)}` returns `μR. :start | {int, R}`,
and a tree insert keyed on `μT. nil | {int, T, T}` returns `{int, T, T}`.

A literal call argument is a fixed input at that site. Encountering the
literal `[:a, :a]` after `[:a]` contributes both observed values. Their
similarity supplies no recursive input equation. When several sites offer
the same row, a slot is fixed only if every site passed a literal there.

When one analysis publishes several calls back to its own activation, their
arguments describe one step of the input equation. If just one argument
varies across the previous and incoming rows, and all rows have the same
passed-value evidence, that argument can be folded once against the union
of the new offers. For example, two pushes of distinct complete frames can
then both lead back to the same stack. Every back edge must receive the whole
previous input. A branch that pushes only on its own kind of frame cannot
use that step to claim that either kind can follow the other.
Rows from different recursive entries
keep their own evidence.

- The iterates are compared with every list's first cell ranged over its cells
  (`Types::forget_list_heads`): a head kept apart is a second channel a climb
  never closes. A fold is made over the cells alone. An iterate that is
  recursive, or that grew only in its heads, is kept without heads whether or
  not a fold fires; any other type keeps its heads. Forgetting widens what a
  type holds, so it reaches only positive signatures, at any depth through
  positive children; a signature a clause subtracts is kept as written,
  because widening it would remove values the type holds.
- A node's HEAD is its constructor kind. A tuple's head is its arity plus at
  most one atom tag: a clause whose first slot is a finite set of atoms yields one
  head per atom, any other first slot yields the untagged head of that arity. A
  map's head is its key set (a struct's module key is not a slot).
- A slot CLASHES when its new value holds a constructor its previous value did
  not hold. It folds when a live child of the slot (a constructor or a leaf
  alone, such as the `int | binary` an element slot widens to) lies inside an
  ancestor's previous iterate AND the slot's whole value, old and new together, lies inside
  that ancestor's joined members. A value that sticks out of the ancestor (an
  `int` beside the list the ancestor is) is ordinary growth: folding it would
  leak the sticking part into the ancestor's closure, so a decoder's proper
  list `μt. int | [t]` stays proper. A clash at the root has no ancestor and
  never folds. A slot that gains only the empty list (a non-empty list that
  becomes possibly empty) has grown by `[]` alone, which is not a rung.
- The fold's `kind` is `cycle` when the slot's values lie inside the ancestor's
  and `replace` otherwise. Both rebuild the same way: every node on a folded
  path becomes an equation, the cut child becomes the ancestor's binder and
  joins the ancestor's body, a part of the child that is not inside stays
  beside the back edge, and `Types::solve_equations` commits the result. A fold
  that changes nothing answers `None`.
- When the walk descends into growing children of a slot, it records which
  children it visited. A sibling alternative can hold a shorter stack in the
  same tuple field. That stack keeps its type when a deeper field of the
  growing alternative folds. A nested equation can absorb a child as a back
  edge when the child also belongs to the concrete alternative being rebuilt.
  For example, an array frame seen under a key can stay there even when a
  different caller accepts that array frame at the top of its stack.
  Homogeneous list summaries share their slots
  across alternatives as described below.
- When a list element folds, the walk has compared one element slot across all
  positive list alternatives. The rebuilt equation shares that slot across
  their terminators. For instance, if the alternatives ended in `:x` and
  `:y`, the folded family admits the joined element at either ending. This
  widening applies during recursive growth. Ordinary tail projection keeps
  those alternatives correlated, and a clause with an exclusion keeps its
  separate constraints during the fold.
- A slot that holds a recursive member a live member mentions or strictly
  contains REOPENS, provided the live members add no head the slot's olds lack.
  The take-in set is the reopened olds, the members nested in them that mention
  their container, and the outgrowing live members with their nested members.
  The set is then closed over its cluster: every recursive member of the slot
  (olds, live and their nested members) that mentions a member of the set joins
  it, until nothing changes. When every added member is nested inside a taken
  member, the whole closed set is replaced by one new binder that takes the
  members' bodies in, so a return whose rungs wrap the previous closed type
  settles instead of copying it each round. A partner left behind would keep
  the old binder and carry a closed copy of the previous iterate into the
  result, one more layer every round. When an added member is not nested inside
  a taken one, the reopen is refused and the walk descends into the slot.
- Several recursive families can occupy one slot. When the live values
  extend beyond the old slot's union, a fresh alternative can reopen the
  families it overlaps. For example, trees of integers and trees of binaries
  already cover the scalar union `integer | binary`. A list with both kinds
  of leaf can fall outside their union. Reopening lets those leaves mix at
  further depths. Scalar fields keep their types. A closed recursive member disjoint from the
  reopened families also keeps its type. Fields with the same substitution
  share a binder in the equation system for this fold.
- A recursive type met on the walk is its own fixpoint: the walk enters only a
  node's other members and judges growth on them. A recursive member never
  absorbs a neighbour, because a tuple slot gathers members from every
  rectangle (`crates/fz-types/src/kernel/clash.rs`).
- A recursive member in a slot is still judged against the ancestors by the
  containment rule above: a return whose every round wraps the previous
  recursive return (`escape` of a nested tuple and list) ends at one recursive
  type instead of one rung per round.

Detection is a read-only walk over `&Types` that builds a plan of cut points and
interns nothing; only a non-empty plan takes `&mut Types` to rebuild the nodes on
the folded paths. A call is cheap to reject: it returns at once when the iterates
are equal or either holds no tuple, list, resource or map, and only then asks
whether the new iterate is a subtype of the old. Folding is idempotent.

Two sites run it. The EVIDENCE site (`World::normalize_contributions`) folds the
activation's joined column grown by a contribution's column against the joined
column, and the folded type replaces the contribution's column. The join is what
climbs, so the join is what folds: in `mix(n - 1, {:l, acc})` beside
`mix(n - 1, {:r, acc})` neither callsite's history alone shows the alternation,
and folding each by itself leaves `{:l, μt. :a | {:l, t}}` and
`{:r, μt. :a | {:r, t}}`, which no union merges into `μt. :a | {:l | :r, t}`. A
contribution the joined column already covers grows nothing, and `clash_fold`
returns at once. The RETURN site
(`ActivationMap::define_return`) folds the joined return against the previous
one. Each fold emits `fz.compiler2.type.clash_folded` (see
[`telemetry`](telemetry.md)). A leaf-only ladder (one that grows atom by
atom) has no ancestor to cover it and is climbed to the program's last atom;
`Types::convergence_class_at` carries no depth cap of its own.

### The ascent ladder, and where it may not climb

`list_element_type([])` is `none`, so `empty_list()` never converges with
`list(τ)`: a slot that KEEPS its element keys an accumulator's first call apart
from every later one. That pair is a RUNG; the ladder it climbs and the
duplicate executables it mints are both open defects (see the rung census
below for the population).

A rung can only appear on a slot one of the two axes names. A FREIGHT slot --
one neither names — collapses every list family reaching it to one addressed
class, so `[]` and `list(τ)` cannot key apart there and a freight
accumulator adds no activations of its own.
`compiler2_no_ascent_rung_sits_on_a_freight_slot_of_a_recursive_key` holds that
over five fixtures, on the same comparand the corpus sweep reads (the canonical
type body) but a BROADER relation: it asks the rung question of each slot
independently, and reads 2 rung/slot findings on those five fixtures, none of
them on freight, which is what the gate asserts. The sweep reads whole keys, so
a number from one is not a number from the other.

Corpus census recipe: the corpus is every `.fz` under `fixtures2/` and `fixtures/` —
`ls fixtures2/*.fz fixtures/*.fz`, 605 files at fz-kdt.199, of which
475 reach a backend dump. Take the list from the tree each time rather than
from a saved file; the list this recipe was last written against had drifted
eight fixtures behind it, which is enough to change a mover count. Dump every
fixture with
`fz2 interp --dump backend=<out>/<name>.canon <fixture>`, then over the `key
<label>[<cols>] need=<need>` lines group by `(label, arity)` and count the
keys whose WHOLE column vector is a sibling's with one or more list positions
EMPTIED (`empty_list()` where the sibling has `list(τ)`), at any structural
depth -- every column must stand in that relation, or the pair is two unrelated
specializations rather than one rung.
`non_empty_list(τ)` is disjoint from `empty_list()`, so that pair is two clause
specializations rather than a rung. Last measured at fz-kdt.183: 58 rungs over 16
fixtures, up from 53 over 15 — six added (`Map.to_list/4` slot 3 with
`Map.reverse/2` slot 0, `Range.slice_from/5` slot 4 with `Range.reverse/2`
slot 0, and `Kernel.dbg/1` with `Kernel.fz_dbg_value/1` on
`00277_enum_tier0_fixture`), one retired (`Range.reduce/5` slot 3), and none of
them on a freight slot.

## Proof gates

```text
cargo test --lib compiler2::drive_test::compiler2_quicksort_root_closes_with_a_finite_recursive_frontier
cargo test --lib compiler2::drive_test::compiler2_recursive_keying_sees_recursion_through_generated_lambdas
cargo test --lib compiler2::drive_test::compiler2_semantic_analysis_derives_reachable_call_edges_and_tuple_return_need
cargo test --lib compiler2::drive_test::compiler2_input_demand_keys_one_activation_where_nothing_demands_the_slot
cargo test --lib compiler2::drive_test::compiler2_no_ascent_rung_sits_on_a_freight_slot_of_a_recursive_key
cargo test --lib compiler2::types     # refine_widen / convergence_class ladders
cargo test --test fixture_matrix -- --test-threads=1 users_key_apart_by_element
cargo test --test fixture_matrix -- --test-threads=1 returned_tuple_field_keys_its_users_apart
```
