# Semantic Fixpoint

Compiler2 semantic facts are local evidence about typed, reachable activations
and executable demand. Artifact readiness is now pulled by product keys; the
semantic side still publishes facts with two readiness levels:

- `Current(fact)`: the fact is present and may be read by iterative semantic
  work.
- `Settled(fact)`: every current publisher is clean, so downstream work may
  consume it as complete for now.

`SeedRoot`, `SeedActivation`, and `AnalyzeActivation` shape those local facts.
Artifact readiness is pulled entirely by product keys; no root-wide inventory
fact stands between local semantic settlement and the requesting product.

## What an activation is today

An **activation** is `ActivationKey { root, function, arrow: Ty, seat }`: one
function specialized for one root at one canonical input shape, and, when it
runs inside a call cycle it did not enter itself, its seat in that cycle
(`seat: Option<CycleSeat>`, whose `entry: (FunctionId, Ty)` is the activation
that entered the cycle and whose `supplied` are the input slots the cycle
supplies, where the key holds no type). The canonical
inputs are the parameter side of an interned arrow type (`arrow_params`); the
result side is the addressed result var `r0` — "return not yet known", an
unknown to resolve, never a `none()` fallback. Read a slot with
`key.slot(types, i)` (a `KeySlot`: a `Type` or `Supplied`), the whole row with
`key.type_inputs(types)` (`None` when a slot is supplied), and the arity with
`key.input_len(types)`
and build a key from raw inputs with `ActivationKey::from_inputs`. Demand and
evidence are separate facts:

```text
Activation(key)       # demand / existence (multi-publisher; callers claim it)
ActivationInputs(key) # correlated caller evidence (cumulative; per-publisher
                      # entries join as a canonical set of whole rows —
                      # ActivationInputAlternatives; AnalyzeActivation
                      # publishers preserve their prior frontier within an
                      # epoch)
```

### A transported stack in a call cycle

Consider two helpers that pass `[:a, :m | s]` and `[:b, :n | s]` back to a scanner. The scanner can pop either complete pair. A list-cell summary would also admit `[:a, :n | s]`. The lowered calls give the compiler the two actual transitions and the clauses that enable them.

`source_equations` follows list tails across the argument positions of direct calls. A component with one transported stack per function, both a push and a pop, and a receiver that inspects a cell is a candidate. The static reach derivation publishes the shared stack shape while it owns the call graph and lowered-body dependencies. For a descendant with a settled reach set that excludes the current function, the descendant's result already supplies its entire subgraph. A descendant that reaches the current function belongs to the same cycle and is expanded from its direct edges. A walk with no current shape subscribes when it reaches a direct return call that could use a later conclusion.

The inputs of actual callers entering the component seed its equations. Each seed retains its own reachable controls. At a shared dispatch node, paths with the same recorded guards have the same remaining transfers. At a continuation, the delivered value and the captured inputs must also agree. Guarded pushes and pops add transitions until the finite stack automaton stops changing. A probe stops as soon as a read cell contradicts a positive literal test at that position. Negated tests still decide against the complete inspected prefix. Constructor records from the same control supply the data carried alongside its stack.

The data carried alongside a stack can pass through `:lists.reverse/1`, which the solver reads by name (`lower::call_result`, `Primitive::Reverse`). A reversed list is a list of its operand's elements, and it is empty only if the operand can be (`DataEquations::reverse`). The solver does not follow which element ends up where: reversing `[:a, :b]` gives a non-empty list of `:a | :b`.

A constructor reached on several paths writes each of its rows once (`data::Rows`). Two paths that build the same row share one equation. Rows that differ in one position are one row that holds both values there: `{:a, :x} | {:a, :y}` is written `{:a, :x | :y}`, which says the same thing in one equation. Rows that differ in two positions stay apart, because one row for `{:a, :x} | {:b, :y}` would also admit `{:a, :y}`, a tuple nothing built. A list cell joins another only at its head. A reader of a row therefore takes a position that may be several things: `:maps.from_list/1` reads a pair whose key may be several types as a pair for each (`DataEquations::pairs`).

A recorded guard is a test on the stack, one of its cells, an argument, or a field of a cell or argument (`Value::is_followed`); a test on any other subject is not recorded and both of its branches are followed. A test on a cell or argument keeps the labels that can pass it. A tuple site's label carries its arity (`SiteKind::Tuple`), so an arity test is a type question like any other. A test on a field, such as the tag of a `{:array, acc}` frame, is answered by the label the site writes in that field (`Written::verdict`). One site can be reached with different operands, so it answers only what all of its constructions agree on; a field written from an argument or a cell has no answer.

At a direct tail call, each productive transition intersects its scalar evidence with the actual operands. When its stack can be materialized, the result must satisfy both the actual destination type and the untouched suffix from the source stack. This lets two callers of the same helper keep different stack lengths. An unsupported saved element leaves the original stack available while other columns can still supply evidence. A direct return call is marked unreachable only when every observed path to that instruction has a proof from its source family.

The solver's rows narrow a stack column. They do not exempt it from the ordinary fold: a row that reaches a receiver is joined into the standing row like any other, and a stack that would repeat itself there is folded into a recursive type. A receiver takes a solved row only when each other column is `any` or carries a bound from the solver that fits the row, so a cycle whose second argument is a map, a list built on the way, or a value of two kinds still has its stack bounded, by the fold.

A receiver follows its contributing callers back to the external seeds. Each seed supplies a graph of reached direct calls between actual activation keys. The target facts at those call sites determine which recursive transfers can share a receiver. The finite equation solver can summarize arbitrarily many iterations of a reached loop.

The receiver first tries the empty and cons alternatives of an individual control. A nullable input can span several alternatives. In that case the complete stack equation for that same control can cover it. Each other argument must fit the entering row. The receiver walks the original row as well whenever a single supported product cannot cover the entire contribution. Every walk retains the diagnostic entry evidence of the caller that supplied it. An edge absent from this partial graph cannot establish that a call is unreachable.

A seed solution records its cycle shape and the source, body, contract and module-interface facts used to build it. Recomputing static reach for another member can leave all of those facts unchanged. Call-target facts own the validity of the routes within that solution. A changed route can reach the same complete constructor witness layouts or produce the same stack equations over the same typed labels. The source proof retains those materialized types. It still recomputes reachability on changed links and checks the exact layouts and equations before reusing types. Replacing the source proof also replaces its materialization table.

A solution built on a read the world could not answer yet is pending, not a failure. Two reads are pending: a fact that does not exist yet but has a job that will produce it (`World::fact_producer`), such as a library module's interface, and a constant helper's body that has not settled. `family_inputs` then returns those facts, and `AnalyzeActivation` waits on them and publishes nothing. It does not analyse the stack as a plain list in the meantime, because a plain list forgets which cells were pushed together and the rows built on it would outlive the answer. An absent fact with no producer, such as the source of a generated function, is an answer, and the solver proceeds on it.

The solver reports each decision as an event that lends `World` and the key it decided about; handlers read the stored decision back through `World::stack_relations()`. `stack_family.defined` carries the function whose family changed (`Relations::family` gives each member's carrier argument). `stack_seed.solved` carries the entry activation and the seed after a solve, not on reuse (`Relations::solution` gives the rows, `Solution::refusal`, and `Solution::pending`). `stack_routes.solved` carries a route's root and its `Reachable` (the links followed, each receiver's rows, and the `StackProofFailure` when the rows could not be solved) after the rows are solved again. `stack_root.dropped` carries the function a solve started from, the `DataError` that left a root's label without a type, and the label table; the root gives its receivers no stack. A label without a type is the decline `data::materialize_with_optional` answers it with, so the event names the label that declined (a `FromList` site, say), not a cell that holds it. `stack_receiver.split` carries a receiver activation and the rows its inputs split into. The solver's tests in `source_equations/events_test.rs` compile and edit real programs and assert on these events.

The seed records its entry activation. Moving an identical seed to another entry can change which receiver it reaches. Changing an internal path back to the same seed leaves that origin unchanged. The source solver starts only from a carrier whose cells are known: a list type of one exact length (`Types::exact_list_cells`), such as `[]` or the cells of a written literal. A call into a family member keeps a literal list's cells at the carrier argument (`stack_carrier`), because the kernel types `[:top]` as a list of open length; other arguments keep only the depth the callee inspects. When all incoming seeds lack such a carrier, the receiver keeps its ordinary input fallback. A replacement among those unsupported seeds leaves that answer unchanged. The origin watch retains the actual seeds so an eligible arrival, a withdrawal of the last seed, or changes to mixed eligible and unsupported seeds still invalidate the answer.

Each publication is one `ActivationInputRow`: columns that arrived together
from one call analysis and may only be read together. A row also carries `entry`, one `MapReach` per column: what the
column's value admitted where the caller passed it, before any narrowing (see
[exceptions](exceptions.md) for how a map update or a field read reads it). Rows that merge by
equivalence, dominance or list fusion join their
entries. The column antichain remains the row-insertion identity (so equal
columns absorb a caller's new entry evidence), but aggregate equivalence also
compares each row's entry: replacing or withdrawing a publisher must wake
readers when only `MapReach` changed. Rows join by set
insertion — never by column-wise union, which would invent Cartesian input
combinations (fz-9i4.7.10.2). Row compression at the insertion point
(`ActivationInputAlternatives::insert_row`) uses separate judgements:

Before that join, one `AnalyzeActivation` conclusion emits each exact
`(ActivationKey, input row)` contribution once. Several reached paths may
observe the same callee evidence, but they are one publisher making one claim;
first-observed order is retained. This boundary compares interned type identity
only. Distinct rows still reach the antichain below, and another analysis
conclusion has its own contribution set, so neither evidence nor publisher
ownership is collapsed.

Callsite coalescing joins the walked targets' transport surfaces and return
evidence while carrying their original activation contributions intact. For
example, rows `(list(int), list(:left))` and `(list(:right), list(int))`
remain two rows even when they select one callee key. The column-wise call
summary is a transport projection, never a new call to resolve or an input
row to publish.

- whole-row EQUIVALENCE (pointwise `Types::is_equivalent`): the incoming row
  says exactly what a standing row says;
- whole-row DOMINANCE (`Types::row_dominates`, fz-kdt.106): a dominated
  incoming row is not inserted, and standing rows dominated by the incoming
  one leave with its landing;
- list fusion (`Types::fuse_list_rows`): when all but one
  of the narrow row's columns are dominated, the differing column may fuse
  by admitting `[]` through positive tuple coordinates. This leaves tuple
  exclusions and every nonempty list alternative as written. Recursive members
  and types containing variables stop the descent. Lists with matching element
  and terminator projections can also fuse when their sibling columns and
  passed-value evidence agree. The fused column is the union of the two
  original columns, so their nonempty alternatives keep their positions.

Dominance exists because a caller's ascent is a CHAIN, not a set of
alternatives: `conclude_preserving_frontier` joins every superseded conclusion
in and, until the caller's ground shifts, nothing takes it out, so a widening column deposits one row per rung.
`Types::row_column_dominates` is deliberately narrower than `is_subtype` — it
also requires equal open-variable sets and containment of the closure-literal
arrow SHAPES, because `types::emptiness::func_clause_empty` decides a closure-literal
arrow from `fn_id` and captures alone and would otherwise let a template row
absorb its own ground instances. The relation's own doc records that its
termination argument is empirical, not proven.

`ActivationInputAlternatives` stores the whole antichain as `members`, and
analysis reads each member as its own row. No count of rows joins their
columns, so a row never pairs one caller's column with another caller's.
`compiler2_activation_input_rows_are_never_joined_by_count` holds this for nine
rows. Nothing bounds how many rows one key holds: equivalence, dominance, list
fusion and the clash fold are what keep the set finite, and where a program's
rows form an antichain that keeps growing, its compile does not finish and
stops at the drive limit. A stack typed as one list whose element type grows
with each pass is such a program: `[key | stack]` admits every element type as
the key, each new key builds a new row, and the new row grows the element
type again.

`the_backend_plan_is_the_same_whichever_order_the_agenda_pops_jobs` compiles
fixtures to their backend plan with the agenda popping first-in-first-out,
last-in-first-out, and in the pseudo-random orders of seeds 1 through 8
(`PopOrder::Seeded`, a deterministic xorshift64 draw per pop), and asserts the
plans are byte-identical. Test builds select the order through
`fz_engine::pop_order::with`, behind the `pop_order` feature that the root
crate's dev-dependency enables; production builds always pop
first-in-first-out.

`world.activation_input_alternatives(key)` reads the rows once the fact is
live; `world.activation_inputs_joined(key)` reads the column-wise joined
projection, which is correlation-blind by construction and only for consumers
whose question is genuinely per-column (transport lane typing) after semantic
decisions. A clause whose params outnumber a row's evidence yields no evidence
that round — incomplete inputs never default to a type.

Clause reachability is a pure compiler2 calculation over the entry
`PatternDispatchPlan`, the shared `Types`, and one input row at a time —
`AnalyzeActivation` dispatches and analyzes each row independently and merges
only post-analysis results (reachable clauses by set union, failure by OR,
return evidence by join, call emissions by coalescing). A clause one row
reaches by several paths -- `other` after `%{b: b}` is reached by non-maps and by
maps without `:b`, one reachability input per path -- is analyzed once per path
and judged over all of them: a call whose callee's `@spec` refuses it is a
`spec/violation` only when every path refuses it, since the clause body serves
every path at once. A surviving path drops the refused alternatives' claims. A
definitely non-map base also records a claim after joining the scopes
that reached the read. Each activation replaces its claims when it reruns.
Map-base diagnostics read whether the site and the incoming type admit maps
or other values. The kernel reads these facts from the inhabited outer axes
of the interned type. A type containing variables or denoting every value
is dynamic.

A shared activation key can forget the first element of a summarized list.
The input delivered to its body still retains the positions of explicitly
constructed cells. Wrapping a frame in a tuple or a map preserves that
evidence. Other summarized lists in the same tuple or map still follow the
key's head policy.

When two bindings vary across constructor alternatives of a common input, the
semantic walk analyzes their original pairs. In `[_, saved | parent] = frame`,
each `saved` is read from the same finite list alternative as `parent`. Given
`{:array, []} | {:object, entries}`, binding `{tag, acc}` supplies the two
original pairs to the body. The same projection logic follows tuple fields
and list cells through mixed paths, constraining the original input to each
alternative. A single varying field and bindings of independent inputs leave
the input rows unchanged. This happens after the `PatternDispatchPlan` has
already chosen the reachable outcomes. The projection follows a shared explicit
list prefix as far as the bindings inspect it.

A call has one verdict per way of reaching it. The continuation after an
inline branch is analysed once per scope the branch delivers, so one callsite
has several arrivals, and each target an arrival reaches is published with the
verdict its contract gave it (`CallResolution::reach`, `Alternative`,
`Verdict::Admitted` or `Verdict::Rejected`). Arrivals merge by callsite
(`merge_call_emission`) and fold by target and activation (`merge_reached`): a
target any arrival admits is admitted, and a target stays rejected only while
every arrival rejects it. A rejection is a claim, so a rejection of a path that
does not survive `analyze_paths` is dropped when the walk concludes
(`WalkClaims::into_held`). A call that may answer without naming a target (a
callable nothing can narrow) holds its verdicts with `answers_unnamed`: that
answer is one more alternative, and it never faults.

A verdict judges the arguments the caller knows. A column of unknown type (`any`,
or carrying type variables evidence has yet to solve) is evidence neither for
nor against, so the row is judged again with each unknown column widened to
`any` (`widen_unknown_columns`): `x + :bad` is refused whatever `x` is, and
`x + 2` is not refused for any `x`.

At quiescence the compiler starts with claim holders and traces faults
back through resolved calls whose alternatives all fault: every target rejected
or doomed, and no unnamed answer. It follows the surviving
root proofs forward to report the distinct fault sites in source order.
The proof uses the current root publications and
resolved call summaries. A call's `CallVerdicts` name each alternative that
rejected the observed arguments. A dispatch can be proven faulty by a
mixture of disjoint target contracts and faults inside target bodies.
A missing or withdrawn edge supplies no proof. A target chosen by narrowing
its argument supplies none either: `CallTargetSummary.narrowed` is set when the
caller's argument is strictly wider than the target's input (`analyze_tail`
marks it on direct-call and closure-call sites, `merge_call_targets` ANDs it
across observations of one target), and `proven_refusals` skips such a target,
so a call is doomed only by targets that take exactly what was sent. A protocol
dispatch on an `any` receiver therefore reaches its impls by narrowing, and an
impl that faults on its own kind does not doom the call. Call target selection alone
cannot distinguish an unconditional invocation from one in an optional branch
(fz-5bq.12.1). Within one row's walk,
every control-flow entry is visited once per distinct delivered scope: an
`if`/`case`/`cond`/`with` construct's shared resume entry answers once for
each scope an arm reaches it with, not once per arriving arm, because every
recorder the walk fills is itself a lattice join and a repeat visit with the
same scope records nothing new. Branch states retain
root input `Ty` values and subject-indexed empty/cons list-shape evidence;
the graph node and this full state form the visited key. Edge proofs refine
the roots and list-shape evidence. Each plan-owned `SubjectId`'s type is projected
fresh by following its `SubjectSource` recipe from the roots, not cached
independently. List-shape evidence rejects contradictory paths without widening
one list position's observation into another's type. The result names sorted
reachable outcomes and whether graph failure remains reachable; it does not
publish a fact or consult `World`.

## Executable demand is local semantic output

`AnalyzeActivation(a)` follows `a`'s reachable clauses, infers value and return
types, and publishes semantic outputs. Path results are
`Option<Ty>`: `None` means "no evidence on this path yet" — a halt, a dead
arm, or a read of a value whose defining path has produced nothing. All of
these are the join's identity.

A pending callee is different: `prepare_function_call` asks `World::answer_use`
how to read the callee's `ReturnType`. A partner — the caller itself, or a
callee already waiting on the caller — is read current, so mutual recursion
cannot deadlock. Any other callee is read once it concludes; until then the
call is `CallReturn::Awaited`, a wait on the callee's own completion, and the
value it would have delivered is marked unknown (`SemanticValues::mark_unknown`).
An unknown is not `None`: it still carries a provisional type (so later steps
can keep walking and reach every other independent call site in the same run),
but it marks every value computed from it unknown in turn, and a callsite
whose argument or callee is unknown publishes its edge unresolved rather than
naming a target. Reaching an unknown on any path this activation's return
depends on withholds the whole return (`reached_unknown`, below) — unlike a
bare `None`, which only withholds the one path that produced it.
Availability is enforced per READ (`value_ty` returns `Option<Ty>`; a step
with an absent operand defines nothing), not per entry: an entry's capture
list is the transitive free-value closure of its children, so gating a whole
entry on it would suppress siblings of the one starved path. The empty type
`none` only ever arrives as a proven fact, so the dead-call checks
(`resolve_direct_call`'s empty-argument drop) are true statements, and `any`
appears only where it is earned: provider boundaries, unresolvable callable
values, mailbox binds, and the root's public inputs.

`resolve_closure_call` sorts every callee into exactly three answers. The line
between the first two is INHABITATION; the line between the last two is
GROUNDNESS. Collapsing any pair of them is a known defect class.

- **Dead — the empty type.** Nothing can arrive in the slot, so the call never
  happens. `callee_has_no_inhabitants` is the predicate: the proven-empty type,
  or a *value template* (`Types::is_value_template` — a bare type variable,
  which has no runtime representation). An activation keyed with a bare variable
  at a callee slot is a specialization for an argument no caller can ever supply
  (fz-hwn.23), so its call is unreachable and the Kleene reading of a call that
  never happens is `none`. That is evidence, not absence.
- **Absent — `None`, subscription retained.** The call has no evidence *yet*.
  Two callees look unresolvable and are not: one that names a concrete closure
  target whose analysis is merely pending this round, and one whose type still
  carries type VARIABLES — the slot has not been instantiated. A callable that
  merely carries a variable, `(int) -> a`, is a real pointer at runtime; only a
  BARE variable is uninhabitable.
- **A declared arrow — its ground return.** A callee that names no closure
  target but carries a declared arrow of the call's arity (a callable clause
  with `closure: None`, as an `@spec` parameter type writes) answers with the
  join of those arrows' returns when that join is ground. The arrow is the
  declared evidence; it is consulted before the variable test, so a callee
  whose parameters still carry variables is not left absent.
- **A dynamic edge — earned `any`.** The narrow case: a callee type that is
  GROUND and carries *no* matching closure-shaped clause and no declared arrow
  with a ground return, so at runtime it really could be anything.
  `callee_is_a_dynamic_edge` is the predicate, and it is `!has_vars`.

The semantic-to-executable boundary closes one further distinction only after
the fixpoint settles. A call result omitted while analysis is climbing means
"no return evidence yet"; the same omission in a settled callsite summary means
the callee provably never returns. `project_executable_facts` records that
result value as `none`. This gives a structurally retained resume entry a
truthful bottom payload type without manufacturing `any` or pretending its
unreachable body can execute.

The ARGUMENT decides which specialization a closure call reaches, and nothing
narrows it. A closure clause's arrow parameters are EVIDENCE — the surface that
lambda has already been analyzed at — not a contract the caller is checked
against, so intersecting the observed argument with them is not a refinement
but a loss: it names a specialization whose domain does not contain the value.
A fold's reducer is minted beside the initial accumulator and keeps that arrow,
so the intersection clamped every later call back onto the initial
specialization: the accumulator's ascent stopped one rung short, the grown
accumulator got no specialization and no construction member, and the values on
that rung reached a body that never named them (fz-kdt.132 — the whole
268-escape surface-membership census). A declared `@spec` return reaches the
same seam through `refine_call_return`, and it only ever OFFERS one the
calculator called a fact: a contract clause whose result names a
partially-joined variable answers `Underconstrained` and publishes no result at
all (see [`addressed-arrow`](addressed-arrow.md)), so the join a `[]`-seeded
fold observes is never met with the seed's own type. `refine_observed_return`
refuses the
kindred narrowing on the return side only where the arrow's type is a strict
subtype of the observed; the argument-side rule here is UNCONDITIONAL -- the
arrow's parameters never refine an observed argument -- which is the stronger
form the evidence-not-contract law implies, not a mirror of the return rule.
Declared `@spec` contracts still refine the surface, in
`apply_function_contract`, where the surface is also enforced; a declared
arrow's DOMAIN on a higher-order parameter no longer narrows a closure call's
argument (only the enclosing spec's own inputs do) -- measured
behaviour-neutral corpus-wide.

The absent/earned line matters because `ReturnType` and the value-type join are
cumulative: a stale `any` unioned in early never retracts once the slot grounds,
and the callsite ends up holding two disagreeing facts — a precisely-resolved
`CallSiteSummary` and an `any` value type. The fz-f98.14.11 artifact guard is
the detector that makes that disagreement fatal instead of silent.

A declared bound is one way that stale `any` used to be manufactured, and
fz-kdt.120 closed it. `close_bounds` fills a variable the walk observed NOWHERE
from its declaration, and the fz-f98.16 empty-list cleaner turned an OBSERVED
variable into an unobserved one by deleting its `[]` binding — so at an early
revision, while a fold's accumulator was still `[]`, `@spec dbg(t) :: t when
t: any` answered `any`, that `any` joined into the callsite's cumulative return,
and it never retracted once the accumulator grew. Fourteen corpus fixtures
published a `return fp[any] any` this way and twelve of those are `main/0`
itself, `00032_lambda_recursion` among them, where the same dump typed the
returned value `fp[L] list(int)` two lines above. With the cleaner gone the
contract answers `[]` at that revision and `list(int)` at the next, and the two
facts agree.

A call to a named function needs two things about the CALLEE before it can
resolve: the `FunctionContract` that refines the surface (only for a function
that declares one — `World::function_declares_contract`) and the facts its
activation key is built from (`Recursive`, `InputDemand`, via
`World::require_activation_key_facts`). `require_callee_prerequisites`
registers both in one pass at each of the three resolve sites, before either
is consumed, so a caller that holds neither blocks once rather than a rung at
a time ([`fact-engine`](fact-engine.md), *One block per prerequisite set*).
`refine_function_call_surface` is then pure contract APPLICATION: it cannot
block. `prepare_function_call` keys the activation purely too, but then asks
`World::answer_use` for the callee's `ReturnType`; that ask may register a
wait rather than a read (`AnswerUse::Wait`), so the CALL can withhold the
caller's own return while the surrounding keying step itself never needs a
prerequisite ladder of its own: `require_callee_prerequisites` already
secures everything the key is built from, in one pass, before either
function runs. A provider boundary names no compiler2 activation, so it asks
for the contract alone; the boundary test is contract-independent and runs
before the ask.

A call's key is its arguments' types run through the callee's demand
([`type-specialization`](type-specialization.md)), with one exception: a call
inside the callee's call cycle, with an argument that carries a constructor,
keys each slot the cycle supplies from the cycle's entry (`call_key`). A call
back to the entering activation's function uses its supplied columns to key
the call. When a nonsupplied column of that key is disjoint from the entry's
column, the key leaves supplied columns open and carries the original entry
in the cycle seat. A call to another member also uses a seat. Entries keep
their chains apart when a fixed input moves them to a disjoint control state.
Overlapping domains still use the ordinary re-entry key. In both cases, the
`ActivationContribution` carries the actual arguments as the callee's input
evidence. `World::require_call_key_facts` asks the callee's
`Recursive` fact beside the keying facts for exactly those calls.

Every callsite the walk REACHES publishes its edge, resolved or not
(`CallSiteResolution`, semantic.rs). Three answers, three representations:

- **no fact** — the call never happens. The walk never reached the callsite,
  or it proved the call dead (an uninhabited callee, a proven-empty argument).
  Every reader of that fact agrees through `Types::has_empty_argument`: a
  closure call with an argument no value inhabits asks its callee for no
  surface (`closure_callee_demand` answers an empty `CallableDemand`, and the
  executable's facts prepare none), so no callable construction target and no
  activation is ever keyed by such an input (`ActivationKey::from_inputs`
  asserts it).
- **`Unresolved`** — the walk reached a live call and can name no target yet.
  This is NOT a provider boundary and NOT an empty target list; it is the
  lattice bottom, so `CallSiteMap`/`CallSiteTargetsMap` never let it overwrite
  a resolved answer and re-emitting it moves no revision. A
  permanently-`Unresolved` edge on a COMPILING program is a standing state
  since fz-kdt.130: a mailbox-delivered callable's callsite settles with no
  summary at all (measured: five such callsites across the two mailbox
  fixtures, behind the settled gate, all three doors correct) — and the
  carrier rule below is exactly what lowers that population as live indirect
  calls instead of misreading the absent evidence as a dead call.
- **`Resolved`** — the targets. A provider-boundary target is a resolved edge
  whose `CallTargetEdge::activation` is `None`, because a boundary names no
  compiler2 activation.

A row that names no target (a callee nothing can narrow, a declared arrow) is
`Unresolved` and carries what it answers in `CallEmission::unnamed_return`.
When the rows of one callsite merge, that answer joins the `Resolved` summary's
return, so the callsite's return agrees with the value type its rows produce
(a bracket read that reaches a map row answering `any` and a list row
resolving to a function returning `binary` settles as `any`). A callsite whose
only rows are unnamed stays `Unresolved`.

Because the walk publishes every followed callsite unconditionally, the analysis's SILENCE about a
followed callsite is knowledge — the walk no longer reaches it — and its edge
withdraws. `World::preserved_analysis_claims` therefore carries no callsite
kind; only `Activation` still rides preservation (fz-kdt.69.2).

`World::callsite_summary`/`callsite_targets` answer the one question lowering
and demand ask — did this callsite NAME targets? — so they read `None` for an
absent edge and for an unresolved one alike; `World::callsite_resolution`/
`callsite_target_resolution` hand back the published answer itself.
Naming no targets is not the same claim as never running. For a closure call
the two are told apart by the callee's transport CARRIER, not by its target
evidence: `closure_call_form` reads any callee whose layout carries a
`TransportCarrier::ValueRef` as a `Seam` call — a live public indirect one — because
a runtime callable value reaches that callsite and the boxed-apply wrapper can
call it. A callable that arrived from outside the analysed world — a mailbox
message — is exactly this shape: no target is named and none ever will be, so
"no targets" there reads UNKNOWN. Only a callsite with neither a callable
carrier nor any evidence is the dead call, and it alone lowers as
`CallReturnFlow::NoReturn` over the empty type — every `ClosureCall` tail
needs a return flow, and a call that never happens never returns. The
distinction is load-bearing at the native door, where `NoReturn` emits a tail
call: lowering a live call that way returns the callee's result straight to the
caller's caller and silently drops everything the call was supposed to return
to (fz-kdt.130).

The other half of the same idea decides what a callable position PHYSICALLY
carries. `exact_direct_callable_layout` (`jobs/transport.rs`) combines the
compatible capture requirements of a position's settled targets. Several
activations of one function can share one physical callable descriptor:
function, source arity, and ordered capture layouts. An absent capture requires
nothing; compatible tuple and callable requirements combine recursively.
Source capture annotations belong to construction wrappers and never split
this physical identity. The value travels as the required captures with no
runtime identity lane (`TransportCarrier::Absent`). Which activation a
callsite reaches is decided at the callsite from the argument types it holds
(fz-kdt.132), so that choice never has to travel with the value. Only where
the targets name different functions or incompatible physical capture
requirements does no exact shared layout exist, and the position uses its
generic layout: a callable that names no function, carried in a `ValueRef` lane
whatever the demand. Nothing static can stand in for such a value, so its layout
depends on the type alone and the two ends of a cut recursion edge, each deriving
from its own demand, agree on it. Counting targets instead of
layouts made a many-target position carry NOTHING while the callsite still
ground a direct call to one of them — the shape a mailbox-delivered reducer
takes through `Enum.reduce/3`, where the accumulator specialization splits one
callable input across two activations of one lambda and the reducer's own
capture then had no lane to travel in (fz-kdt.152).

Published outputs:

```text
ActivationAnalyzed(a)
ReturnType(a)
CallSiteTargets(callsite)
Activation(callee_key)
Executable(callee_key, need)
```

That publication is how executable demand grows. No separate sweep discovers
reachable callees. Publishing any `Activation(key)` is also a recorded need:
`World::demand_recorded_needs`, reached from `complete_job` right after the
completion that published it, demands the key's own `AnalyzeActivation` at
that moment, unless it has already run at least once (its own read/wait
subscriptions carry every later revision from there). Root entries published
by `SeedRoot` and caller-discovered callees published by `analyze_activation`
use this one path.
`analyze_activation`
itself never schedules the callee directly: publishing `Activation(callee_key)`
is unconditional, for every callee a reached callsite names, whatever
`prepare_function_call` learns about its `ReturnType` (a partner's current
read, a concluded one, or a wait that leaves the call `CallReturn::Awaited`).
Discovering a callee and reading its return are two different questions, so
nothing about discovering a callee blocks on its analysis, and the frontier is
the ignition path for that caller-discovered callee's first analysis pass. A
partner's `ReturnType` read stays current, so mutual recursion cannot
deadlock; any other callee's read is a wait, not a block on discovery.
`ActivationInputs(a)` is cumulative under silence and withdrawn on knowledge.
If an `AnalyzeActivation` rerun stops seeing a callsite, or the callsite is
unresolved this round, the publisher keeps its prior activation-input frontier
and only adds or widens entries. The rerun withdraws a row in three cases, each
a fact the analysis knows: a callsite it still reaches and resolves now names a
different activation than the publisher's previous resolved edge, so the old
key loses the publisher's row (`superseded_activations`); an activation
nothing calls any more (`Activation` unclaimed) is retired
(`semantic::retire_unclaimed`, [`fact-engine`](fact-engine.md)): its job
concludes without running the analysis and withdraws every row it published
(the runtime-demand job of its executables retires too when the activation has
no input types),
which cascades down the callees it fed, each retired in turn; and a rebased conclusion, from any publisher (`AnalyzeActivation`,
`SeedRoot`, `SeedActivation`), replaces its rows rather than joining them, as
every other publisher's does
(`ContributionMap::conclude_preserving_frontier`, `join = !rebased`). A
callsite's target set is replaced, not joined, so it can name a callee, drop it
and name it again; a (publisher, callee) pair that was withdrawn and then
added back is never withdrawn again (`World`'s `RowWithdrawals`), and each
refused withdrawal emits `fz.compiler2.activation_inputs.withdrawal_refused`.
After that the pair follows the cumulative rule, whose ascent the fixpoint
already bounds. Source/root publishers use ordinary replacement so real
external changes can withdraw stale contributions. If another publisher
remains, the store reports whether a withdrawal actually narrowed the joined
input rows; a changed withdrawal travels as a ground shift, while an equal
withdrawal is quiet. The `Activation` CLAIM follows the same rule: a
non-rebased conclusion keeps every `Activation` it did not re-emit unless the
callee is superseded or the publisher is itself uncalled, and a rebased one —
whose ground actually shifted — withdraws (`World::preserved_analysis_claims`;
[`fact-engine`](fact-engine.md), *Absence is bottom; rebasing is the narrowing
path*). Silence keeps fixpoint evidence from descending just because an
intermediate clause-reachability approximation changed. The row set is compared by per-column type equivalence, not raw `Ty`
handle equality, so representative-only changes do not dirty the scheduler.

A recursive caller can feed an input row straight back into the activation that
supplied it. After an edit, that copy can keep a removed callback in the joined
rows. Each activation records the external submission in which it first accumulated evidence.
When a caller explicitly withdraws its input, or a retained activation's input is
replaced on rebase, the compiler checks whether the remaining callers outside
the cycle still supply the old evidence. An explicit withdrawal can happen
during the first submission. If the surviving callers lack the old evidence,
the compiler clears the cycle's feedback inputs and keeps its live seed rows.
A restart from a retained activation also clears old return evidence in the
affected recurrence. During the first submission, published returns remain
available while the cycle derives new answers. The work graph publishes the affected cumulative facts at new
revisions and existing readers derive the new result. A rebased
callsite replaces its resolved input and return snapshot so materialization
uses the same return as the semantic walk. This decision comes from the work
graph's `AnalyzeActivation` rebase bit itself: a fresh root may rebase before a
submission boundary, so `retained_from_prior_submission` is not a prerequisite
for replacing a standing callsite summary.

`ReturnType(a)` is a CUMULATIVE claim: the store
(`ActivationMap::define_return`) joins each round's evidence by union (which
preserves closure identities), reports `changed=false` for equal joins (equal
ids: a recursive return joined with evidence it already holds keeps its id, see
[`type-world`](type-world.md)), and
only a rebased publisher replaces — within an epoch the return can only
ascend, which is what makes the iteration converge on every schedule. Before the
join stores, the clash rule folds a type that repeats itself at the slot where
it grew (`Types::clash_fold`, [`type-specialization`](type-specialization.md#the-clash-rule));
the same fold runs on each activation's evidence rows in
`World::normalize_contributions`. Past a per-epoch
bound of strict ascents (`RETURN_ASCENT_BOUND`, a total since the last
rebase — not a consecutive-ascent delay, which spurious quiet wakes could
starve) the compile stops with `type/return-did-not-converge`; corpus programs
converge in a few rungs and never meet it, and the clash fold ends the ladders
that nest a constructor in itself before it is reached. `CallSiteSummary` snapshots carry
`return_ty: Option<Ty>` — honest mid-ascent records whose `None` reads, behind
the settled gate, as "provably never returns" (`settled_return`).

`CallSiteTargets(a, callsite)` is the membership signal, published only for a
callsite a stack family follows (`source_equations::follows_call_site`) and
defined as world data for every reached callsite: each edge carries only
callee identity plus the selected activation key, so surface/return type ascents
do not bump the revision that reachability readers subscribe to.
`CallSiteSummary(a, callsite)` remains the semantic call boundary, held as world data
rather than published as a fact: a change to it moves `ActivationAnalyzed(a)`. Its
target list is keyed by callee identity: repeated observations of the same
callee join their surface inputs and return evidence before artifact/native sees
the fact. The summary does not synthesize a new activation key while joining;
activation demand remains owned by the separate `Activation(callee_key)`
publications from local semantic analysis. Downstream products consume that
already-joined boundary surface instead of rediscovering or deduplicating
semantic targets.


An activation can prove that no input reaches a direct tail call even if its shared dispatch still names the containing entry. It records the original control-entry ID in `unreachable_call_tails` only when all analysed paths to that call prove it unreachable. Executable projection preserves the entry and its preceding steps, replaces the tail with `Unreachable`, and rebuilds the body tables. A missing or unresolved call target without that evidence follows the normal diagnostic path.

## Artifact products wait on exact facts

The product path consumes settled facts directly. For one executable `E`,
`MaterializedExecutable(E)` waits on settled `ExecutableFacts(E)`, settled
`ReturnType(E.activation)`, `RuntimeDemand(E)`, the
transport positions required by the local body. The shared fact already carries
the analysis, lowered body, entry dispatch, and exact callsite summaries, so
materialization neither rereads nor reconstructs that projection.

The root product waits on `RootEntry(root)` and, unless the entry activation
is self-keyed (no type variables, already its own convergence class),
`Recursive(entry)` and `InputDemand(entry)` as well, only so it can key the
entry executable; it then asks for `BackendExecutable(entry)`. Each backend producer records typed membership
edges for its local calls, positioned callable targets, and reachable schemas.
The retained memo updates rooted membership from those committed edges, including
withdrawal when a recursive component loses its last root path. Value reads
and membership have separate roles: a caller can retain its unchanged body
while a changed callee remains part of the root artifact. Those exact
dependencies grow artifact membership; no root-wide scan decides it.

`DeriveRuntimeDemand(E)` owns the ordinary `RuntimeDemand(E)` World
fact. It waits for `ExecutableFacts(E)` to appear settled and thereafter reads
its Current content, the Current exact `RuntimeDemandInput(E)`, and Current
`RuntimeDemandInputs(target)` sub-facts for direct and first-class callable
targets. First-class surfaces name exact
`CallableConstructionTarget(owner, value, surface)` facts, one per surface
whose input count is the producing lambda's own arity: a call of n arguments
raises at the call when the callable takes another number, so a surface of
another arity is no flow to that producer, is never requested and never
settles to an activation. A loaded target
input vector can expose another captured local callable, so the formula follows
only those newly named target keys to a finite local closure; it does not
inventory functions or executables. A self sub-fact is read only when an exact
self edge names it. A non-self target's answer is read once it has concluded;
a target already waiting on this job is its partner in one fixpoint, and its
present answer is read however unfinished. Any other target without a
concluded answer is waited for, never read as bottom. The job sends a callee
its return demand once that call's returned value reaches no unanswered
callee's argument, and a run that waits only adds to the answers it already
gave (see `fact-engine.md`, "Executable facts and runtime demand").
Peer-dependent capture/input contributions wait for an absent target. It never
waits for a cyclic peer to settle.

Each formula conclusion owns a complete forward contribution set. A wait-free
conclusion atomically replaces that publisher's exact target contributions, so
omission retracts only that publisher. A blocked run extends without recanting
prior evidence. Exact target activation keys retain capture/surface correlation;
there is no callable-row aggregate or contribution store. Ordinary fact
movement wakes the exact registered readers, including self and mutual cycles,
until the scheduler reaches finality; an equal answer moves no content and
wakes no current reader.

When retraction processing examines a queued partner reader, it computes and
joins the reader's retraction waits before removing it from the agenda. If no
unmet retraction wait remains, the reader is already runnable and must stay
queued; replacing its waits with an empty set after removing it would strand
the job with no future edge capable of waking it.

A first-class callable edge contributes the target's exact `ExecutableNeed`
return contract through that same ordinary map. Observed return demand remains
an independent publisher and joins with the construction owner's contract;
neither publication widens or replaces the other, and either retracts with its
owner.
The return contract is all an edge or a caller contributes to a target: a
target's input demands come from the target itself.

`RuntimeDemand(E)` is the single stored semantic demand value.
`RuntimeDemandInputs(E)` addresses its input vector with an independent
revision, but stores no clone and has the same producer: return/value-only
movement wakes full-value consumers, while input movement wakes both keys.
Artifact producers
read it only when settled and retain that allocation in materialized, ABI, and
backend products. There is no runtime-demand product, private cone ascent,
dirty-member index, epoch replay, or PullSession demand side map. This makes the
same World fact authority observable to dormant retained sessions through the
normal fact-movement subscription path. The production arrival-order gate
registers independent, self-recursive, and mutually recursive roots in several
orders and compares the canonical backend, interpreter output, causal
`DeriveRuntimeDemand` work multiset, and settled state of every observed demand
fact. The target
fixture gates separately pin cross-door output. A second formula-only canon
would duplicate the production artifact proof while bypassing the reactive
scheduler that this boundary is meant to test.

## Current vs settled is the key boundary

Semantic jobs iterate on **current** evidence. Product artifact producers consume
only **settled** fact evidence.

Examples:

```text
AnalyzeActivation(a)      reads Current(ReturnType(callee))      when callee is a partner
                           or   waits on Concluded(ReturnType(callee))  otherwise
MaterializedExecutable(E) waits on Settled(ReturnType(a))
AbiExecutable(E)          waits on Product(MaterializedExecutable(E))
BackendExecutable(E)      waits on Product(AbiExecutable(E))
```

This is the important line in the current design: type values are not used to
encode readiness. `any` and `none` are semantic values. Fact readiness lives in
the scheduler.

The `ReturnType(a)` fact separates three statements, and each one is read by
somebody:

```text
the CLAIM      someone is deriving a's return -- the question is live
the REVISION   the derived answer moved; 0 means it is still at bottom
Settled + no
stored return  the Kleene answer IS bottom: a never returns
```

`analyze_activation` claims the key as soon as the activation is analysed at
all, before any evidence exists, provided this run never crossed an awaited
call (`reached_unknown` stays clear). That first claim is presence, not
content, so it is minted at revision 0 and wakes no `Current` reader
([fact-engine](fact-engine.md), *Absence is bottom*): a `Current` reader of
the empty join sees exactly what a reader of the absent key sees. A run that
crosses an awaited call withholds the claim entirely, however many of its
other paths concluded with real evidence: an unknown absorbs the whole
return, so nothing is claimed, revision 0 included, and the previous claim,
or the continued absence of one, simply stands until a run reaches every path.

The third line is a real answer with four consumers, and it is why the empty
claim cannot simply be withheld until evidence arrives: `Settled(ReturnType(a))`
with no stored return is how a non-returning function is reported.
`produce_materialized_executable_product` (`jobs/artifact.rs`) waits on the
settled fact and unwraps the missing return to `none`; the transport jobs read
the same settled fact at three positions and, finding no return, take the
bottom layout (`jobs/transport_layouts.rs`: `ExecutableReturn` and a
tail call's `ReturnPayload` take `bottom_transport_layout`; the callable-owner path in
`jobs/transport.rs` treats them as unreachable). An absent fact could never carry that: nothing
claims it, so it can never settle.

## What a path through the walk answers

`analyze_entry` and everything it calls answer each path with a `PathResult`
(`jobs/semantic.rs`), not an `Option<Ty>`:

| Answer | Meaning |
| --- | --- |
| `Value(ty)` | the path returns `ty` |
| `Unknown(why)` | no value yet; a fact the walk needs is absent and may arrive |
| `Awaited` | a dispatch's input content is still unknown, so the walk stopped there and the run withholds its return |
| `NeverReturns(why)` | the path provably does not return |

The reasons:

- `UnknownWhy`: `ClauseInputShort`, `DirectCallOperand`, `ModuleValueOperand`,
  `ClosureCallOperand`, `DispatchOperand` and `DeliveredValue` (an operand or
  input with no type in scope); `PartnerRead` (the callee is a partner in this
  climb and has no value yet); `CalleeTypeOpen` (the callee's type still has
  variables, so no target can be named); `ExternWithoutContract` (an extern,
  which has no body, whose declared contract applied to none of its input rows).
- `NoReturnWhy`: `Unreachable` (the lowered body says control never gets
  here); `NoImpl` (a protocol call no implementation provides); `NoTargets` (a
  resolved callee list that came out empty); `CalleeNeverReturns` (the callee
  concluded with no stored return); `NoPath`, which names three things: no
  clause of the body reached, a dispatch or receive with no reachable arm, and
  the empty fold (the seed of every join).

`join_path_results` joins two paths. A value joins another value by union and
outranks every answer that has none. With no value on either side the more open
answer wins: `Awaited`, then `Unknown`, then `NeverReturns`, so a join never
claims "never returns" while some path may still answer; within one kind the
later-declared reason wins. `CallReturn` carries the same four answers for a
call's callee, and `join_call_return` joins several targets of one call through
the same rule, with `Awaited` dominating.

Stored facts keep a value or nothing. `PathResult::evidence` is how a walk's
answer reaches `ReturnType`, a call site's `return_ty` or an emission, and
`join_evidence` joins those stored `Option<Ty>` values (merging rows and
targets into the facts already published). The reason a path has no value is
read from telemetry (`fz.compiler2.semantic.walk`, see
[performance instrumentation](performance-instrumentation.md)); no fact stores
it.

## How recursive convergence works right now

`canonical_activation_key(function, raw_inputs)` still decides activation
identity. It collapses UNDEMANDED inputs to their convergence class, using the
`InputDemand(fn)` fact to decide which slots may balloon and the `Recursive(fn)`
fact to decide whether the collapse must be bounded for an ascent. `InputDemand`
is transitive: a slot this body hands unchanged to a callee carries that
callee's demand too, because the value that arrives decides which callee
activation is reached and therefore what this activation publishes (fz-kdt.183,
[`type-specialization`](type-specialization.md)). It carries a second axis
beside that one: a position the body RETURNS, and the recursion does not supply,
is kept as well, because an activation publishes ONE return and two callers
sharing a key would share it (fz-kdt.199).

A NON-recursive body takes the same collapse without the bounds an ascent
needs: its callables keep their shape and its returned positions stay as the
evidence states them. Then it takes one erasure. A body
that never consumes callable identity -- never calls through a callable, never
constructs a lambda, and is not itself a capture-holding lambda
(`BodyKeying::consumes_callable_identity`) -- only TRANSPORTS the closures that
reach it, so `Types::activation_key_arrow` erases their BRANDS
from every non-dispatch slot: every same-shape lambda that travels through a
forwarder shares one activation of it, instead of dragging a private copy of
the whole library chain behind it (fz-6gb). What the value CLOSED OVER survives
the erasure, at every depth, brands inside captured closures erased by the same
rule (`closure[?](int)`, `closure[?](closure[?]((a1_p0) -> a1_r))`). That is
the whole difference between freight and meaning here: a body keyed at one
capture type grounds its callees' capture lanes to that type, so one key
holding two capture types would leave a choice only a runtime test could
answer, and a forwarder handed one lambda at an int capture and at a float
capture is a program that knows statically which is which (fz-kdt.127).

So a forwarder SHARES across lambda identity and SPLITS on capture tuple. In
this tree, over the 597 corpus fixtures and the 469 that reach a backend dump,
58 dumps differ from what the whole-literal erasure produced: 45 differ in key
TEXT only, 13 fixtures settle more executables and none settles fewer, five
lose dispatch nodes -- the key answers what a runtime test used to -- and four
gain ten between them. The gains are `enum_take_drop_split` and its `00420_`
twin, whose recursive core asks two real questions (the accumulator tag
`{:cont, _}` vs `{:cont | :halt, _}`, and which construction the reducer is),
the dynamic same-lambda witness, whose closure comes out of a `case` no key can
pin, and `callable_union_capture_containment`, rehomed on that same dynamic
shape because the key answered its old static body outright (fz-kdt.171).
Stdout is byte-identical on all three doors on every one of them.

Where a closure is built once over a union (`if flag, do: {:a, 1}, else: {:k}`
captured by one lambda), the walk keeps one activation per member, and the
dispatch over them carries one arm per member. Those arms share the lambda's
code word, so the word cannot separate them: a callable test loads a capture
only when the code matches and the annotation does not settle it, and then asks
the held value each arm's question. The kind byte every capture slot carries
makes that read independent of the layout the construction stored (see
[dispatch-matrix](dispatch-matrix.md), "ADMISSION on this axis").

Identity-consuming bodies still split into distinct semantic activations. That
semantic split is not, by itself, a claim that the native machine code must be
distinct. `NativeProgram` retains an `ExecutableKey -> FnId` entry for every
activation and shares physical sibling CPS graphs only after native lowering
has made the observable distinction explicit. In particular, a captured
callable carried as `ValueRef` and used only as the callee word of an indirect
call may differ in rich semantic `Ty` while producing the same native graph.
The graph comparison does not erase direct callees, closure-construction words,
ABI layouts, effects, captures, or any type attached to another use. Thus
grounded direct calls remain specialized while boxed calls can share code
without merging activation or construction identity (fz-kdt.163).

The split is by capture TUPLE, so it separates two lambdas with different
capture tuples as readily as one lambda at two capture types --
`spawn/1` keys `closure[?](pid)` apart from `closure[?](pid, int)`, and the
capture-free `Enum.all?/1` wrapper apart from the capturing `all?/2` one. Six
of the thirteen fixtures whose inventory moves are the same-lambda shape this
erasure exists for; the other seven are that different-lambda population.

The context-free key therefore retains the capture tuple unless flow-sensitive
evidence proves that layout cannot become observable (fz-kdt.169). Whole-tuple
and arity-only erasure lose dispatch-free static grounding: after brand erasure
the key cannot know same-lambda from different-lambda values, and the static
same-lambda witness needs one-slot `int` and `float` capture layouts to key
separately or else leave their choice to runtime. Three-door behavior remains
correct under the measured alternative. This is a conservative
correct-by-construction and performance law, not a proof that every possible
tuple component is universally necessary.

A measured flow-sensitive alternative added capture-layout relevance as a
fourth component of the existing `InputDemand` fact. It safely recovered six
executables, but added 3,173 work-graph applies across 478 backend-producing
fixtures while removing only 89 product evaluations. The deterministic
comparison and complete mover classification are recorded in
[`fz-kdt.169-capture-key-proof`](../measurements/fz-kdt.169-capture-key-proof.md).
The recurring read/join/transform cost is disproportionate, so that component
was rejected and capture relevance remains implicit in the retained tuple.

List-family convergence is coarse at the key exactly where the slot is
FREIGHT. On a slot both `InputDemand::forwarded_dispatch` and
`InputDemand::returned` leave at `Ignore`,
`Types::convergence_class_at` maps every list family reaching it to one
addressed class, so `[]` and `list(t)` share one recursive identity there (and
their union already reuses the `list(t)` identity). On a slot demand REACHES,
`convergence_collapse_list_shape` keeps the element instead, at every depth, so
`empty_list()` does not converge with `list(t)` and two callers whose lists
differ in their element key two activations apart -- which is what stops one
caller's return from being published as the join of both. The precise caller
evidence remains in `ActivationInputs(key)`, so clause reachability is decided
by evidence, not by downstream code rebuilding a more precise key.

A record is coarse at the key where demand finds it unread. A position both
axes leave at `Ignore` that is itself a record -- a struct or a map literal's
field set -- keys as the map class (`convergence_collapse_ignored_leaf`), on
both key paths, so `%Point{x: 1}` and `%Size{w: 2.0}` handed to a body that
never reads them share one activation. A record nested inside freight
structure keeps its fields. A key whose every input is already its own key
skips demand (`Types::probe_keys_as_itself`), and a ground record counts as
its own key there: collapsing it only where demand was going to be derived
anyway saves activations, while deriving demand for a record's sake costs
more than it saves. A record is ground when no field holds a literal atom,
the one literal family the types have (`Types::widen_literals` leaves it
unchanged). The two records above are not ground: the fields they leave unset
hold the atom `nil`. `%Point{x: 1, y: 2}` and `%Size{w: 3, h: 4}` are ground,
so the same body keys them apart.

So today:

```text
key.input     = canonicalized identity and current body input
ReturnType(a) = current return approximation
Settled(...)  = scheduler-level proof that downstream work may rely on it
```

That is not yet the final semantic shape, but it is the current code shape and
the basis for the remaining type-system tickets.

## Ownership boundaries

- `SeedRoot` owns `RootEntry(root)` and seeds the entry `Activation` and
  `Executable` demand facts.
- `SeedActivation(a)` owns `Activation(a)`/`ActivationInputs(a)` for the
  activations the runtime-demand frontier minted from a callable surface which
  no analysis walked and no caller claimed. It reconstructs the input row from
  the key's own arrow, so `World::demand_fact_producer` routes a demand to it
  only while `ActivationInputs(a)` has no publisher and the key has no seat
  (`World::seed_activation_producer`). A key a caller discovered, and any
  seated key, is the caller's to publish and to withdraw.
- `AnalyzeActivation(a)` owns `ActivationAnalyzed(a)`, `ReturnType(a)`,
  `CallSiteTargets(...)` for followed callsites, and any callee demand facts it
  publishes; it publishes an edge for every followed callsite it reaches, so an omitted
  edge is withdrawn by any conclusion, while an omitted `Activation` is
  withdrawn only by a rebased one. It
  schedules no follow-up job of its own: publishing `Activation(callee_key)` is
  a recorded need, and `World::demand_recorded_needs` demands the callee's own
  first `AnalyzeActivation` the moment that completion is applied. When its
  OWN `Activation(a)` is absent -- nothing claims `a` -- it concludes on the
  recorded read and re-lists its standing claims, rather than waiting on a
  producer that no longer exists for it.
- `World::demand_recorded_needs` is the sole site that turns a published
  `Activation(key)` into a demanded `AnalyzeActivation(key)`: there is no
  separate standing-demand set alongside the scheduler to maintain, since the
  need is read and discharged in the same step it is recorded, not carried
  forward for a later sweep to find.
- Product artifact producers own request-local `ProductValue`s in
  `PullSession`, not scheduler facts. They wait on settled semantic facts by
  exact key and must not publish activation facts or schedule follow-up jobs.

## Module facts at the walk's gates

`ModuleDefined(m)` means m's body has been scoped and published;
`ModuleInterface(m)` means m's exported callable surface is available. The
semantic walk consumes NO `ModuleInterface` facts, and that is correct:
names resolve during body lowering (which does consume the interface), so by
the time the walk runs, every callee is already a `FunctionId`. The walk's
remaining `ModuleDefined` gates are all body readiness or demand
bootstrapping, each carrying its verdict in place: the protocol gate exists
to make `DefineModule(protocol)` publish `ProtocolDispatch`; the
runtime-module gate loads defimpls that registration alone implies; the
unresolved-function gate produces a held `FunctionId`'s definition. Protocol
call targets gate per FUNCTION (the same `wait_for_unresolved_function_module`
the direct-call path uses) — the old `ModuleDefined(owner_module)` wait
re-serialized every protocol call behind whole-module scoping and was
removed as over-waiting.

Entry planning is gated the same way. `PlanEntryDispatch(f)` asks for
`FunctionDefined(f)` and the exact `TypeDefined`, `StructDefined` and helper
`GuardDispatch` facts f's clause heads name. It does not wait on
`ModuleDefined(f's owner)`: the wait was there, and nothing ever read its
value. A plan settles whether or not that aggregate exists, which is what
`entry_dispatch_settles_without_its_module_aggregate` records.
