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

Each publication is one `ActivationInputRow`: columns that arrived together
from one call analysis and may only be read together. A row also carries `entry`, one `MapReach` per column: what the
column's value admitted where the caller passed it, before any narrowing (see
[exceptions](exceptions.md) for how a map update or a field read reads it). Rows that merge by
equivalence, dominance, list fusion or a rung's climb join their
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
also requires equal free-var sets and containment of the closure-literal arrow
SHAPES, because `types::emptiness::func_clause_empty` decides a closure-literal
arrow from `fn_id` and captures alone and would otherwise let a template row
absorb its own ground instances. The relation's own doc records that its
termination argument is empirical, not proven.

`ActivationInputAlternatives` stores the whole antichain as `members`, and
analysis reads each member as its own row; there is no count past which rows
merge. What keeps a recursion's rows few is the recursion's own shape. A row a
function sends into its own cycle (`World::reach_returns_to(callee, caller)`)
is a RUNG: `ActivationInput::rung` and `ActivationInputRow::rung` hold a `Rung`,
which names the caller, the callsite the row went through and the row's
ORIGIN, the row from outside the cycle its chain started from. Each call a walk
emits carries the origin of the row it was walked from
(`ActivationInputRow::origin`: a rung's origin, or the row itself when it came
from outside). A new row on the same rung is the next iterate of the rung
before it: it takes that rung in (`ActivationInputRow::climb_from`, a
column-wise union with the entries joined), folds each column where it repeats
the rung below (`Types::clash_fold`), and takes its place. So a chain holds one
row per in-cycle callsite however many shapes the recursion builds: a decoder
that pushes a frame per `[` sends one stack row through that callsite, not one
per depth, and a value nested one list deeper on each step closes into one
recursive type
(`a_rung_that_nests_its_column_deeper_on_each_climb_folds_into_a_recursion`).
The fold against the activation's joined column
(`fold_clashes_against_standing_row`, `fold_joint_step`) judges growth across
callsites together. Rows through different
callsites stay apart, so a frame and the payload pushed beside it reach the
next call together (`compiler2_recursive_callsites_keep_each_payload_with_its_frame`).
Rows with different origins stay apart too: a function entered with two rows
from outside climbs two chains, and no row pairs one chain's column with the
other's (`rungs_from_different_outside_rows_stay_separate_rows`,
`analyze_activation_preserves_real_rows_without_publishing_their_cartesian_blend`).
A rung names its caller, so the rows a callee reads from every publisher
(`join_all`) keep their rungs. Rows from outside a cycle are never merged by
count
(`rows_from_outside_a_recursion_stay_apart_however_many_there_are`).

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
return evidence by join, call emissions by coalescing). A clause one input row
reaches is reached by the rows of its outcome node: one when what reaches it
differs in one input -- `other` after `%{b: b}` is reached by non-maps and
by maps that may lack `:b` as one row, their union -- and several when it differs
in two, as
`(:b, :x)` and `(:a, :y)` do. It is analyzed once per row (a path) and judged
over all of them: a call whose callee's `@spec` refuses it is a
`spec/violation` only when every path refuses it, since the clause body serves
every path at once. A surviving path drops the refused alternatives' claims. A
read of a field no tuple of the argument has is a claim of the path that makes
it, judged the same way: a two-field match over a value of several shapes walks
the rest of the body once per shape, and a read that fails on some shapes and
answers on another is left to run time (fixture `02423`). The paths that fail
at one read share one claim, so the read is reported once, naming the union of
their tuples. A definitely non-map base also records a claim after joining the
scopes that reached the read. Each activation replaces its claims when it reruns.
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
original pairs to the body. The same projection logic follows tuple fields,
struct fields, map values and list cells through mixed paths, constraining the
original input to each alternative. A union of maps splits into one alternative
per map clause, as a union of tuples or lists does
(`Descr::projection_alternatives`): `f(%S{k: k, v: v})` of
`%S{k: :a, v: :x} | %S{k: :b, v: :y}` supplies the pairs `(:a, :x)` and
`(:b, :y)`, never `(:a, :y)` (fixture 02487). A shape less a pattern of several
fields is one alternative until a clause reads more than one of those fields;
then it is one for each way to miss the pattern (`Types::alternatives_read_at`):
after `f(%S{k: :a, v: :x})`, `f(%S{k: k, v: v})` of `%S{k: :a | :b, v: :x | :y}`
supplies `(:b, :x | :y)` and `(:a, :y)`, never `(:a, :x)` (fixture 02489). A
pattern that also tests a field the clause does not read splits nothing: a value
can miss it there, so it says nothing about the fields read. A single varying field and bindings of independent inputs
leave the input rows unchanged. This happens after the `PatternDispatchPlan` has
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
does not survive its group of paths (`Paths`) is dropped when the walk concludes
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
caller's argument is strictly wider than the target's input (the entry walk's
`direct_call` and `closure_call` mark it, `merge_call_targets` ANDs it
across observations of one target), and `proven_refusals` skips such a target,
so a call is doomed only by targets that take exactly what was sent. A protocol
dispatch on an `any` receiver therefore reaches its impls by narrowing, and an
impl that faults on its own kind does not doom the call.

One refusal is reported without that proof. An extern refuses a row that
overlaps its domain without fitting whole, and such a call has no run-time form:
the extern has no clause tests to sort the row's values. Its `Refused.partial` is
set where the `DeclaredRow` is an extern's (`is_extern`) and `takes_some` of the
row (`AppliedFunctionContract::overlapped`), and `proven_refusals` reports every
held partial refusal, whether or not every path into the call faults. A closure
that is one of two a call may reach is refused for it (fixture `02403`). A row
disjoint from the extern's domain is not partial: it raises at
run time and is reported only when proven. Call target selection alone
cannot distinguish an unconditional invocation from one in an optional branch
(fz-5bq.12.1). Within one row's walk,
every control-flow entry is visited once per distinct delivered scope: an
`if`/`case`/`cond`/`with` construct's shared resume entry answers once for
each scope an arm reaches it with, not once per arriving arm, because every
recorder the walk fills is itself a lattice join and a repeat visit with the
same scope records nothing new. Clause reachability reaches each dispatch node
once, in one forward pass ordered by `DispatchJoins`. A node's state is rows,
each a root input `Ty` per input and subject-indexed empty/cons list-shape
evidence; a join merges rows that differ in one input and keeps rows that
differ in two apart (`.agents/docs/dispatch-matrix.md`). Edge proofs refine
the inputs and list-shape evidence. Each plan-owned `SubjectId`'s type is projected
fresh by following its `SubjectSource` recipe from the inputs, not cached
independently. List-shape evidence rejects contradictory paths without widening
one list position's observation into another's type. The result names sorted
reachable outcomes with the rows each is reached with, and the rows that reach
graph failure, on which the walk enters the dispatch's miss entry; it does not
publish a fact or consult `World`.

The walk enters an arm with the dispatch's inputs narrowed to the arm's row,
and with the values the body built an input from narrowed too. A `case` on a
tuple literal records the values the literal was built from
(`ControlDispatch::input_items`, recursively for an item that is itself a
tuple literal), and each is narrowed to its field of the row
(`narrow_built`). So in `case {x, y} do {:ok, _} -> ...; {_, :e} -> ...;
_ -> ... end` with `x` `:ok | int` and `y` `binary | :e`, the second arm
sees `x` as `int` and `y` as `:e`, and the third `x` as `int` and `y` as
`binary`, as Elixir's checker types them (fixture 02531).

## Executable demand is local semantic output

`AnalyzeActivation(a)` follows `a`'s reachable clauses, infers value and return
types, and publishes semantic outputs. Each path answers a `PathResult`: a
value, a value so far, or the reason it has none (see *What a path through the walk answers*).

One analysis may walk its body more than once. After a walk, `CallJoins::of`
asks which of the rows each call gives a callee are one arm
(`dispatch-matrix.md`, "The arms of a call"). Where rows join, the body is
walked again with them keyed by the joined inputs, and only the walk that joins
nothing new publishes.

A pending callee is different: `prepare_function_call` asks `World::answer_use`
how to read the callee's `ReturnType`. A partner — the caller itself, or a
callee already waiting on the caller — is read current, so mutual recursion
cannot deadlock. What it gives is always open (`partner_return`): it is still
deriving that answer together with the caller, so a value it gives is a value
so far, even one it published as whole before the two were partners. Any other callee is read once it concludes; until then the
call is `Unknown(Awaited)`, a wait on the callee's own completion, and the
walk holds the value it would have delivered as unknown (`Held::Unknown` in
`SemanticValues`). An unknown value has no type, not even a provisional one,
so no reader can mistake it for evidence. A step that reads it cannot work out
what it makes, so what it makes is unknown too. A call handed one cannot be
resolved: it is reached, publishes its edge unresolved rather than naming a
target, waits, and the walk goes on past it, so one run still reaches every
other independent call site in the body. A dispatch cannot go on that way: it
picks its path from its subjects and its pins, so one that reads an unknown
stops the walk with `Unknown(Awaited)`. An unknown that is returned answers
`Unknown(Awaited)` too, never a value. Reaching an unknown on any path this activation's return
depends on withholds the whole return (`reached_unknown`, below) — unlike
an `Unknown` for any other reason, which ends the one path that produced it.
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
- **Not known — `Unknown`, subscription retained.** The call has
  no evidence *yet*.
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
  whose parameters still carry variables is not left unknown.
- **Named and unnamed together — both answers.** Each clause of
  `callable_clauses` is one callable the callee may be: a closure literal, or
  a function no clause names. A meet folds a surface into a literal's own
  arrow at construction, so no clause is a view of another, and a union is
  never read as a meet: in `(integer -> integer) | λ` the arrow is another
  function the value may be.
  A callee with both kinds resolves to the literals' targets AND an unnamed
  answer (`answers_unnamed`) that joins the call's return, and lowering calls
  it through the seam, since `callee_check` is not `Proven` while an unnamed
  alternative stands.
- **A dynamic edge — earned `any`.** The narrow case: a callee type that is
  GROUND and carries *no* matching closure-shaped clause and no declared arrow
  with a ground return, so at runtime it really could be anything.
  `callee_is_a_dynamic_edge` is the predicate, and it is `!has_open_vars`: a
  closure literal's own argument and result variables are its binder, which
  nothing instantiates, so a callee that may be any function but one written
  beside a literal (`any ∨ λ`, or any value but `:keep` ∨ λ) is ground.

### Who enters a function that travels as a value

A closure's parameter is unknown until a call says what it is passed. A closure
put in a list, a map or a tuple no longer shows its calls at the place that
builds it, so the compiler follows the value to them. In

```elixir
h = fn x -> is_integer(x) end
h.(1)
[g | _] = [h]
g.([1, 2])
```

the value `h` reaches two calls, one with an integer and one with a list, and
the function is built for both. What one call passes says nothing about what
another does: built for the integer alone, `g.([1, 2])` would answer `true`.

Some functions also reach code the compiler does not see. One that is sent in a
message, thrown, or shown in an error may be called by code the compiler never
sees, with anything. For such a function a parameter that is still unknown is
`any`, so `send(self(), fn f -> f.(1) + 10 end)` gets a body for `f = any`, in
which `f.(1)` is a dynamic edge and answers `any`.

`UnseenCaller(owner, value)` says who enters the callable `owner` builds at
`value`. `DeriveUnseenCaller` answers it by following the
callable forward from where it is built: into the tuples, lists, maps and
captures that hold it, into the functions it is passed to, and back to every
caller that gets it returned (`ReturnReceivers(E)`). `ExecutableFacts::value_flow`
is the map of one body the walk reads. It answers `MayEnter` as soon as the
callable leaves:

- through a whole-value argument of an extern that does not say it borrows
  (`send/2`, `Process.exit/2`, `throw/1`, `exit/1`);
- as an input a failing dispatch shows in what it raises;
- as the callee or an argument of a closure call whose callee is not proven
  (`callee_check`): the call cannot say which function it enters, and one it
  refuses is held by the error it raises;
- through a call that crosses a provider boundary.

An extern that says it borrows (see
[externs](externs.md#a-call-that-only-borrows-its-arguments)) hands what it was
given back at most in its result, so the walk goes on through what the extern
returns. A callable returned by a callable that is
itself followed goes wherever that one goes. A captured callable leaves only if
the body that captured it lets it out.

When the walk runs out of places it answers `OnlyInView` with the calls it
passed on the way. For each it takes the argument types from the call's own
settled targets, which are the versions of the function the call was analyzed
against. Closures written at one place share their function, so a call counts
only when its target takes what this closure captured. A call whose types a
wider one covers is left out, since the entry built for the wider call takes it.
The answer holds for the program as it stands, not for good: the walk is
subscribed to every fact it read, and runs again when one of them moves.

`DeriveRuntimeDemand` asks only about a callable that has a parameter no visible
call typed. `OnlyInView` replaces the surfaces that hold one with the calls
found. `MayEnter` keeps them, and `entered_at` is the one place such a parameter
becomes `any`. Where no call was found at all, it stays unknown.

The walk ends a path at a call that never returns, so it gives the call's
result no type. `project_executable_facts` records that result as `none` where
the settled callsite's return is `none`, which is only where the call is proven
never to return (see *Settled code reads a proof or a value*). A structurally
retained resume entry then has a truthful bottom payload type, without
manufacturing `any` or pretending its unreachable body can execute.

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

The unknown/earned line matters because `ReturnType` and the value-type join are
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

A named call can send inputs before the callee has a lowered body. It needs the `FunctionContract` that refines the surface (only for a function
that declares one — `World::function_declares_contract`) and the facts its
activation key is built from (`Recursive`, `InputDemand`, via
`World::require_activation_key_facts`). `require_callee`
registers both in one pass at each of the three resolve sites, before either
is consumed, so a caller that holds neither blocks once rather than a rung at
a time ([`fact-engine`](fact-engine.md), *One block per prerequisite set*).
For a constructed list, `refine_inspected_list_arguments` waits for
`EntryDispatch` at the call site to determine how much of the list to
reconstruct. An unreachable clause never requests that plan.
`refine_function_call_surface` is then pure contract APPLICATION: it cannot
block. `prepare_function_call` keys the activation purely too, but then asks
`World::answer_use` for the callee's `ReturnType`; that ask may register a
wait rather than a read (`AnswerUse::Wait`), so the CALL can withhold the
caller's own return while the surrounding keying step itself never needs a
prerequisite ladder of its own: `require_callee` already
secures everything the key is built from, in one pass, before either
function runs. A provider boundary names no compiler2 activation, so it asks
for no keying fact. It is a function whose module has no source in the program,
and only source declares a contract, so no contract refines or rejects a call
of it, and its answer is the earned `any`. `require_callee` is the one place a
call asks which of the two its callee is (`CalleeShape`).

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
  This is NOT a provider boundary and NOT an empty target list. It carries what
  the call answers all the same (`CallSiteAnswer`, a `PathResult`): the value
  the callee's type names, a proof that the call raises, or why nothing is
  known. `CallSiteMap` and `CallSiteTargetsMap` keep the targets a resolved
  answer named, so an unresolved round narrows nothing. The call takes the
  round's answer. Each kept target keeps its own, but one that names an
  activation was not asked this round, so it is open again (`PartnerRead`) and a
  proof it gave does not outlive the round. A
  permanently-`Unresolved` edge on a COMPILING program is a standing state
  since fz-kdt.130: a mailbox-delivered callable's callsite settles with no
  summary at all (measured: five such callsites across the two mailbox
  fixtures, behind the settled gate, all three doors correct) — and the
  carrier rule below is exactly what lowers that population as live indirect
  calls instead of misreading the missing targets as a dead call.
- **`Resolved`** — the targets. A provider-boundary target is a resolved edge
  whose `CallTargetEdge::activation` is `None`, because a boundary names no
  compiler2 activation.

When the rows of one callsite merge, what they answer joins as any paths join,
whether or not a row named a target, so the callsite's return agrees with the
value type its rows produce (a bracket read that reaches a map row answering
`any` and a list row resolving to a function returning `binary` settles as
`any`). A callsite whose only rows name no target stays `Unresolved`.

Because the walk publishes unconditionally, the analysis's SILENCE about a
callsite is knowledge — the walk no longer reaches it — and its edge
withdraws. `World::preserved_analysis_claims` therefore carries no callsite
kind; only `Activation` still rides preservation (fz-kdt.69.2).

`World::callsite_summary`/`callsite_targets` answer the one question lowering
and demand ask — did this callsite NAME targets? — so they read `None` for an
absent edge and for an unresolved one alike; `World::callsite_resolution`
hands back the published answer itself.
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
A closure built here lays out each capture from what its targets read of it
(`local_callable_layout`): a closure that is only called directly carries
nothing of a capture no target reads, as an entry is handed only the captures
it reads, while a first-class closure keeps every capture whole. In
`fixtures/02499_a_closure_called_directly_holds_only_what_its_target_reads.fz`
the direct closure captures a callable its target ignores, built in an entry
that was never handed it, and carries nothing of it.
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
read, a concluded one, or a wait that leaves the call `Unknown(Awaited)`).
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
(the jobs about its executables retire too when its key leaves a slot to its
cycle that no evidence supplies: `Job::lacks_its_claim`),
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
(`ActivationMap::define_return`) keeps a `PathResult` and joins each round's
value by union (which preserves closure identities). It reports `changed=false`
for equal joins (equal ids: a recursive return joined with evidence it already
holds keeps its id, see [`type-world`](type-world.md)). A round without a value
never takes the standing one away. Whether the return is open, and why, is what
the newest round says, since a round walks every path. A reader has to read
again when the value moves, and when a closed return opens, because it took that
return for the whole (`PathResult::superseded_by`). A return that closes with the
same value moves no revision: its caller is open for it, and
`World::conclude_return` reads the callee as it is by then. Another reason for
being open moves none either. Only a rebased publisher replaces — within an epoch the return can only
ascend, which is what makes the iteration converge on every schedule. Before the
join stores, the clash rule folds a type that repeats itself at the slot where
it grew (`Types::clash_fold`, [`type-specialization`](type-specialization.md#the-clash-rule));
the same fold runs on each activation's evidence rows in
`World::normalize_contributions`. The clash fold ends the ladders that nest a
constructor in itself. A ladder nothing folds is climbed rung by rung to its
end: no count of ascents refuses a program (fixtures `02420`-`02422` climb 17,
40 and 20 rungs, one atom or one tuple constructor a rung). `CallSiteSummary` and its
`CallTargetSummary`s carry `return_ty: PathResult`, so a mid-ascent record says
why it has no value yet, or why its value may not be all.

`CallSiteTargets(a, callsite)` is the membership signal: each edge carries only
callee identity plus the selected activation key, so surface/return type ascents
do not bump the revision that reachability readers subscribe to.
`CallSiteSummary(a, callsite)` remains the semantic call boundary, held as world data
rather than published as a fact: its readers wait for `ActivationAnalyzed(a)` to settle. Its
target list is keyed by callee identity: repeated observations of the same
callee join their surface inputs and return evidence before artifact/native sees
the fact. The summary does not synthesize a new activation key while joining;
activation demand remains owned by the separate `Activation(callee_key)`
publications from local semantic analysis. Downstream products consume that
already-joined boundary surface instead of rediscovering or deduplicating
semantic targets.


An activation can prove that no input reaches a direct tail call even if its shared dispatch still names the containing entry. It records the control-entry ID in `unreachable_call_tails` only when all analysed paths to that call prove it unreachable. Executable projection preserves the entry and its preceding steps, replaces the tail with `Unreachable`, and rebuilds the body tables. A missing or unresolved call target without that evidence follows the normal diagnostic path.

## Artifact products wait on exact facts

The product path consumes settled facts directly. For one executable `E`,
`MaterializedExecutable(E)` waits on settled `ExecutableFacts(E)`, settled
`ReturnType(E.activation)`, `RuntimeDemand(E)`, the
transport positions required by the local body. The shared fact already carries
the analysis, the concluded return, lowered body, entry dispatch, and exact
callsite summaries, so materialization neither rereads nor reconstructs that
projection. It takes nothing from `ReturnType`: asking for it makes a drain
settle the analysis that `DeriveExecutableFacts(E)`, not yet started, is gated
on.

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
targets. First-class surfaces name one exact
`CallableConstructionTargets(owner, value, surfaces)` fact, asked of every
surface together because which of them enter one body turns on them all (see
`dispatch-matrix.md`, "The arms of a call"). A callable entered at one surface,
named by a call, enters the body that call names and asks for no such fact.
Only a surface whose input count is the producing lambda's own arity counts: a call of n arguments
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

The job sends anything at all only while its demand is owned
(`World::runtime_demand_owned`): an ask reaches it from outside its call cycle,
directly or through the asks of other members of that cycle. Activations that
share a `cycle_entry` (the seat's entry, or the activation itself when it holds
no seat) are one cycle group, and an ask from a `DeriveRuntimeDemand` of the
same group is an inside ask. Inside asks alone own nothing: an edit can leave
behind a cycle whose members only ask each other, and such a ring would
otherwise keep itself alive. The walk reads `RuntimeDemandInput` of every
member it looks at. That store is grouped
(`ContributionMap::grouped`, built by `world::runtime_demand_asks`), so a
member's fact also moves when its first outside ask arrives or its last one
leaves, and, while it has none, when an inside ask arrives or leaves: an
owner can arrive asking for no more than the cycle already asks, and its
readers still hear it.

Each formula conclusion owns a complete forward contribution set. A wait-free
conclusion atomically replaces that publisher's exact target contributions, so
omission retracts only that publisher. A blocked run extends without recanting
prior evidence. Provisional requests stand on the caller's reads. Only a
conclusion with outgoing requests traces which calls consume each result
(`result_consumers`). For `consume(produce(x))`, the request to `produce`
depends on the input demand of `consume`. Each final request records its
own dependencies through `split_runtime_demand_sends`.

Exact target activation keys retain capture/surface correlation;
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
stored value   either a proof that a never returns, or a return nobody knows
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

The third line is why the empty claim cannot simply be withheld until a value
arrives: a function that never returns settles without one, and the reason
stored in its place says so. `DeriveExecutableFacts` waits on the settled fact,
asks `World::conclude_return` what it says, and keeps the answer as
`ExecutableFacts::concluded_return`. The artifact producer and the transport
jobs read it there; the transport jobs do at three positions and, finding no
value, take the bottom layout (`jobs/transport_layouts.rs`: `ExecutableReturn` and a
tail call's `ReturnPayload` take `bottom_transport_layout`; the callable-owner path in
`jobs/transport.rs` treats them as unreachable). `ConcludedReturn` has no
unknown, and no facts are made for a return nobody knows, so no layout can
mistake one for a return that never comes. An absent fact could never carry that: nothing
claims it, so it can never settle.

## What a path through the walk answers

The entry walk (`EntryWalker` in `jobs/semantic_entry_walk.rs`) answers each
path with a `PathResult` (`semantic.rs`), not an `Option<Ty>`. It runs on
`walk_entries` (`entry_walk.rs`): entering an entry applies its steps, and the
visit then waits on what its tail enters -- the entry a value or call delivers
to, an `if`'s arms, a decision's or a receive's arms one path at a time, a
`try`'s body and handlers. The walk table records every entry reached.
A body's length and nesting cost heap space on the walk's own stack.

When exactly one dispatched path starts the walk, the first entry owns
a `LinearScope`. Lowering numbers the body's values from zero, so
`ValueMap<Held>` can look up a binding directly by number. A delivery
to a resume entry with one incoming delivery and no incoming branch
moves this table into the next entry. Only the delivered input and the
entry's own definitions need checking for the type summary.

For example, in `{f(), g()}` the result of `f()` stays in its slot
while the walk resolves `g()`. A result the walk still awaits occupies
its slot as `Held::Unknown` and supplies no type to the summary.
A delivery clears integer literal evidence, which belongs to the entry
that wrote it. The evidence of what a narrowed value admitted on entry
stays with that value.

A branch, a join or multiple starting paths require exact scopes.
One incoming edge can still carry different rows. A `ProjectedScope`
holds only the input, parameters and captures in a sorted map. A dispatch
arm narrows the inputs it inherited, and the values a `case` built its
subject from (`narrow_built`), in this scope. An arm therefore
needs space for its own names even when the body has thousands of values.
The walk checks the whole local scope after applying the steps. Only a
projected scope can key an answer and its claims in the walk table.

| Answer | Meaning |
| --- | --- |
| `Value(ty)` | every path that returns gives a `ty`, and each callee it passes on is whole too |
| `ValueSoFar(ty, why)` | some paths gave `ty`, and at least one is open |
| `Unknown(why)` | no value yet; a fact the walk needs is absent and may arrive |
| `NeverReturns(why)` | the path provably does not return |

The reasons:

- `UnknownWhy`: `ClauseInputShort`, `DirectCallOperand`, `ModuleValueOperand`,
  `ClosureCallOperand`, `DispatchOperand` and `DeliveredValue` (an operand or
  input with no type in scope); `PartnerRead` (the callee's own return is open, or
  not there yet; the callee holds the reason); `CalleeTypeOpen` (the callee's type still has
  open variables, so no target can be named); `ExternWithoutContract` (an extern,
  which has no body, may take the arguments it was sent, but its declaration
  names no result for them); `Awaited` (a wait is registered that will wake this
  run: a callee has not concluded, or a dispatch's input content is still
  unknown, and the run withholds its return).
- `NoReturnWhy`: `Unreachable` (the lowered body says control never gets
  here); `NoImpl` (a protocol call no implementation provides); `NoTargets` (a
  resolved callee list that came out empty); `ContractRejects` (an extern whose
  declared domain takes none of the values it was sent, so the call raises
  whenever it is made); `CalleeNeverReturns` (the callee provably never
  returns);
  `NoPath`, which names three things: no
  clause of the body reached, a dispatch or receive with no reachable arm, and
  the empty fold (the seed of every join).

`join_path_results` joins two paths. Their values join by union. The join is
open while either side is, and it is `NeverReturns` only when both sides are:

```text
Value(1)           with  NeverReturns(_)        ->  Value(1)
Value(1)           with  Unknown(PartnerRead)   ->  ValueSoFar(1, PartnerRead)
NeverReturns(_)    with  Unknown(PartnerRead)   ->  Unknown(PartnerRead)
```

So a join never claims "never returns", nor "this is all it returns", while some
path may still answer. Of two reasons for being open one is kept
(`UnknownWhy::joined`), and two facts decide which. `Awaited` is kept before any
other, because the wait ends with the run made again. `PartnerRead` gives way to
any other, so an answer that is open for `PartnerRead` waits on callees and on
nothing else. Between two other reasons the choice is arbitrary, and the one whose
name sorts first is kept, so the answer does not depend on which path was joined
first. Several targets of one call join by the same rule, and a call that
is open for `Awaited` hands no value on (`deliver_call_return`).

What an open answer allows depends on who reads it. The walk, and every reader
in the middle of the climb, goes on with `PathResult::value_so_far`. A call that
answers `ValueSoFar` hands its value to the rest of the path, and what the path
answers is open for the call's reason (`deliver_call_return`). A call takes from
its callee the value and whether it is open, but not why
(`PathResult::as_call_return`). What each function stores once it is settled:

| Function | Stores | Concludes |
| --- | --- | --- |
| `def sum([]), do: 0` / `def sum([h \| t]), do: h + sum(t)` | `ValueSoFar(integer, PartnerRead)` | `integer` |
| `def spin(x), do: spin(x)` | `Unknown(PartnerRead)` | never returns |
| `def choose(0), do: :ok` / `def choose(x), do: spin(x)` | `ValueSoFar(:ok, PartnerRead)` | `:ok` |
| `def outer(x), do: choose(x)` | `ValueSoFar(:ok, PartnerRead)` | `:ok` |

`Value` is the whole return, but only a settled one is final. While the program
is being derived, a caller can be the first to pass its callee some inputs, and
then it reads an answer that is not about them:

```fz
def go(f, n) do
  case f.(n) do
    {:halt, a} -> a
    {:cont, a} -> go(f, a)
  end
end
def run(f, n), do: go(f, n)
```

With a callback that always halts, `go/2` answers `Value(integer)`. When `run/2`
then passes one that can continue, it stores that `Value(integer)` in the same
run that hands `go/2` the new row. None of these survives to settled code. The
new row queues `go/2`, and `run/2` is not settled until `go/2` has answered for
it. When that answer opens `go/2`'s return, or moves its value, `run/2` is woken
and answers again; when it does neither, `run/2` was right.

The reason itself is not copied. Around a cycle each member would read it back
from the next, and it would stand after the member that gave it had answered.
Settled code reads neither an unknown nor a value so far; it asks for the proof
below.

`ReturnType`, a call site's return and each of its targets' returns store the
`PathResult` itself, so whoever reads one learns whether a value is missing
because nobody knows it or because there provably is none, and whether a value
is all of it.

## A call cycle with no way out never returns

`none` is a conclusion, so a return is only `none` where something proves it.
Most proofs are local: the walk sees the reason in one body. A loop is not:

```fz
def ping(n), do: pong(n + 1)
def pong(n), do: ping(n + 1)
```

Each one reads the other mid-climb, finds no value, and stores
`Unknown(PartnerRead)`. Neither run can tell a loop from a partner that answers
later. The same holds of a loop with a way out: `sum/1` above is open because
`sum/1` is. `World::conclude_return` (`world/return_proof.rs`) is the only place
such a cycle closes. It answers for all of it at once, when a reader finds the
return concluded. It follows the call sites of `ping`'s last analysis to each
target whose return is open, and from there on in the same way:

| An activation reached | What it means for the proof |
| --- | --- |
| `Value` or `NeverReturns` | that path ends: nothing of the answer is open |
| open with `PartnerRead`, beside a value or not | follow its open targets; one already seen is the cycle coming back around |
| open for any other reason | no proof: this activation holds the reason |
| not settled | no proof: it may still move |

When nothing else is open, no open path ever answers more. A return with a value
so far is then exactly that value, `ConcludedReturn::Value`; one without is
`ConcludedReturn::NoBaseCase`:

```fz
def spin(x), do: spin(x)
def choose(0), do: :ok
def choose(x), do: spin(x)
```

`spin/1` is proven to end
nowhere, so `choose/1` returns `:ok` whenever it returns. Otherwise the answer is `Unanswered`, which names the
activation that holds the reason and the reason.

No stored answer holds the conclusion. The members of the cycle keep the open
answers they published, and so does every caller of the cycle. `NoBaseCase` is
not a `NoReturnWhy`, so a stored `PathResult` cannot hold it, and every reader
asks for the conclusion itself.
Settled readers ask behind the settled gate, where the members can no longer
move.

A proof is about every member of the cycle alike, and about each caller that
only passes the cycle on, while a settled program asks at every call that leads
there. So `ActivationMap::proven_closed` keeps the activations a proof covered,
and later questions about any of them read it. The proof stands on the answers
and the calls of the activations it covers. An `AnalyzeActivation` that completes
replaced both for its activation, whatever it found, so `World::complete_job`
drops the kept proofs there, when one of them covers that activation, and nowhere
else. A kept proof is read only while the asked return is settled, so none is
read while a function behind it is queued to run again. Each proof is announced
once as `fz.compiler2.return_type.closed`, with the activations it newly
covers. The artifact producer reports what it concluded of each executable it
makes as `fz.compiler2.return_type.concluded`.

## Settled code reads a proof or a value

`settled_callsites` (`executable_facts.rs`) turns each `CallSiteSummary` into a
`SettledCallSite`, whose returns are plain types. A value is its type, a proven
never-returns is `none`, and there is no third case. A call that is open for its
callees is proven whole by one proof over all of its open targets
(`World::settle_callsite`). Anything still open is the error
`artifact/incomplete-semantic-plan`, which names the caller, the activation whose
return is open and the reason. A caller of `spin/1` whose return was never
learned reads:

```text
compiler2 cannot compile `main/0` called with (): the return of `spin/1` called
with (int) is not known (unknown: clause_input_short)
```

No known program reaches this error. It guards the invariant that settled code
never reads an unknown return, and its tests publish the unknown by hand
(`world/return_proof_test.rs`).

`ActivationAnalysis::unanswered_callsites` lists the call sites that name no
target and are open. No callee can close one, so the first is that error.
`settled_return` asks the same of the activation's own return.

Settled code is made of the call sites in `ActivationAnalysis::callsites`, which
are those the last analysis resolved. A call site can stop resolving. Here the
callee is first the function `get(0)` returns, and then, once a message has
widened the return of `get/1`, any value at all:

```fz
def get(0), do: fn x -> down(x) end
def get(n) do
  f = get(n - 1)
  f.(2)
  receive do
    message -> message
  end
end
```

The call `f.(2)` then answers `Value(any)` and names no target, while its
stored summary keeps `down/1` with a return that is open. The site is in neither
list, so no code reads that return. For a site in `callsites` the call's answer
joins what each of its targets answers, so an answer that is whole has no open
target behind it, and proving the answer proves every return the settled summary
holds.

`none` is a subtype of every type, so a reader that asks whether a settled
return fits somewhere asks first whether the call returns at all.
`NeedContext::admits` (`callsite_needs.rs`) does: a call that never returns has
nothing to write into its caller's constructor.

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
fixtures while removing only 89 product evaluations. The recurring
read/join/transform cost is disproportionate, so that component was rejected
and capture relevance remains implicit in the retained tuple.
See the [capture-key comparison and classification](https://github.com/jallum/fz/blob/321411be7890554c9161e0559fba85d3e1fa707c/.agents/measurements/fz-kdt.169-capture-key-proof.md).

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
  seated key, is the caller's to publish and to withdraw, and its input
  evidence leaves with the caller's claim (`world::claims_a_rebase_drops`).
- `AnalyzeActivation(a)` owns `ActivationAnalyzed(a)`, `ReturnType(a)`,
  `CallSiteTargets(...)`, and any callee demand facts it
  publishes; it publishes an edge for every callsite it reaches, so an omitted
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
