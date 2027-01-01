# Dispatch Matrix

`src/dispatch_matrix` is the shared model for source-pattern and type-directed
dispatch. Function heads, `case`, `with else`, `try else`, selective receive, guard helper
dispatch, and protocol finite-union dispatch all build a `DispatchMatrix`,
compile it to a `DispatchGraph`, and let producer policy decide what a winning
outcome means. `SourcePatternRows` normalizes AST patterns into rows, but the
runtime decision graph for source patterns is owned by `DispatchMatrix`.

The model names four separate concepts so dispatch work does not grow new
subsystem-specific cascades:

- `Region` is the value-space question an arm asks of a subject: type,
  constructor shape, equality against a literal or pinned value, map-key
  presence, bitstring shape, or a guard predicate.
- `Order` is why an arm wins when regions overlap: source order, type
  specificity, or an explicit materialized order.
- `Outcome` is an opaque handle chosen after an arm wins. Pattern bodies,
  receive accept/reject behavior, protocol direct calls, fallthroughs, and halts
  stay outside the region model.
- `DispatchGraph` is the executable decision shape: tests route to nodes, and
  successful edges carry branch-local proofs and projections.
  Nodes are shared: every question of a clause leads its miss edge to the one
  node that tries the next clause. `DispatchGraphBuilder::build` records the
  graph's join set (`DispatchGraph::is_join`): the nodes two or more edges of
  reachable tests lead to. It also requires each test's targets to have
  smaller ids than the test (`DispatchGraphError::TargetNotBeforeTest`), so
  ascending ids order the graph from its leaves to its root. `trimmed` rebuilds
  through `build`, so a trimmed graph names its own joins.

  Every walker of a graph visits a node once. The native lowerings, the
  receive emitters and the reachability calculator share
  `dispatch_matrix::joins::DispatchJoins`: an edge into
  a join records the arrival's state and jumps to the join's block, made on
  the first arrival; after the root, joins are emitted from the largest id
  down, each in its block with the meet of its arrivals' states
  (`ArrivalState::meet`, which reads a walker's context: `()` for native,
  `Types` for reachability). Native's meet
  keeps a cached value (`DispatchState::values` and `binary_facts`) only when
  every arrival holds the
  same one, which makes it dominate the join. Native's walkers
  (`lower_dispatch_graph`: entry dispatch, control dispatch, call dispatch,
  callable-construction wrapper, guard dispatch, receive matcher) supply only
  how a `Fail` or
  an `Outcome` is lowered; `lower_dispatch_test` is the one test lowering.
  The code of a dispatch is therefore linear in its node count:
  `compiler2_native_a_guarded_clause_chain_is_lowered_linearly` holds it. The
  atom collector of the backend iterates `DispatchGraph::reachable`;
  redundant-row analysis asks the typed reachability calculator instead.

  A native arrival also carries what the dispatch has learned of a cursor's
  first field: whether it fits (`DispatchState::fit_answers`, by
  `FitQuestion`: binary, position, width) and the value read there
  (`DispatchState::field_reads`). A bitstring test whose first field does not
  fit leaves by its own block, so that arrival holds the answer no. An edge
  passes over every test whose first question its arrival answered no
  (`first_unsettled`), so a join is reached only by arrivals that agree and
  keeps the answer yes and the read. A clause that begins where the clause
  before it began asks no fit question and reads no byte again;
  `compiler2_native_a_byte_scanner_reads_its_byte_once` and
  `tests/binary_loop_price_test.rs` hold it.

A plan is syntactic and lane-blind. `Pattern::Tuple` always pushes
`tuple_arity`, and reachability prunes outcomes rather than questions, so the
plan says nothing about how a value will physically arrive. The lowerings decide
that: over a subject that arrives in lane form -- one lane per tuple field
rather than a heap struct -- `Region::TupleArity` is answered statically from the
transport shape, and a `ProjectionKind::TupleField` is a view over lanes already
in hand. Neither builds a value, and a statically settled question emits no
branch at all.

A projection that is not a view over lanes reads its value into one native
`Var` -- `TupleField`, `StructField`, `ListHead`, `ListTail`, `MapValue` -- and
that `Var` is typed when it is read: `project_subject` takes the subject's type
from the entry's input evidence and gives the field, element or value type within
it (`any` when the subject's type has nothing there). It climbs no further than
the nearest subject whose type is already known (`project_subject_from`): a
receive projector is entered with the roots its matcher answered with, not with
the message, so what it reads below a root is typed from that root
(`DispatchState::known_subjects`). A `DispatchState` is built with one type per input
(`DispatchState::new` asserts it): a clause dispatch takes the activation's
joined input evidence, an in-body dispatch and a dispatched call
(`lower_dispatch_call_tail`) the materialized types of the values they
question, a guard helper the types of
the expressions its caller hands it, and a receive matcher and a callable
wrapper the types their input parameters were born with. So a projection
that climbs to an input always finds that input's type. The state holds each
root as its `runtime_envelope`, the values the input can be at run time, as
semantic reachability does: a root typed by a type variable (`a0`, the
parameter of a function that arrived in a message) is any value there, so
the first field of a tuple it holds is `any`, not the `none` the typing
relation would project. The `Var` is the subject
of every test that follows and is handed to every clause that binds it, so it
keeps that type. A clause that learns more -- `is_atom(form)` having passed --
binds the narrower type to its own entry-block parameter, and the jump into the
block converts the value; the tested `Var` is never retyped. Every
`Var` native lowering binds is born typed: the three ways `NativeFnCtx` makes
one -- `emit_let`, `emit_let_many` and `typed_params` -- each take its type, and
`ty_of` reads it back, panicking on a `Var` that has none. The type comes from
what the statement makes: a constant's ground value, the fields of a tuple it
builds, the field of the tuple it reads, `bool` for a test, the row an extern's
contract answers, the executable's materialized type for a value of the body,
and `none` for a statement run only for its effect, which binds no value. A
join is born after the paths into it are built, holding the union of what they
deliver (`materialize_union_lanes`). A capture read from a closure holds what
each closure literal of the closure's type holds there; where the type names no
literal, because the self-nesting fold widened it to `fun`, the capture holds
what the one lane of its layout carries. Codegen reads a `Var`'s type the same
way (`type_pred::born_ty`), with no fallback. A type is recorded once
(`record_value_type`): a different second type is a lowering panic. The one
permitted sharpening is a lane's own: a parameter, or a lane a machine call
returns, is born with the type it travels in (`record_lane_type`) and takes the
type of the value bound to it (`record_carried_type`). A constant's `Var`
carries the exact type of the value it holds, so binding the value changes
nothing.

The entry's input types are the activation's joined input evidence
(`World::activation_inputs_joined`), never the executable's key. A key is an
identity: a recursive call that re-enters the activation that entered a cycle
hands it values outside the types its key names, and the joined evidence is
what covers them.

`Region::Type` is decided from lane form too, per position. A guarded clause
head -- `def tag({:cont, n}) when is_integer(n)` -- asks a whole-value question
about a parameter that can perfectly well arrive as lanes, so the lowering asks the
predicate what it wants of a tuple of that arity instead.
`RuntimeTypePredicate::tuple_positions` is that calculator: `Never` and `Always`
are settled answers, and `AnyOf` is the shapes of that arity, each a question per
position, combined with `and` within a shape and `or` across them. Whatever the
shapes settle is decided before anything is emitted, so a shape the value cannot
match costs nothing. That one function is also what `matches_tuple_shape` and the
boxed emitter ask, so no door decomposes a tuple test differently. A position
lands on a raw lane, and the emitters answer a kind question about one of those
from its representation rather than a tag, so no lane is boxed to be asked.

A binary that travels as a cursor -- its source binary and a bit position, the
`ShapeDescr::Cursor` lane form -- is always a bitstring, so a type test on it
reads only the predicate's bitstring axis. A predicate that admits no bitstring
is settled false, one that admits both whole-byte and partial-byte bitstrings is
settled true, and `is_binary` (whole bytes only) is answered from the lanes: the
source's bit length, read from its header, less the position, is a multiple of
eight. Nothing is built or called to ask it.

What is left needing a whole value is the set of questions no decomposition
reaches: a pinned equality, a guard, and the map, list and bitstring regions.
Those build the value at the question that asks for it and keep it for the rest
of that branch, except that a cursor stays a cursor: a bitstring region over a
rest it matched reads from the rest's position, and the binary built for another
question is remembered by source and position. `DispatchDemand::Whole` does not decide any of this: that lattice
governs type collapsing and activation keying, not the physical layout a
parameter arrives in. The lattice is defined in `dispatch_matrix::demand`; the keying jobs in
`compiler2::jobs::keying` join it across bodies into the published input demand.

The lattice is `Ignore < Class < {ListShape, TupleFields, MapValues} < Whole`.
`MapValues(d)` says every value of a map or struct is asked `d`: a map value or
struct field is one of many values under a key the lattice does not name, so a
structural question about one is a question about each. A `Class` or `Whole`
question about a map value or struct field is the same question about the
position; a list tail or bitstring field takes only `Ignore` and `Class`
unchanged and is `Whole` for anything else.
`demand_for_region` is the single site that decides what a question charges:
a list shape question is `ListShape(Ignore)`, a tuple arity question is
`TupleFields({})`, and a type test whose type names no atom
(`Types::is_literal_blind`) or an equality against a constant that is no atom is
`Class` -- the value is read, but nothing that reads it can tell one literal from
another. Every other question (an atom or atom-bearing type test, an equality
against an atom, `true`, `false` or `nil`, a pinned equality, a guard, the map
and bitstring regions) needs the value itself and is `Whole`. The plan builder
asks the type calculator through `PatternResolver::is_literal_blind`, and a plan
trimmed to the edges an activation reaches asks again, so trimming a test away
can lower what is read. `Class` joins as the lowest read: `Class ⊔ Ignore =
Class`, and any structural demand or `Whole` absorbs it. At runtime a `Class`
read is a read of the value (`runtime_demand_of_dispatch`).

`compile_dispatch_matrix` is pure and side-effect-free. It consumes ordered arms
into a deterministic graph, moving the matrix's subject table into that graph
and dropping the arms and matrix-level outcome bookkeeping. It returns
`DispatchCompileStats` so tests can assert
shape signals such as test count, fallback count, and shared-prefix tests without
depending on formatted graph dumps. It takes the producer's `DeclaredInputs` --
the declared input count, where each pin arrives, and what each guard reads --
because `DispatchGraphBuilder::add_node` folds every question into
`DispatchGraph::input_demand` as the node is added. The declared count is the
producer's, not the matrix's: a plan that declares no inputs still mints one
subject to carry its guards.

`compile_dispatch_matrix_with_type_order` handles `Order::Specificity` for
type-region arms. It uses `Types` operations only: pairwise relations are
`Equal`, more-specific, less-specific, disjoint, or ambiguous overlap; ordering
puts strict subtypes before supertypes while orthogonal arms keep deterministic
identity order. Equal-overlap handling is producer-policy driven: a producer can
classify equal regions with different outcomes as duplicate coverage or as an
ambiguity. `analyze_type_coverage` computes covered and residual receiver
domains, distinguishing closed coverage from open residuals.

Protocol call dispatch is callsite-owned in compiler2. `jobs/semantic.rs`
settles each callsite as a `CallSiteSummary` with one `CallTargetSummary` per
viable impl target. `compiler2::callsite_dispatch::call_destinations` is the one
door from that summary to what the call actually is: it answers
`CallDestinations::None`, `::Direct(target)`, or `::Dispatch(plan + targets)`,
and materialization follows the answer. The plan is a `PatternDispatchPlan<Ty>`
built from the receiver-narrowed `CallTargetSummary.surface_inputs`, with opaque
body ids assigned to the destinations in order.

A call on a module value (`m.f(a)`) settles the same summary with one target
per module `m` can be, and each target's `selector` is the atom of its module.
The plan's first input is then the selector and the arguments follow it. The
selector only chooses: `callsite_dispatch_demands` reports what the plan reads
of it apart from what it reads of the arguments, and no target receives it.
When `m` is an argument's `__struct__`, a target's activation takes that
argument narrowed to its own module's structs while its surface keeps the
argument whole, so the plan asks the selector and not the struct again.
A receiver whose type lists no module adds the miss, a target selected by
every value no module claims; it is a row of the plan like the others, and
reaching it raises (see `modules.md`, "A call on a module value").

### A bitstring pattern is a chain of field questions

A bitstring pattern asks one `Region::Bitstring` question per field, in field
order. The one exception reads no bits: a pattern that is one unsized `binary`
or `bits` field of unit 8 or 1 is a `Region::Type` question on the subject
(`WholeRest`), and its field is the subject itself (see `pattern-matching.md`). A question's `BitstringShape` names the one field it asks (`fields`, empty
only for the pattern `<<>>`) and `start`, the field before it, whose recorded end
position is where this field begins; the first field has none. Only the last
question has `require_done`: the bits that remain are the field's own and no
more. Every consumer keeps a map from field subject to end position beside its
field values -- `DispatchState::field_ends` (native, with what the text says of
the position, for static byte offsets), `DispatchExecState::field_ends`
(interpreter, undone with the branch that wrote it), and
`DispatchEmitState::field_ends` (receive). A question that follows another asks
nothing again of the subject being a bitstring. A row's question for a field
exists only after the matrix has specialized the row on the field before it, so
the earlier question's match edge dominates every later question and its end is
always recorded; a consumer that finds it missing panics. A join keeps a field
end only if every arrival holds the same one.

Two clauses whose leading fields are the same subjects therefore ask equal
leading questions, and `compile_arm_sequence` shares them as it shares any equal
first question (`shared_prefix_tests`). A field subject is its extraction (the
field before it, its spec, whether it is last), so equal subjects are the same
bits read the same way. Order is untouched: a question is a conjunct of its
arm, and only consecutive arms are grouped. A size taken from an earlier field
reads that field's value from the state the earlier question wrote; the matrix
charges it as it charges any asked subject.

What makes sibling literals share is where their fields are cut. A literal is
one unsigned big-endian integer field, and a literal is cut at every position
where a field of a sibling row for the same subject ends, while every field
before that position has a stated size (`LiteralCuts`). `"true"` and `"null"`
end at bit 32, so `"false"` is the field they ask and one more byte, and the
three clauses ask `<<_::32>>` once. Rows are known before any is added, which is
why the cut needs no pass over finished shapes.

### Which inputs the plan asks, and in what order

`dispatch_columns` decides both, once, from the same runtime questions the drop
and the seat read.

*Which*: only the inputs the alternatives do not all carry one observable
surface at. Where every arm carries the same surface the emitted test admits the
same values to all of them, so it separates nothing and the plan does not ask
it — the same fact *Seating* states from the other side.

*In what order*: an input where some pair of arms is **separated** — their
questions admit no value in common, `separated_at`, which is the one relation
`seating` folds across the inputs and this folds across the pairs — is asked
before an input the arms only **overlap** at. Among inputs of one kind the plan
keeps input order, which is determinism and nothing more.

The order is free to choose because a row is a conjunction over its inputs and
every row lists the same inputs: permuting the conjuncts leaves each arm
admitting exactly the set it admitted, arm order is untouched, and a first-match
walk over unchanged arms admitting unchanged sets routes every value where it
already went. What the order does decide is how many questions a value answers
on the way. A value bound for a later arm walks through the arms seated ahead of
it and leaves each at the first question that refuses it, so a separating input
costs it one question per arm skipped, while an overlapping input costs it that
question *plus* the separating one behind it.

This is Maranget's column selection, with one twist: our "constructors" are
type-membership tests that OVERLAP — `{:cont, C}` lies inside
`{:cont | :halt, C}` — so "separates" is the overlap verdict on the runtime
tests — `RuntimeTypePredicate::overlaps`, read as `separated_at` — and not
constructor inequality. The decision-tree spine is already in
`compile_arm_sequence`: it walks the columns in the order the rows state them
and shares one test node across the run of arms that ask a column identically.
What it lacked was a principled order, and it needs no verdicts of its own to
get one — every row of a selection plan lists the same columns in the same
order, so the block's arms already agree on which column comes next.

`List.reduce_while_step/3`'s `delivered_resume` continuation is the measured
case: two arms carrying `{:cont | :halt, {[int], int}}` and `{:cont, {[int], int}}`
at one input and two disjoint closure sets at another. Asking the closure first
costs two matched questions in either seat; asking the tuple first costs three
for the values of whichever arm is seated second. That is why the seat a separated pair is
given is now a determinism choice in COST as well as in meaning — flipping
`lex_elements_then_longer`'s tie-break, which decides that seat, moves no
`SURFACE_MEMBERSHIP_CENSUS` row.

What this does NOT do is merge the two arms' separating questions into one test.
Sharing a test node needs the two arms to ask the SAME question, and a
separating column's questions are disjoint by definition; collapsing them would
need a proof that failing one arm's question implies passing the other's, which
nothing on the path supplies.

A settled target is not automatically a destination. An arm asks its question
through `RuntimeTypePredicate`, which is coarser than the type it is projected
from: `[int]` and `[int | :ok]` project to overlapping questions -- the head
test separates only DISJOINT element families (the one-sided-filter law), and
a same-fn-id pair differing only in captures projects to one question
entirely. (Before fz-kdt.107 step 3, ANY two list types were one question --
a list test read the cons cell and nothing inside it; `[int]` vs `[:ok]` now
separate by head.)

A target is dropped when some sibling W *stands in for* it — names the SAME
callee, accepts a strictly wider analyzed input domain, and asks a question that
admits everything its own admits — **and** the seat itself would not put it
ahead of W:

```text
    unroutable(N)  ⇔  ∃ W ≠ N :  stands_in_for(W, N)  ∧  ¬ seats_before(N, W)
```

`seats_before` is the seating relation under *Seating* below, factored into one
free function that both the seat and the drop call. For a stand-in pair that is
a routing question at all, `seating(W, N)` is `Covering` unconditionally, so the
condition reduces to
*keep N iff `covering(N, W)` and N's test is strictly inside W's*: a redundant
arm survives exactly where the seat would place it ahead of the arm that stands
in for it, and nowhere else. A callsite left with one destination is a `Direct`
call rather than a one-armed dispatch.

All three conjuncts of `stands_in_for` are load-bearing. The same-callee one:
a multi-target summary normally names one target per selected callee, which is
exactly what protocol dispatch is, and a wider domain sitting on a different
function's body is no stand-in at all. Strictness makes the relation a strict
partial order, so a maximal arm has no stand-in and survives, and arms with mutually covering analyzed inputs keep each other. And test containment is NOT implied by
surface containment: `[int | :ok] & not([:ok])` is a strict subtype of
`[int | :ok]`, but a negated list clause cannot be projected to a head
question, so its axis degrades to `ListShapes::shape_only` and the narrower
SURFACE carries the WIDER TEST — it admits `[:zzz]`, which its sibling refuses.

The observable envelope is also the static projection surface. Plain-map
fields remain in it so map patterns can project and bind their values, although
the emitted `RuntimeTypePredicate::maps` question observes only map kind. Named
structs take the other branch: the envelope preserves the atomic schema tag and
clears positive fields because schema identity is the runtime question and the
settled schema/lowered struct operation owns field storage.

The compiler checks input coverage on the settled `surface_inputs` with
`Types::row_dominates`, the coverage relation used for activation input rows.
It checks both the runtime values and the callable signatures the body can
read at each input position.
It checks runtime coverage on the predicates obtained from
`Types::runtime_type_test_envelope`. For example, a body accepting one or two
cells can handle a singleton. If the two bodies ask the same runtime question,
the covering body handles both lengths. The envelope
erases what no runtime test can read back off a value: a callable argument
keeps its literal `fn_id` AND the capture types beside it, and loses the
parameter and result types of the arrow it was typed at, because a closure
object's heap word at `+8` is the address of the construction wrapper that
minted it — and a wrapper is one function at one capture layout, so the capture
TYPES are a fact about the value while those types are not. A capture type
keeps its type but not its literals (`:false` and `:true` are one `atom`
layout), at every depth of nested closures, so a test asks no finer than an
activation key does of a callable it keeps. The NUMBER of
parameters is a fact about the value too: the closure's header holds it. So a
function type that names no construction keeps its arity through the envelope,
as the arrow `(none, …) -> any` of that arity, and
`Types::runtime_type_predicate_callables` projects it to
`CallableShapes::of_arities`. A function type that takes such an arrow away
excludes that arity: `fun` less `(none, none) -> any` is every function but
those of two arguments, a cofinite arity set (`callable_arities`), and its
envelope keeps the subtraction. Taking away a narrower arrow, such as
`(int) -> int`, excludes no arity, since a run-time test cannot tell the
functions left over from the ones taken. The interpreter's matcher and the native
`emit_callable_axis` both read the header's arity before any construction
test.

A callable position is therefore a real question, and it is what separates
`Range.reduce_step/6`'s `({:cont, int} | {:halt, int}, #66closure[])` from its
`({:cont, int}, #68closure[])` sibling by its reducer. Before the callable axis
existed the pair asked one question, neither arm contained the other, and
`:halt` was one legal arm order away from being read as a continue. Now each arm
is reached by the values its own reducer travelled with. The axis reaches one
callable at two capture layouts too: `#66closure[int]` and `#66closure[float]`
are two construction wrappers, so they are two addresses and two questions. A
value's captures are loaded to decide it only when the code word matches and
the annotation does not settle the answer (below). What the axis
cannot reach is a capture layout the projection could not shape — a clause that
pins several literals at once is an intersection, and it degrades the whole
axis to the target-only reading. The envelope hands such a clause on whole,
literals and all, so that degradation is decided in one place and the plan path
— which projects the ENVELOPED type, not the settled one — reads exactly what
projecting the settled type would.

The callable envelope is applied AT EVERY DEPTH (fz-kdt.119), not only to a
top-level argument. A closure nested in a tuple is read by the same one
comparison as a top-level one, so `{:tag, #66(int)}` and `{:tag, #66(float)}`
are two observables exactly as `#66(int)` and `#66(float)` are, and
`{:tag, #66}` and `{:tag, #68}` are two. Widening a nested callable to
`fun_top` instead would reproduce the defect above one tuple deep, and leave a
depth-0/depth-1 seam nothing in the runtime justifies.

Dropping decides no routing except in the one shape named after this paragraph,
and the argument is relative to arrival order rather than absolute. Take the
arrival [survivors in post-drop seated order, then the dropped arms
widest-first]. It is a permutation of the settled targets, so it is an order
the fixpoint could have delivered, and the seat reproduces its own output — for
two arms adjacent in a seated order the later one refuses to pass the earlier,
either because it stopped there or because the earlier one passed it and
antisymmetry forbids the reverse — so the first k insertions reproduce the
survivors' seat and the dropped arms arriving afterwards cannot reach back into
it. Each dropped N is then inserted and cannot pass its stand-in W: passing it
needs `seats_before(N, W)`, which the drop condition says is false. So W
precedes N there and admits everything N admits, N receives nothing, and the
routing the plan performs after the drop is one that legal arrival already
produced.

WHERE THAT STOPS: THE DROP CAN DISSOLVE A GROUP. Every step above assumes the
survivors group the same way with the dropped arm and without it. The seat
moves whole question groups and coverage quantifies over the product, so a
group is harder to cover than any one member — an arm sharing its question with
a SURVIVOR is part of what pins that survivor behind a wider arm. Drop it, the
group dissolves, the survivor is judged alone, and the seat can promote it past
the arm that used to swallow its values: those values then reach the survivor's
body, where every arrival of the un-dropped arms sent them to the wider arm. It
is not a blind escape — `seats_before` demands `Covering` before it moves
anything, so the promoted arm's surface names what it now receives, and the
escape census does not move — it is a routing the drop decides that arm order
used to.
`a_drop_that_dissolves_a_question_group_reseats_the_survivor_it_pinned` builds
the smallest case, three arms wide, and pins it. The precondition is exactly "a
dropped arm shares its question with a surviving one", and no callsite on the
corpus has one: swept over 597 fixtures at the fz-kdt.143 landing the count is
zero, which is why the corpus reads 0 behaviour movers on both doors. The
residue is fz-kdt.118's as much as fz-kdt.143's — 118 dropped a member of a
group, which dissolves one just the same. The re-routed values lie in BOTH
surfaces, so when the promoted survivor and the wider arm are specializations of
ONE callee the move is meaning-neutral by construction and the post-drop seat is
simply the more precise one; it is meaning-bearing only when they are DIFFERENT
callees, which is the semantic layer offering two callees for one value at one
callsite — an ambiguity no seat can resolve honestly. **fz-kdt.176** owns that
invariant (targets of different callees at one callsite have disjoint observable
surfaces, or the overlap is a diagnostic); with it this residue reduces to a
statement about precision.

The population beyond fz-kdt.118's is named exactly. Where the two arms ask ONE
question their tests are equal, `strictly_inside` is false, and N is dropped —
118's rule, decided identically, which is why the generalization is the
identity on 118's population. Everything the quantifier adds is
`{N : some W stands in for N and ¬covering(N, W)}`, and `¬covering(N, W)` is by
definition "seating N ahead of W is a blind escape". So nothing the seat would
have put first is ever dropped, and what leaves is exactly the arms that were
either dead behind their stand-in or a blind-escape seat waiting for a legal
arrival to produce it.

The check's shape carries two facts. The drop asks `seats_before` of two single
arms while the seat asks it of two question GROUPS; coverage quantifies over
the product of the groups, so a group reading can only be falser than the
singleton one. That mismatch cannot drop an arm the seat would have put ahead
of its stand-in: reading it group-wise could only turn `covering(W, N)` false,
which reduces `seats_before(N, W)` to plain `covering(N, W)`, and for the
singleton check to have refused while that holds the two tests must be equal —
which puts N and W in ONE group, where no seat separates them at all. What it
does not cover is the grouping the drop CHANGES, above. And no
cascade is needed: `stands_in_for` is a strict partial order, the existential
ranges over every arm rather than the survivors, so an arm dropped only on
account of another dropped arm is dropped by that one's own stand-in too.

Two adjacent facts close the loop. A drop to a single destination converts the
plan to a `Direct` call, which also removes the plan's fail node — a value
outside every arm's observable domain would have trapped and now routes to the
survivor. That conversion is fz-kdt.104's pre-existing `sole_destination` and
is fenced by the semantic analysis, not by this rule; what fz-kdt.143 changed
is that the drop can now reach it across the whole arm set where fz-kdt.118
reached it only within one question group. Measured at that landing: 51 call
dispatch sites before and 51 after, so no callsite on the corpus collapsed to
`Direct` that was not one already. And a drop cannot ground a call it should
not: `call_destinations` has exactly one consumer, at artifact materialization
— the semantic fixpoint, `RuntimeDemand`, and transport never read it, so
dropping an arm cannot shrink a `CallableDemand.targets` count or manufacture a
`CallEdge::Direct`.

What separability does not buy is order-independence. A test is coarser than
the surface it was projected from, so a value can pass an arm's test without
belonging to the domain that test was projected from, and seating decides which
arm receives it — order costs meaning wherever two tests overlap, and that is
fz-kdt.107's subject one rung wider than the arms asking ONE question.
(fz-kdt.129 corrects the "order costs precision, not meaning" phrasing this
paragraph inherited; the measurement is under *Seating*.) A `:timeout` arm
beside an `any` arm is the benign case — the atom test is exact, so nothing but
a `:timeout` passes it, coverage runs both ways, and the narrower TEST is
seated first rather than dropped.

Arms with no stand-in between them survive and stay order-decided: neither
analyzed input domain covers the other, or they are two different functions, or
the narrower surface carries the wider test.

That surviving order-decided residue is a live wrong answer, not a tolerated
imprecision: a body specialized on a closure literal can ground a DIRECT call
to it (`exact_direct_callable_layout` → `TransportCarrier::Absent` →
`closure_call_form`), so a sibling's closure routed into it never
runs. Keeping the dead arm does not prevent that — the plan has no question to
separate them either way. See fz-kdt.107 and fz-kdt.125.

### The two free orders, and the stress that moves them

Two orders decide which body a value reaches, and neither is the language's.

A callsite's **arrival order** is the settled targets' order, which is the
semantic fixpoint's, which is the agenda's. A callable value's
**construction-wrapper member order** starts from the same free order: a
`BTreeSet<CallableSurface>` walked in interned-id order — the type interner's
mint order, which is the agenda's again. `plan_callable_flows`
(`jobs/runtime_demand.rs`) removes that schedule channel by sorting the
first-class surfaces with `Types::cmp_activation_tys` over their inputs. The
typed relation walks addressed arrows and typed callable identities; raw type
handles and rendered strings never establish construction order. The formula
then resolves each edge directly from the same immutable callable-flow plan.
`finish_callable_flows` preserves that edge order and applies
the test perturbation. The semantic ordering authority comes afterwards:
**fz-kdt.179** routes those edges through `construction_member_selection`, which
drops the members no seat would route to and seats the rest, and
`jobs/transport.rs` builds the member list by walking exactly that seated order.
So the fz-kdt.108 weld — a selection row's `body_id` equals its member's index —
is re-derived from the seat as a data dependency (member `i` was PUT there by
the same walk), never inherited from resolution-product completion order. The direct half
(`callable_flow_edges_for_targets`, a `BTreeSet<CallableTarget>`) is ordered by
the same typed relation for the same reason. The stress knob still owns the
order for testing: `wrappers:<seed>`
permutes the resolved edge list in `finish_callable_flows`, before
`construction_member_selection` drops and seats it, so the fz-kdt.141 gate that
proves the perturbation reseats the members stays honest.

Any permutation of either order is one the fixpoint could have delivered, so an
answer that moves under one is an answer a schedule decides. `dispatch_stress`
(in `callsite_dispatch.rs`) makes that testable through
`FZ_STRESS_PERMUTE_DISPATCH`, a comma-separated list of clauses:

| setting | what it perturbs |
| --- | --- |
| unset, `""`, `0` | nothing — production borrows the settled order |
| `7` | seed 7 on both surfaces |
| `arms:7` | a callsite's arrival order only |
| `wrappers:7` | a construction wrapper's member order only |
| `reverse` | both surfaces reversed |
| `arms:reverse` | each runtime-indistinguishable GROUP mirrored — what the retired `FZ_STRESS_REVERSE_DISPATCH_ARMS` did |
| `arms:3,wrappers:9` | a different seed per surface |

A seed names a permutation of the whole order and NEVER the settled one: most
free orders in the corpus are two items long, a fair shuffle of two comes out
settled half the time, and a seed that leaves the order it was asked to perturb
is a green reading with nothing behind it. A setting the grammar does not
recognize panics rather than sweeping inertly, for the same reason.

**Why the group reversal was not enough** (fz-kdt.141). It reaches ONE
permutation, of exactly the pairs the plan cannot separate — so every time the
predicate learned to separate more of them (fz-kdt.119) the same knob got
weaker, and on a callsite whose groups are all singletons it is the identity.
And it never touched the wrapper order at all (fz-kdt.136). Measured by
backend-dump comparand over all 604 corpus fixtures, 475 of which render one:

| perturbation | movers at fz-kdt.141 (584 fixtures) | at `ca23b676f` | + fz-kdt.194 |
| --- | --- | --- | --- |
| `arms:reverse` | 8 | 0 | 0 |
| `arms:<seed>` | 27 | 22 | 0 |
| `wrappers:<seed>` | 19 | 19 | 19 |
| unset vs `""` vs `0` | 0 — the knob is inert when off, on the same comparand | | |

`arms:reverse` reached 8 fixtures at the fz-kdt.141 landing and reaches none
now, because fz-kdt.119 and fz-kdt.107 step 3 turned the groups it mirrors into
singletons. An arm seed reached 27 then and 22 at `ca23b676f` — the identical
fixture set at each of seeds 1-6 — and fz-kdt.194's canonical order over
separated pairs takes those 22 to 0 at every seed. The wrapper column does not
move, and the reason is fz-kdt.107's and fz-kdt.131's residue on that surface,
not a repair that declines it: see "The canonical order over separated pairs"
below, where the repair is measured firing on wrapper members.

**The gates.** `compiler2_dispatch_answers_the_same_under_a_permuted_arm_order`
and `..._under_a_permuted_wrapper_order` hold each census to one answer through
the interpreter, in process, under `arms:reverse` + two arm seeds and two
wrapper seeds respectively.
`compiler2_a_permuted_wrapper_order_reseats_the_construction_members` asserts
the wrapper perturbation LANDS (a moved canon), because a gate is worth exactly
what its perturbation reaches. `compiler2_jit_halts_a_reduce_under_every_arm_order`
holds the one fixture that can face the native door in process.

**The sweep recipe.** The in-process gates are bounded; the whole corpus by
every door is a shell sweep, and it is what a dispatch-order change should be
re-measured with:

    for setting in arms:reverse arms:1 arms:6 wrappers:1 wrappers:6 1 6; do
      for fixture in fixtures2/*.fz fixtures/*.fz; do
        base=$(fz2 interp "$fixture" 2>/dev/null); base_rc=$?
        stressed=$(FZ_STRESS_PERMUTE_DISPATCH=$setting fz2 interp "$fixture" 2>/dev/null); rc=$?
        [ "$base" = "$stressed" ] && [ "$base_rc" = "$rc" ] || echo "MOVER $setting $fixture"
      done
    done

Swap `interp` for `run` (JIT) and for `build -o /tmp/x && /tmp/x` (AOT). Stdout
and the exit status are the behaviour comparand — stderr carries thread ids.
This recipe measures BEHAVIOUR movers (the zero column). The artifact-mover
table above is measured with the canon comparand instead: add
`--dump backend=<path>` to both invocations and compare the dump hashes -- a
fixture whose stdout is invariant can still move its plan content, which is
what the 8/27/19 numbers count.

**What the sweep reported at fz-kdt.141, and what it reports now.** The
interpreter was invariant under every setting then and is now: 0 movers over the
corpus × 19 settings. Natively FOUR fixtures aborted, all with one signature —
`fz_list_head_int_ref`, a list whose elements are not ints (atoms on two
fixtures, bitstrings on `enum_map_family`, structs on `00277`) read through the
int accessor — and all in the fz-kdt.107 step-3 class of list arms whose bodies
use incompatible element accessors and none of which covers another:

| fixture | settings that aborted it | at fz-kdt.107 step 3 |
| --- | --- | --- |
| `enum_map_family` | `arms:reverse`, `arms:6` | rc 0 |
| `00277_enum_tier0_fixture` | `arms:1` … `arms:5` | rc 0 |
| `dispatch_seat_element_blind` | every arm seed | rc 0 |
| `enum_predicate_search` | `arms:6` | rc 0 |

All four are dead. Re-measured at the step-3 landing over `arms:reverse` and
`arms:1` … `arms:6` on the JIT, and over `arms:reverse`/`1`/`6` on the AOT door:
every run exits 0 and prints what the settled order prints. The head question is
what killed them — the three arms of each group are three questions now, and
where two of them still meet at the head the covering one is seated first.

### What a test can see

`RuntimeTestAxis` (`crates/fz-types/src/predicate.rs`) is the table of every axis a
runtime test can decide, and it is the ONE table this layer is written against.
A predicate is a union over those axes and nothing else: a value reaches exactly
the axes its kind names, so a test is the OR of its axes' answers, containment
is the AND of them, and two tests overlap when they overlap on some axis. The
three lowerings — the interpreter's `matches_runtime_type_predicate`, and the
one native emitter in `native_codegen::runtime_test` that both the compiled-body
door and the receive door go through — each decide the axes by matching the
table exhaustively, so an axis cannot join the lattice without every lowering
refusing to compile until it is taught to test it.

An axis is a question about a language value, not about a storage kind, and
those are not one-to-one. A binary is held two ways — an inline `Bitstring`
below `SHARED_BIN_THRESHOLD_BYTES` and a shared-buffer view (`BinView` kind) above it — so
the binaries axis is reached by both, and `ValueKind::BINARY_REPRS` is where
that is said once for every lowering to read. Asking the axis about `BITSTRING`
alone meant a view reached no axis at all and therefore answered NO to
every runtime test: on the native doors a binary over 64 bytes matched no
bitstring pattern and no `case` clause, silently, with control falling to the
next clause (fz-5xp.57).

The binaries axis asks about length as well as kind, through
`BitstringAlignment`: `binary` tests the tag and `bit_len % 8 == 0`, `bitstring
and not binary` tests the tag and `bit_len % 8 != 0`, and a test that admits
both reads only the tag. The interpreter reads the length off the value; a
cursor answers with its source's bit length less its position. The native doors
read it through the `bitstring_bit_len` method of the shared emitter, which the
compiled-body door answers with `emit_binary_bit_len` and the receive door with
`emit_proven_binary_bit_len`, after its own kind guard. A `bitstring` pattern region tests the tag alone, because
it tests a pattern and not the type.

Each axis carries an `AxisPrecision`, which is what a SEAT may read from
deciding it:

| axis | precision | why |
| --- | --- | --- |
| atoms | separating | passing is BEING one of the named values |
| callables | per position | passing is being MINTED FROM a named construction -- a function AND the capture types it closed over, literals widened -- so it separates exactly as far as the capture sub-tests do |
| ints, floats | separating | presence bits (`RuntimeTypePredicate::ints` and `floats` are `bool`, so a test admits every number of the kind or none, and its native test is one kind comparison): one representation, so no admitted body can misread what arrives — brands are runtime-erased by construction (fz-bsx), and restoring numeric singletons to the lattice would re-open this row |
| pids and references (opaques) | separating | presence bits like ints: the value's kind says which of the two it is, so no admitted body can misread what arrives |
| lists | per position | empty-or-cons, plus the first element's own question — as separating as two head questions are DISJOINT |
| named/other structs, maps, binaries, resources | erasing | a schema id or a kind, never the contents (a binaries test also reads the bit length, never the bytes) |
| tuples | per position | as separating as the positions' own sub-tests |

A named struct and a tuple are both `ValueKind::STRUCT`, and the three struct
axes divide those values between them. The other-structs axis takes the unnamed
structs the tuple axis does not NAME -- `RuntimeTypePredicate::other_struct_arities`
is that complement, and every door reads it rather than deciding for itself:
the interpreter's matcher, the whole-value reading in `tuple_positions`, and the
native boxed emitter. Naming is a top-level reading, so it is not the same set
as the arities a schema gets registered for, which is `tuple_arities_at_every_depth`
and includes the arities only a nested position asks about.

The tuple axis is `TupleShapes`: one shape per tuple CLAUSE of the descriptor it
was projected from, each carrying its positions' own predicates, plus the arity
reading derived from the shapes' lengths for the callers that only want that.
One shape per clause is what keeps cross-position correlation — `{:cont, int} |
{:halt, atom}` is two shapes, and joining them position-wise would admit
`{:cont, atom}`, which neither clause names (fz-kdt.126: never re-join what the
lattice kept apart). A clause with several positive signatures is an
intersection and one with negations is a difference; neither is a list of
positions, so either degrades the whole axis to the arity-only reading, which is
what every clause answered before fz-kdt.119 and is a sound over-approximation
of what it says now.

The callable axis is `CallableShapes`, built to the same pattern: one shape per
positive closure-literal CLAUSE, each carrying the function it names and one
sub-predicate per CAPTURE position, plus the target set derived from the shapes
for the callers that only want that. A construction wrapper is one function at
one capture layout and stamps its own address into every value it mints, so
which wrappers a test admits is decided at codegen from each wrapper's own
shape, and the value pays one address compare per listed wrapper. A wrapper
whose annotation lies inside a shape of the test is listed outright and its
captures are not loaded. A clause that pins several literals at once is an
intersection and is not one shape, so it degrades the whole axis to the
target-only reading, which is what every clause answered before fz-kdt.127.

That degradation is decided exactly once, in
`Types::runtime_type_predicate_callables`. `callable_identity_clauses` — the
envelope the plan path projects through — keeps the clause shape it was handed
rather than splitting such a clause into its several literals over no captures:
several zero-capture literals would arrive here as EXACT shapes with no capture
positions, and since a shape is admitted only at an equal capture count, that
axis would refuse every CAPTURING construction of the very targets it names.
Under-admission is the one direction a runtime test may never err in.

ADMISSION on this axis has two parts, and it is the one place the axes differ in
kind. A capture type is the ANNOTATION the mint stamped, not a fact re-read off
the value: the layout a capture was STORED in belongs to the construction, so a
wrapper closed over `int | float` stores the capture's word and its kind byte,
and a body whose capture lane is a raw int must not receive a closure that holds a float even though the
two tests overlap. `CallableShapes::listing` answers one of three things for
each construction:

- `Listed`: the annotation lies INSIDE a shape the test names, capture by
  capture. The code word settles it and no capture is read.
- `Unlisted`: no shape of the test overlaps the construction.
- `ByCaptures`: the construction overlaps a shape without lying inside it. The
  code word names the construction, and then each capture position the
  annotation leaves open is read from the closure and asked the test's
  question for that position, exactly as a tuple arm reads its elements. The
  closure is listed when every position of some overlapped shape answers.

A callable test therefore loads a capture only when the code matches and the
annotation does not settle it, and the read is layout-independent: every
capture slot carries its own kind byte, so the value read is what the closure
holds whatever layout the construction stored, and the test proves that kind
before the arm that assumes it runs. The interpreter asks through
`RuntimeValueReader::captures`; the native doors emit the compare, then
`closure_capture` and the capture's own runtime test, inside a guard that the
code word matched. The receive door names no callable and refuses the question.
The two-test relations a seat reads (containment, overlap, erasing overlap) are
the ordinary ones, and recurse into the captures exactly as a tuple's recurse
into its positions. A capture test is a projection like any argument test: a
list capture is asked its head, an int capture its presence.

The list axis is `ListShapes`: which shapes the test admits, plus one CELL
question (`ConsQuestion`) per list clause that admits a cons cell — the same
one-per-clause rule, for the same correlation reason. A cell question asks the
head its own type (`ConsSig::head`, not the cells' `elem`: the first cell is the
cell the test reads, so `[int | ...]` and `[binary | ...]` put disjoint
questions), and asks the TAIL too where the clause names it exactly (`ConsSig::tail`):
`[int | []]` and `[int | [int]]` ask the same head and disjoint tails, so the
test tells one cell from two or more. The predicate envelope keeps an exact
tail for the same reason, and the tail costs one more load. A clause with several positive signatures or
with negations is not one element type, so either degrades the whole axis to the
shape-only reading, which is what every clause answered before fz-kdt.107 step 3.
An `[]`-only clause puts no head question: there is no cons cell to read.

**The one-sided-filter law.** A list type knows its first cell's type and
the type every cell shares, and nothing about a second cell on its own — so one
head load is a one-sided test:

- EXACT ON REJECTION. A head outside the element question proves the whole value
  lies outside the surface. That is a real proof, and it is what makes disjoint
  heads a real separation: `[:false | :true]` against `[int]` can never both
  admit a value, so no seat between them owes a surface check.
- ERASING ON ACCEPTANCE. A head inside the question proves nothing about the
  tail, which no test reads unless the clause names it exactly. So two `NonEmpty` tests whose heads overlap AT ALL
  erase, however exactly the heads themselves are decided: `[int]` and
  `[int | :ok]` put the same question to a first element and disagree only about
  what may follow it.

Disjoint heads, and disjoint exact tails, are therefore the ONLY claimable
separations, and this direction is
load-bearing rather than conservative. The rule that shipped in the step-3
proposal read "the heads differ" as separation; the prototype measured it seating
`[int]` ahead of `[int | :ok]` on the precision preference, at which point
`[1, :ok]` passes the narrow head test and lands in the body that reads every
element as an int — the very abort the axis exists to kill, re-created by it.
`an_arm_whose_head_overlaps_a_wider_one_is_seated_after_it` is the gate that
catches it.

**The `[]` exception.** Two tests meeting ONLY at the empty list do not erase.
`[]` is a single value carrying nothing for a body to misread, which is the same
reason the atom axis separates. Meeting through a cons cell is the erasing case,
because the tail behind it is what neither test looked at.

Both the interpreter and the two native doors read the head through the
representation's own owner — `matches_list_elements` through a `ListHeadReader`,
`emit_list_axis` through `RuntimeTestEmitter::list_head` — and the head question
is asked INSIDE the cons branch and nowhere else, so a head-blind or `[]`-only
test emits and answers exactly what it did before. The nested question is a full
`RuntimeTypePredicate`, so an arity reachable only through a head is an arity
every lowering must register a schema for; `RuntimeTypePredicate::sub_predicates`
is the ONE walk that reports them, matched exhaustively over the axis table so
the next nested axis cannot forget to answer (**fz-kdt.145**).

**What the head does not buy.** Splitting a question group does not cost the
drop any more, and `[int]` beside `[int | :ok]` is why: they are two questions
now, so fz-kdt.118's group-local drop no longer reaches the pair, but the arm
rule under *Protocol call dispatch* is quantified over every arm and drops
`[int]` anyway — their heads overlap, so `covering([int], [int | :ok])` is false,
the seat would never place `[int]` first, and an arm the seat would never place
first is no destination (**fz-kdt.143**). What the head DOES leave behind is a
pair whose heads overlap while neither surface contains the other: no seat is
escape-free, neither arm stands in for the other, so nothing is dropped and
arrival stands. `enum_predicate_search` carries the corpus's two, and
**fz-kdt.131** owns them.

The dropped arm is still a demanded executable wherever something else calls
it. On `dispatch_list_head_separates` the two arms fz-kdt.143 removes from the
`List.reduce_while_cont/3` callsite stay in the artifact and stay natively
defined, reached by direct call edges the callable-flow path grounds:
`define_function` holds at 111 while the callsite's arms go 4 → 2. Where the
dropped arms had no other caller the code goes with them — the three receive
fixtures lose six `Kernel.dbg/1` arms each, `define_function` 46 → 34, 49 → 37,
49 → 37.

**Every position is asked, at every depth.** A tuple position carries a full
predicate, so it is decided by the same lattice and the same three lowerings as
a top-level test, whatever axes it spans — a list-bearing position asks the list
axis, and a position holding a tuple recurses. There is no position a test
declines to ask, so there is no position a seat has to treat as overlapping and
erasing on principle.

It read differently until **fz-kdt.138**: a position that could hold a LIST was
excluded from the lattice and from all three lowerings alike, because deciding
it separates `{[], int}` from `{[int], int}` and that separation reached a fold
accumulator specialization that did not exist yet (**fz-kdt.132**, which minted
it). What the exclusion cost is `dispatch_nested_list_position_separates`: the
first clause took every value, so `{:a, [integer]}` against `{:a, [:ok | :err]}`
answered by clause order rather than by the value, on `interp`, `run` and
`build` alike — the tag defect `dispatch_annotated_tuple_tag_clauses` pins and
the element defect `dispatch_list_head_separates` pins, one nesting level in.
A blind position only ever ACCEPTS, so the defect showed only where the
list-bearing clause was written first, and a literal argument hid it entirely:
the argument's own type settles the clause at compile time, so a
literal-argument probe reports no defect at all.

### A test that reads a property

A type test can be the read of a property. `DispatchState` carries the
`PropertyRead`s of the executable (one per clause parameter whose runtime demand
is `Projected`) and, per input, the property values the tests walked so far have
read (`properties`; `meet` keeps only a value both arrivals agree on).
`property_read_by_test` accepts a `Region::Type` test when its matched edge
goes to an outcome that reads the property of this input, and `tested ∩ held`
lies within the property's domain and the domain within `tested`, where `held`
is what the subject can be at run time (`runtime_ty_of`): a type variable there
is any value, never an empty meet that makes both containments hold. The domain
is the map size property's: what `Region::MapSize` proves on its hit
(`Region::proves`, see [pattern matching](pattern-matching.md)).
`lower_property_test` then emits `Term::IfProperty { subject, property, then_b,
else_b }`: `then_b` takes the property as its one integer parameter. A clause
entry is made once, so every arrival serves the same inputs (`clause_entry_block`
refuses a disagreeing arrival as an incomplete native program). A served input is
bound in `ValueEnv::served`, not as a value: only the extern that reads the
property takes it (`call_lanes`), and any other read of it is an internal error.

## Seating

Which arm is tested first is therefore not read off arrival alone.
`specificity_order` starts from arrival order and corrects it wherever the arms
themselves say it is wrong.

### What a seat can get wrong

An arm's `RuntimeTypePredicate` is COARSER than the surface its body was
compiled for: a list head says nothing about the tail, and a tuple position
erases whatever its own sub-test erases.
So a value can satisfy every question an arm asks and still lie outside that
arm's surface, and seating that arm first routes the value into a body whose
representation never named it — the integer head read takes a list of atoms for
a list of ints on the JIT and native doors, while the interpreter's dynamic tags
hide it.

Call that a BLIND ESCAPE: `early` is seated before `late`, and at some position
the two tests both admit some value on an axis whose projection erases what the
bodies read, while `late`'s surface holds values `early`'s does not. Two
orderings were built on containment alone and BOTH create blind escapes, in
opposite directions (both were measured when a list test still saw empty-or-cons
and nothing else, which is why both examples turn on lists):

- seating the narrower SURFACE first puts `list(int) × {all?/1, all?/2, empty?}`
  ahead of `list(:ok) × {empty?}`. `list(int)` was a subtype of its sibling and
  the very same test — every list was "a non-empty list" to a predicate that
  recorded list shape and nothing else — so the surface rule seats an arm whose
  CALLABLE test admits three lambdas in front of one admitting a single lambda,
  where it swallows that sibling's values.
- seating the narrower TEST first puts `list(int) × {all?/1}` ahead of
  `list(:ok) × {all?/1, empty?}`, because a callable set of one is strictly
  inside a set of two. Then `Enum.all?([:ok, :ok])` carrying the shared lambda
  satisfied BOTH of its questions and reached the int-reading body.
  `dispatch_seat_element_blind` is that program; fz-kdt.107 step 3 gave those
  two arms disjoint head questions, so the pair no longer meets on an erasing
  axis at all.

Neither containment is the criterion on its own, and neither applies at all
until the pair is a routing question. `seating(early, late)` answers one of
three things:

- SEPARATED — no value satisfies both arms' tests. A plan row is a conjunction
  over its subjects, so the two arms admit a common call only where EVERY
  subject admits a common value (`RuntimeTypePredicate::overlaps`, position by
  position). Where one subject refuses, the plan's own test keeps the arms
  apart whichever way round they sit; the seat has nothing to decide and the
  pair keeps arrival order (**fz-kdt.186**). Before 186 the coverage check ran
  position by position under an `all`, so a pair disjoint at subject 0 passed
  that subject on the separation arm and was then judged blind at subject 1 —
  a routing that routes nothing, reported as a seat obligation.
  A subject the two arms ask IDENTICALLY is skipped: it admits the same set to
  both, whatever that set is, and where every arm asks it `dispatch_columns`
  drops it and the plan emits no test there at all. That is stated rather than
  inferred, because not every projected test is realizable — a tuple clause with
  a subtracted signature loses its whole arity in
  `runtime_type_predicate_tuple_arities`, so `{any, any} & not({int, int})`
  projects to a test that admits nothing and does not overlap itself, and
  reading a subject like that as a separation collapsed a two-arm callsite to a
  `Direct` call on the arm the seat had put SECOND
  (`an_untested_position_is_not_a_separation`). So a separated pair always
  differs at the separating subject, which makes that subject discriminating and
  the emitted test the thing that keeps the arms apart.
- COVERING — some value satisfies both, and SURFACE COVERAGE holds: at every
  position where their tests could both admit a value on an ERASING axis
  (`overlaps_on_an_erasing_axis`, which reads the `AxisPrecision` table above),
  `early`'s surface already contains `late`'s.
- ESCAPING — some value satisfies both and that coverage fails somewhere.

"The tests differ" is not separation on an erasing axis: `[int]` and `[int | :ok]`
both admit a cons cell whose head is an int, and an arity-only tuple test at {2}
and one at {2,3} both admit a 2-tuple. A separating axis excuses the surface
check, because a value passing it is pinned down far enough that no admitted
body can misread it. A tuple pair is judged position by position: it is erasing
only where two shapes that could both admit a value overlap at a position that
is itself erasing — so `{:cont, int}` against `{:halt, int}` separates on an
atom and needs no surface check, while `{:ok, [int]}` against `{:ok, [int | :ok]}` is
one and the same question. Under that definition, seating a covering arm first
cannot escape anything, by construction -- the surface check is skipped only
where the tests cannot both admit a value the projection would blur.

### The rule

- arms are seated by their QUESTION GROUP, and a group's members keep arrival
  order. Keeping arrival order inside a group is the safety story — no test the
  plan emits separates a group's members, so their order decides which body
  their shared values run,
  and fz-kdt.107 prototyped canonically ordering them and got `{:done, 3}` where
  `{:halted, 3}` was due.
- groups start in arrival order, and group `x` is moved ahead of group `y` when

      covering(x, y) and ( not covering(y, x) or test(x) strictly inside test(y) )

  The first disjunct is the OBLIGATION — only one direction is escape-free, so
  take it. The second is the PRECISION preference — both directions are
  escape-free, so hand a value both tests admit to the arm that named it most
  precisely. The relation is antisymmetric: if both directions held, both would
  need `Covering` both ways, so both would rest on strict mutual containment of
  the tests, which makes the tests equal and the two groups one. A SEPARATED
  pair is false both ways for free.
- where NEITHER group covers the other, no seat is escape-free and the rule
  declines to have an opinion: the pair keeps arrival order. That is fz-kdt.107's
  inseparable class one rung wider, and **fz-kdt.131** owns it. The cure is a
  runtime test that can see what the body relies on — fz-kdt.119's per-position
  tuple tags, fz-kdt.107 step 3's list elements — not a cleverer sort.
- where the pair is SEPARATED, the seat has nothing to decide — and because it
  has nothing to decide, that pair is put in a CANONICAL order rather than the
  one the fixpoint delivered (**fz-kdt.194**, below).

So the three pair classes the covering relation leaves are one apiece: an
inseparable GROUP (fz-kdt.107), an overlap WITHOUT containment (fz-kdt.131),
and a SEPARATED pair (fz-kdt.194). The first two carry a routing the order
decides and keep arrival order. The third carries none, and is the only one any
canonical order may touch.

The correction is one backward insertion pass: each group walks left past
already-seated groups for as long as the relation holds of the pair, and stops
at the first group it may not pass. A permutation comes out, so the seat is
TOTAL by construction and needs no tie-break to fall through to, and it is a
deterministic function of the arms and their arrival order. Stopping at the
first refusal is a requirement, not a compromise: passing a group means passing
everything between. `Covering` is not transitive — two groups can be blind at
different positions — so no rank or comparator linearizes it, which is why the
pass is an explicit insertion rather than a sort.

### The canonical order over separated pairs

Reordering two arms changes where a value lands only if that value satisfies
BOTH arms' tests: a plan is a first-match walk, so a value only one arm admits
reaches that arm wherever the other sits. `Separated` is the statement that no
such value exists. Swapping a separated pair is therefore a routing no-op by
construction, and the order such a pair was in was never a fact about the
program — it was the order the fixpoint's agenda delivered.

So `canonically_order_separated_neighbours` runs after the insertion pass and
puts every ADJACENT separated pair in `Types::cmp_activation_tys` order of what
the two groups say. Three properties carry it:

- **Adjacent transpositions only, never a sort.** One swap of two adjacent
  entries changes the relative order of exactly one pair — the pair it swapped
  — and leaves every other pair alone. By induction over the swaps, the only
  pairs this can reorder are separated ones, so fz-kdt.107's and fz-kdt.131's
  residues are untouched by construction, and every inversion against arrival
  order is still `Covering` or `Separated` and never `Escaping`. A comparison
  sort would not have that property: it moves entries past neighbours the
  comparator never examined, and a group could then cross a pair the relation
  refuses. `specificity_order`'s `only_separated_pairs_moved` debug_assert
  holds the result to it on every seated plan of every debug compile, which the
  fixture matrix drives across the corpus.
- **The key is the group's, not the first member's.** A group is compared by
  typed-activation-least observable surface among its members. Reading the key
  off whichever member arrived first would put the schedule straight back,
  because a group's internal order is fz-kdt.107's residue. The key is a strict
  total order across groups: the typed activation relation is `Equal` only on
  identical `Ty` slices, identical surfaces project to identical questions,
  and one question is one group — so two distinct groups can never tie. The
  relation walks structural addresses and immutable typed callable identities; neither
  raw type ids nor rendered strings break ties.
- **It removes the axis exactly where the axis was free, and nowhere else.**
  `Separated` is symmetric but NOT transitive: `A|B` and `B|C` separated says
  nothing about `A|C`. The repair settles a run only where the run is pairwise
  separated END TO END. One non-separated pair anywhere in it stops the repair
  there, and everything that pair sits between stays a deterministic function
  of the arrival rather than of the arm SET. The blocking pair is not
  necessarily one whose order means something: a `Covering` pair — one the seat
  ITSELF decided — blocks it exactly as an `Escaping` one does, which
  `a_covering_pair_blocks_the_repair_and_leaves_the_arrival_showing` builds on
  a callsite carrying neither an fz-kdt.107 group nor an fz-kdt.131 pair. So
  the honest claim is the narrow one, and this repair does not make the
  artifact a function of the arm set.

**Two keys, and they are different quantities.** This repair orders semantic
destinations by the typed activation relation over the OBSERVABLE ENVELOPE.
Earlier, `plan_callable_flows` orders independent first-class surfaces by their
full inputs before resolving them. That order schedules resolution; it does not
order wrapper destinations. `construction_member_selection` alone drops and seats
the finished edges, so no concordance between the two quantities is assumed.

**Under this rule, `Separated` means "may reorder" and not merely "leave
alone",** which raises the bar on the one separation `seating` can read off a
fiction: two arms with DIFFERENT surfaces at a position where one projects to a
predicate admitting nothing (**fz-kdt.202**). Such a pair is still a routing
no-op, one step further along — `dispatch_row`'s preconditions are these same
observable `Ty`s, so the arm emits a row no value can take, and moving an
unreachable row changes no destination. The population is measured rather than
assumed: classifying every `Separated` verdict as a FICTION when every
separating position is self-blind on one side, the count over all 604 fixtures
is **0** at the settled arrival and under `arms:1`/`:3`/`:6` and
`wrappers:1`/`:6`, against 172-214 real separation readings per setting.

Measured at `ca23b676f` over all 604 corpus fixtures, sweeping
`interp --dump backend=`: the settled canon differed from the `arms:N` canon on
**22** fixtures at each of seeds 1-6 — the identical fixture set at every seed
— and on **0** with the repair in place, at every seed. `arms:reverse` moved 0
both before and after, because a group mirror is the identity on singleton
groups. The construction-wrapper axis reads **19 movers under
`wrappers:1`/`6`/`reverse` before and after, the same fixture set** — and NOT
because the repair declines a wrapper. It applies there (member selection runs
the same `routable_alternatives`) and it FIRES there: 0 swaps at the settled
arrival, and 14 / 10 / 14 under `wrappers:1` / `:6` / `:reverse`, on
`00197_poly_capture_ref`, `00391_poly_capture_ref`,
`fixtures/01425_callable_union_capture_containment`,
`fixtures/01569_opaque_fn_mixed_return` and
`fixtures/01608_same_lambda_two_capture_types_dynamic`. The 19 are unchanged because
the residue those 19 carry is fz-kdt.107's and fz-kdt.131's, which no canonical
order may touch.

`compiler2_a_permuted_arm_order_renders_the_same_artifact` is the ratchet over
that whole population. Removing the repair returns it to 66 findings under the
four settings the prototype swept (22 fixtures × seeds 1, 3, 6; `arms:reverse`
contributes none), and to 44 under the two seeds it now drives.

### What the seat guarantees

**All of this is about COMPILER-SEATED dispatch: a call edge and a construction
wrapper's member selection alike.** The seat runs where `routable_alternatives`
runs, and both paths run it — the callsite path through `call_destinations`, and
member selection through `construction_member_selection` (**fz-kdt.179**), which
before then built a wrapper's rows straight from the edge list and ran neither
the drop nor the seat. The three SOURCE-ORDER sites — an executable's own entry
dispatch, a body's `case`, a `receive` — have no seat, and must not: their order
is the source clause order, which is the language's meaning.

Of compiler-seated dispatch, then: every pair whose seat differs from arrival
order was individually checked and moved only under `Covering`, which admits no
blind escape; every other pair sits exactly as arrival left it. So **the seat's
blind escapes are a SUBSET of arrival order's** — this rule can only ever remove
one, never add one. A `debug_assert` in `specificity_order` holds every seated
plan of every debug compile to it — call edge and member selection both — and
the fixture matrix drives every fixture through a debug build, so that assert is
the seat law's gate in production. `compiler2_dispatch_blind_escape_census_is_the_known_population`
reads the same property back off the landed artifact across the arm-order census,
and it reads zero.

What the seat does NOT guarantee, in principle, is that no blind escape remains.
`compiler2_dispatch_blind_escape_census_is_the_known_population` counts the
survivors, and today there are none. At fz-kdt.129's landing there were 19, over
12 arm pairs, every one a list subject a shape-only test could not see the
elements of; fz-kdt.119 retired none of them, exactly because they were all
lists. fz-kdt.107 step 3 retired SEVENTEEN — a pair whose heads are disjoint
never meets on an erasing axis at all, including all three of `enum_map_family`'s
(which is why its arm-reversal abort dies) and `dispatch_seat_element_blind`'s
one (which is why that fixture stops aborting under every arm seed).

The last two on call edges were both in `enum_predicate_search` — `[:false | :nil]`
seated before `[int | :nil]`, and `[:false | :true]` before `[int | :ok | :true]`,
heads that genuinely OVERLAP with neither surface containing the other, which is
**fz-kdt.131**'s facet 3. fz-kdt.183 retired them: the two arms were reducer
specializations sharing one activation key over a list element the key did not
name, and keying on that element makes them two keys whose arms no longer meet
blind. And fz-kdt.179 retired the wrapper-selection escapes by putting member
selection through the drop and the seat. So the reachable census now reads zero.
The reproducer fixture `dispatch_list_head_separates` still carries the facet-3
pair on purpose, but the fold hands the recursive dispatch the list's TAIL, so
the mixed list never reaches the `[:false | :true]` arm — the pair is statically
constructible and dynamically unreached, and **fz-kdt.131** owns constructing a
new live reproducer.

### What the static census walks

The artifact carries a `PatternDispatchPlan` at FIVE kinds of site, and the
runtime reaches a body from each of them by the same first-match walk of the
same decision graph, so all five are censused (**fz-kdt.178**; before it, only
the call edges were). Three of the five have a plan field of their own —
`DispatchCallEdge`, `ExecutableDispatch`, `BackendConstructionWrapper` — and
two ride a `BackendTail`: `BackendTail::Dispatch`'s `ControlDispatch`, which is
a body's own `case`, and `BackendTail::Receive`'s `BackendReceive`.
`drive_test.rs`'s `artifact_plans` yields them, named by site: `callsite <n>
(executable <e>)`, `entry dispatch of executable <e>`, `case dispatch at entry
e<n> (executable <e>)`, `receive at entry e<n> (executable <e>)` and `wrapper
w<canonical> (published w<identity>) selection` — a wrapper's two numbers,
because the dump prints one and the interpreter prints the other
(**fz-kdt.193**). Each site lists its bodies in its own order — the call arms,
the reachable clause ids, the `case` arms and `receive` clauses whose target
analysis did not prove unreachable, the member index — and
`compiler2_dispatch_lists_its_bodies_in_the_graphs_first_match_order` holds
that list to the order the graph actually reaches them in, over every plan the
census fixtures carry plus 00637's `||` and `&&` (242 plans, 0 disagreements),
because the list is what every seat argument here is read off and the graph is
what execution follows. A plan narrowed by what its subject is known to be
keeps every outcome id, but a `case` keeps an edge, an entry and bound
arguments only for an outcome its trimmed plan can win: `nil ->` on a boolean
subject has no arm in that executable's body. A `receive` plan is not trimmed,
so a `receive` clause that cannot win keeps its edge, its target entry has an
`unreachable` tail, and the site does not offer it.

TWO OF THE FIVE ARE THE COMPILER'S ORDER and three are the PROGRAMMER's. A
call edge's arms and a wrapper's members are seated by the compiler, and those
are the two a seat rule may move. A function's clauses, a `case`'s clauses and
a `receive`'s clauses are tried first-match in SOURCE order, which is what the
language means, so all three are excluded from the seat and counted for blind
escapes under one source-order class instead.

The population, on the 22 census fixtures at the settled arrival:

| kind | plans | unreadable | blind readings | seat findings | one-question groups |
| --- | --- | --- | --- | --- | --- |
| call edge | 21 | 0 | 0 | 0 | 0 |
| entry | 169 | 162 | 0 | excluded | 0 |
| case | 3 | 3 | 0 | excluded | 0 |
| receive | 2 | 0 | 0 | excluded | 0 |
| wrapper selection | 49 | 0 | 0 | 0 | — |

244 plans, of which 79 are readable — 21 call edges, 49 wrapper selections, 7
entries and both receives. Those 79 open 87 arm pairs: 36 `Separated`, 51
`Covering`, 0 `Escaping`. Re-measured at fz-kdt.193 (the table read 17 / 153,146
/ 86 before); the entry class grew with fz-kdt.183's and fz-kdt.199's keying and
the selection class shrank because fz-kdt.199 collapsed most wrappers to a
single member, which needs no selection plan at all.

The wrapper-selection seat findings are ZERO now that member selection runs the
drop and the seat (**fz-kdt.179**); before it there were 45 REACHABLE readings —
34 on 00277's escaping wrappers, 3 on `enum_hof_three_distinct_closures`, four
apiece on `00420_enum_take_drop_split` and `enum_take_drop_split` — plus 28 that
stood here until **fz-kdt.186** on seven of 00277's wrappers, which were never
readings at all (the pair is SEPARATED, the walk does not open it). Those seven
were `w13`-`w19` in the PUBLISHED numbering of the tree they were measured in;
00277 publishes five wrappers at head, so that range names nothing in either
numbering now, and the wrappers themselves are gone (fz-kdt.199 collapsed them
to single members). The one-question groups are counted on their own
thirteen-fixture list by
`compiler2_dispatch_offers_no_runtime_indistinguishable_arm`, and they read
**0**: the 44 that stood here — all fz-kdt.107's, members no runtime predicate
told apart — dissolved when fz-kdt.199 gave a returned accumulator position its
own type.

THE SOURCE-ORDER CLASS READS 0, and that zero speaks for 15 plans of 168: a
clause dispatch asks whatever the source patterns ask, and the reader compares
`Region::Type` questions only, so 153 are skipped — on entry plans
`Region::List` 73, `Region::Equal` 11, `Region::TupleArity` 45,
`Region::Guard` 13, and all eleven `case` plans on a `Region::Equal`. The gate
prints the breakdown and pins the plans and the skips per kind. A guard that
only calls type predicates is not among the 13: it is read as the type
questions it is (see pattern-matching.md), and the 13 are guards the reader
cannot see into. A `Guard` cannot be read statically; a `List` or a
`TupleArity` can, and reading them is **fz-kdt.187**'s.

The `case` and `receive` kinds contribute nothing to any of those columns
ANYWHERE, not just here: a corpus walk of the 469 drivable fixtures finds 70
`case` plans and 86 `receive` plans, and zero blind pairs across all 156,
because those sites ask `Region::Equal`, `TupleArity`, `List`, `MapKind`,
`Bitstring` or a guard and almost never a bare `Region::Type`. So the census
fixture list needed no widening for them.

The census is a RATCHET pointing at its tickets, not a target: any other new
entry is a new latent miscompile and wants a ticket, not a re-blessed constant.

The static and the dynamic instrument see different subsets of the same class,
and it takes both to tell them apart. Before fz-kdt.183 and fz-kdt.179 the two
saw complementary halves of the live population — `enum_predicate_search`'s pair
statically real and dynamically reached only under `arms:6`, 00277's wrapper
selections both (34 reachable seats statically, 12 escapes dynamically) — and
both are cured now, so both instruments read zero and hold that zero as a
ratchet. `dispatch_list_head_separates` remains statically constructible and
never reached at all (fz-kdt.131).

### The dynamic tripwire

The static census reasons about pairs of arms on hand-picked fixtures, and it
reasons about pairs the running program may never build.
`FZ_STRESS_ASSERT_SURFACE_MEMBERSHIP` measures the real thing instead, on the
production path, over whatever the corpus actually runs (fz-kdt.135,
fz-kdt.144): the interpreter answers each dispatch type test under
`PositionScope::Lowered`, which is what the three lowerings can afford, and the
tripwire re-asks the admitted value's own axes under `PositionScope::Full`,
which is what the surface names. A value admitted by the first reading and
refused by the second passed a test no shape of the arm's surface names, which
is precisely a blind routing.

**What the two readings disagree about is the list SPINE.** Every tuple
position is asked identically by both (fz-kdt.138), and scalar and content-blind
axes coincide, so the only gap left is the one the one-sided-filter law names: a
head load is exact on rejection and erasing on acceptance, and the tail is what
no emitted test reads. Under `Full` a list is inside the surface when SOME ONE
clause's element question admits EVERY element — per-clause homogeneity, because
a `ListSig` carries one element type, so `[int] | [:ok]` must not claim
`[1, :ok]`. Each element is asked under `Full` in turn, so a list inside a list
or inside a tuple position walks too. A clause the projection could not shape
(fz-kdt.146's `shape_only` degrade) asks no head, so it has no `Full` content and
reports nothing: honest inertness, not a guess.

The cost is O(clauses × length) per admitted list and O(clauses × outer × inner)
one level of nesting down, which is why it lives behind the env gate and never
on the production answer. The walk stops at anything that is not a cons cell —
the empty list and an improper tail alike — and is bounded at 2^16 elements, so
its termination is a fact of the code rather than of the heap it reads.

Unset, the instrument is off and costs nothing; set to `abort` each finding is
fatal, which is how a single fixture is bisected down to the dispatch; set to
anything else each finding is reported on stderr with the offending VALUE and
the element that broke it, and a corpus census is

    FZ_STRESS_ASSERT_SURFACE_MEMBERSHIP=1 fz2 interp <fixture> 2>&1 >/dev/null \
      | grep -c 'surface-membership escape'

Sweep the whole corpus by looping that over `fixtures2/*.fz
fixtures/*.fz`, and re-run it under each legal arrival by adding
`FZ_STRESS_PERMUTE_DISPATCH=<setting>`: an escape the settled order does not
reach is still a latent one. The whole 597-fixture sweep costs about 10s, and
the knob's cost does not separate from that sweep's run-to-run spread —
measured at fz-kdt.144, 9.4-9.8s off against 11.0-13.2s on, and re-measured on a
second machine at 9.0-12.6s off against 8.9-10.6s on. Read it as free at corpus
scale rather than as a number.

**Interpreter only, and that is the whole instrument rather than half of one.**
All three doors answer the same `Lowered` question over the same dispatch plans,
so the escaping POPULATION is door-independent by construction. What differs
between doors is the HARM — `interp` survives on dynamic tags where the native
doors read the element through a grounded accessor — and harm is what the
three-door behaviour sweep above measures.

**The measured population is now zero at every setting on every fixture.** The
two that once reported are cured:

| fixture | setting | escapes then | escapes now | cure |
| --- | --- | --- | --- | --- |
| `00277_enum_tier0_fixture` | settled, `arms:reverse`, `arms:1` … `arms:6` | 12 | 0 | fz-kdt.179 |
| `00277_enum_tier0_fixture` | `wrappers:1`, `wrappers:6`, `wrappers:reverse` | 0 | 0 | — |
| `enum_predicate_search` | `arms:6` | 1 | 0 | fz-kdt.183 |
| `enum_predicate_search` | settled, every other setting | 0 | 0 | — |

`00277` is a construction-wrapper MEMBER SELECTION, not a callsite: a wrapper's
plan for `Enum.reverse(1..7//2, [:tail])`'s reducer tested
`empty_list() → list(int) → list(int | :tail)`, so the accumulator `[1, :tail]`
and its growth (`[3, 1, :tail]`, `[5, 3, 1, :tail]`, four values each) passed
`list(int)`'s head test and ran the body compiled for `[integer]`. stdout was
right on every door because the accumulator lane is `ValueRef` in both bodies
(boxed element access, the correlation nobody proved), so the escape was latent —
and only the SETTLED wrapper order escaped, fz-kdt.147's shape reborn on the list
axis. **fz-kdt.179** routes member selection through `routable_alternatives`, so
the covering member stands in for `list(int)`, the drop takes it, and the settled
order reads 0 like every wrapper permutation always did.

`enum_predicate_search` under `arms:6` was fz-kdt.131's facet 3 measured on the
production path for the first time: `[1, :ok]` reaching a `[integer]` body
through two arms whose heads overlap and neither of whose surfaces contains the
other. **fz-kdt.183** cured it by keying the two reducer specializations on the
list element they carry, so the arms no longer meet blind.
`dispatch_list_head_separates` — the written-down reproducer for the same
facet — reads 0 at EVERY setting, because `Enum.all?` consumes the first element
before the recursive dispatch: the values that reach the `[:false | :true]` arm
are `[false]` and `[]`. That pair is statically real and dynamically unreached,
and **fz-kdt.131** owns constructing a new live one.

**A row must OBSERVE before its zero means anything (fz-kdt.187).** The
tripwire counts the values it looks at as well as the ones that escape, and
`SurfaceMembershipCensus` exposes both. Measured at head, seven of the fifteen
rows the ratchet used to drive observed NOTHING — `00277_enum_tier0_fixture` at
the settled arrival, `arms:6`, `wrappers:1`, `wrappers:6` and
`wrappers:reverse`, and `enum_predicate_search` at the settled arrival and
`arms:6` — so their 0 said "nothing was looked at" rather than "nothing
escaped". The cause is **fz-kdt.199**, read off `interp --dump backend=`:
`00277` now publishes five construction wrappers and `enum_predicate_search`
32, and every one of them is single-member with NO selection plan, so
`select_construction_member` takes its `None if members.len() == 1` branch and
no dispatch runs. The cures above are real; those two fixtures no longer build
the shape that shows them.

The census stays a RATCHET with names, and it is now THIRTEEN named
`(fixture, arrival)` pairs:
`compiler2_no_value_reaches_a_construction_member_that_never_named_it` drives
the SETTLED arrival of `00183`, `00230`, `00418`, `00419`, `00420`,
`fixtures/00420_enum_take_drop_split`, `fixtures/01638_unused_range_binding` and
`fixtures/01450_dispatch_list_head_separates` (the last being the row that holds its header's
"dynamically unreached" sentence to the tree), plus five permuted arrivals
re-homed off the blind fixtures: `fixtures/00420_enum_take_drop_split` under `arms:6`
and each of the three wrapper orders — 23 of its 38 wrappers are multi-member
WITH a selection plan, so a permuted order really does reseat the members a
value is routed among — and `00419_enum_take_mixed` under `arms:6`, which is
where fz-kdt.183's "two list arms whose ELEMENTS differ" still lives. The gate
asserts a positive observation count before it reads the escapes, and pins
both, so a count that moves in either column is a new latent miscompile, a cure,
or a fixture that stopped exercising the property — and all three want the table
edited deliberately rather than a number re-blessed. The remaining `arms:` seeds
are the SWEEP's measurement above, re-read with the recipe rather than pinned in
process, because every one of them reads
what the settled row already pins.

**What it read before the spine.** fz-kdt.119 landed the tuple reading and
measured SEVEN fixtures and 268 occurrences (`00183` 16, `00230` 16, `00418` 4,
`00419` 16, `00420` 106, `enum_take_drop_split` 106, `unused_range_binding` 4),
and they were all one defect: a nested LIST position inside a fold's
accumulator, and a MISSING SPECIALIZATION rather than a blind dispatch. A
reducer is minted beside the fold's initial accumulator and carries that arrow;
`resolve_closure_call` used to intersect every later argument with it, so the
accumulator's ascent stopped one rung short and the accumulator the fold
actually produces got no specialization and no construction member at all.
fz-kdt.132 minted the rung and the tuple population emptied; fz-kdt.138 then made
those positions testable, at which point the two scopes coincided and the
instrument had nothing left to compare. All seven still read 0, and they are in
the ratchet table's first rows so that stays a measurement.

Arm order was the settled targets' order and nothing else before fz-kdt.129 —
the fixpoint's, which is the agenda's — and `enum_predicate_search` seated one
`List.reduce_while_step/3` dispatch's wide arm first under FIFO and its narrow
one first under LIFO. That pair is now seated the same way under both, and
fz-kdt.119 moved WHICH way: the two arms' `{:halt, :false}` and
`{:cont, :true} | {:halt, :false}` states used to be one question, so coverage
had to seat the wide arm first to keep a `{:cont, :true}` out of the narrow
arm's body. Both positions of that state are atoms, the test now asks them, a
`{:cont, :true}` fails the narrow arm's first question outright, and with
nothing left for coverage to protect the second conjunct — precision — seats the
narrow arm first. Measured at the landing: all four schedule lenses stay
byte-identical under FIFO and LIFO, and the corpus dump census stays at the same
three schedule-movers (`00277_enum_tier0_fixture`, `enum_map_family`,
`dead_closure_capture_empty_list`), which carry arms no seat can separate.
Re-measured at fz-kdt.107 step 3: the four lenses are byte-identical still, and
the census is unchanged at three.

**The schedule sweep recipe.** The perturbation above permutes ARM order; the
agenda's own order is a second axis, and it is measured by rebuilding with
`Agenda::pop` flipped from `pop_front` to `pop_back` (`crates/fz-engine/src/agenda.rs`) and
comparing the two builds' canon dumps over the corpus (`fz2-fifo` is the
unpatched binary, `fz2-lifo` the one built with `pop_back`):

    for fixture in fixtures2/*.fz fixtures/*.fz; do
      fz2-fifo interp --dump backend=fifo/$(basename $fixture).canon "$fixture" >/dev/null 2>&1
      fz2-lifo interp --dump backend=lifo/$(basename $fixture).canon "$fixture" >/dev/null 2>&1
    done
    for f in fifo/*.canon; do cmp -s "$f" "lifo/$(basename $f)" || echo "MOVER $f"; done
    grep -c '^ *key ' fifo/*.canon | awk -F: '{s+=$2} END {print "executables", s}'

A fixture that moves is one whose artifact the agenda decided; a total
executable count that differs between the two is the same finding read program-
wide. Both are answers no schedule may choose.

Re-measured at fz-kdt.183 (597 fixtures, 469 backend dumps, FIFO against a build
with `Agenda::pop` flipped to `pop_back`): TWO movers before the landing
(`00277_enum_tier0_fixture` and `dead_closure_capture_empty_list`; the
`enum_map_family` reading had already retired), ONE after
(`dead_closure_capture_empty_list` alone). The emitted executable count stops
depending on the schedule with it: 5,297 under FIFO against 5,298 under LIFO
before, 5,282 under both after. Both readings have the same cause — a
`List.reduce_*` activation that stood for two users over an element its key did
not name published whichever return the schedule delivered first — and the one
that remains is the empty-list ambiguity: `list_element_type([])` is `none`,
so an accumulator seeded with `[]` publishes no element evidence of its own.

Re-measured at fz-kdt.199 on a REFRESHED corpus — all 604 `.fz` files under
`fixtures2/` that exist at its base, 475 backend dumps; the 597-file list that
reading used had drifted eight fixtures behind the tree. Over that corpus the
returned axis leaves the schedule reading exactly where it was: TWO canon
movers before the landing and the SAME two after
(`dead_closure_capture_empty_list` and
`with_index_users_keep_nested_list_elements`, the second of which is one of the
eight the older list was missing), zero `run` stdout+stderr movers either side,
and the emitted executable count schedule-independent at both — 5,469 under
FIFO and LIFO alike before, 5,536 under both after. The `+67` between those two
totals is the returned axis's own cost, and it is the same under either
schedule, which is the point of reading it here: the axis adds keys, it does
not add order-dependence. On the older 597-file list the same two builds read
5,282 -> 5,357 with one mover, because the second mover is not in that list.

Re-measured at fz-kdt.120 (605 `.fz` files under `fixtures2/`, 476 backend
dumps): the reading goes to ZERO. TWO canon movers before the landing — the same
`dead_closure_capture_empty_list` and `with_index_users_keep_nested_list_elements`
— and NONE after, with zero `interp` and zero `run` stdout movers either side and
the emitted executable count schedule-independent at 5,755 under FIFO and LIFO
both, before and after. The cause named above is what went: the empty-list
ambiguity was the fz-f98.16 cleaner dropping a `[]`-pinned binding, which left an
accumulator seeded with `[]` publishing no evidence of its own, so whichever
return the schedule delivered first stood. The cleaner is deleted; the binding is
a fact; there is nothing left for the schedule to pick between.

The artifact rung materializes a `CallEdge::Dispatch` for the `::Dispatch`
answer: the plan is the runtime type-test graph, while each `DispatchCallArm`
carries the existing impl `CallTarget`, return flow, and extern marshal facts
outside `DispatchMatrix`. The arm table is in dense `OutcomeId` order, so a
winning outcome routes directly to its artifact-owned arm; it is not translated
through a copied body-id table. Dispatch misses are unreachable for closed
receiver unions that the implementations cover. A protocol callsite whose
receiver type reaches beyond every implementation carries a `LastResort`
(`Protocol.UndefinedError`, whose message names the kind of the receiver), so
the plan tests the receiver even where one implementation is left, and a miss
raises it on every path. A receiver that overlaps no implementation has no arm
at all: its plan is the fail node alone, and the plan charges the inputs its
last resort shows to the input demand as `Class`, so the receiver reaches the
raise. A plan with no outcome decides nothing, so the raise needs the value but
no literal it shows tells one meaning of the body from another: callers that
raise with different atoms (`Map.key_error/2` given `:a`, `:b`, `:c`) share one
activation. A plan with outcomes charges what its last resort shows as `Whole`,
because the outcomes bind parts of that subject and the key must keep them. A callsite plan with no last resort belongs to a
closure callsite or to a protocol call whose implementations cover the receiver;
its `Fail` node lowers to `Term::Unreachable` in native code and is an internal
error in the interpreter. There is no residual protocol-stub outcome in the
matrix.

A decision that can end with no outcome names what it raises:
`PatternDispatchPlan::last_resort` is a `LastResort`, set when the rows are built through
`SourcePatternRows::raising` and kept through narrowing and type mapping. A
`LastResort` has two forms: `Exception` (the exception module and the fields
the failure sets, each the plan's subject or a literal; the module's
declaration gives the rest) and `Reraise`, which continues the raise a handler
was delivered, with inputs 0 and 1 as its kind and value; a `try` handler's
dispatch, and an `after`'s dispatch with no rows, end in it. A plan with no last
resort belongs to a construct that handles the miss itself: a `with` binding
(its `else` takes the value, or without one the `with` yields it), a guard,
`receive`. Native
lowering of a reached fail builds the exception's struct and emits
`Term::Raise`, which calls `fz_panic`, or `Term::Reraise`, which calls
`fz_reraise`; the interpreter's `raise_last_resort` calls
`failure::raise_exception`, or `failure::reraise`, and then `after_panic`. The raise goes to the nearest handler, so a `rescue` around the
decision catches it like any raise; with no handler the process prints Elixir's
line for that exception and ends, and drivers read `Process.failed`, never
`halt_value`. See [exceptions](exceptions.md).

Narrowing keeps the plan's subject, guard and pin identifiers. The original and
trimmed plans share immutable guard expressions and the leaves they read.
Rebuilding the graph charges leaves only for retained guard tests.

A plan also records the tuple arity every outcome proves each input to have
(`PatternDispatchPlan::proven_tuple_arity`), read from the graph as built so a
later narrowing that drops the arity question keeps the proof. It is recorded
by the generic producer, whose resolver may read no types, and its readers
work per lowered body rather than per activation, so no reachability result
answers it for them. An inline
decision that cannot fail and proves its input an N-tuple asks the call that
produced the input for N fields, so `{a, b} = f()` receives `f`'s result as
lanes.

Runtime demand reads an inline decision's input as what its questions ask plus
what its arms read of the subjects they are handed
(`runtime_demand::inline_dispatch_input_demands`). The walk records each arm
entry's parameter demand, and each is lifted back through the subject's
projections: a tuple field becomes a field prefix, a bitstring field is a
`Matched` read of its source, and any other projection reads its source whole.
A handed subject is read as its arm's parameter reads it, so a rest the arm only
walks stays a cursor over its input. A callable handed to an arm is first-class
(`escape`) while keeping the calls the arm makes on it. The callsite-return
trace (`callsite_returns_feeding`) follows an arm parameter back to the input
it was carved from, so a callable taken out of a call's result by `case` or
`=` and captured across a later call keeps its boundary.

`pattern_dispatch_from_source` is the source-pattern producer. It consumes the
AST-facing `SourcePatternRows`, extracts positive proof paths into `Order::Source`
arms, and keeps pattern-specific payloads as opaque outcome metadata: body id,
leaf bindings, pinned inputs, prepared keys, and guard expressions. A row's
`RowTarget` is a body or the plan's miss. A miss row is an arm whose
`ArmTarget` is `Miss`: it has no outcome, and its leaf is the plan's one fail
node, the node a subject no row claims reaches, so the construct takes its miss
or the plan raises its last resort. Rows keep source order, so
`nil -> miss; false -> miss; _ -> body` sends `nil` and `false` to the miss
before `_` sees them, and trimming folds a `nil | false` subject to the fail
with nothing asked. Body ids increase strictly among body rows
(`NonMonotonicBodyId`); miss rows take no part in that order.
`find_redundant_rows_with_resolver` names rows by position; a miss row is never
reported, though it may be the row that covers a later one.
Inline lowering for function heads, `case`, `=`, `with else`, and `try else`, plus interpreter
receive probes and native receive codegen, walk the resulting
`PatternDispatchPlan` directly. Receive accept/reject policy is not encoded in
`DispatchMatrix`; selective receive remains a producer/outcome policy layered
above the same regions. For selective receive specifically, the winning outcome
is not "put the message somewhere and revisit it later". A hit outcome is a
projected outcome-closure payload for the winning clause body; a miss outcome is
"append the full message to the mailbox and stay parked".

Compiler2 semantic reachability is another consumer, not another dispatch
model. `compiler2/dispatch_reachability.rs` interprets the graph's edge proofs
against root input `Ty` rows. Before traversal it asks the plan's
`required_input` fact for each root: only a root the plan reads receives a
runtime envelope. It then follows the graph's proof subjects to project and
refine those roots; it does not scan graph nodes to derive a second
tested-input set. It never stores types by `SubjectId` and never adds
type/domain policy to this generic module. A runtime envelope replaces bare
inference templates in positive, recursively inspectable tuple/list/map/resource
slots with `any`, narrows unresolved negative exclusions instead of widening
them, and preserves callable arrows that the pattern graph cannot inspect.
Negative finite variable branches are erased while preserving their concrete
axes; negative cofinite branches with excluded variable IDs become empty. A
cofinite variable axis with no excluded IDs remains ordinary top. Exact tuple
and named-struct projections lift to their roots; ambiguous positional list
projections keep their root type on both edges. The traversal separately
retains the graph's branch-local empty/cons fact for each subject. When the
projected domain is already a list, proper or not, `not empty` therefore
proves cons and `not cons` proves empty; contradictory tail-shape paths are rejected
without adding spine length to the type lattice or covering non-list inputs.
Each reachable outcome retains its refined root inputs for clause analysis, so
reachability and clause binding consume the same proof.

The calculation is one forward pass over the graph, ordered by
`DispatchJoins`: each node is reached once per calculation, with the rows of
input types (`FlowRow`) that reach it, each with the list shapes its questions
proved. A question hands each row to the edges its proofs leave live. A join
merges rows that differ in at most one input into their union there, when
both carry the same brand slot there (`Types::brands_agree`), and keeps rows
that differ in two inputs apart: `(:b, :x)` and `(:a, :y)` would merge to a
rectangle holding `(:a, :x)`, which neither arrival holds. The misses of one
clause's questions about one input therefore meet at the next clause as one
row. Rows are merged in order of their inputs, so the meet does not depend on
the order arrivals came in. A merged row keeps the list shapes both rows
proved.

An outcome retains the rows of its node -- several when they differ in two
inputs; the semantic consumers (`case`, `receive`, function heads) group them
with `outcome_paths` and judge a spec refusal over the whole group with
`Paths`. A `Fail` node retains its rows too (`DispatchReachability::fail_inputs`,
non-empty exactly when the plan can fail): they are the inputs less what the
plan's outcomes match, as exactly as the questions on the way prove it. Type
analysis walks a dispatch's miss entry once per such row, with the dispatch's
inputs narrowed to it, as it walks an outcome's arm. So in
`with {:ok, v} <- x do ... else other -> ... end` over
`{:ok, int} | {:error, :e} | :none`, `other` is `:none | {:error, :e}`;
`{:ok, 1}`, which proves an integer only on its hit edge, leaves `other` the
whole of `x`'s type (fixture 02523). A `case` on a tuple literal narrows
the literal's items as well, each to its field of the row (see
[semantic fixpoint](semantic-fixpoint.md)).

## Vocabulary Boundary

DispatchMatrix has three layers that must stay separate:

- **Region question:** the semantic question, such as "is subject in this type",
  "is this value a cons cell", "is this key present", or "is this value equal to
  that literal or pinned value".
- **Branch evidence:** what becomes true only on a branch. A cons success can
  project head/tail. A map-key-present success can project the map value, even if
  that value is `nil`; the miss branch records absence. A failed empty-list
  question means "not empty list", not "cons".
- **Backend emission:** the current IR can still use `TypeTest`, equality,
  `IsListCons`, `IsEmptyList`, or `MatcherMapGet` plus `IsMapMiss`.
  Those names are lowering choices, not DispatchMatrix source vocabulary.
  A native body and a receive's dispatch function lower both list questions
  through `list_flag` (`native_codegen/list_question.rs`), which reads a kind only
  when the subject's type does not prove it a list.

Future dispatch changes should add producers on top of this model instead of
adding one-off pattern, protocol, or planner dispatch passes. Graph compilation
is tested with fake outcome handles, callsite-dispatch arm ids, and
source-pattern-derived pattern outcomes. Protocol dispatch and source-pattern
dispatch share the same decision model; runtime helper names that still say
"matcher" are ABI vocabulary, not a separate compiler data model.
