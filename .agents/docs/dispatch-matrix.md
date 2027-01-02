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
  `compile_dispatch_matrix` builds it from the arms a value can win
  (`winnable_arms`): an arm that asks every question an earlier arm asks is
  left out, and its outcome can win only by another arm.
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

`dispatch_columns` decides both, once, from the runtime questions the arms ask.

*Which*: only the inputs the alternatives do not all carry one observable
surface at. Where every arm carries the same surface the emitted test admits the
same values to all of them, so it separates nothing and the plan does not ask
it.

*In what order*: an input where some pair of arms is **separated** — their
questions admit no value in common (`separates_some_pair`) — is asked before an input the arms only **overlap** at. Among inputs of one kind the plan
keeps input order, which is determinism and nothing more.

The order is free to choose because a row is a conjunction over its inputs and
every row lists the same inputs: permuting the conjuncts leaves each arm
admitting exactly the set it admitted, arm order is untouched, and a first-match
walk over unchanged arms admitting unchanged sets routes every value where it
already went. What the order does decide is how many questions a value answers
on the way. A value bound for a later arm walks through the arms tested ahead of
it and leaves each at the first question that refuses it, so a separating input
costs it one question per arm skipped, while an overlapping input costs it that
question *plus* the separating one behind it.

This is Maranget's column selection, with one twist: our "constructors" are
type-membership tests that OVERLAP — `{:cont, C}` lies inside
`{:cont | :halt, C}` — so "separates" is the overlap verdict on the runtime
tests — `RuntimeTypePredicate::overlaps` — and not constructor inequality. The decision-tree spine is already in
`compile_arm_sequence`: it walks the columns in the order the rows state them
and shares one test node across the run of arms that ask a column identically.
What it lacked was a principled order, and it needs no verdicts of its own to
get one — every row of a selection plan lists the same columns in the same
order, so the block's arms already agree on which column comes next.

`List.reduce_while_step/3`'s `delivered_resume` continuation is the measured
case: two arms carrying `{:cont | :halt, {[int], int}}` and `{:cont, {[int], int}}`
at one input and two disjoint closure sets at another. Asking the closure first
costs two matched questions in either order; asking the tuple first costs three
for the values of whichever arm is tested second.

What this does NOT do is merge the two arms' separating questions into one test.
Sharing a test node needs the two arms to ask the SAME question, and a
separating column's questions are disjoint by definition; collapsing them would
need a proof that failing one arm's question implies passing the other's, which
nothing on the path supplies.

Every settled target is a destination. Which rows of a call are one target is
decided before any body is keyed, under *The arms of a call* below, so a plan
never offers two arms a test cannot tell apart and nothing is dropped from it.
A callsite with one target is a `Direct` call, not a one-armed dispatch.

The observable envelope is also the static projection surface. Plain-map
fields remain in it so map patterns can project and bind their values, although
the emitted `RuntimeTypePredicate::maps` question observes only map kind. Named
structs take the other branch: the envelope preserves the atomic schema tag and
clears positive fields because schema identity is the runtime question and the
settled schema/lowered struct operation owns field storage.

The plan's tests are the predicates of `Types::runtime_type_test_envelope`. The
envelope erases what no runtime test can read back off a value: a callable argument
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

### The orders no program states

A callsite's targets arrive in the order the semantic fixpoint found them, and
a callable value's surfaces in the order the demand walk met them. Neither
order is the program's, so neither decides anything. `separating_order`
(`call_arms.rs`) orders both by what the arms say. `CallableConstructionTargetsKey`
sorts its surfaces with `Types::cmp_activation_tys`, which walks the typed
arrows and callable identities; raw type handles and rendered strings never
establish an order.

`the_order_arms_are_tested_in_is_the_same_from_every_arrival` and
`the_arms_do_not_depend_on_the_order_of_the_rows` (`call_arms_test.rs`) hold
this over every permutation of their rows. Two tests hold it over whole programs.
`the_backend_program_is_the_same_whichever_order_rows_are_found_in`
(`drive_test.rs`) compiles a program again with its rows shuffled and compares
the artifact and what it prints. The shuffle (`call_arms::arrival`, test builds
only) stands where rows enter: the emissions of a call before
`coalesce_call_emissions`, and the surfaces of a callable before the key sorts
them. `the_backend_plan_is_the_same_whichever_order_the_agenda_pops_jobs`
reorders the jobs instead.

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
The two-test relations an order reads (containment, overlap, erasing overlap) are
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
  admit a value, so their order routes nothing.
- ERASING ON ACCEPTANCE. A head inside the question proves nothing about the
  tail, which no test reads unless the clause names it exactly. So two `NonEmpty` tests whose heads overlap AT ALL
  erase, however exactly the heads themselves are decided: `[int]` and
  `[int | :ok]` put the same question to a first element and disagree only about
  what may follow it.

Disjoint heads, and disjoint exact tails, are therefore the ONLY claimable
separations, and this direction is
load-bearing rather than conservative. Were "the heads differ" read as
separation, `[int]` could be tested ahead of `[int | :ok]`, and `[1, :ok]` would
pass the narrow head test and land in the body that reads every element as an
int. `lists_a_first_element_cannot_tell_apart_are_one_arm` holds this.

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

**What the head does not buy.** `[int]` beside `[int | :ok]` is two questions and
still one arm: their heads overlap, `[1, :ok]` passes the narrow head test, and
only the wide arm holds it, while the wide test takes every value of the narrow
one. Two lists whose heads overlap while neither holds the other are one arm
too: each would take a value of the other's. Disjoint heads keep their own
bodies.

**Every position is asked, at every depth.** A tuple position carries a full
predicate, so it is decided by the same lattice and the same three lowerings as
a top-level test, whatever axes it spans — a list-bearing position asks the list
axis, and a position holding a tuple recurses. There is no position a test
declines to ask.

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

## The arms of a call

A call reaches a callee along several paths, each with its own row of argument
types, and each row could be an activation with a body of its own. A running
value chooses between those bodies by tests, and a test is COARSER than the type
it is projected from: a list test reads the first cell, a map test reads that
the value is a map. A body built for one row may leave out a check its types
already answered. So a value may only reach a body whose inputs hold it, and a
body it must not reach has to be one it cannot reach.

`call_arms.rs` owns that rule, in two halves.

### Which rows are one arm

Arm E TAKES A VALUE IT DOES NOT HOLD from arm L when one value passes both
arms' tests and, at some input, a value L holds and E does not passes E's test.
L must then be tested before E. Two arms are ONE arm when

- each must be tested before the other, along any chain of such pairs, or
- one must be tested before the other and its test takes every value of the
  other, which would then never be reached.

A joined arm's inputs are the union of its members', column by column; where one
member's column holds the other's, it is that column. Joining repeats until
nothing joins, because a union can overlap an arm its members did not.

`%{a: :on}` beside `%{a: int}` is one arm: a test sees a map in both. `[int]`
beside `[binary]` is two: the first cell tells them apart. `int` beside `any` is
two: `int`'s test takes only integers, so it goes first and `any` keeps the
rest.

What the arms agree on is asked of none of them: the rule reads only the inputs
where some two arms say different things (`where_arms_differ`).

The question is `Types::runtime_type_question`: the plan's predicate, with a
named closure's own arrow kept. Two closures are told apart by the address of
their construction wrapper, so a closure less another one is still that closure.
`Types::held_values` is the type side of the same comparison: two types that
differ only in a closure's arrow hold the same values.

What L holds and E does not is a type difference, so the rule leans on a test
admitting everything its type holds, differences included. A tuple test reads
the arity and never what was subtracted: `{:ok, map}` less `{:ok, %{a: int}}`
still asks for pairs. An arity leaves the test only when no tuple of it is left
(`runtime_type_predicate_tuple_arities`).

### Where it is asked

`callee_bodies` is the one authority. It is asked where a body is about to be
keyed, before any body exists:

- **A call to a named callee.** `analyze_activation` walks the body, then
  `CallJoins::of` asks it of each callsite's rows, callee by callee. Where rows
  join, the body is walked again with those rows keyed by the joined inputs. A
  call's rows turn on the calls before it and never on its own result, so each
  walk settles at least the next call in order, and the walks end without a
  bound. A walk that is given up leaves nothing: its reads, waits and partners
  go with its `UseCollector`. A joined arm whose own key stands on a fact that
  is not ready ends the run with its reads and waits alone.
- **A callable value.** `DeriveCallableConstructionTargets(owner, value,
  surfaces)` asks it of every surface the callable is entered at, together,
  since which of them are one body turns on them all. A callable entered at one
  surface asks the same fact. What a caller names adds surfaces to the set the
  fact is asked of, but the body a surface enters is always the fact's answer,
  never one a caller names. A caller's naming moves with the demand of the body
  it names, so a choice taken from it could undo itself: fixtures `02640` and
  `02641` are closures that capture one of their own kind, which never settled
  when it did.

So an activation the rule refuses is never keyed, and no call, wrapper or dump
names it.

### The order arms are tested in

What is left can be ordered. `separating_order` takes, again and again, an arm
that no waiting arm must be tested before. Among those it prefers one whose test
lies strictly inside no other's, so a wide arm does not leave a narrow one
nothing, and `Types::cmp_activation_tys` settles what remains. The result is a
fact about the arms. If no arm is free to go, a pair that should have been
joined was keyed, and it panics rather than route a value wrongly.

`call_route` uses it for a call and `construction_member_selection` for a
wrapper's members. Plan row `i` is target `i` and selection row `i` is member
`i`, because the targets and members are listed in the same order.

Two callees are not joined by this rule: a protocol call's arms name different
functions, and no union gives one body that is both. Their order still comes
from it. `separating_order` tests the callee that alone holds a value before one
that would take it, and panics if neither can go first.

A call through a callable value has no route at all. The value it calls says
which body runs, so `callsite_dispatch_demands` asks nothing of its arguments.

Three things hold the landed artifact to the rule without consulting it:
`compiler2_dispatch_blind_escape_census_is_the_known_population` reads each
plan's order back, `compiler2_dispatch_offers_no_runtime_indistinguishable_arm`
looks for two arms with one question, and the dynamic tripwire below watches the
values themselves.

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
census fixtures carry plus 00637's `||` and `&&` (269 plans, 0 disagreements),
because the order rule speaks of the list and the graph is what execution
follows. A plan narrowed by what its subject is known to be
keeps every outcome id, but a `case` keeps an edge, an entry and bound
arguments only for an outcome its trimmed plan can win: `nil ->` on a boolean
subject has no arm in that executable's body. A `receive` plan is not trimmed,
so a `receive` clause that cannot win keeps its edge, its target entry has an
`unreachable` tail, and the site does not offer it.

TWO OF THE FIVE ARE THE COMPILER'S ORDER and three are the PROGRAMMER's. A
call edge's arms and a wrapper's members are ordered by `separating_order`. A
function's clauses, a `case`'s clauses and a `receive`'s clauses are tried
first-match in SOURCE order, which is what the language means, so those three
are counted for blind escapes under one source-order class instead.

The population, as the gate prints it:

| kind | plans | unreadable | blind readings |
| --- | --- | --- | --- |
| call edge | 6 | 0 | 0 |
| entry | 136 | 123 | 0 |
| case | 65 | 39 | 0 |
| receive | 2 | 0 | 0 |
| wrapper selection | 1 | 0 | 0 |

`compiler2_dispatch_offers_no_runtime_indistinguishable_arm` counts the groups
of arms with one question on its own fixture list, and reads **0**.

An unreadable plan is one that asks something other than a type: the reader
compares `Region::Type` questions only. The entry plans skipped ask
`Region::List` (73), `Region::TupleArity` (21), `Region::Equal` (17) and
`Region::Guard` (12); the `case` plans ask `Region::List` (16), `Region::Equal`
(12), `Region::TupleArity` (6) and `Region::MapKind` (5). The gate pins the
plans and the skips per kind. A guard that only calls type predicates is not
among the 12: it is read as the type questions it is (see pattern-matching.md).
A `Guard` cannot be read statically; a `List` or a `TupleArity` can, and reading
them is **fz-kdt.187**'s.

The census is a RATCHET pointing at its tickets, not a target: any other new
entry is a new latent miscompile and wants a ticket, not a re-blessed constant.

The static and the dynamic instrument see different subsets of the same class:
the static one reads pairs no run may reach, and the dynamic one reads values
the static reader's question cannot name. Both read zero and hold it.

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

Sweep the whole corpus by looping that over `fixtures/*.fz`. The whole 597-fixture sweep costs about 10s, and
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

**The measured population is zero on every fixture.**

**A row must OBSERVE before its zero means anything.** A wrapper with one member
has no selection plan, so a fixture whose wrappers are all single-member reads 0
because nothing was looked at. The tripwire counts the values it looks at as
well as the ones that escape, `SurfaceMembershipCensus` exposes both, and
`compiler2_no_value_reaches_a_construction_member_that_never_named_it` pins both
for its named fixtures after asserting that each observed something. A count
that moves in either column is a new latent miscompile, a cure, or a fixture
that stopped exercising the property, and all three want the table edited
deliberately.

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
instrument had nothing left to compare.

**The schedule sweep recipe.** The order the agenda pops jobs in is
measured by rebuilding with `Agenda::pop` flipped from `pop_front` to `pop_back`
(`crates/fz-engine/src/agenda.rs`) and comparing the two builds' canon dumps over the corpus (`fz2-fifo` is the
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
cofinite variable axis with no excluded IDs remains ordinary top. Tuple
fields, struct fields and map values under one known atom or integer key lift
to their roots; ambiguous positional list projections keep their root type on both edges. The traversal separately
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
