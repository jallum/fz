# Pattern Matching

Pattern matching has one decision model shared by function clauses, `case`,
`with else`, receive probes, and guard-compatible helper dispatch.
`SourcePatternRows` is row data over source patterns; `DispatchMatrix` owns the
questions, ordering, branch evidence, and executable `DispatchGraph`.

The pipeline is direct:

```text
source clauses
  -> SourcePatternRows
  -> PatternDispatchPlan
       graph: DispatchGraph
       payloads: outcomes, bindings, guards, pinned inputs, prepared keys
       graph payload: input_demand -- what the questions read of each input
  -> inline lowering / interpreter execution / receive codegen
```

There is no production `Matcher` data model. Pattern code must not rebuild a
second graph shape to satisfy an old ABI. If a path needs matching semantics, it
should consume `PatternDispatchPlan` or the underlying `DispatchGraph` directly.

## Layer Ownership

- `src/dispatch_matrix/pattern/source.rs` owns AST-facing row data and diagnostics over those rows.
  It does not own executable matching.
- `src/dispatch_matrix/mod.rs` owns the generic dispatch model: `Region`,
  `Order`, `Outcome`, branch-local `EdgeEvidence`, and `DispatchGraph`.
- `src/dispatch_matrix/pattern.rs` owns source-pattern production. It converts
  AST patterns into `RegionQuestion`s, consumes that temporary matrix into a
  graph, and stores pattern-specific payloads beside the retained graph as
  `PatternDispatchPlan`.
- `src/compiler2/jobs/body.rs` constructs inline outcome edges and their target
  signatures together; `jobs/native.rs` lowers the graph and its winning values.
- `src/ir_interp/dispatch_exec.rs` owns `Dispatch`, the interpreter's one
  dispatch door, for inline dispatch, function dispatch, guard helpers, callable
  construction and receive probes.
- `lower_receive_matcher` in `jobs/native.rs` lowers a receive's matcher, the
  function the scheduler shows each message, with the same
  `lower_dispatch_graph`. `lower_receive_projector` beside it lowers the
  projector of a clause whose arguments are not its roots: an IR function that
  takes the roots and reads each argument through the same subject reads
  (`dispatch_subject_var`). A root every way to the clause tested for a tuple
  of one arity (`DispatchGraph::proven_tuple_arity`) is a parameter of that
  tuple type, so its fields are read at fixed offsets. The projector is built
  per lowered receive, not per activation, so it reads the graph's tests rather
  than a reachability result.
- `hold_as_proven` in `jobs/native.rs` runs on the edge a passed test selects:
  when the question's hit (see "What a question proves" below) narrows the
  type the subject is held at, the subject is rebound to a `Prim::Proven`
  variable of `runtime_ty_of(held) ∩ hit`, and every read below that edge
  takes its type from it: after a tuple-arity test the fields are at fixed
  offsets. The meet is with what the subject can be at run time
  (`runtime_ty_of`, its type's runtime envelope), not with its type: a
  parameter typed by a type variable `a` meets no kind of value as a type
  (`a ∩ map` is `none`), yet the map it stands for passed the test, and its
  keys are read below it (fixtures 02534, 02535). A join keeps the rebinding
  only when every arrival made the same one.
- `ruled_out_by_proof` lowers only the miss edge of a question when no value
  the subject can be lies in its hit: `is_value_disjoint(held, hit)`, the
  run-time relation (see "Which predicate, where" in
  [set-theoretic types](set-theoretic-types.md)), never the typing relation
  `is_disjoint`, which calls a type variable disjoint from `int`. Removing a
  test is sound only when the run-time test itself could never pass.

Once a typed plan leaves its producer, `Rc<PatternDispatchPlan<Ty>>` is its
only retained representation. Inline control, receive control, call-edge
dispatch, and callable-construction selection all carry that same immutable
allocation through the artifact projections; cloning one retains identity, it
does not copy the graph or payloads. No plan leaves the compiler: a native
receive's `Term::ReceiveMatched` names the matcher and projector functions
lowered from the plan, not the plan.

## Test First, Project Second

Constructor projections are valid only on a branch where the constructor test
has succeeded. The graph carries that rule structurally.

For `[head | tail]`, the dispatch asks `ListCons(subject)`. The success edge
projects `ListHead(subject)` and `ListTail(subject)`; the miss edge does not.
A cons is non-empty and says nothing of its terminator, so the test passes
improper lists too. For a single list signature with element type `E` and
terminator `L`, `ListTail` gives `cons(E, L) ∪ L`. For unions and differences,
`Types::list_tail_type` keeps each tail for which some head forms a cell
in the source type.
For tuples, `TupleArity(n)` dominates every `TupleField` projection. Where the
subject already arrives in field form -- a caller delivered the tuple as one
lane per field -- the arity is read from the transport shape and the projection
is a view over those lanes, so the domination is structural rather than a
runtime test on a heap value. A `Region::Type` over such a subject is decided the
same way, one question per position, through the predicate's own
`tuple_positions` decomposition. For maps,
`MapKeyPresent(map, key)` projects a map value only on the present edge, so a
present `nil` value and an absent key remain distinguishable. The key is a
`ComparisonValue`, the type an equality question compares against: a literal
(`%{name: v}`) or a pin (`%{^key => v}`), which looks the map up by the value
the pinned variable holds, in a `case`, a `receive` or a closure head. A
pinned key is read as a plan input like any other pin and narrows nothing about
the map's type. It projects the value the map's type holds at the pin's type, or
at the one atom the pin's type is when it is exactly one.
A key that is neither is `SourcePatternError::UnsupportedMapKey`.
A literal key becomes a `MapKey` in one place, `GroundValue::as_map_key`: an
atom is that atom, `nil`, `true` and `false` are the atoms of those names, an
integer is itself, and a float or a binary has no `MapKey` (it is read by its
kind, `KeyAt::OfType`). The key a map-key question names
(`named_map_key`, `src/compiler2/region_proof.rs`), the projection of a bound value (`map_value_key`) and
the lowering of a map literal (`literal_term_ty`, `lowered_map_key`) all call it.
`fixtures/01767_a_map_pattern_looks_a_key_up_by_the_value_of_a_pinned_variable.fz`
checks the pinned form against Elixir on all three paths.

Compiled code decides a map-key question whose key is an atom or an integer
where the question stands. `WordKeyFind` (`native_codegen/clif.rs`) reads the
subject's header. For a flat map it compares the key's word against each
stored key word, then the stored key's kind. For a trie it hashes the key as
`TermHasher` does, an atom by reading the key hash its table keeps through
`Process::atom_key_hashes`, an integer by the finalizer, and walks the nodes
with a popcount at each (`docs/any-value.md`, the hash trie). Either way the
search ends in the value as the map stores it, a word and its kind, with kind
`NULL` for a key that is not there (the question a matcher asks is one compare
of that kind) and `nil` for a read that answers nil. No ref is built for the
caller to take apart again; a ref is made from the pair only where one is
needed. A subject the types prove is a map that names no module is not asked
its kind first. A struct, a value not proven a map whose kind is not `MAP`, a
walk that reaches a collision node and every other kind of key call
`fz_map_read` in `MATCHER` mode, which answers a word and a kind like the inline search.
A key the question names, a literal or a pin whose type is exactly one atom
(`Map.get(m, :b)`), proves the same thing: a map passes exactly when it lies in
`%{k => any}`, the open map that requires the key. A subject whose type holds
the key as a required field, a plain map or a struct, takes only the hit edge:
the miss edge is dead, the value's type carries no `nil` and the code no test
for it. A struct type requires a field only where something proved it: a value
built by `%S{...}` holds every declared field, and a head's hit is the pattern's
type met with the subject's, so a built struct passed through a `%S{}` head
keeps them. A struct pattern proves only what it tests: `%S{f: p}` is
`%{__struct__: S, f: p}`, one type question on `World::struct_pattern_ty` (the
maps whose `__struct__` is `S`) and then one `MapKeyPresent` question for each
field it writes, whose hit edge projects the `StructField`. So a struct that
lost a field (`Map.delete`) passes `%S{}` and the key question is asked at run
time, as in Elixir (fixtures `02484`, `02513`).
A pinned key typed as one atom or something else (`int | :a`) is not that atom:
`as_atom_singleton` answers only for a type that is exactly the atom, so the
key is read by its type and the miss edge stays.
A question about a literal atom key of a subject typed as one known struct is
not asked of the map at all: `key_read` (`docs/any-value.md`) answers it as
`Prim::StructKeyHeld` and `Prim::StructSlot`.
Function bodies and a receive's matcher (`Prim::MatcherMapGet`) go through it.
The sequences are
`fz_flat_get` in `bench/maps/floor/flat.s` and `fz_trie_get` in
`bench/maps/floor/trie.s`;
`fixtures/01768_a_map_pattern_finds_a_one_word_key_in_a_small_map_a_large_map_and_a_struct.fz`
holds the three layouts and the value kinds to one answer, and
`fixtures/01771_a_map_pattern_finds_a_one_word_key_in_a_map_past_the_flat_limit.fz`
holds tries up to three levels deep, new atoms, both key kinds in one map, and
a receive.

### What a question proves

`Region::proves` (`src/compiler2/region_proof.rs`) is the one answer to what a
question proves of its subject, as a `RegionProof`. Its `hit` is the type every
value that passes lies in. Its `miss` is present only when passing is exactly
being in `hit`, and is then what the miss edge takes away from the subject. A
question with a hit and no miss narrows only the edge that passed: `x == 3`
proves an integer, but an integer may fail it.

An equality question's operand is typed by one function, `operand_type`: a
literal has the literal's type, a pinned variable the type the reader holds it
at, and an earlier subject of the same pattern its projected type, each as the
running program reads it (brands erased, so two differently branded types of
one atom may still be equal). The reader says what it holds through
`EqualityOperands`: reachability holds the pins and the subjects at the types
its path's roots give them (`HeldOperands`), while guard unfolding, a question
about a literal and native lowering pass `NoOperands`, which types only a
literal. The question compares strictly (`===`), so the hit edge has the
operand's type; the miss edge takes the operand away only when it is one atom.
`x = :a; case v do ^x -> ...` holds `v` at `:a` on the arm that matched and at
`v`'s type less `:a` after it.

Reachability removes arms, so it asks what a value can be at run time: every
value a question reads enters `calculate_dispatch_reachability` at its
`runtime_envelope`, the pins the enclosing scope holds as well as the inputs a
test names. A pin held at a type variable (the parameter of a function that
arrived in a message) is any value there, so it proves nothing:
`def three(p), do: (case 3 do ^p -> :equal; _ -> :differ end)` keeps its `^p`
arm, where the typing relation would call `int` disjoint from the variable
and drop it (fixtures 02538, 02539).

The caller gives one type for every input of the plan. A different number of
them stops the compile: an input nobody typed is a fault, not a value that could
be anything. A call of a variadic extern passes more arguments than its dispatch
tests, so activation analysis hands over the types of the declared parameters.

| Question | hit | miss |
| --- | --- | --- |
| `Type(T)` | `T` | `T` |
| `Equal` an operand whose type is one atom (`:a`, `true`, `false`, `nil`) | that atom | the same |
| `Equal` an operand of any other type | the operand's type | none |
| `Equal` an operand the reader holds no type for; `Guard` | none | none |
| `IntegerIn` | every integer | none |
| `TupleArity(n)` | the tuples of `n` fields | the same |
| `List(Empty)`, `List(Cons)` | `[]`, every non-empty list | the same |
| `MapKind` | every map | the same |
| `MapKeyPresent` a key it names (a literal map key, or a pin of one atom) | `%{k => any}` | the same |
| `MapKeyPresent` a key known only by type; `MapSize` | every map | none |
| `Arity(n)` | the functions of `n` arguments | the same |
| `ByteSize` | every bitstring | none |
| `Bitstring` | by the alignment rule below | none |

Four readers use it:

- Reachability (`ReachabilityCalculator::apply_proof`,
  `src/compiler2/dispatch_reachability.rs`) sends an alternative of the
  subject's type disjoint from `hit` to the miss edge only, and one inside
  `miss` to the hit edge only. Otherwise, where the root's type can state the
  subject (`lift_projection_constraint`), the hit
  edge takes the alternative met with `hit` lifted to the root, and the miss
  edge takes it less the lifted `miss`, or whole when there is no miss. So
  after `%{a: _}` a `map` subject is `%{a => any}` on the hit edge and a map
  without `a` on the miss edge, and after `%{a: :x}` it is `%{a: :x}` on the hit
  edge and, on the miss edge, one type: the maps whose `a` is absent or holds
  anything else. A clause of several questions is missed at any of them, and the
  misses reach the next clause as one type too: a row remembers what its last
  missed question was asked of and what the question took (`Missed`), so where
  the second question was asked of what the first took, the two misses join as
  what the first was asked of less what the second took
  (`join_consecutive_misses`). `n` clauses that each test two keys of their own
  hand the clause after them one type with `n` exclusions, not `2^n` types. A
  question some value could answer either way leaves no such memory, and its
  rows join by union. A key known only by type also kills the hit
  edge of a map that can hold nothing at it (`key_present_holds_nothing`). An
  equality with an earlier subject narrows both subjects, each by the other's
  type, as described under "A Repeated Variable Is An Equality Question".
  Each dispatch an activation's walk reaches (its entry dispatch and each
  `case`) is lent to the raw event `fz.compiler2.semantic.dispatch_reached`:
  the plan, the input types the walk reaches it at, and the
  `DispatchReachability` (the edges of each test those types can take). A
  test none of whose visits takes the miss edge was decided at compile time;
  `map_key_decision_test.rs` reads the map-key decisions from it.
- `not` asks the complement of a question with a miss
  (`RegionProof::complement`), described below.
- A question about a literal fails when the literal's type is disjoint from
  `hit`, and holds when there is a miss and the literal lies in `hit`
  (`RegionProof::at_literal`).
- Native code holds a subject that passed a test at
  `runtime_envelope(held) ∩ hit` (`hold_as_proven`), and a map-size test that
  reads a property takes its domain from `MapSize`'s hit
  (`property_read_by_test`).

A bitstring pattern that is one unsized `binary` or `bits` field whose unit is 8
or 1 (`<<rest::binary>>`, `<<rest::bits>>`, `"" <> rest`) reads every bit of its
subject, so it reads none: `append_bitstring_pattern` asks it as
`Type(binary)` (unit 8) or `Type(bitstring)` (unit 1) through
`PatternResolver::whole_rest_type` (`WholeRest`), and matches the field's own
pattern against the subject itself. `rest` binds the subject, with the
subject's type met with the question's, and the plan holds no bitstring field.
`Type` is exact, so the clause after `<<_::binary>>` sees its subject less
`binary` (fixture `02522`). A rest with a size, a field before it, or another
unit is a bitstring question like any other.

Every other bitstring pattern is one question per field, and a bitstring question's hit
follows Elixir's alignment rule (`Module.Types.Of.bitstring/4`), read from the
plan that asks it (`PatternDispatchPlan::bits_past_whole_bytes`). Every field
reads bits, so a passed question proves a bitstring. A question that ends the
pattern, the last field or an unsized `binary` rest (which takes whatever
remains), fixes the subject's length; when each field up to it says how many
bits it spans past a whole byte (`BitstringFieldShape::remainder`), the subject
is a `binary` if they sum to whole bytes and `bitstring and not binary` if not.
An unsized `bits` field, or a size known only at run time with a unit that is
not a byte, says nothing, so the subject is a `bitstring`. `ast::bits_past_whole_bytes`
is the one sum of those remainders: the plan walks a field's `previous` chain
into it (`bits_through`, `bits_before`), construction feeds it each segment's
`bit_remainder`, and the constant folder keeps its running offset with it.
A bound `binary` or `bits` field is typed by its own remainder
(`Types::bitstring_of_len` in `project_subject`): `<<x::binary-size(3)-unit(1),
_::bits>>` binds a `bitstring and not binary`, `<<x::bits-size(16), _::bits>>`
and `<<x::binary-size(2), _::binary>>` bind a `binary`, and an unsized `bits`
rest binds a `bitstring`. A question read
while a guard is unfolded has no plan yet, so it proves a `bitstring`. A binary
literal in a pattern compiles to sized bitstring fields like any other binary
pattern. The meet with the subject's type does the rest: `int | binary` through
`<<"-", _::binary>>` is `binary`, and through `<<_::4, _::bitstring>>` is still
`binary`, since the subject holds no other bitstring. A miss of a bitstring
question proves nothing about a bitstring; the whole-rest pattern above is a
type question, whose miss does. Fixtures `02470`, `02471`, `02481` and `02522`
pin the keys, and
`src/compiler2/bitstring_pattern_narrowing_test.rs` reads them.
`record_rest_proof` keeps `rest_unproven`: a rest whose subject may still be a bitstring that is not a
binary is tested at run time (`a_binary_rest_is_tested_unless_subject_and_prefix_are_both_whole_bytes`).

For `%Box{value: x}`, the source producer asks `Region::Type` with Box's
atomic tagged-record `Ty`. Its success edge publishes a `StructField("value")`
projection; both a binding and a literal subpattern read that field subject.
The miss edge publishes no field access. Named fields resolve through the
runtime schema's named-field accessor; tuple offsets never establish struct
identity or field meaning.

`PatternResolver` supplies the source producer's two contextual answers:
struct types and guard-helper dispatch. Compiler2's `SourcePatternResolver`
uses the definition's World namespace and owner to resolve `ModuleTarget` to
`ModuleId`, then constructs the existing tagged-record type with unconstrained
fields. Definition diagnostics use that same identity resolver without needing
physical layout. Entry, guard-helper, and body jobs wait for the struct each
source pattern names and check the pattern's fields against it before
executable planning.

This rule is the reason the matrix carries branch evidence rather than letting
lowering freely materialize paths from syntax.

## A Struct Named By A Variable

`%m{f: p}`, `%_{}` and `%^m{}` decode (`decode_struct_binder_pattern`) to the
map pattern `%{__struct__: m = <atom>, f: p}`, where `<atom>` is
`Pattern::AnyAtom`, which asks `Region::Type(atom)` of the subject. Elixir
guards the module with `is_atom`, so a map whose `__struct__` is `3` is no
struct for any of the three. The same spelling as an expression is refused with
`parse/struct-name`, and so is a call or a literal that names no module, in
either place. `fixtures/02055_*` checks the patterns against Elixir on all
three paths.

## Pattern Payloads

`PatternDispatchPlan` keeps producer-specific payloads outside the generic
matrix:

- `outcomes`: body id plus source bindings for the winning row. A row that
  leads to the miss (`RowTarget::Miss`) has none (`dispatch-matrix.md`).
- `guards`: guard expressions and nested guard dispatch plans.
- `pinned`: names the patterns reach for but do not bind, each with the span
  that reaches for it, how it reached (`^name`, a guard variable, a bitstring
  size), and the input that delivers it when the rows carry a prematch.
- `prepared_keys`: the heap values a map pattern is keyed by -- atom, binary or
  float -- which the graph names by id instead of spelling out, so one prepared
  key is one value however many questions ask it. Each door decides when to
  build them.

The graph carries one payload of its own: `input_demand`, a slot per declared
input saying what the plan's questions read of it. `input_demand` and
`required_input` on the plan are how every door asks.

## Both Sides Of `=`

`p1 = p2` in a pattern decodes to `Pattern::Both(p1, p2)`; each side is any
pattern, so `%{} = m`, `m = %{}`, `{a, _} = {_, b}` and `[h | _] = [_, x | _] = l`
all decode. Every consumer handles the two sides against the same subject:
the planner (`append_pattern`) appends both sides' questions and bindings on
one subject, the lowering of a pattern that asks nothing (`bind_unasked_pattern`) binds both from one source, and the
collectors of bound names, pins and requirements recurse into both. Function
heads, `case`, `fn`, `receive` and body matches share this path. Reachability
and the interpreter, native and receive doors read only the compiled plan, so
they see no `Both`. A variable that appears twice in one pattern is not tested
for equality.

## Concatenation Patterns

`src/compiler2/quoted_concat_pattern.rs` decodes `<>` and `++` in a pattern
into patterns the matrix already knows; no new row kind exists.

- `l <> r` flattens, through chains and nested `<<>>`, into one bitstring
  pattern. A literal operand is a binary segment sized by its byte length. A
  pinned variable is a binary segment sized `PatternBitSize::ByteSizeOf(name)`: the
  byte size of the pinned value. The final name takes the rest as an unsized
  binary.
- `ByteSizeOf` reaches the matrix as `BitstringFieldSize::PinnedByteSize`, whose
  pin is delivered like any pin (lexical, or as a dispatch input when a lambda
  captures it). Each backend converts the pin to a size at match time through
  `fz_pinned_binary_segment_size`, which answers `u32::MAX` for a value that is
  not a byte-aligned bitstring, so the segment fails to match. The match
  path carries it as `BitSizeIr::ByteSizeOf`. A pattern field's spec is `BitFieldSpec<PatternBitSize>`, the only size type with
  `ByteSizeOf`; a construction's is `BitFieldSpec<BitSize>`, and its lowered and IR
  sizes (`LoweredBitSize`, `FieldSizeIr`) are a literal or a value, so none can say it.
- `[a, b] ++ r` is `[a, b | r]`; the left side must be a literal proper list,
  `[] ++ r` is `r`, and a chain merges.
- A left operand of `<>` that is a bare variable or `_`, a non-binary operand
  of `<>`, or a left operand of `++` that is not a literal proper list is
  refused with `parse/concat-pattern-operand`, in Elixir's wording.

## A Bitstring Size May Be An Expression

`<<n, body::binary-size(n * 2 - 1), rest::binary>>` and
`<<head::binary-size(byte_size(p) + 1), tail::binary>>` parse to
`BitSize::Expr` (`PatternBitSize::Expr` in a pattern): any guard expression other than a bare name (`decode_bit_size`
in `quoted_function.rs`). A bare name stays a `Var`, and a pinned
`binary` operand stays `PatternBitSize::ByteSizeOf`.

A pin in a size is a pattern's own form, taken out of the expression where a
pattern's size is made (`PatternBitSize::of_expr` in `ast/mod.rs`), so no
reader of a size meets a call to `^`. `size(^n)` is `PatternBitSize::Pinned`:
the binding `n` had before the pattern began, even when an earlier field binds
an `n` (`<<n::8, h::binary-size(^n)>>` reads the outer `n`, as Elixir does). A
pin inside an expression becomes a variable of its own, minted where it is
written, and `PatternBitSize::Expr`'s `pins` maps it to the name it pins. So
`size(^n + n)` reads two variables: `n` is the earlier field's, and the minted
one reads the outer `n`. No pattern binds a minted variable, so `size_guard` and
`scope.rs` resolve a size's names one way, an earlier field first and then the
binding from before the pattern, and only look a pin's name up in `pins`.
`fixtures/02555_*` and `fixtures/02556_*` check the pinned forms against Elixir
on all three paths.

- In a pattern, `bitstring_field` (`dispatch_matrix/pattern.rs`) compiles the
  expression with the same `guard_expr_from_ast` a `when` clause uses and
  stores it in the plan's `guards`; the field's size is
  `BitstringFieldSize::Guard(GuardId)`. Names an earlier field of the same
  bitstring binds are that field's subject; every other name is a pin, resolved
  like any size name. `collect_local_pattern_requirements` waits for the guard
  callees (`+`, `div`, `byte_size`, ...) a size calls, so a size may call
  whatever a guard may.
- Every backend evaluates the size with its one guard evaluator: the interpreter
  in `Dispatch::bit_size_value`, and native dispatch, a receive's matcher
  included, in `lower_dispatch_bit_size`. A guard that fails (a
  call that errors, an unbound earlier field) or a size the binary cannot hold
  is a miss of the whole bitstring test, as for a guard; the result narrows to
  `u32` like every other runtime size, so a negative size misses.
- The matrix charges a size guard's leaves like a guard's (`charge_guard`), so
  an earlier field the size reads is extracted even when no outcome reads it.
- In a construction, `lower_bitstring_expr` evaluates the expression into a
  value named by `segment_size(index)` before the segment's own value. That name
  stands for the size in the construction check (`construction_contract.rs`) and
  in the lowered `LoweredBitSize::Value`, so a negative size raises Elixir's
  construction `ArgumentError` through the same check a named size meets.

## A Repeated Variable Is An Equality Question

A name written twice in one row's patterns (`{x, x}`, `def f(x, x)`,
`[x | x]`, `%{a: x, b: x}`, `<<x, x>>`) is bound by its first occurrence and
compared by every later one, as in Elixir. `PatternDispatchProducer::bind`
keeps one `PatternDispatchBinding` per name, so a guard's view of the row and
the arm's bound arguments both see the first occurrence. Each later
occurrence adds `RegionQuestion::equality(this_subject,
ComparisonValue::Subject(first))`. A row's questions are asked in pattern
order, so the first occurrence's subject is already reached when the
comparison is asked.

`ComparisonValue::Subject` is the third operand of an equality, beside
`Const` and `Pinned`, and every evaluator compares it as strictly as a pin
(`1` is not `1.0`): `interp_value_eq` in the interpreter and
`IrBinOp::Identical` in native code, a receive's matcher included. The
question is not rebased into a caller by guard unfolding (the helper stays a
call), and charges the earlier subject's input as read in full. A map-key
question never holds a `Subject`.

Equality is symmetric, so reachability (`ReachabilityCalculator::apply_proof`)
narrows both subjects: the later one by the earlier one's type, then the
earlier one by the later one's. `def f(x, x)` called with `(int | :c, int)`
binds `x` as an `int`, although the first occurrence, which binds it, arrived
as `int | :c`. Each subject is narrowed in its root where the root's type can
state it: tuple and struct fields, list heads and tails, and a map value under
one known atom or integer key, so `%{a: x, b: x}` over `%{a: int | :c, b: int}`
is reached with `%{a: int, b: int}`. A map value under a key known only by its
type, and a bitstring field, narrow no root. Two fields of one tuple of a known arity are also
linked in the tuple's type (`link_equal_siblings`,
`Types::tuple_with_equal_fields`), the one shape the lattice can state two
equal positions in: `{x, x}` over `{:a | :b, :a | :b}` keeps the pairs whose
fields agree on the edge that matches and the pairs whose fields differ on the
other. `fixtures/02482_*` (pins) and `fixtures/02483_*` (repeated variables)
pin these types against Elixir on all three paths.

The same repeat of an underscored name warns `lower/repeated-underscored-variable`
once per later occurrence, in Elixir's words ("the underscored variable
\"_x\" appears more than once in a match ..."); `ScopeWalk::bind` in
`compiler2/jobs/scope.rs` sees it. `fixtures/01954_*` checks every pattern
site against Elixir on all three paths.

Reading an underscored name warns too: `lower/underscored-variable-read`, once
per place it is read, in Elixir's words ("the underscored variable \"_x\" is used
after being set ..."). `ScopeWalk::read` in `compiler2/jobs/scope.rs` sees every
read, a pin and a bit size among them. Only a name the source wrote warns, read
at a place in the source: a name a macro wrote does not, and neither does the
read the definition-time evaluator makes of what a module-body line binds, which
it writes without a span. `fixtures/02580_*` holds this.

## Pins Resolve Against The Prematch

A pin names a binding that existed BEFORE the pattern began. Three spellings
reach for one: `^name` (in a bitstring size too: `size(^name)`), a guard
variable the row's patterns do not bind, and a
bitstring `size(name)` no earlier field of the same bitstring binds. All three
become a `PatternPinnedInput` carrying a `PinnedKind`, which says what the
diagnostic has to say back: `Pin` names the pin and why it is undefined, and
the two spellings without a caret are `Variable`, an undefined variable.

`SourcePatternRows::prematch` is that snapshot, and it has two shapes.

- `Prematch::Lexical`, from `SourcePatternRows::lexical`: an enclosing scope
  holds the earlier bindings. `case`, `with`, `receive` and `cond` all match
  inside a body where that scope is live, as do the rows built to ask a
  question about patterns rather than to execute them. Each pin keeps
  `input: None` and travels to the lowerer, which resolves it by name.
- `Prematch::Inputs`, from `SourcePatternRows::entry`: the earlier bindings
  arrive as the leading inputs, and they are all there is. `entry_source_patterns`
  passes a lambda's captures paired with the input that delivers each; a `def`
  closes over nothing and passes an empty list. So `fn ^x -> ... end` pins the
  input that delivers `x`, while a `def` head can pin nothing at all.

`collect_pinned_names` resolves every pin against that snapshot, and
`pin_for_name` resolves the ones bitstring sizes create on first use. Under
`Inputs`, the producer then refuses every pin left unresolved — all of them at
once, in one `SourcePatternError::UndefinedPins`, because Elixir reports every
undefined name in a head rather than only the first. The diagnostics repeat
Elixir's wording: `undefined variable ^NAME. No variable "NAME" has been
defined before the current pattern` for a pin, `undefined variable "NAME"` for
a guard name or a bitstring size.

A clause becomes a dispatch row in one place, `compiler2::dispatch::surface_pattern_rows`:
its patterns after the leading inputs and its guard. A pattern carries no
type: a clause is chosen by its patterns and guards, and types are declared
with `@spec`. `::` in a pattern outside a bitstring segment is the error
`parse/misplaced-type-operator`, spanned on the `x :: T` and worded as Elixir
words it (`misplaced operator ::/2`); a call in a pattern is
`parse/call-in-pattern`, worded as Elixir words it (`cannot find or invoke
local foo/1 inside a match`, or `cannot invoke remote function :erlang.+/2
inside a match` for an operator); a pin of anything but a variable is
`parse/invalid-pin`, spanned on the pin and quoting it as written (`got:
^__MODULE__`). `entry_source_patterns` and the reification
of a guard helper both take their rows from `surface_pattern_rows`, so a call
and a guard ask the same question.

An extern's entry row takes the same shape: wildcard patterns and one
precondition per fixed parameter, from the contract's entry domain
(`extern_entry_preconditions`). An unproven argument that fails one raises the
same `FunctionClauseError`. The test for a `pid`, `reference` or `c_pointer`
parameter admits every value.

A guard helper's clauses are kept as facts over the helper's own parameters
(`PatternGuardDispatch::facts`, built in `PatternDispatchProducer::finish` and
defined in `dispatch_matrix/pattern/unfold.rs`). A clause's facts are the
questions its patterns and preconditions ask, the residual guard expressions
that are not questions, and what it answers: `Holds` with the facts of its body,
or a refusal (`False` for a body that answers false, `Fails` for a body that
raises, `Either` when the cause is not kept). No name is matched, so `is_integer`, `is_function/2`,
`is_struct` and a user's own helper unfold alike.

In `PatternDispatchProducer::add_row` the guard's top-level `and` chain is read
left to right (`admit_guard`). A conjunct that calls a helper with every
argument a variable the row binds or a literal is replaced by the helper's
facts rebased onto the caller's subjects (`unfold_call`): its questions are
asked of the argument's subject, placed after the pattern and precondition
questions and before the guard, and a question already asked of that subject is
not asked twice. Its residual expressions stay the guard, with the helper's
parameters replaced by the arguments. A literal argument is substituted, a
conjunct made only of constants is evaluated on the spot (`evaluate`), and a
question about a literal is decided at once (`decide_at_constant`): an
equality or a byte size by comparing the value, a tuple, list, map or function
question as false since a literal is a scalar, and a type or bitstring question
by the literal's type (`PatternResolver::holds_at_literal`, which reads the
question's proof). A helper
that ignores an argument asks nothing of it. A clause whose body raises answers
false, as it does in the guard evaluator, where any failure fails the guard.

The call unfolds only when one clause can answer true for the arguments
(`resolve`). Two clauses that can both answer true, or a live clause that
follows a clause that conditionally matches and answers false or raises (only a
negation separates them), leave the call as the guard it is, with the helper's
own plan embedded. A conjunct that is not a call or an `or`, a call under `not`,
a call with an expression argument, and one naming an unbound (pinned) variable
also stay guards. Names resolve through the same `bound` map the guard uses, so
the unfolded questions cannot disagree with the guard about which value a name
means. Every row source passes through `add_row`, so entry clauses, `case` arms,
`receive` arms and lambda clauses unfold alike, and the analysis reads an
unfolded question like an `is_*` guard's: the body narrows by it and an
activation whose type decides the clause skips the test.

An `or` is facts that hold in more than one way (`Alternatives`, in
`unfold.rs`): a disjunction of conjunctions, tried in order. `admit_or` admits
each side of the `or` chain as a guard of its own, so a side unfolds, asks and
splits like any other. A disjunction with more than one live side is not split
into rows (`MAX_ALTERNATIVES` is 1). When every live side asks one subject only
questions that, together, hold of exactly a type, the disjunction is one type
question over the union of those types (`Alternatives::type_union`, through
`PatternResolver::union`, which takes it only when the run-time type test asks
exactly the union, as `complement` does). So `is_integer(x) or is_float(x)` is
one question whose hit and miss are `int | float`, and `x in [:a, :b]`, which
expands to `x === :a or x === :b`, is one question over `:a | :b`; `not` of it
is the complement. The lattice has no integer singletons, so an `or` of `===`
tests of one subject against integers is no type; it is one question
`Region::IntegerIn` over those integers instead (`Alternatives::integer_union`).
`b === 32 or b === 33 or ...`, a `defguardp` with that body, and `b in [32, 33,
...]` all ask one `IntegerIn` (fixture 02015). Native lowering asks it as a kind
test and the windows of `emit_window_membership`
(`native_codegen/runtime_test.rs`): the set is cut into windows of 64
consecutive integers, each one unsigned range compare and one bit test, so a
set of bytes costs at most four windows however many values it names. The
interpreter looks the integer up in the set. Any other disjunction stays one
row, and the disjunction is the guard expression that row runs. An `or` with one live side, the others
refused, is that side's facts. No guard is read as more than one way today: `and` and `not`
refuse a product past `MAX_ALTERNATIVES`.

An exception anywhere in a guard fails the whole guard, so a disjunction can be
facts only when no side before the last can raise (`Conjunction::cannot_raise`):
a side that is only questions cannot, because a question mismatches where a
residual expression would raise; a residual, a refusal other than a plain false,
and a call to a helper that has no clause for some arguments (`partial`, set in
`resolve` when no clause matches every argument, or when a trailing certain
clause is refused for a reason other than false) can. Otherwise the whole `or`
stays the one guard expression the evaluators run, which stops at the first side
that raises.

`not A` is read when the questions `A` asks of each subject have, together, a
complement that is itself a question, because a row asks whether a question
holds and the matrix has no arm that matches by a question's miss
(`PatternResolver::complement`). Questions asked of one subject pass together
where their hits meet, and exactly there when each has a miss
(`RegionProof::and`): `is_function(f, 2)` asks that `f` is a function and that
it takes two arguments, and passes exactly the functions of two arguments. A
miss `T` complements to a type test over `Types::runtime_value_top() \ T`
(`runtime_complement`); the runtime top omits type variables, generic opaques
and C pointers. The complement is taken only when the run-time type test asks
exactly that type (`runtime_type_test_envelope` leaves it unchanged): a wider
test would pass values that pass the question too. So a type test, an equality
with an atom, `true`, `false` or `nil`, a tuple arity, a map kind, an empty list,
a cons test and a function arity each complement to the type that leaves them
out. `not (a or b)` is
the complement of its one type question when it is one, and otherwise
`not a and not b`, which is read when each of `a` and `b` is one way; `not (a and b)` is
the alternatives `not a`, `not b`, one way per subject asked; more than
`MAX_ALTERNATIVES` ways stays the one guard expression. A residual expression, a question with no miss (an
equality with a number, a binary or a variable, an integer set, a key test, a size test, a
bitstring test, a `Guard` question), or anything that may
raise (the `or` rule above) has no complement, and the whole `not` stays the one guard
expression the evaluators run.

Callsite and callable-wrapper selection project each argument surface before
building its runtime question. A surface refined from `any` may still carry
the complete variable and opaque axes. When the predicate reads those two
ambient axes together, it retains the exclusions on the concrete shape axes.
For example, a fallback that admits scalars and the empty list cannot select an
empty-only executable for a cons cell. Explicit unknown opaque surfaces,
including protocol domains, still use the conservative projection.

### Comparison questions

A guard conjunct that compares a bound variable with a literal, either way
round, is the equality question a pattern of that literal asks
(`admit_comparison` in `unfold.rs`, read before any call unfolds): `x === c`
for every literal, and `x == c` when `c` is no number, as only numbers compare
equal across types (`1 == 1.0`). So `x === :a` holds `x` at `:a` on the edge
that passed and at its type less `:a` after it, `x === 3` holds it at an
integer and keeps every type after it, and `not (x === :a)` is the complement
type test. `x == 3` stays the guard expression it is written as. `===` is read
this way only unqualified, as the operator; `Kernel.===(x, c)` is the call it
spells.

A guard conjunct `P == n`, either way round, where `n` is a non-negative
integer constant and `P` reads one property of a subject, is the question the
property asks of that subject. `P` is a call to an extern marked `projects:`
(see [externs](externs.md#a-call-that-reads-one-property-of-its-argument)), or a
call to a helper whose one live clause for those arguments returns such a call
-- `is_function(f, n)` returns `fz_function_arity(f) == n`, which rebases onto
the caller's constant arity. The set of properties is `ProjectedProperty`:

| Property | Question | Holds of |
|---|---|---|
| `arity` | `Region::Arity(n)` | a function that takes `n` arguments |
| `tuple_size` | `Region::TupleArity(n)` | a tuple of `n` fields |
| `map_size` | `Region::MapSize(n)` | a map or struct of `n` entries |
| `byte_size` | `Region::ByteSize(n)` | a bitstring that `n` bytes hold, a partial last byte counted |

A test that reads a property is also an answer to a clause that asks it. When
an executable's entry dispatch tests a subject's type and the matched edge
selects a clause whose parameter has the demand `Projected(MapSize)`, and on the
values the subject can be the type test and "has a map size" admit the same
values, native lowering lowers the test as one `Term::IfProperty`: the matched
block takes the count as a parameter, the off-domain edge goes to the other arm,
and the clause is entered with the count in place of the input's lanes
(`Provenance::Property`, so `fold_map_count` answers the clause's `fz_map_count`
with that variable). Only `map_size` is served this way; the other properties
and a clause entry parameter that is `Projected` are delivered whole.

Each input of an executable enters a clause in one of three shapes
(`InputEntry`, in `jobs/native.rs`): whole, in its own lanes; served, as the
count above; or unread, in no lane. `entry_shape` reads the shape from
`ExecutableRuntimeDemand::clause_param_reads`, what the clause body reads of its
parameter. It is not `value_demands`, which also holds what the dispatch reads of
the input to make the clause's arguments: a clause that binds only the tail it
matched (`def skip_ws(<<" ", r::binary>>)`) reads nothing of its subject, so its
entry block has no parameter for it, while the fallback clause that returns the
subject reads it whole. The entry block is made once, so every arrival shapes
the inputs the same way, or the compile stops (`clause_entry_block`).

Every other comparison stays the residue it was. The run-time test reads the
property in place on all three paths: `Arity` is a `RuntimeTypePredicate` that
admits callables of that argument count, and `MapSize` and `ByteSize` call the
total runtime readers `fz_map_size_of` and `fz_bitstring_byte_size_of`, which
take the subject as its stored word and kind and answer -1 for a value of the
wrong kind before any heap word is read, so no size matches it and asking a
number boxes nothing.

Reachability decides each question from the subject's type. `Arity(n)` has the
type `arrow(none^n, any)` -- the functions of `n` arguments -- exactly, so a
closure of known arity answers it and an arrow of another arity, or a type that
is no function, misses. `MapSize` and `ByteSize` only refine: a type with no map
(no bitstring) misses, and the match edge narrows to maps (bitstrings), but a map
type never implies a size, so the test stays. A tuple size narrows the tuple
exactly, as a pattern does. `MapSize` and `ByteSize` have no miss, so no
complement, and `not` over them stays a guard. `not is_function(f, n)` is the
type question over every value but the functions of `n` arguments: the run-time
test of that type passes every function whose arity is not `n`
(`callable_arities`).

A call that stays a guard inside a larger expression still makes its call, so
what it needs to answer at all is asked first (`ask_what_its_calls_need`): the
questions every clause that can answer asks, of a variable argument. `byte_size/1`
answers in its `when is_bitstring(bits)` clause and raises in the other, so
`def kind(b) when byte_size(b) > 1` asks `b` a bitstring before the guard, and
`kind(:a)` never reaches the body. A call is sure to be made at any depth of a
conjunct, under `not` and inside a comparison or another call's arguments, but
not under `and` or `or` within the conjunct, which may decide without their
right-hand side. A residual that is an extern call on a callable still reads the
callable whole, so the callable is constructed first-class.

## Type predicates

A one-parameter function is a type predicate when every clause has its own
`@spec`, each spec answers the literal `true` or `false`, the `true` clauses
come first, and the last clause's spec takes `any` (or `term`) and answers
`false`. It tests for the union of the `true` clauses' domains:

```elixir
@spec is_integer(integer) :: true
def is_integer(x) when is_integer(x), do: true

@spec is_integer(any) :: false
def is_integer(_), do: false
```

The shape is read once, when the function's source is noted
(`quoted_function::type_predicate`, stored as `FunctionSource::type_predicate`),
from the raw source: specs sit before their clause among the items, and
expansion passes them through unchanged, so nothing waits on the definition.
`jobs/type_predicate.rs` is the one place a guard learns what its callee needs
(`require_guard_callee`): a callee whose source is not noted waits on
`FunctionSource`; a type predicate waits on the `TypeDefined` and
`StructDefined` facts its specs name (builtin names need none) and on the
`GuardDispatch` of any other helper its clause guards call, and is then
published into the same `guard_dispatches` slot a reified helper fills, so
`World::guard_callee` reads either. Any other function waits on its
`GuardDispatch` as before. The published callee is the helper its clauses read
as, so a guard call unfolds to the questions the clause asks: one `Region::Type`
question for `is_integer`, the struct and each field for `%Point{x: _}`.

Publishing checks the clauses against their specs, and a mismatch is a
`spec/type-predicate-clause` error. It points at the clause and names the type
the clause admits beside the type its spec says. No call is at fault: the last
spec takes `any`, so every argument is in the contract's domain, and the two
disagree whatever the argument. The check runs when a guard or a call first
needs the predicate; one that nothing uses is not checked:

- each clause's body is the literal its spec answers;
- each `true` clause admits exactly its spec's domain. What a clause admits is
  the type its questions prove together (`GuardFacts::admits_exactly`, over
  `RegionProof`), with a tuple, map or struct field's question read as a type of
  the argument. `%Point{x: _}` admits `%Point{x: any}`; it does not admit
  `%Point{}`, which also holds a map whose `x` was deleted. A clause no type
  states is refused: a residual guard expression, a number literal, or one
  element of a list, whose type speaks of them all. Fixtures `02657` and `02658`;
- a clause may call its own predicate (`when is_integer(x)` in `is_integer`).
  The call asks the spec's domain as far as one run-time type test can, so the
  clause is accepted when the test asks exactly that domain and refused when it
  asks less, as for `[integer]` (fixture `02659`);
- the last clause (spec domain `any`, answer `false`) admits every argument:
  its patterns and guard ask nothing of the parameter.

A function whose clauses do not have the shape is an ordinary function; no
error names it, and its clause bodies are not compared with its specs. The
check runs when the predicate is first published, whether a guard or the
function's own entry dispatch asks (`plan_entry_dispatch` requires a predicate's
own callee), so a body call or a `&is_integer/1` capture and a guard use the
same definition.

A reified guard helper is an ordinary function, so `guard_dispatch_from_rows`
builds its plan with an empty `Inputs` list and a pin in the helper's head is
refused while the helper's own plan is built. The diagnostic therefore lands on
the helper, which is the locus Elixir names too, not on the guard that calls it.

A lambda closes over the names its pins reach for: `lambda_free_names` collects
the free names of a clause's parameters against the empty pre-pattern scope
before binding them, so a pinned capture is captured. A bitstring field's size
is walked too: a size name, or any name in a size expression, that the head does
not bind is a capture.

Nested guard calls carry their own typed operand-binding edge, and a child
prepared key names a caller `PreparedKeyId`. The source constructor lifts child
keys into the parent's existing prepared operands, transitively through
helpers. Receive therefore prepares constants before parking, not while probing
messages. Only the root ABI decoder knows flattened offsets; child execution
receives its own plan-local bindings. Caller demand follows the call operands,
never child subject ordinals.
Named helpers have no implicit lexical capture edge. A helper body names either
something its own head bound or something that was never bound, and lowering
the body says which, so an unresolved helper name is a construction diagnostic
against the helper even when the caller has a same-spelled binding.

`graph.subjects` is the sole retained subject graph. Source-facing
`PatternSubjectRef` values exist only during construction. Bitstring field
subjects carry their exact extraction recipe: source, preceding field subject,
kind, size (including a dependent subject), endian, signedness, unit, and whether
the field is last. Shape questions reference those subjects; consumers do not
recover field meaning from an arm or field ordinal.
Edge evidence reveals only projected subject IDs; it stores no second copy of
their source or projection recipe.

Test builds retain the consumed matrix only as a compile-phase witness for
source-arm census assertions. Release `PatternDispatchPlan`s do not contain it
or map it across type handles.

The generic `DispatchMatrix` sees only regions and opaque outcome ids. Bodies,
receive wakeup behavior, and guard result interpretation belong to the producer.

## The Interpreter's Dispatch Door

`Dispatch` in `src/ir_interp/dispatch_exec.rs` borrows what deciding a plan
needs -- runtime, types, program, module, the plan, and its `DispatchOperands`
(transport, inputs, pins and prepared keys) -- and owns the subject state the
walk fills in. Every step of the walk is a method on it, so a question reads its
operands rather than being handed them, and a type test asks
`Types::runtime_type_predicate` through the same context instead of a closure
built per call. The lane-form decomposition (`TypeTest::matches`) and the
whole-value answer (`TypeTest::whole_value_matches`) are two methods on the
reader half of that context, borrowed apart from the subject state they are
asking about; `backend.rs` answers only what the representation owns, which
callable a code word denotes.

The subject state is one slot per subject the plan's graph declares, allocated
once for the run, beside a journal of the subjects written since the branch
point the test being walked opened. A test that misses clears the slots its
journal names and a test that matches keeps them, so the questions after a taken
branch read what it learned and nothing a failed branch produced outlives it.
`undo` drains only the writes the branch it closes made, so what an earlier
branch learned still stands. Reading a bitstring is why it has work to do: it
binds field by field and can still fail on a later field, and a bitstring field
(and the position it ended at, `DispatchExecState::field_end`) is written only
inside the branch of the question that reads it -- nothing else produces one,
since `resolve_subject` answers no such subject -- so what a failed question
bound goes with it. A bitstring pattern is one question per field (see "A
bitstring pattern is a chain of field questions" in `dispatch-matrix.md`), and
each question starts from the end its predecessor recorded. Every other slot the drain clears is
produced again from the operands when a later question asks for it.

`Dispatch::run` is the only entry. It consumes the run and answers `Ok(None)`
where no clause matched, an error where the plan and its operands disagree, and
otherwise a `Decided`: the decision as a value, holding both the winning outcome
and the run that produced it. A winning outcome's arguments are read through
`Decided::subject_word`, off the operands the decision was made on, so nothing
rebuilds them and no caller can ask a run that never decided what it bound. A
guard's nested dispatch runs the helper plan through the same door; a helper
that matches nothing is a guard that does not hold, however deep in the guard
it was called. `OutcomeId` is dense and
plan-owned: every retained target table is built in that order, validates one
slot per outcome, and indexes its winner directly. Entry dispatch therefore
routes an `OutcomeId` straight to `ExecutableDispatch::clause_index`; call
dispatch, inline dispatch, and receive route it to their own target slot. A
source `body_id` remains plan payload; it is not duplicated into a retained
reverse lookup authority for target routing.

`dispatch_values` builds the operands every door needs beyond its inputs, and
each door goes through it. Its `DispatchSource` says where those come from:
`Inputs` reads a pin from the ordinal the plan's prematch recorded out of the
decoded inputs and gets one empty cell per constant the plan's patterns named,
while `Bound` reads both out of the environment values a match site named. A
guard helper is the one exception to building: its prepared keys are its
caller's, named by position, because the source constructor lifted every child
key into the caller's operands, so the helper reads through the caller's cells.

A prepared key is built the first time a question reads it and kept for the rest
of the run. A binary of 64 bytes or fewer is read-only data on every path, so
naming one as a key, or comparing against one in a guard, allocates nothing;
`fixtures/01542_map_key_unreached.fz` pins that at zero. A longer binary is
built on the process heap where it is asked.

Only a map pattern's literal heap key is prepared; a pinned key is already a
value. Every other constant a question
compares against is built where it is asked, through `dispatch_const_to_value`.

Inputs are borrowed as decoded -- `None` for a semantic input the ABI published
no layout for. An input the plan's demand says it reads is refused before the
run; reaching one inside the walk stops the run naming the ordinal, so the two
readings of "did this input arrive" cannot disagree quietly.

## Lowering Sites

- Multi-clause functions build one subject per parameter and route each
  outcome to its clause's body, which native code lowers as a block of the
  function that decides (see [pipeline](pipeline.md)). Exhaustion raises
  `FunctionClauseError`.
- `case` builds one subject for the scrutinee and routes each outcome to an arm
  entry. An arm has one way in, so native code lowers it as a block of the
  function that decides (see [pipeline](pipeline.md)). Exhaustion raises
  `CaseClauseError` showing the scrutinee. A scrutinee that is a tuple
  literal, `case {a, b}`, records the values it was built from, so each arm
  sees `a` and `b` narrowed to what its row leaves them (see
  [semantic fixpoint](semantic-fixpoint.md)).
- `pattern = value` is a one-row decision over the value
  (`Lowerer::lower_match`); exhaustion raises `MatchError` showing the value.
  In statement position the match reads as `case value do pattern -> rest
  end`: `Lowerer::lower_statements` hands the rest of the block to
  `lower_match`, whose single arm binds the pattern's names and runs the rest,
  and the arm's result is the block's result. A match that ends its block runs
  an arm that yields the value. A match whose value an enclosing expression
  consumes, such as `foo(x = 1)`, binds into the enclosing scope and yields the
  value. A pattern whose plan wins at its root, such as a bare name, binds
  directly with no decision.
- A condition that is a question about a name is a guard. `if`, each `cond`
  clause, the operands of `and`, `or` and `not` lower it as the
  one row `names when condition`, so each side knows what the answer proves:
  after `if is_integer(x)`, `x` is an integer in the `do` branch and is not one
  in the `else` branch (fixtures 02478 and 02479). `jobs/condition.rs` says
  which conditions are questions: type predicates of a name, comparisons of
  names and literals, and `and`, `or`, `not` of these. None of them can raise, so a guard answers as the expression would. Any other condition, such
  as `if ready?(x)` or `if rem(x, 2) == 0`, runs as written and is decided on
  its value, as below. In `and`, `or` and `not` each operand that is a question
  is decided as one and the rest run, so a condition that mixes the two still
  proves what its questions do: `if rem(n, 2) == 0 and is_integer(x)` enters its
  `do` branch with `x` an integer, because the join after the condition is
  walked once per answer, each with what led to it.
- `and`, `or` and `not` are decisions over a value; exhaustion raises
  `BadBooleanError` or `ArgumentError`. They are strict: only `true` and `false`
  are booleans to them.
- An `if` and a `cond` clause are each one decision over the condition's value
  (`Lowerer::compile_truthiness_dispatch`), with the rows
  `nil -> miss; false -> miss; _ -> body`, so it enters its body on any value
  but `nil` and `false`, as in Elixir. The miss is the rest of the cond, or,
  after the last clause, `CondClauseError` raised in place. A condition whose
  type excludes `nil` and `false` is entered with no test, so a literal `true`
  costs nothing; a boolean is asked only whether it is `false`, and in native
  code its own word answers that (`RegionOutcome::IsBoolean`).
- A `with` binding `pattern when guard <- expr` is one row, its pattern and
  its guard, as a `case` clause is (`WithBinding::Match`); the guard expands
  in `Guard` and is checked as any guard is.
- `with else` dispatches the unmatched value through the same machinery and
  raises `WithClauseError` when no `else` clause matches. The unmatched value
  reaches it narrowed by the binding's miss edge, as a later clause of a
  `case` is: after `{:ok, v} <- x`, the `else` sees `x` without `{:ok, _}`
  (see [dispatch matrix](dispatch-matrix.md)). A guard is part of the row:
  after `{:ok, v} when is_integer(v) <- x` over `{:ok, int | :a} | :none`,
  the `else` sees `:none | {:ok, :a}` (fixture 02524). Each `<-` of a
  chained `with` has its own copy of the `else`, so each copy sees what its
  own pattern and guard refuse.

Each of these plans carries the exception it raises
(`PatternDispatchPlan::last_resort`); see
[exceptions](exceptions.md) for the table of what each prints.
- `receive` builds one subject for the candidate message. The interpreter
  runs the plan against mailbox messages; native code runs the matcher
  function lowered from it.
- Function heads, inline `case`, `with`, `with else` and `=` outcomes do not
  re-walk syntax to bind values: an outcome argument names the subject each
  bound name reads. Only a pattern that asks nothing is bound from syntax
  (`bind_unasked_pattern`): every name in it is the matched value itself.
  A name an inline `case` or `with else` clause binds to the dispatch's input
  is that input value, as a function head's name is its parameter, so a
  callable bound this way is applied where it stands and is never constructed
  first-class. A name bound to a projection of the input, and every name of a
  `receive` clause, is an outcome argument. (`lower_match_clause_block`)

## Outcome Values and Retained Lists

Each inline or receive target slot owns its `OutcomeEdge` target and explicit
`{ subject, parameter: ValueId, role: Semantic | Physical }` arguments. Its
index is the plan-owned `OutcomeId`. The pattern payload and every target record
derive that identity from their shared slot; none repeats it or validates a
parallel copy.
Target parameters are constructed from that relation. Semantic typing and the
existing value-origin machinery borrow the owning body's plan and dispatch
inputs; keying, tuple/callable transport, and execution do not reconstruct
bindings by position or source spelling. Execution transfers the actual
successful state; native miss paths keep the pre-test state.

Receive origins terminate at `MailboxMessage(owner)`, not a fabricated caller
value. Semantic parameters project their types from mailbox `any` through the
winning plan's evidence. Native receive preserves subject-to-parameter identity
in its function ABI; pinned values and prepared keys are indexed by the plan,
never by source spelling. `PatternDispatchPlan::outcome_roots` names, for a
clause's arguments, the *roots*: the outermost argument subjects on each
chain of tuple-field, struct-field, list-head and list-tail projections (a
bitstring field or a map value ends a chain and is its own root). Roots are
disjoint, and each argument is a root plus the path of projections below it.
The native matcher ends every leaf in `Term::ReceiveAnswer`, which writes the
roots to its `out` buffer and returns the clause, and a clause whose
roots are not its arguments in order gets a projector beside the matcher
(`ReceiveClause::projector`): an IR function whose parameters are the roots and
whose one `Term::ReceiveAnswer` writes the arguments, each read back out of its
root by those paths; the interpreter reads the same table. A sender-side winning probe runs the matcher on the sender and
copies each root once, with no record of what it has copied, into a gift on the
sender's own heap; the receiver grafts the gift at its next dispatch and
projects its arguments from the roots it finds there. A pattern like
`[_, head | tail]` gifts the second cell alone, and `head` and `tail` are read
out of the receiver's copy of it. Misses and timeouts expose no
outcome arguments.

A one-cons `List` construction may carry `ListRetention { source, permission }`.
A construction is one-cons when it has one item, whatever its tail: `[h]` and `[h | []]` are the same
list, and a construction with no tail ends in the empty list on every backend.
The source is an ordinary traced physical operand through entries, captures,
and `Prim::MakeList`, not a head-to-source capability map. A source that is
the decision's own input is that input value, captured by the arm like any
other value; only a subject with no value of its own in the deciding entry,
such as a projected tail or a received message, reaches the arm as a
`Physical` outcome argument. Identical head/tail
contents retain the source even when published. Changed contents require both
construction-owned `Rewrite` permission and a runtime unaliased cell; otherwise
they allocate. Body-local permission examines the existing origins and reachable
entry DAG: desired operands cannot retain the source, and no later competing
use may retain it. A live ancestor/equal path retains the cell; a strict descendant
does not reach its parent. Another construction's retention is an exact-cell
identity edge, not access to the source's old children. The result and its pure
projections are the new owner; exclusive arms may each receive conditional Rewrite.

Actual call arguments and tuple fields own `Transfer | Share` annotations;
the backend job later downgrades a call argument's `Share` to `Transfer` when
every local callee only reads that parameter (see
[any value](any-value.md#a-call-argument-whose-callee-only-reads-it)).
Peer overlap and caller-retained semantic/physical sources force Share before
independent incoming or returned roots are used. Both questions -- where a value
is defined, and whether a use that can still happen wants it -- are answered
from the body's tables (see [pipeline](pipeline.md#function-local-control-is-an-entry-graph)),
so a decision costs a lookup rather than a search through the body. A value that
several deliverers join (the arms of an `if` or `case`, or a call and a local
value) is one of the values they deliver, so it overlaps what one of them
overlaps, each judged by its own origin. A delivering call's result is a root of
its own, so an arm that raises holds nothing the program still uses, and an arm
that builds a value holds only what that value holds. Unknown overlap stays
conservative; one-shot captures themselves do not split ownership. Receive arms
share their traced physical capture layout. The runtime guard and container/copy
publication rules live in [AnyValue's shared lists and structs section](any-value.md#shared-lists-and-structs).

## Guards

Guards compile into `PatternGuardExpr`. A call in a guard resolves, through
`PatternResolver::guard_call`, to a `GuardCallee`: either a helper or an extern.
The callee may be named on a module alias (`Kernel.f(x)`) or on an Erlang-style
bare-atom module (`:erlang.binary_part(b, 0, 1)`): `Callee::for_call` resolves
both to the same exact callable. `binary_part/3` is guard-callable because
`:erlang.binary_part/3` clause 1 is one extern call, `fz_binary_part`, over
normalized bounds, and its other clause only raises.

`left in right` and `left not in right` in a guard are expanded by the quoted
expander (`expand_guard_membership`, rules in `source_sugar::rewrite_guard_membership`)
before decoding, as Elixir's `in` macro does: a literal list becomes an `or`
chain of `===` comparisons (`1 in [1.0]` is false), an empty list becomes
`false`, and an integer-literal range, with or without a step, becomes
`is_integer(left)` with bounds and, for a step other than 1 or -1, a `rem` test.
A right side that is neither stays `in` and fails as not dispatch-pure.

A helper call lowers to a nested `PatternGuardExpr::Dispatch` whose
`PatternGuardDispatch` contains a full `PatternDispatchPlan` for the helper
clauses plus one expression per helper body. That helper is shared, not copied:
the node holds an `Rc<PatternGuardDispatch>`, so every reference to a helper --
across guards, across clauses and across caller plans -- names the one artifact
`Job::ReifyGuardDispatch` built, and `World::guard_callee` hands out that same
pointer. Guard helper lowering tracks a call stack
and rejects cycles with `GuardCallCycle`.

An extern call lowers to `PatternGuardExpr::Extern { extern_fn, args }`. Every
extern is guard-callable. `Job::ReifyGuardDispatch` publishes the same
`GuardDispatch(function)` fact for an extern, holding a `GuardExtern` built from
the extern's settled wire, so a guard waits on the extern's `FunctionContract`.
`GuardExtern::new` admits parameters of class `I64`, `F64`, `Any`, `StoredValue` or `BinaryCursor` and a return
of `I64`, `F64`, `Any`, `StoredValue`, `Bool` or `Never`, either plain or `Checked` (an extern that
declares `raises:`; a `Checked` return is never `StoredValue`, whose two words leave no
register for the failure flag); any other class (a binary, a pair, a variadic extern) is
refused with `GuardExternClass` where the node is made, so no evaluator is handed
a call it cannot carry. A `Checked` extern's failure is the guard's failure: the
clause does not match and nothing is raised. The two evaluators each handle the
node once:

- the interpreter's `eval_guard` calls `call_lowered_extern`, and
  `ExternCallValue::CheckedFailure` ends the guard with `DispatchStop::NoMatch`;
- native lowering (`lower_guard_extern`), for entry dispatch, `case` and a
  receive's matcher alike, emits `Prim::Extern`, declares the extern the first
  time a guard names it, and branches a `Checked` return's `failed` lane to the
  guard's failure block.

The arithmetic operators in a guard (`+ - * / %`, unary plus and unary minus) are calls, not
guard operators: `guard_expr_from_ast` resolves them through `guard_call_expr`
to the same Kernel functions a body calls (`BinOp::arithmetic_function`,
`CallableName::negation`; unary plus is the call `+/1`), so a program that imports its own `+` is answered by
that `+` in a guard as in a body, and a failed operation (overflow, `rem` or
`/` by zero) leaves the clause unmatched. `PatternGuardBinOp` keeps comparison
and boolean operators; `PatternGuardUnaryOp` is `Not`.

A helper's dispatch graph tests the clauses of every operand type, and is
shared by every caller, so a value meets tests its own type already answers. In
codegen, a test the lane decides is answered without a branch: `settled_by_lane`
asks `RuntimeTypePredicate::settled_for_scalar_lane`, and
`emit_runtime_type_branch` turns the answer into a plain jump.

Dispatch lowering settles a test earlier, by the subject variable's type, in
`settled_by_type` (jobs/native.rs). It reads what the variable can be at run
time (`runtime_ty_of`, the runtime envelope of its type), never the typing
relation: a variable typed by a type variable can be any value, so a struct
test of a function's parameter that arrived in a message is asked, not
settled false. A type whose runtime predicate shares no
value with the test's hit predicate fails the test. One whose predicate lies
inside the hit predicate passes it. Nothing else is decided there.
- It answers the tuple-arity, callable-arity and map-kind tests, the
  lane-form type test (all through `type_test`) and the list questions
  (`Region::List`, against the empty list or any cons cell).
- A tuple held as lanes is no list.
- Only the live successor is lowered. So a helper whose clause head is a cons
  pattern, called with an integer, an atom or a tuple, lowers only its failure
  successor, and its `ListHead` and `ListTail` projections are never emitted for
  a value that is not a list.
- Native therefore binds no value typed `none`.
- The readers of a wrong lane (`as_raw_i64`, `as_raw_f64`) refuse rather than
  reinterpret.

`tests/guard_matrix_test.rs` runs 296 generated mixed-lane guard programs
(`tests/guard_matrix/programs.json`, with Elixir's answers recorded in it) on the
interpreter, the JIT and AOT, as one test per operator and left operand kind (a
program belongs to the group its name starts with, and one test checks that
every program has exactly one group); `tests/guard_matrix/generate.py`
regenerates the table, and the test's doc gives the command.

An extern whose return is `none` fails the guard and is not called. That is
decided by the declared return, not by a name: `Kernel.raise/2` reaches
`fz_panic :: none`, so a helper clause
`def tuple_size(_), do: raise(ArgumentError, "...")` makes the guard false for a
non-tuple and raises `ArgumentError` in a body. A call that can only abort is
one `PatternGuardExpr::Fails` node, made in `guard_expr_from_ast` for an extern
returning `none` and for a helper whose every body is itself `Fails`: the callee
is resolved before its arguments, so they are never built and no evaluator
lowers them. The walk that gathers what a guard function's reification needs
(`collect_requirements`, `jobs/dispatch.rs`) follows the same order: it asks
whether the callee only aborts (`only_aborts`) before it looks at the arguments,
so an aborting call's arguments may be anything, a struct literal or a call to
an impure function included, and name no requirement. A function's domain is
therefore written once, in its Kernel heads, and the extern under it is only
called inside the domain.

Failing is propagated to the guard, not to the helper: a helper that matches
nothing, or an extern that aborts, makes the whole guard false however deeply it
was called, so `not (map_size(x) == 0)` is false for a non-map. `and` and `or`
evaluate their right side only when the left leaves it open, in all three
evaluators. The Kernel functions a guard may call this way are `map_size/1`,
`tuple_size/1`, `elem/2`, `length/1`, `bit_size/1`, `byte_size/1`, `hd/1`, `tl/1`, `abs/1`,
`round/1`, `trunc/1`, `floor/1`, `ceil/1` and the `is_*` type tests; `is_tuple/1`
is a typed-head helper over `tuple`, like the other type tests, and
`is_function/1` is one over `fun`. `is_function/2` checks its arity first and
raises `ArgumentError` for one that is not a non-negative integer, so in a
guard such an arity makes the guard false; for a function it compares the
arity the closure header records (`fz_function_arity`). `abs/1` and the
float-to-integer conversions are typed heads over `Checked` externs
(`fz_op_abs_i`, `fz_op_round_f` and its siblings), so a result outside the
64-bit range fails the guard; their last clause raises `ArgumentError`, which is
the guard's failure for a non-number. `hd/1` and `tl/1` test the cell with
`fz_list_is_cons` in a clause guard and read it through the private helpers
`head_of/1` and `tail_of/1`, whose `[head | _]` and `[_ | tail]` patterns load the
cell inline. `fz_list_is_cons/1` is a spec-form predicate over
`nonempty_maybe_improper_list`, like `is_list/1` over `list`, so the guard narrows its
argument to a non-empty list: the helpers are proven total behind it, and the
`@spec`s of `hd/1` and `tl/1` (`nonempty_maybe_improper_list(a, any) :: a` and
`nonempty_maybe_improper_list(a, b) :: [a] | b`) return the element and the tail
types. A call proven to pass `[]` or a non-list is a compile-time `spec/violation`.
A guard's operands include every literal a scalar or binary can be (an integer, a
float, a binary, an atom, a boolean, `nil` and a module alias:
`PatternGuardExpr::Const(GroundValue)`) and the tuple, list and map literals
(`Tuple`, `List`, `Map`), whose parts are operands themselves, so
`when {x, y} == {1, hd(list)}` and `when map_size(%{k => 1}) == 1` are guards. Each
evaluator builds one as a body does, on the heap of the process that runs the guard:
`make_tuple_on_proc`, `interp_list_cons` and `make_map_on_proc` in the interpreter,
`MakeTuple`, `MakeList` and `MakeMap` in native lowering. A part that fails, as
`hd([])` does, fails the guard. `[]` is a `List` with no items. The comparisons are
the ordinary `==` and `===`, so `c === []` and `not (c === [])` answer as in Elixir
for a value of any type.

`PatternGuardExpr::operands` lists the expressions whose values a guard expression
takes, and `Expr::aggregate_parts` the parts of a tuple, list or map literal in the
source; the walks over guards read those. `walk_guard_calls` and
`guard_expr_from_ast` each name the operand forms, so a new one is added to both. A
bitstring, a struct, a map update and a field read (`x.a`) are refused as not
dispatch-pure.

A guard passes only when its answer is `true`, not on any truthy value:
`when x` refuses `:yes` and `1`, and so does `when hd(list)` or a `defguard`
that answers its argument (fixture 02673). `lower_guard_answer` in native
lowering and the `Region::Guard` arm of `dispatch_exec.rs` in the interpreter
ask it of the whole guard; an operand of `and`, `or` or `not` that is no
boolean fails the guard before that.

A receive guard's comparisons are a body's. `lower_guard_binop` names the
`IrBinOp`, and `lower_cmp_binop` and `lower_eq_binop` (`native_codegen/prim.rs`)
emit it in the matcher as in any function. A pinned match and a literal pattern
are `IrBinOp::Identical`, which tells `1` from `1.0`. A matcher holds its
message as a stored word and kind, and `lower_eq_binop` compares a value held
that way with an unboxed atom, or under `Identical` an unboxed integer, by two
inline compares, of the kind and of the word (`raw_scalar_vs_stored`). `==` and
`!=` against an unboxed integer ask `fz_op_eq`, because a float
may equal it.
Two unboxed ints or atoms, however held (including a constant of no recorded
type), are decided without a call: the same kind compares the two words, and
differing kinds are never equal (`raw_scalars_equal`). A map pattern's key test
is one such pair, the kind `fz_map_read` returns against the atom `false`.

### A Guard Already Answered

A guard names the values it reads by its plan's subjects, which mean nothing
in another plan. `PatternDispatchPlan::guard_key`
(`src/dispatch_matrix/pattern/guard_fact.rs`) writes a guard the graph asks as
`Region::Guard` with each subject as its path from a plan input (the input's
ordinal, then the projections taken from it), so the same expression over the
same input has the same `GuardKey` in every plan. A guard that reads a pin, a
helper's dispatch or an extern has no key. A `GuardFact` is a key and whether
the guard passed.

`calculate_dispatch_reachability_knowing` takes facts the caller holds about
the inputs. At a `Region::Guard` whose key a fact names, the edge the fact
contradicts takes no row (`ReachabilityCalculator::answered`), so the other
edge alone is reached. A fact decides only a guard with the same key:
`n > 0` passed says nothing about `n > 5`, though it follows for some values
(`a_guard_answered_decides_no_other_guard`). A fact never changes a row's
input types. `calculate_dispatch_reachability` is the same calculation with
no facts.

### Receive Guards Run On The Sender

A send to another process runs the receiver's parked matcher on the sender, so
the matcher's process argument is the sender and serves allocation only. A
guard therefore never asks it for identity. `lower_receive` hoists every
zero-argument call a receive guard makes (`hoist_zero_argument_guard_calls`,
`jobs/dispatch.rs`): the call becomes an ordinary call the receiver evaluates
before it parks, its result is bound to a generated variable, and the guard
reads that variable, which the plan pins like any guard variable the patterns do
not bind. A zero-argument call has no inputs but process state, so `self()` and
every other identity builtin reach the matcher as a pinned value in the park
record, and a constant helper such as `answer()` keeps its value. The
interpreter evaluates the same plan and reads the pin from the same slot.

Guards run on the sender under the probe, so they must be pure and non-faulting.
The exception-handling design (fz-sc8.9 and fz-sc8.24, PR #278) keeps guards
non-faulting, and gift-heap send depends on that.

`compiler2_receive_guard_zero_argument_calls_lower_to_pinned_values` pins the
lowered shape, and fixture 00904 pins the behaviour: a message carrying the
sender's pid misses and one carrying the receiver's pid hits.

## Diagnostics

A missing clause is not a compile-time diagnostic. A function or `case`/`with`
whose clauses do not cover every input compiles clean; an input that reaches
none of them raises `FunctionClauseError` or `CaseClauseError` at runtime, the
same exception Elixir raises for the same program.

What the compiler does flag at compile time is the opposite shape: a clause
that can *never* run because an earlier clause already matches everything it
could see. `src/dispatch_matrix/pattern/source.rs` finds this from the
compiled plan, not from a syntax walk. `find_redundant_rows_with_resolver`
takes the caller's own already-compiled `PatternDispatchPlan` for the real
rows — real guards, nothing normalized away —
and asks the resolver which body ids some input can still reach.
`PatternResolver::reachable_bodies` is answered by the typed reachability
calculator (`calculate_dispatch_reachability`) given inputs of `any` type, so
coverage is the same entailment real plan trimming uses: after `is_integer(x)`
misses, the literal `1` cannot match, and a clause `def g(1)` behind
`def g(x) when is_integer(x)` is unreachable. A row whose body id is missing
from the answer is unreachable; its `RedundantRow` names it by position
(`row`) and also names the earliest earlier row (`covered_by`, also a
position) whose own coverage, once you replay just that prefix plus the
redundant row, already renders it unreachable on its own. A row that leads to
the miss has no body to lose and is never reported, but it can be the row that
covers a later one.
Coverage only grows as earlier rows are added, so the first prefix that
reproduces the miss is the row responsible for it, and the search halves the
prefixes to find it.

A clause that repeats an earlier one never reaches the calculator.
`winnable_arms` (`src/dispatch_matrix/mod.rs`) leaves an arm out of the graph
when it asks every question an earlier arm asks, since that arm took whatever
it would match: the third clause of `k(1)`, `k(2)`, `k(1)`, and `k({:a, 1})`
behind `k({_, 1})` whatever stands between. The questions say so where types
cannot: the type of `1` is every integer, so failing `1` narrows no type
(fixture 02670). The arm's tests are not in the plan either, so none of them
runs. Two guards kept as expressions are two questions even when written
alike.

A guard made of constants is decided where it is written, as a helper's body
is (`admit_opaque`, `src/dispatch_matrix/pattern/unfold.rs`): `when true` and
`when 1 == 1` ask nothing, so the clause covers what its patterns match, and
`when false` and `when :yes` leave the clause no way to match, since a guard
passes only on `true` (fixtures 02671, 02672). A clause that cannot match even
alone is not redundant: no earlier clause took its values, and the search for
one starts from no clause at all.

Because the check runs on the real compiled plan, a guard that is more than a
type test is never mistaken for covering: `x > 0` stays a `Region::Guard`,
which the calculator never decides, so both of its outcomes stay reachable
and the clause behind it is not redundant. A guard that is a type test
(`is_integer(x)`, `is_atom(x)`) is a type fact, and a guard that
actually partitions the input (`f(x) when is_integer(x)` beside
`f(x) when is_atom(x)`) is never mistaken for overlap; each clause's own
type question is what the plan branches on.

`plan_entry_dispatch` (function clauses) and `compile_match_dispatch` (`case`
and `with` arms) each run this check once, right after their own plan
compiles, skipping it when there is only one row. The warning is
`type/redundant-clause`, in Elixir's words. When the earlier clause matches
whatever it is given, so that compiled alone it asks nothing
(`RedundantRow::cover_always_matches`): "this clause for g/1 cannot
match because a previous clause at line N always matches", where a `case`, a
`fn` and every other form without a name leaves out "for g/1". When it asks
something of its input: "this clause cannot match because a previous clause at
line N matches the same pattern as this clause". Fixture `02667` holds both.

Diagnostics should not reimplement matching with syntax walkers. If a warning
depends on dispatch reachability, ask the reachability calculator.

A variable a clause binds and never reads warns `lower/unused-variable`, in
Elixir's words: "variable \"x\" is unused (if the variable is not meant to be
used, prefix it with an underscore)". A binding of a name already bound where
it is made (a rebinding match, a `case` clause over an outer name) carries
Elixir's other advice: "there is a variable with the same name in the context,
use the pin operator (^) to match on it or prefix this variable with
underscore if it is not meant to be used". A name that starts with `_`, and a
name a macro or the compiler wrote (any context but `nil`), never warns
unused.

The question is one of scope, not of matching, and
`src/compiler2/jobs/scope.rs` answers it. `ScopeWalk` holds the function's
scoping rules once: every binding a head makes, with its span and whether it
shadows, and which binding each reference reaches. A head is one pattern: a
pin reads the scope before it, a name written twice is bound by its first
occurrence and compared by the rest, and a binary size reads a field bound
earlier in the same head. Lowering asks the same walk which names a nested
block, handler, `receive` or lambda reads from outside it (`free_names` and
its siblings), which is what each captures. `lower_function` asks it for the
unused bindings of each clause, judged on its own, and emits them through
`emit_warning_once`. Only a lowered function warns: a function the program
never reaches is never lowered, where Elixir warns for every function it
compiles. Fixtures `01304` through `01308` are the cases. A variable named
as a segment's size, in a construction or a pattern, is read there; `01821`
is the case.

## A rest that is only matched is a cursor

`<<..., rest :: binary>>` binds `rest` as the subject's source binary and the
bit position the fields before it end at. When `rest` is demanded `Matched`
(only matched again or measured with `byte_size`), no binary is built: the next
clause's reads and dispatch start at that position, a rest a dispatch matches
is held in its state as the same cursor, and a use that needs a binary makes it
whole. Interp, JIT and AOT agree. A sizeless last
`binary` segment holds whole bytes, so a `rest :: binary` that starts or ends
between bytes does not match: `field_end` in the runtime and the `Rest` arm of
native `BitFieldFits` both ask whether the bits that remain are a multiple of 8.
When the activation proves the rest whole, neither asks: the subject's type is a
subtype of `binary` and the fields before the rest span whole bytes together
(`PatternDispatchPlan::bits_before` is `Some(0)`: sized fields whose bits sum to
a multiple of 8, `size(n)` fields whose unit is a multiple of 8, `utf8` fields). `DispatchGraph::trimmed` records that in the
rest field's `rest_proven_whole`, `BitstringFieldShape::runtime_kind` then
answers `Bits`, and the interp dispatch, the native dispatch and the native
receive read that kind. Reachability decides it from every visit of the
bitstring test, so one visit that cannot prove it (an `any` or `bitstring`
subject) leaves the test in place.
A last `bits` segment takes whatever remains, and the value it binds is typed
`bitstring`; a bound field with a size is typed by the bits that size and unit span. A cursor stands for the bitstring that remains from its position,
and `is_binary(rest)` answers whether those bits are whole bytes.

A binary literal in pattern position is a bitstring pattern with one literal
segment of its bytes and nothing after it. `""` is the zero-length binary
pattern: the pattern with no segments, which `<<>>` is. `"abc"` is the pattern
`<<"abc">>` is. `append_pattern` in `src/dispatch_matrix/pattern.rs` asks a
literal the questions of that bitstring (an exact size and the bytes at the
cursor, through `ast::binary_literal_fields`), so a subject that is a rest
stays a cursor and no constant is compared. Each literal field is then cut at
every position where a sibling row's integer field ends (`LiteralCuts` in
`dispatch_matrix/pattern/literal_cuts.rs`), so `"true"`, `"null"` and `"false"`
are the 32-bit field and, for `"false"`, one more byte: the clauses ask the same
first field and the matrix shares it. A map-pattern key stays a literal
compared by value. Fixture `01707` walks a binary with each pair of spellings
and prints equal allocation counts.
