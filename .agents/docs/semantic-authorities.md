# Semantic authorities

A semantic question is one whose answer is part of the language: is this value
true, are these two values equal, which of them is smaller, is this a binary.
Every such question is answered on three doors — interpreter, JIT, AOT — and the
doors must agree.

This note says, for each question, WHO OWNS THE ANSWER and which per-door fast
paths are allowed to sit beside it. A fast path is legitimate: quicksort's
allocation pin depends on an inline both-integer compare, and
asking a shared function about two integers would defeat it. What is not
legitimate is a SECOND ANSWER — a door deciding the question itself, so that
changing the rule in the owner leaves the other statement behind.

The list exists because counting is the diagnosis. Every divergence this epic
found was the same shape, and in each the count was knowable before the bug was:

| question | answers found | how it showed |
| --- | --- | --- |
| ordering | 3 | `2 >= 1.0` false on JIT, true on interp (fz-5xp.18) |
| is this a binary | 4, two wrong | a binary over 64 bytes matched no pattern, silently (fz-5xp.57) |
| inline or shared storage | 6 | one caller already disagreed with the heap (fz-5xp.45) |
| where a foreign symbol lives | 4, three dlsym | passed on macOS, failed on Linux, one door at a time (fz-5xp.59) |
| what is this bitstring field | 2 lowerings | two tail allocations per scan step (fz-5xp.56) |

## The table

**Closure denotation** — owner `World::FunctionMap`. Named functions have a
typed module/name/arity origin; generated lambdas have their shared owner's
origin and a `LambdaOccurrence` assigned in final quoted-function decoding's
existing recursive traversal. Immutable AST clones preserve that occurrence,
including the `with` lowering that emits its `else` at each failed binding.
Source spans are diagnostic metadata, so repeated metadata-identical
macro expansions cannot alias definitions. `FunctionId::denotation` projects the
same World identity into interpreter, JIT, and AOT closure headers. Specializing
code or changing capture layout does not change it. The ID answers equality of
source denotations, not order: `FunctionRef::semantic_cmp` compares typed origins
and numeric arity. `Types` shares these immutable origins with `FunctionMap`;
neither canonical labels nor generated display names are comparator inputs.
The same immutable `FunctionDenotation` is shared with the runtime Node. Closure
construction registers the source origin; JIT/AOT publish typed origin data
with their program. Runtime comparison asks the Node for source order, never
orders numeric denotation IDs. A closure's one retained environment stores one
complete value per lexical capture; execution wrappers project that environment
into their own ABI layouts without changing its identity.
`CallableDescr` interns only function, arity, and ordered physical capture
layouts. Each construction owns its ordered source capture annotations, carried
unchanged into the backend wrapper and its runtime type predicate. Distinct
annotations can therefore share one physical descriptor without sharing a
construction's semantic type; invocation target prefixes supply neither.

**Truthiness** — owner `Lowerer::compile_truthiness_dispatch`
(`compiler2/jobs/body.rs`). The rule is "every value is true except `false` and
`nil`", and it is the rows of a decision: `if` and `cond` name `nil` and
`false`, so both backends answer them by running a plan, and neither has a
truth test of its own. What native code branches on is a boolean
(`CodegenFn::boolean_condition`). A guard passes only on `true`
(`pattern-matching.md`).

**Equality — two questions, and the IR names both.** `TermComparator::compare`
(`runtime/src/term.rs`) owns comparison over borrowed immutable values, Node,
and SchemaRegistry. `NumericMode` selects the semantic question:

  * `Widening` is the `==` OPERATOR. Numbers compare by value, recursively,
    so `1 == 1.0`, `[1] == [1.0]` and `%{a: 1} == %{a: 1.0}` are all true —
    while `%{1 => :a} == %{1.0 => :a}` is false, because widening applies to
    values and never to the keys that decide which entries line up. Entry
    points `fz_value_eq_widening_ref`, `interp_operator_eq`, and IR
    `BinOp::Eq`/`Neq`.
  * `Strict` is STRUCTURAL IDENTITY: `===`, a pinned match, a map key,
    `Enum.member?/2`, `--`, and every kind of pattern matching. `1` and `1.0`
    are different values, as are the two signed floating zeros. Entry points `fz_value_eq_ref`, `interp_value_eq`,
    and IR `BinOp::Identical`.

The IR ops are the load-bearing part. One `BinOp::Eq` used to serve both, with
the question decided by a `widen_numerics` boolean that each lowering CALL SITE
set from what it knew about its caller — so a guard, which reached the matching
call site, answered `same?(1, 1.0)` as `:different` where Elixir says `:equal`
(fz-5xp.24). Both doors agreed, which is why it read as correct: it was one
operator with two meanings, not a divergence. The lowering now derives the
question from the op, so a call site cannot get it wrong.

**Equality is asked, not derived from order.** `TermComparator::equal` answers
exactly `compare(..) == Equal` and is the one implementation of the question:
`fz_op_eq`/`fz_op_neq`/`fz_op_identical`/`fz_op_not_identical`,
`fz_value_eq_widening_ref`, `fz_value_eq_ref`, map-literal key deduplication and
`map_view_delete` all call it. It settles two integers, two atoms (by id, so
an atom is equal to itself without a registered name; ordering two different
unregistered atoms still panics), two pids or references, two identical floats
and two bitstrings (bit length, then bytes, ignoring the padding past the last
bit) without an ordering, and answers false for terms of different categories;
everything else, including an integer against a float, goes to `compare`.
`compare` itself returns early for two scalars of one kind and two bitstrings,
after its entry asserts.

**Two integers or two atoms are answered from their stored words** by one
pair of functions, `stored_scalar_order` and `stored_scalar_equal`
(`runtime/src/term.rs`, beside `stored_key_order`). Integers order as `i64`,
atoms by `Node::cmp_atom_ids` (one id is equal to itself, any two others
order by name), and equality is word equality; the numeric mode never
matters for these pairs, and any other pair (a float, a heap value, two
kinds) is `None`. `fz_value_cmp_ref`, `fz_op_eq`, `fz_op_neq`, `fz_op_identical`
and `fz_op_not_identical` ask them on the words they receive, before decoding
either operand or touching the registry; `fz_value_cmp_raw_const` asks them on
its two decoded operands; `TermComparator::order`, `equal` and `key_order` ask
them too, so a scalar pair has one implementation however it arrives.

**Ordering** — the same `TermComparator`, reached through `fz_value_cmp_ref`
and its scalar adapters, which take a number as its word and kind, owns every published finite term's order:
`number < atom < reference < fun < port < pid < tuple < map < list < bitstring`.
A pid and a reference each have a `ValueKind` of their own, so each stands in
its category and two of one kind order by their words; a resource stands with
the references, below the functions. For the atom category it delegates to
`Node::cmp_atom_names`, the single owner of atom name order (`cmp_atom_ids` adds
only the equal-id shortcut). The atom table
keeps the first eight bytes of each name as a big-endian word; two atoms order
by those words, and by their names when the words agree. Compiled code
reads the same words through `Process::atom_name_prefixes` for two known atoms
and asks `fz_value_cmp_ref` only when the words tie (`atom_compare.rs`). Atom ids are handed out in first-seen order, so ordering by
id would depend on which atom the program mentioned first. Ordinary comparison
reaches the node through its process; each process heap shares that same node so
map ordering asks the same question without ambient process state (fz-5xp.90).

A run-time type test compares atom ids, resolving each name it tests for to an
index in the program's `atom_names`. `RuntimeTypePredicate::each_atom_name`
reports every such name at any depth (the test's own atoms, list heads, tuple
positions, closure captures), and `collect_region_atoms` registers them, so a
name a test compares is always in the table. Both lookups panic on a missing
name. Named structs are compared by schema id, not by atom id, so module names
need no entry for that.

`interp_cmp` shares unboxed numeric handling across expressions, intrinsics,
and guards. Same-kind native lanes use integer/float instructions; mixed lanes
call `term::compare_int_float` through `fz_int_float_cmp`, the same exact helper
used by `TermComparator`. No integer is rounded through `f64` before comparing
its magnitude. Strict mode breaks equal numeric magnitudes by kind and retains
signed-zero identity; widening mode equates signed zeros.
`fz_value_cmp_raw_const` compares a ref against a raw payload without
allocating.

For the ORDERING operators `Kernel` declares a typed clause per numeric pair
and a final `any`/`any` clause through `Kernel.compare/2`, so `1 < :atom`
answers `true` by the total term order rather than being refused. That is the
same shape `==` and `===` have; ordering, equality and identity are all total
functions, so each catch-all answers a real pair rather than standing in for a
missing one. `Enum.sort/1` calls `compare/2` directly. The ordering
operators' `binary` clauses sit ahead of the catch-all as the fast path: a `binary` test is a
whole-byte check on a representation brands do not change
(`RuntimeTestAxis::precision` answers `Separating` for `Binaries`), and a
partial-byte bitstring falls through to the comparator's bitstring branch.

**Arithmetic and comparison exports** — `runtime/src/ir_runtime.rs` owns the
real C functions, and the `Kernel` extern declarations own how they are called.
Neither interpreter nor native code discovers behavior from a symbol spelling
or suffix. The interpreter calls the real export through the
ordinary FFI path, and both arithmetic and comparison exports remain ordinary
calls in native code too.

Fallible arithmetic returns an unboxed `{result, boolean}` C scalar pair.
The runtime returns initialized values and a canonical status word; each
Kernel declaration names the number it yields and declares `raises:
ArithmeticError, message: "bad argument in arithmetic expression"`, so the
extern wrapper raises that exception itself (see [externs](externs.md)).
Kernel's `arithmetic_error/0` raises the same exception for an operand that is
not a number. Numeric comparisons — ordering, equality and identity alike — are raw
`extern "C"` calls on unboxed integer and float lanes. Binary and
general-value comparisons use the ref-carrying `fz` ABI instead, so they
retain process/schema context rather than pretending a C byte pointer has a
length; that ABI is what `==` and `===` reach through their `any`/`any`
clause.

`%` is the one operator with no Elixir counterpart to be checked against —
Elixir has no `%`, and its `rem/2` is integer-only. fz's `%` is C's `fmod`, so
the result takes the sign of the dividend, and its float lanes are a CALL rather
than an instruction because Cranelift has no `frem`: the real
`fz_op_rem_{if,fi,ff}` exports retain that one fmod-backed call on native paths.

**Runtime type tests** — owner `RuntimeTestAxis` (`crates/fz-types/src/predicate.rs`),
one axis table with three lowerings that must each be taught, and the design we
want everywhere. The claim held under audit, with one hole: an axis is a
question about a language VALUE, not a storage kind, and a binary has two
representations. `ValueKind::BINARY_REPRS` names them once so every lowering
reads the same fact (fz-5xp.57).

**Source struct matching** — the source producer in `dispatch_matrix::pattern`
asks the same `Region::Type` question with a World-resolved tagged-record `Ty`.
Its success evidence owns named `StructField` projections. Field names are
source atom keys; schema module identity is typed, and neither tuple storage
offsets nor a rendered type name participates in clause selection. Interpreter,
local native dispatch, and receive dispatch consume this shared plan and use
the existing named-field accessors.

**Bitstring field source semantics** — owned by the final quoted-source decoder in
`compiler2/quoted_function.rs`. A raw field has the language's integer default,
but quoted source represents an unsuffixed string field as the raw binary value:
there is no `:: binary` node downstream can consult. The decoder therefore
reifies that one source shape as `BitType::Binary`. Construction leaves its
size absent so the writer consumes the whole source binary; matching gives the
literal's byte length as its size, and `bitstring_pattern` then replaces a
literal of exactly that size with big-endian unsigned integer fields, one per
run of up to seven bytes, for both `<<...>>` and `<>` patterns. A literal is
therefore tested as integers, the same way an integer-literal segment is, and
allocates nothing. A literal whose field has an authored size of another
length keeps the `Pattern::Binary` equality test. Backend lowering and the three runtime doors consume that spec and never
reinterpret a value's carrier from the surrounding fields.

Bitstring matching carries the reader as a bit position (a raw int). The
bounds check is emitted arithmetic (`BitFieldFits`, `BitFieldNext`), and
`BitReadField` cannot miss: `fz_bs_read_int_ref` returns a raw int and a binary
field is the window `fz_bs_slice_ref` slices; `fz_bs_read_binary_ref` computes
the field's width and makes the same call for the interpreter. Neither
re-checks the field: every reader proves it first (the emitted bounds
arithmetic in native regions, a receive's matcher included, `bs_field_end` in the
interpreter's dispatch, and a cursor's own construction for a rest made
whole), and `fz_bs_read_binary_ref` and `Heap::slice` check the claim with a
`debug_assert!`. Native code reads a whole-byte field
without the runtime. `BitstringBitLen` and `BitstringBase` branch inline on the
two binary representations (inline bitstring, a view through a `BinRef` over a `SharedBin`;
layout constants in `runtime/src/bits.rs` and `any_value.rs`). `BitstringBitLen`
is also the region's "is this a binary" test: one read of the reference's kind
against the one mask of the kinds a binary is held in (`kind_is_one_of`), and
`NOT_A_BINARY` (-1) for any other kind, so a region makes no `fz_type_of` call
and asks no sentinel question. `BitFieldFits` compares signed, so -1 fits no
sized field and a clause keeps only its own bounds compare; a first field whose
fit asks nothing of the length (a bare `bits` rest, a field the runtime
decodes) is guarded by one `pos <= bit_len` compare (`require_binary`). The kind,
the length and the base are asked once per subject per dispatch: the first test
of a binary stores them in `DispatchState::binary_facts`, in the block that
dominates every later clause. A bitstring
region does not answer yes or no: `lower_bitstring_region` returns
`RegionOutcome::Matched`, ending in the block where every field matched with
every miss edge leading to one `missed` block, so no boxed result crosses a join. An
unsigned big-endian integer field of one to seven whole bytes at a position
known statically to be a whole byte (`BitMatchField::whole_byte_integer_width`,
`static_bits`) lowers to `BitReadByteInt`, a load from the base plus a byte
swap. The first test of a source binary resolves the base once for the whole
dispatch when some field of the test is such an integer
(`reads_bytes_by_address`); a position is known when it is a literal or follows known
positions by statically sized fields. The base is a raw address, safe only
because the heap moves objects only at a quantum boundary, which compiled code
reaches at a call or a back edge, and neither occurs inside a dispatch.
A `float` of a literal 32 or 64 bits at a statically known byte
offset lowers to `BitReadFloat`: one load of the field's width, a byte swap
when the field's order is not the host's, and for 32 bits a promotion
(`float_read_at_byte`), then `FloatIsFinite`, `value - value` compared ordered
with itself (`float_is_finite`), whose miss edge is the clause's. The finite test
runs for every such float, read or not, because NaN and the infinities are no
float. `reads_bytes_by_address` resolves the base for these floats too, and
`FitQuestion::of` is `None` for a decoded field, so no fit answer cached by
width stands in for the finite test. Every other field (rest, signed,
little-endian, unaligned or dynamically sized position, 16-bit float, utf)
keeps its runtime call. A little-endian integer field of any width (and `native` on a little-endian host) has one
definition, `apply_endian_for_write` and its inverse `apply_endian_for_read` in `runtime/src/bitstr.rs`: the
whole low bytes first, then the remaining `width % 8` high bits as the final partial byte, as Elixir spells it
(fixture 01831). Construction and every match read it through the runtime; no inline load swaps a
little-endian field. The field emitters live in
`native_codegen/bit_match.rs` (extent, fit, next position, the runtime reads and
the byte loads), and the native lowering of the `BitField*` prims calls them.
A receive's matcher is lowered by the same `lower_bitstring_region`, so a
receive tests and reads a field with the instructions a function clause does.
The interpreter runs the
runtime's `bs_field_end`, which is the definition; `bit_match_test.rs` proves the
emitters equal it over kinds, sizes, units, signedness, byte orders, positions and
lengths. The CLAUSE HEAD is lowered once,
into the entry dispatch region that selects the clause and hands it the values
it binds. A dispatch region (`lower_bitstring_region`, `Dispatch::read_bitstring`)
emits `BitReadField` for a field only when
`DispatchGraph::asks` says a question reads its value (a comparison, a guard
leaf, a later field's `size(len)`, and the subjects those were projected from)
or the executor's outcome reads it (`DispatchState::outcome_reads`: the
subjects of the outcome arguments of a control dispatch or of a function's entry
dispatch, or of a guard helper's bodies). Every other field is only checked to
fit. An entry dispatch hands a clause only the arguments its body reads, so
`first(<<c, _ :: binary>>)` builds no view of the rest.

**What a dispatch plan demands** — owner `DispatchGraphBuilder`
(`dispatch_matrix/mod.rs`). The builder folds each question into
`DispatchGraph::input_demand` as the node is added, one slot per DECLARED input,
and every reader reads that recorded fact: the interpreter through
`PatternDispatchPlan::input_demand`/`required_input`, native lowering through
`required_input`, the executable facts through
`ExecutableFacts::entry_dispatch_demand`, and activation keying by taking the
slice as a body's local demand. Semantic reachability asks `required_input`
before interpreting graph proofs; it does not scan the graph to invent a
second tested-input fact. A slot that stays `Ignore` is an input the plan never
reads, and a backend is free to pass it as nil.

A slot the plan reads is present in the executable. The runtime-demand projection
of a tuple type whose fields are all ignored, such as `{}`, is a `Whole` demand
rather than an ignored one (`read_tuple_demand`, `compiler2/executable_facts.rs`).
Such a tuple has no lanes, so keeping it costs nothing, and a tuple of them, such
as `{{}}`, keeps it as a field and so stays present too.

A type has two runtime-demand readings (`RuntimeDemandTypeProjection`): `boundary`,
what a value needs when it crosses a boundary, and `dispatch`, what it needs when
a choice inspects it. They agree on every type but a callable. A boundary reads
a callable with the surfaces it can be called at and marks it escaping; a choice
reads it as the whole value with no calling surfaces, because it inspects the
closure and never calls it. A function's entry fold and a call's choice between
its destinations both read arguments through `dispatch`. For a call, the
arguments read come from the plan of `call_destinations`, the plan lowering
dispatches by, kept as `ExecutableFacts::callsite_dispatch_demand`.

Three rules decide what a question charges. A test charges its own subject at
the demand its region asks for, plus the input that delivers any pin it names --
a pinned equality, or a bitstring field whose size was bound before the pattern
began. A guard rides a CARRIER subject that it need not read -- input 0 when
the plan declares one, and a subject minted for the purpose when it declares
none -- so the carrier is not charged and the guard's leaves, the subjects and
pins its expression reads, are charged instead. Edge evidence is
not charged at all: a proof restates its test's predicate, and a projection is a
binding under a test that already charged its root, which `build` asserts before
it hands the graph over.

A guard helper is reified as a NESTED plan numbered in its own input space and
fed only through the call's argument list. Its leaves are the caller's, derived
from the finished expression when the plan is finished, so the helper's own
numbers never reach the caller's slots. A collector that walked the nested plan
instead made a 3-input helper called from a 1-input clause demand semantic input
2; native dispatch iterates its own inputs and asks whether each is required, so
it never looked at the impossible ordinal, while the interpreter iterated the
demands and indexed the arguments, so it refused the call (fz-5xp.74). Charging
asserts every ordinal is inside the declared count, which keeps a recurrence at
the plan that produced it rather than at whichever door reads it first.

Every value a guard computes has a type, and `guard_expr_ty`
(jobs/dispatch.rs) is the one function that says which:
- a constant is its literal's type (`GroundValue::ty`);
- a subject is its projection from the plan's input types, and a pin is its
  scope's type;
- a comparison or a boolean operator is `bool`, and a node that only fails is
  `none`;
- an extern call is what its contract returns for its arguments' types:
  `extern_row`, the same answer a body's call gets;
- a helper call is the union of the helper's bodies, each typed with the
  helper's inputs set to the types of the expressions its caller hands it.

Native gives a helper's dispatch those input types, so what the helper projects
from its inputs is typed, and the block where its bodies' answers join is born
with the type of the helper call. A call whose type is `none` -- every body
fails for what this caller hands it -- fails the guard and is not made, as an
extern call whose row is `none` is not. The helpers form no cycle
(`build_guard_dispatch` refuses one), so the recursion ends.

**Which target a dispatch outcome selects** — owner `OutcomeId` in the
completed `DispatchGraph`. Matrix construction assigns those ids densely;
`PatternDispatchPlan` validates and retains the matching source payload in the
same order. An artifact that owns a target constructs one `OutcomeId`-indexed
slot per plan outcome, and interpreter, native, and semantic consumers route
the decision through that slot. An absent executable clause is an explicit
empty slot. `PatternBodyId` identifies source payload only; it is not a second
retained body-to-target lookup authority.

**Map key identity and order** — `TermComparator` in `Strict` mode owns both.
A map asks through `TermComparator::key_order`, which takes each key as the
word and kind a map stores. An identical word and kind is the same key; two
integers, two atoms and two binaries are ordered from their words; any other
pair is decoded and ordered as terms. A binary's equality and order are
`Bin`'s (`runtime/src/bits.rs`): a `Bin` is where the bits start and how many
there are, whichever storage holds them.
A lookup finds its key through `Heap::find`, in a flat map, a trie and a
struct read as a map alike. An integer, an atom, a pid or a reference is the
same key exactly when its stored word and kind are the same, so it is found
by scanning stored words and no keys are ordered. Any other key, and every
put (which needs the slot a new key takes), goes through the one ordered
search, `Heap::find_or_place`.
Tuple/list/map keys compare structurally; binary storage kinds share bit
identity; tuples compare by arity and then elements, and a named struct
compares as the map it is, its module the atom under `__struct__`, equal to
an entries map holding the same keys and values. Neither flattening a module
name nor parsing a rendered schema label participates in schema publication,
transport, or comparison.
The registry rejects a second layout for an existing identity, so one borrowed
schema can read both compared objects without a layout compatibility path.
Closures compare source denotation then exact environment; resources compare
the generative `ResourceId` on their existing off-heap owner. Schema indices,
display labels, wrapper IDs, and physical capture lanes never decide map key
identity or order. After validity checks, exact retained value identity proves
equality without descending; distinct addresses prove neither inequality nor
semantic order.

Both public heap builders feed one normalization function: a stable sort and
last-value-wins dedup at publication. Destination freeze compacts that same
allocation. Put, delete, and lookup share one binary search; updates copy the
ordered sequence directly, absent deletion returns the original allocation,
and GC/transport preserve order without sorting. Iteration consumes this stored
order directly; above 32 entries a map is a hash trie and its order is the
trie's node order. Quoted-source equality erases diagnostic metadata, which can
change key order; its distinct relation matches entries without assuming that
metadata-erased keys retain runtime order.

Published terms are finite immutable DAGs. Proper list construction rejects
non-list tails; low-level struct/closure/map writes require exclusive unpublished
ownership. Map destinations carry construction state and cannot re-enter it
after freeze. Checked float construction and ref decoding
reject nonfinite payloads. Collector-only cyclic test graphs stay outside term
comparison. Comparison defensively rejects unfinished maps, internal absence,
forged nonfinite floats, and unregistered atom IDs; none receives a fallback
language order.

**Binary representation** — owner `ValueKind::BINARY_REPRS`
(`runtime/src/any_value.rs`). Inline `Bitstring` below
`SHARED_BIN_THRESHOLD_BYTES`, shared-buffer view above it.

**Inline or shared storage** — owner `Heap::alloc_bitstring`, which returns the
VALUE rather than a pointer the caller re-classifies (fz-5xp.45). Two other
readings of the threshold remain and are different questions:
`alloc_bitstring_slice` asks whether a VIEW is worth a stub, and native codegen
asks what to EMIT for a constant bitstring, which it must answer at compile time
with no heap to ask.

**Appending to a binary** — owner `Heap::alloc_concatenation`: a `<>` (which is
the construction `<<left::binary, right::binary>>`), or a
construction whose first segment is an unsized binary, whose left
side ends where its buffer's written bytes end writes into the buffer's spare
room, and only the owning process may (`shared_bin_freeze` closes the buffer
before any cross-process copy).

**Where a symbol lives** — owner `fz_extern_symbol_addr`
(`runtime/src/symbol_lookup.rs`), for fz's own exports and foreign ones
alike. The interpreter's `resolve_symbol` and its variadic path call it, and
the JIT is built with it as its `symbol_lookup_fn` rather than cranelift's own
dlsym. Neither door keeps an address table: the compiler's binaries and test
binaries export dynamically (`build.rs`), so fz's own exports are in the
process to be found. The AOT door is answered by the linker instead, which is a
fourth place and why `-lm` is hardcoded until a declaration can say which
library it comes from.

**How a C variadic call is made** — owner `emit_variadic_c_call`
(`native_codegen/variadic.rs`). Cranelift cannot mark a call variadic, so the
platform's variadic placement is produced by choosing the call's parameter
list, and one function makes that choice for every target. Native codegen calls
it directly; the interpreter reaches it through a generated trampoline, so
there is no second description of the ABI to drift. Its correctness rests on
variadic arguments being integers and pointers only, which the marshal front
end enforces.

**How a runtime helper is typed at a compiled call site** — owner the Rust
function item. `runtime_call!(body, fz_mark_published_ref_aliased, [process, head])`
reads the linker symbol off the identifier and the Cranelift signature off the
item's type (`native_codegen/runtime_call.rs`), so a compiled call cannot
describe a helper differently from the function it reaches. The helper is
declared on first use in each body; there is no table of helpers to keep in
step with the runtime. A helper with a row in the inline recipe table
(`native_codegen/recipe.rs`) is not called at all: see
[externs](externs.md), "Inline recipes".

**How a ref word is read in generated code** — owners `kind_field`,
`access_pointer`, `address_value` and `payload_field`
(`native_codegen/clif.rs`; only `access_pointer` is emitted by `CodeTarget`,
`src/compiler2/target`): the kind of a word (one shift, the same on every
processor), the pointer a load or store goes through (the word itself on arm64,
whose hardware ignores the kind and literal bits; the masked address on
x86_64), the address as a number, and the address with the literal bit. A result of `access_pointer` is only the base of a load
or store, with or without an offset added; every other use of an address
(comparison, hash, call argument, stored word, arithmetic, frame slot) takes
`address_value`. Test builds check this on every function the code generator
finishes (`access_pointer_audit.rs`). The runtime turns a word into an address
only through `heap_word_addr` and the `ref_word` functions
(`tests/target_scan_test.rs` lists the doors), so the layout of a ref word
(`any_value::ref_word`) is read in one place per field.

**UTF-8 validity and prefix errors** — owner `utf8_prefix`
(`runtime/src/ir_runtime.rs`). It recognizes one codepoint as either a valid
width or the first byte offset at which that prefix becomes impossible. The
whole-binary `fz_bitstring_valid_utf8` folds that decision over the input.
A `<<c :: utf8, rest :: binary>>` match segment reaches the same decision
through `bs_field_end` (the segment's end, or a miss) and `utf8_scalar_at`
(the scalar it binds) on every path, and is how fz code decodes UTF-8: the
`JSON` decoder and encoder walk a string with it and never build a codepoint
they do not need. `fz_bitstring_utf8_prefix` exposes one decision to
`Utf8.next/1`, which returns a branded codepoint or the original suffix
beginning at the offending byte. Code calls `Utf8.next/1` only where a
`utf8` match has already failed and it needs to know where: `JSON` asks it on
its failure path to report the offending byte, or the end of input when a
sequence is cut short. Parsers consume that suffix to recover a source
offset. They do not carry a second UTF-8 table or validate a whole document
before its syntax is parsed.

**Decoded bitstring fields** — owner `decode_field`
(`runtime/src/ir_runtime.rs`), for the kinds `BitType::is_decoded` names: `utf8`,
`utf16`, `utf32` and `float`, whose bytes decide whether a binary holds the field.
It answers the field's value and the bits it spans, or `None`. A `utf16` field is
one unit outside the surrogates or a high surrogate followed by a low one, each
unit read in the field's byte order; `utf32` is one scalar value; `utf8` is
`utf8_scalar_at`. A `float` is 16, 32 or 64 bits (`BitType::float_width`, the one
size rule, which also admits a size of 0 that binds 0.0 and spans nothing), read
in the field's byte order, and NaN and the infinities are not held. `bs_field_end`
(`field_width`), `fz_bs_read_int_ref` (a scalar) and `fz_bs_read_float_ref` (a
float) all call it, and the interpreter, native function clauses and the receive
matcher reach it through those. The inline float read is the one other reader, and
`bit_match_test.rs` proves it returns the runtime's bits for a finite float and is
not finite exactly where `decode_field` answers `None`. `half_bits_to_f64` in
`runtime/src/construction.rs` is the inverse of `f64_to_half_bits`. The runtime
call for utf16 and utf32 is deliberate: a utf16 field's width is 16 or 32 bits as
its bytes say, as BEAM's `erts_bs_get_utf16` does.

**UTF-8 scalar encoding** — owner `encode_utf8` (`runtime/src/bitstr.rs`),
reached by an fz `<<codepoint :: utf8>>` segment. A format parser such as
`JSON` owns its format-specific scalar syntax (including joining a UTF-16
surrogate pair, and rejecting a lone surrogate) and appends
`<<codepoint :: utf8>>` to its output; it does not carry another UTF-8 encoder.

**Text** — `String` (`lib/string.fz`) is plain fz over
binaries, and declares three primitives of its own: `to_atom/1`, which reaches
the node's atom table, and `fz_binary_upcase`/`fz_binary_downcase`. It does not
declare `byte_size/1`; that comes from `Kernel`. Everything else is recursion
over a binary, which is only affordable because a tail is a view and a computed
size can be matched.

Case mapping is the one place the owner is a Rust table rather than fz. It is
FULL Unicode casing — `char::to_uppercase` and its inverse, all 103 special
casings, so `"straße"` upcases to `"STRASSE"` — and the oracle fixtures check it
against Elixir's DEFAULT mode, not `:ascii`. The table lives in the runtime
because as fz clauses its 2,723 pairs would go through the dispatch matrix and
make compile work proportional to the table rather than to the program; it
belongs in fz once a table can be data rather than clauses (fz-5xp.68).

**What does an activation return** — owner `ActivationMap::define_return`
(`compiler2/semantic.rs`), joined monotonically within an epoch. A CLAUSED
function's return evidence comes from observing its clauses and refining that
observation against `FunctionContract::apply`'s answer for the row
(`refine_call_return`). An EXTERN has no body to observe, so its return
evidence is its `FunctionContract` applied to its own row, set directly: the
joined result of every clause the row overlaps
(`AppliedFunctionContract::overlap_result`; `result` joins only the clauses that
admitted the row) —
never refined against an observation that does not exist (`extern_row_return`;
see [`specs`](specs.md)). A return without a value is stored as a `PathResult`
that says why: `Unknown` where nobody knows it, `NeverReturns` where it is
proven never to come. A value beside a path that is open, or from a callee that
is, is stored as `ValueSoFar`, with the reason. Neither an unknown nor a proof is the type `none`, which settled code reads only
for the proof. What a concluded return says is `World::conclude_return`
(`compiler2/world/return_proof.rs`), which also draws the one proof no single
activation can: a call cycle with no way out. `LoweredExtern` carries only the physical wire ABI;
its wire derivation reads the same `FunctionContract` fact the return does, so
the declaration is resolved once.

**What does a call of a field-reading function return** — owner
`narrow_forwarded_read` (`compiler2/jobs/semantic.rs`). `SemanticValues`
records each integer constant the source wrote, by value, because a numeric
literal is no type: the callee's activation is keyed `(T, integer)` and cannot
know the index. A function whose first clause forwards two of its own parameters
to a `reads: :field` extern (`forwarded_read`) is a field reader, the index
parameter written plain or shifted by an integer literal (`i - 1`), and a call
of it, by name or as a module value (`:erlang.element(2, t)`), with a constant
index W holds `tuple_field_type(T, W + shift)` of the tuple argument.
The narrowing is sound only if no other clause of the callee answers a value.
`ActivationAnalysis::clause_outcomes` says what each reachable clause gives
(`ClauseOutcome::of` its joined `PathResult`):

- `Answers`: a value.
- `Silent`: provably nothing, because the clause never returns or returns `none`.
- `Open`: nothing so far, but one of its paths waits on an answer nobody has yet.

A call is narrowed only when every other clause, across every activation the
call reaches, is `Silent`. An `Open` clause may still answer, and so may a
callee not analysed yet, so either keeps the call whole. Each such decision is
a `fz.compiler2.semantic.forwarded_read` event naming what the other clauses
give. `Kernel.elem/2` qualifies because each of its other clauses raises.
When the argument is entirely tuples and none the type admits the shifted field
(a shifted index below zero admits none), the call can never answer on that
path. The path claims the fault (`WalkClaims::field_past_every_arity`), and the
walk holds it only when every path into the clause claims something, as it does
a `@spec` rejection (see `semantic-fixpoint.md`). A held claim is a
`spec/violation` at the call (the same library-code gate as
`function_contract_is_enforced`) whose message names the index as written,
`field W lies outside every tuple the argument can be`. An unknown argument, a
union with an admitting arity, a non-constant index and a non-tuple are left to
run time, which raises Elixir's `ArgumentError`.

**Which dispatch plan an activation runs** — owner
`calculate_dispatch_reachability` (`compiler2/dispatch_reachability.rs`).
Activation analysis calls it for every function-clause plan and every `case`
plan it reaches, and folds the answer into the walk it already makes. A
`TestEdges` records, per test node, which of its two edges some row that
reached it could take. `ReachedEdges` joins those records over every scope that reaches the same
plan, and `trimmed()` rebuilds the plan from them through
`DispatchGraphBuilder` (`PatternDispatchPlan::trimmed`): a test with one live
edge becomes its child, an arm no live edge reaches goes, a fail nothing
reaches goes, and node ids are compacted. Subject and outcome ids are kept. A
plan nothing narrows is returned as the same `Rc`.

The record is per activation, because a plan is type-blind and the same plan
meets different subject types in different activations. `TrimmedPlans` holds
the trimmed entry plan and one plan per `ControlEntryId`, plus the
`trimmed_tests` and `removed_fails` counts the `activation_analysis` event
reports. Type analysis does not walk an unreachable miss.

`project_executable_facts` puts the trimmed plans into the executable:
`LoweredBody::adopt_trimmed_plans` replaces each reached `ControlDispatch.plan`,
sets its `miss_entry` to `None` exactly when the trimmed plan cannot fail, and
drops the edge of every outcome the plan cannot win (`ControlDispatch` keeps one
slot per plan outcome, in the plan's order, and that slot is empty).
`ExecutableDispatch` wraps the trimmed entry plan.

The plan is the one authority on which edges of a `case` control can take, and
a dispatch holds an edge for exactly those outcomes
(`PatternDispatchPlan::can_win`, recorded when its graph is built).
`ControlDispatch::targets()` yields the entry of each such edge, then the miss
when the plan can fail; `edges()` and `numbered_edges()` yield the edges
themselves. Every walk of an executable's body follows `targets()`: executable
facts' need walk, runtime demand, the return-origin walk, `BodyTables::ways_in`
and the divergence check, and so do pruning and native lowering.
For `pick(1)` over `case x do nil -> :none; n -> n end`, the trimmed plan wins
only the `n` arm, so type analysis, executable facts and runtime demand all
enter the clause's entry and the `n` arm and never the `nil` arm; the pruned
body keeps no entry for it and the backend dump lists `arms [o1 -> e1 []]`.
`ControlDispatch::outcome(id)` answers only for an outcome the plan can win.
Native lowering and the
interpreter lower the plan they are given and nothing else: native reports an
internal error when a fail is reached with no miss entry, and the interpreter
reports one naming the entry. A `case` the analysis never reached keeps its
type-blind plan.

The builder charges an input when a surviving test reads it or the plan pins
it, so a trimmed plan asks its inputs only what its surviving questions ask.
Edge evidence carries no tuple, struct, list or map projections other than the
map value `MapKeyPresent` fetches; native, the interpreter and `receive` derive
those subjects on demand. Receive, call-site and wrapper-selection plans, and
the definition-level uses, are not trimmed.

## Reading this list

Two properties make an entry safe. The rule is stated once, and the places that
do not state it can only ASK. Where a door restates the rule —
`guard_cmp`'s numeric arms — the restatement is narrower than
the rule and cannot answer a case the owner would answer differently.

Where an entry names a ticket, that question currently has more than one answer
or an answer that is not yet complete. Adding a semantic predicate to fz means
adding a row here, not just an implementation.
