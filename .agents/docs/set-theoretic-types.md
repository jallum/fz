# Set-Theoretic Types

## Model

A fz type denotes a **set of values**. Subtyping is set inclusion, and the lattice
operations are literal set operations:

```text
A <: B        <=>  ⟦A⟧ ⊆ ⟦B⟧
A and B       =    ⟦A⟧ ∩ ⟦B⟧        (intersect)
A or  B       =    ⟦A⟧ ∪ ⟦B⟧        (union)
A \ B         =    ⟦A⟧ \ ⟦B⟧        (difference)
A is empty    <=>  ⟦A⟧ = ∅          (the decision procedure)
A, B disjoint <=>  ⟦A⟧ ∩ ⟦B⟧ = ∅
```

Everything reduces to deciding emptiness: `is_subtype(a, b)` asks whether
`(a \ b)` is empty; `is_disjoint(a, b)` asks whether `(a and b)` is empty.
Difference, not complement, is the primitive: a descriptor cannot hold the
complement of a branded type (see "Brands carry their inner" below), so
`Descr::diff` subtracts factor by factor rather than meeting with a negation.

`is_subtype` is NOT a safe "covers everything the other says" test for a
closure-literal column. `emptiness.rs::func_clause_empty` decides `P \ N` for a
negative arrow carrying a `ClosureLit` from `fn_id` and `captures` alone — it
never reads `args` or `ret` — so two arrows over ONE lambda are mutually
subtypes however far apart their signatures are. That is also why a template
arrow and its ground instance come out equivalent: it is `func_clause_empty`'s
capture-subset test on the shared literal that erases the difference, not a
general absorbing property of free vars. A literal whose own capture TYPE is
empty is empty whatever the rest of the clause says — a closure holds exactly
one value per capture slot, so `#3closure[none]` denotes nothing. Two literals
that can name one value MERGE at intern time rather than staying distinct, so
that is where a `none` capture comes from: one brand met at two capture types,
or the ANONYMOUS literal (a `ClosureLit` with no `fn_id`, fz-kdt.127, which is
every brand at once) met with a branded one. (Vars are nominal on their own axis:
`is_subtype(int, α)` and `is_subtype(α, int)` are both false.) The blind spot
is structural — a lambda inside a tuple, a list, a resource payload, a map
field or another arrow's signature is reached the same way.

Callers that need containment rather than the lattice order ask
`Types::row_column_dominates`, which adds equal `free_var_ids` and containment
of `lit_arrow_shapes` — the `(fn_id, captures, args, ret)` evidence subtyping
discards, collected by the same structural walk `free_var_ids` uses — on top of
`is_subtype`. It is memoized under its own NON-symmetric
`ComparisonKey::RowColumnDominates`; the symmetric-key helper is for relations
whose two positions are interchangeable, and this one's are not.

A type is a union across independent **axes**, one per runtime kind, held in
disjunctive normal form (DNF). A `Descr` is that union:

```text
basic      presence bits: int, float, binary, bitstring-and-not-binary
           (`bitstring` is the union of the last two; str is the binary bit)
atoms      finite-or-cofinite set of atom names   (:ok, :error, nil, true, …)
opaques    finite-or-cofinite set of opaque-type names   (nominal)
vars       finite-or-cofinite set of type-variable ids
tuples     DNF of tuple shapes (nested type per element)
lists      DNF of list shapes  (empty flag; non-empty part: head, elements, terminator, optional exact tail)
resources  DNF of resource shapes (nested payload type)
funcs      DNF of arrow shapes (arg types + ret type, optional closure lit)
maps       DNF of map shapes   (nested value types)
```

One slot is NOT a kind. `brands` is a finite-or-cofinite set of brand names
that REFINES every kind above it at once — a conjunctive factor, not another
member of the union:

```text
brands     which brand a value carries: top = "no constraint" (the unbranded
           case and every brand), a finite set = a nominal refinement
```

`nil`, `true`, and `false` live on the `atoms` axis, not on `basic` (`bool_lit` is
`atom_lit("true")` / `atom_lit("false")`). `str` is exactly the `binary` basic bit.

**A bitstring is a binary only when its bit length is a whole number of bytes.**
`BasicBits::BINARY` is the bitstrings whose bit length is a multiple of 8 and
`BasicBits::BITSTRING_NO_BINARY` the ones whose is not, as in Elixir's
`Module.Types.Descr`; `bitstring` is their union (`Types::bitstring`), and
`BasicBits::ALL` covers both. `display` and canon print the union as
`bitstring` and the lone second bit as `bitstring and not binary`. Both words
are type names: `resolve.rs` registers `binary` and `bitstring`. A value is
typed by the bits its construction adds (`Types::bitstring_of_len`, fed by
`ast::bits_past_whole_bytes` over each segment's `LoweredBitFieldSpec::bit_remainder`): known sizes that sum to whole bytes give
`binary`, any other known total gives `bitstring and not binary`, and a size
known only at run time, or an unsized `bits` segment holding a value that is not
a binary, gives `bitstring`. A literal and `<<>>` are `binary`. A match binds
a `binary` or `bits` field as `bitstring_of_len` of the bits its own size and unit
span: `rest :: binary` is a `binary` and an unsized `rest :: bits` is a `bitstring`.
A pattern that is that one rest (`<<rest::binary>>`) reads no field: `rest` is the
subject, at the subject's type met with `binary` (or `bitstring`).
`Types::is_bitstring` asks whether every value of a type is a bitstring, which
is what chooses a cursor for a matched rest.

**Numbers have no literal sets — numeric constants are values, not types.** The
lattice deliberately cannot express `int_lit(42)` or `0 | 1`: `int()` and
`float()` are indivisible presence bits, exactly as in Elixir's
`Module.Types.Descr`. Constant dispatch (`def f(0)`) is a value comparison the
matcher performs at runtime; constant map keys ride the lowering as values
(`LoweredMapKey`). A numeric literal written in TYPE position (`@type d :: 0`)
means its kind and emits the `type/numeric-literal-widened` warning
(`compiler2/resolve.rs`). Atoms keep singleton sets because `:ok | :error`
unions are the language's backbone. Compiler2's `int_lit` and
`as_int_singleton` trait methods are documented degenerates for the shared
trait surface.
A value belongs to a type if it belongs to the axis for its kind AND its brand is
one the slot admits. `any()` is every axis at top, `none()` every axis at bottom,
and a descriptor is empty when its brand slot is empty (`Meters and Feet`) or every
kind axis is (structural clauses checked recursively). Below an ordinary type the
recursion descends to strictly earlier descriptors and ends. Below a recursive type
(see "Recursive types") it can arrive back at a question it is deciding; that question
is assumed to hold. `Descr::none()` alone carries the empty slot; every value
constructor starts from `Descr::unbranded()`, whose slot is top. Because a bottom
therefore has more than one shape, `union` asks `looks_empty()` before it joins
anything, so a bottom is the identity however it was reached — a pointwise hull
would read an empty operand's top slot as "any brand" and widen the other side by
it.

DNF construction keeps clause lists hygienic by boolean identity. One clause-
product skeleton (`dnf.rs::dnf_intersect_with`) serves both intersections —
the structural kernel (`Descr::intersect`) and the semantic path
(`Types::intersect`, which collapses same-shape positives through `MergeSig`)
— and it drops clauses holding a literal both positively and negatively
(`P ∧ ¬P = ∅`), clauses a `MergeSig` merge proves empty (`PosMeet::Empty`:
tuple arity mismatch, arrow arity mismatch, an empty tuple coordinate or
resource payload, a non-empty list sig with no element or no terminator
left), and every clause another kept clause covers. A clause covers another
when each of its positive and negative literals is also a literal of the
other: the other only adds conditions, so dropping it changes no denotation
(`A ∨ (A ∧ B) = A`; equal clauses cover each other, so `A ∨ A = A` is the
same rule). Because of it, the negation of n clauses that share one negative
literal is two clauses rather than 2^n.
`dnf_union` drops duplicate clauses and `dnf_neg` skips duplicate factors.

The structural difference in `kernel/dnf.rs` intersects the left clauses with the
negation of the right. Negation constructs each clause from single literals and
removes repeated factors as it goes. When the left factor list is empty, the
product can copy the complement factors directly. Raw
intersection also accepts repeated factors within its right operand.

The persistence boundary (`Types::intern`) canonicalizes every descriptor
entering the interner.

Its first pass drops IDLE NEGATIVES (`axis::drop_idle_negatives`): a negative
the rest of its clause is already disjoint from takes nothing away (`A ∧ ¬N =
A` when `A ∧ N = ∅`), so it is dropped from the clause. "The rest" includes
the other negatives, so a negative another one already covers goes too. An open
map known to be no struct holds no atom under `__struct__`, so that map less
`%Range{}` is the map itself, one id, not a second spelling with
`& not(%Range{...})`. A
negative is idle when its clause with that negative made positive denotes
nothing, asked of the axis's own clause emptiness. It runs on the tuple,
resource and map axes. The list normal form below already rewrites a list
clause to the lists it denotes, so a subtraction that removes nothing is gone
there too; the callable axis keeps what was written, for the reasons the
absorption exclusion gives. A clause's negatives are put in canonical order
first, and each is asked about against those still kept, so of two negatives
that each make the other idle the first in that order stays, whatever order
the operations wrote them in. A clause that names a type variable keeps its
negatives: the kernel reads a variable as disjoint from every other value,
and a substitution can undo that (`{α, int} \ {int, int}` is empty once `α` is
`int`). The pass runs before the tuple normalizer, so a tuple clause it leaves
a plain rectangle is carved with its siblings: `({int, int} \ {atom, atom}) ∨
{int, atom}` is `{int, int | atom}`.

`Types::widen_literals` maps a type to the same type with every finite atom set
(a literal atom, a union of them, `true`, `false`, `nil`, `boolean`) replaced by
`atom`, through tuple elements, list elements, resource payloads, map field
values and closure-literal captures. The arguments and result of an arrow are
left alone: they are a function's contract, not a value's literals. A
subtracted signature that names a literal is dropped, because widened it would
subtract its whole kind: `{atom, atom} & not({:a, :a})` widens to
`{atom, atom}`. The result holds every value the input held and names no atom.
It is
memoised, idempotent (the widened type maps to itself) and monotone, and
numeric and binary types pass through because the lattice has no numeric or
binary singletons. `Types::is_literal_blind` is the same question as a pure
attribute settled at intern -- true exactly when widening changes nothing -- so the plan builder,
which holds no mutable calculator, can ask it. The activation key applies the
widening where no use can tell one literal from another
([`type-specialization`](type-specialization.md)).

ONE SPLIT, TWO VISITORS (`crates/fz-types/src/kernel/split.rs`). A product minus a
union of products, `∏t \ ⋃∏n`, is a disjoint union of rectangles whose
coordinates are all inhabited. A coordinate is anything that is empty or not,
disjoint from another or not, and can be met, subtracted and joined (the
`Coordinate` trait): a descriptor for tuples and lists, a map key's entry for
maps. `inhabited_pieces` produces the pieces: it drops a
negation disjoint from the product on any coordinate, skips a cut that leaves
nothing, and computes each meet once, then hands each piece to a `Pieces`
visitor. Emptiness (`emptiness::phi_tuple`) is the walk with a visitor that
breaks on the first piece. A field projection is the walk with a visitor that
joins the requested coordinates of every piece and breaks once each equals the
product's own coordinate, which no piece can exceed. So a tuple field is exact:
after `{:a | :b, :a | :b} \ {:a, :a} \ {:a, :b}`, field 0 is `:b`.
`tuple_projections`, `tuple_field_type` and `tuple_any_field_type` are views of
the one reader `split::tuple_fields`. A clause with no positive is every tuple
of the requested arity minus its negatives; with no arity named, arities past
its negatives leave every field unconstrained, so the field is `any`. For
example, the union of `tuple() \ {:a, any}` and `{:a, :a}` still admits
`{:b, :c}`.

Every projection is a set operation: it reads what the members of a type that
have its shape hold, and a type with no such member holds nothing there, so the
projection is `none`. The heads of `int` are `none`, and so are the fields of
`int` read as a pair, what `int` holds at `:a`, and the payloads of a type with
no resource; `none` itself projects to `none` everywhere. A type variable is a
member of its own, disjoint from lists, tuples, maps and resources, so it adds
nothing to any projection. Beside a member without the shape, a member with it
answers alone: the heads of `int | [int]` are `int`. Whether a type has such a
member at all is a separate question with its own answer (`has_list_shape`,
`has_resource_shape`, `exact_tuple_arity`), never read off a projection.

A map clause is the same product (`crates/fz-types/src/kernel/map_line.rs`).
Its positive signatures meet in a `MapLine`: the entry (a type, and whether the
key may be absent) at each key the line names, and one type per kind of key.
Entries meet as `(a ∩ b, absent_a ∧ absent_b)`, subtract as
`(a \ b, absent_a ∧ ¬absent_b)` and join as `(a ∪ b, absent_a ∨ absent_b)`; an
entry is empty when its type is empty and it may not be absent. A negative
signature whose every kind the line lies within cuts a rectangle over the keys
it and the line name; a negative that admits less than the line somewhere is
dropped, because a fresh key of that kind holds a value it rejects. A cut
limits a key when its entry there is anything but every value with the key
allowed to be absent (`MapSig::limits_key`, also what `refine_map_field`
asks; "every value" is `Descr::is_full`, since `any` has more than one written
form). The coordinates are the limited keys among the
line's, the cuts' and the reader's, in key order; a key no cut limits is a
factor no cut touches. `map_clause_empty` tests the line for an empty entry,
then takes the first piece of that rectangle; `value_at`, `can_miss`,
`map_slot_ty` and the named slots of `map_entries` read an interned type, whose
clauses are all inhabited, so a key no cut limits is the line's own entry
(were a clause empty the answer would be wider, never unsound) and the others
join one key's entry over every piece; which negatives cut the line is asked
only when one of them limits a key that is read. A kind of key holds the line's
type for it, whatever is subtracted. Deciding whether a negative cuts the
line asks nothing of the line for a kind the negative allows every value of.
After `%{k: :a | :b, j: :a | :b} \ %{k: :a, j: :a} \ %{k: :a, j:
:b}`, `k` reads `:b`. The counters `map_emptiness_steps` and
`map_projection_steps` count calls of the walk beside the tuple ones.

A recursive union can sometimes skip tuple normalization entirely. Joining
`{:ok, tree}` and `{atom, tree}` for a recursive `tree` returns the second
operand's existing handle. The kernel checks for strict containment when the
combined tuple axis has multiple alternatives and differs from both inputs.
Both operands must be settled, and a recursive cluster must have finished
installing its descriptors. If both operands contain each other, ordinary
normalization selects the handle. Two equivalent tuples can carry different
callable capture cases, and the compiler uses those cases during transport.

First the TUPLE NORMALIZER (`crates/fz-types/src/kernel/axis.rs`), the tuple axis's own normal form
and the one rule that reaches a different CARVING of one type. Per clause
first: a ground difference whose cover differs in exactly one coordinate is
still one rectangle, and is rewritten to one — which also turns a clause
carrying a negative into a plain rectangle the axis step can carve. Then the
axis as a whole, to fixpoint: FUSION merges two rectangles that agree on every
coordinate but one into the single rectangle over the union of that coordinate
(`{A,C} ∨ {B,C} = {A∨B, C}`, exact, and what turns a tagged union's width
growth into depth growth), and WIDENING grows a coordinate to the union of that
coordinate over its same-arity siblings while the grown rectangle is still
inside the axis union. Growing one rectangle from `A × P` to `C × P` adds only
`(C ∖ A) × P`. When the two coordinate descriptors have the same brand set,
their difference is exact, so only the other rectangles need to cover that
strip. With one other rectangle, coverage of an inhabited strip is a subtype
check on each coordinate. When the brand sets differ, the normalizer checks
the whole candidate rectangle against the original union.
A rectangle only grows and never past the union, so the
denoted set is invariant and the outcome does not depend on the order the steps
are taken in. A step asks whether a strip, its own rectangle with one
coordinate replaced by what the sibling union adds to it, lies inside the axis
union. A kept step leaves both unions the sets they were, and a strip of a grown
rectangle holds the strip it held before, so a refused step stays refused. One
widening is therefore one pass that asks every step once
(`widen_to_axis_union`). Fusion runs first, until no pair merges. Only a fusion
hands widening a new problem, so after a widening that grew something fusion is
tried again, and widening runs again only if that fusion merged a pair
(`fuse_tuple_rects`). When fusion joins two interned coordinates, it retains their handles while
the other rectangles are examined. If that coordinate survives the carving,
the ordinary typed union supplies its handle. For example, after joining
`A` and `B`, joining `{tag,A}` and `{tag,B}` can reuse that child result.
During a cluster commit, a new coordinate that reaches recursion needs an
existing handle. A nested tuple union can rediscover the member being
committed even when every immediate child of the coordinate predates it.
If the coordinate lacks a handle, the original rectangles already express
the exact union. Outside the commit, the in-flight protocol of "Recursive
types" handles re-entry while materializing the coordinate.

Then the MAP NORMAL FORM (`Types::normalize_map_axis`): what a clause says about
one key is said by that key's field, a type and whether the key may be absent. A
negative that admits everything its clause holds except at one key is folded
into that key's field, whether or not the clause already named it: `%{a: int |
:x} \ %{a: int}` is `%{a: :x}`, and `map_top \ %{status: :ok}` is one field,
`status`, optional and holding every value but `:ok`. A negative that cuts at two
keys stays a negative, as it does on the tuple axis, and a clause that names a
type variable keeps its negatives. A field that says what its key's domain
already says is not written. Then two plain clauses that differ at one key only,
one of them without it, become one clause in which the key is optional: the maps
without `k` beside the maps whose `k` holds `T`. Dispatch asks for a key and then
for its value, so the maps that miss `%{k: :v}` arrive in those two parts; stated
as one clause, n clauses testing n different keys leave one clause that names n
fields rather than 2^n clauses. Two clauses that both hold the key stay apart
(`%{k: :a} ∨ %{k: :b}`), so a union of structs still lists each struct
(`Types::listed_structs`). A clause that tests two keys misses in two parts that
differ at both, which no one signature states, so clauses testing pairs of keys no
other clause tests do multiply, as tuples and structs with that shape do.
`display` writes a field that takes something from every map as what it takes:
`not(%{:status: :ok})`.

When deciding which list terminators survive a subtraction, the kernel constructs
the difference between the allowed and excluded element types. A single positive
constraint retains its element ID. The type world can then reuse the difference
for the same ordered pair of permanent IDs, even when the surrounding tuple tags
change. An intersection built during the fold, an unsettled solver slot, or a
cluster still being normalized takes the direct construction path. Each proof
tests the difference for emptiness under its own recursive assumptions.

A list signature holds its non-empty lists as one cell (`ConsSig`,
`crates/fz-types/src/kernel/cell.rs`), in one of two forms. A SUMMARY cell
(`ConsSig::summary`) has no tail: `head`, `elem` and `last` are what it says. An
EXACT cell (`ConsSig::exact`) is a head and the interned tail that follows it;
its `elem` and `last` are copies, which the constructor derives from the head
and tail with `fold_tail`. The fields are private to that module, so every cell
is written by one of its constructors, and a changed cell is a newly built one.
A third entry, `ConsSig::with_copies_as_written`, stores the fields it is given
without deriving the copies. `Descr::map_children`, the activation-key
addressing of lists, the run-time envelope of a list, `unfold_folded` and the
merge of cells that differ only in `head` write through it, so the copies in an
exact cell they wrote can differ from what its head and tail give.

A constructed list cell built by `Types::cons_cell(head, tail)` stores the
interned tail. For a frame built from two such cells, popping twice retrieves
the original suffix. Narrowing a union of frames by tag preserves the matching
payload. Recursive widening follows head and tail separately. When a growing
position reopens, nested members reached only through a field retain their
own equations. A reference to a positional member inside the reopened family
retains its first-cell constraint and its original empty-list possibility.
Two references with the same constraint share the projected equation. A cell
whose stored tail becomes a member's reference reads its elements and
terminator again from that reference (`ConsSig::exact`). The list axis drops a
clause by comparing those two fields when the covering clause stores no tail,
so a cell still carrying the replaced member's elements and `[]` would be
dropped from a union that does not hold it. A positive exact prefix can be summarized by
`Types::forget_list_heads`.

Clash folding compares tuple alternatives by head and field. A field that
retains a closed member can also gain a direct use of the previous root.
When the same tuple wraps that root in another field, widening can close the
two uses together. For example, in `{:x, {r, :v}, r}` the last field returns
to the same equation as the value under `{r, :v}`. A separate tuple with
the same head and a different payload supplies its own evidence. Summary
lists share one element position across alternatives. Joint input folding
still requires the whole preceding input.

When a tuple family is only referenced, the walk can check its fields before
reopening the family. This preserves growth alongside a retained field and
keeps a partner's scalar leaves under their constructor when a local return
is available. It reads the old equations but stops at closed members on
the offered side. A family outgrown at its own position reopens directly.

When reopening a single-equation member with no exact tail, projection or
extra alternative, the kernel compares its original equation with the proposed
one using the same binder. Identical right-hand sides reuse the existing member.
A rebuilt parent whose body has no free variables passes that body upward directly.

Then, still before the sort, the LIST NORMAL FORM (`emptiness::list_denotation`,
`crates/fz-types/src/kernel/axis.rs`). A summary `ListSig` denotes `[]` (when `empty`) together with every
non-empty list whose first cell lies in `head`, whose cells all lie in `elem` and
that ends in `last` (`tail == None` and `head ⊆ elem`), so a list clause
says exactly two things: does it hold `[]`, and which non-empty lists does it
keep. A list type carries its terminator, as in Elixir's `descr.ex`: a proper
list ends in `[]`, so `list(T)` is `[] ∨ non_empty_list(T, [])`, and `[1 | 2]`
ends in `2`. `Types::cons(h, t)` summarizes `[h | t]`: always non-empty,
improper when `t` may be a non-list. A list whose first cell is the whole of `elem`
(`head == elem`, the same `Ty`) is the homogeneous list and has the id and
canonical form it has without a head; `[1, :a]` is the only shape that keeps its
head apart. Clauses that differ only in
`head` merge into one clause over the union of the heads. Positional cells with the
same `head` merge into one cell over the union of their tails
(`merge_cells_that_differ_only_in_tail`), so `[int] | [int, int]` is
`[int | ([] | [int])]`. A positional cell whose tail is exactly what its summary
allows after the first cell, `cons(E, L) ∪ L` for its own `elem` and `last`, is that
summary and stores no tail (`read_cell_over_its_own_list`): `[int | list(int)]` is
`non_empty_list(int)`, and with `[]` it is `list(int)`. `Types::forget_list_heads`
widens every positive signature's `head` to its `elem`, at any depth through positive
children, and leaves each subtracted signature as written: a widened subtrahend would
remove first cells the type holds. An arrow's arguments and result keep their
heads too: a function over more lists is a smaller set of functions.
The type attributes record whether a positive list signature has a distinct head or
explicit tail and inherit this fact through value children. A settled value without
that detail already has its widened form and keeps its id, including a recursive
value that would otherwise reopen and settle its equations. For one summary signature
over `E` ending in `L`, the first cell pairs a head in `head` with a tail in
`cons(E, L) ∪ L`. A non-empty list is that pair, so it is the tuple split above at
arity two: each subtracted signature is a rectangle (its head set, its tail set),
and the surviving heads and tails are coordinates 0 and 1 of the pieces.
For an explicit tail, emptiness stops at the first surviving pair. A projection
continues until the requested coordinate is covered or the pieces run out.
A single explicit cell reads its interned coordinates directly. A coordinate in
an unsettled recursive equation still receives an emptiness check.
`Types::list_head_type` joins coordinate 0, `Types::list_tail_type` joins
coordinate 1, and `Types::list_terminator_type` reads what the joined tail ends in:
its non-list part, plus each of its list clauses' `last` less the `last` of every
subtracted signature whose head set and cells cover that clause's. After removing
the `:a`-headed lists ending in `:x` and then those ending in `:y` from the
non-empty lists over `:a | :b` ending in `:x | :y`, the head is `:b`; after
removing the `:a`-headed and the `:b`-headed lists ending in `:x`, the ending is `:y`.
A clause that states an exact tail and subtracts a cell is followed tail by tail,
and the endings are joined over the clauses the walk passes. A clause it meets
again adds nothing, so a cell over its own type is passed once: for
`t = binary | [] | ([int | t] less [any | []])` the ending is `binary`.
`Types::list_element_type` is positive-only. The
projection joins across clauses. For example, removing
both uniform families from proper lists over `:a | :b` leaves lists containing
both atoms. Their tails are exactly the non-empty lists over `:a | :b`.
`Types::list(any)` is the proper lists only; `Types::any_list()` is every list,
improper ones included. One function reads those two
facts off a clause's factors, and the boundary writes them back as the clause —
one positive sig carrying the fragment and the `[]` flag, one negative sig per
surviving subtraction. So `list(T) ∧ ¬[]` is stored as `non_empty_list(T)`, a
subtraction that removes nothing (`[int] \ non_empty_list(:nil)`) is dropped
instead of kept as a factor, and one that removes the whole fragment leaves
`[]`. Across the axis, `[]` is held as soon as ONE clause holds it, so every
clause that keeps only non-empty lists is widened to hold it too and a bare `[]`
clause is then redundant: `[] ∨ non_empty_list(T)` is `list(T)`. That decision
reads the finished clause SET, never the order a fold arrived in. A merge that
reaches `any_list()` leaves the axis's widest SIG, which absorption below rewrites
to the contentless clause, so the merge feeds the one top spelling rather than
competing with it.
`Descr::union` used to carry the same merge and could not: over the members
`non_empty_list(binary)`, `non_empty_list(:nil)`, `non_empty_list(:nil)`,
`empty_list()`, folding forward gave `list(:nil) | list(binary)` and folding in
reverse `non_empty_list(binary) | list(:nil)` — one union, both already in
canonical clause order, two ids (fz-kdt.48.6). The same denotation reached by
`difference`, `intersect` or substitution was not merged at all.

A nullable list whose later cells and ending are unrestricted can still
require a particular first cell. A single signature covers every nonempty
list only if its head also accepts every value. When several signatures
between them may cover all heads and endings, the exact coverage query
decides whether their union is the whole list axis.

Two positional cells with the same interned tail describe one cell with a
choice of heads. Joining those heads and their element summaries preserves
the common tail's positions through a recursive call. Cells with different
tails keep their original pairings.

Subtracting `[]`
from a positive positional list clears its empty alternative and preserves its
explicit cell tails. A nullable exact frame therefore recovers its original
interned type when the empty alternative is removed. Two ground exact cells
with the same head or tail share that coordinate through subtraction. For
example, removing `[:a]` from the two singleton lists `[:a] | [:b]` leaves
`[:b]`, whose element type is just `:b`. When the coordinates being subtracted
are disjoint, the positive pair survives. An existing element or terminator
summary can be reused after comparing it with the projection of the current
pair. The empty alternative survives precisely when the positive clause admits
it and the cut excludes it.

Element ARITHMETIC — meeting two positives' elements, or meeting a subtraction
with the fragment — is skipped when a clause's elements carry type variables.
The kernel reads a variable as an atom disjoint from everything else, so
`list(α) ∧ list(int)` has no non-empty fragment and
`non_empty_list(α) ∧ ¬non_empty_list(int)` subtracts nothing: both true of the
clause as it stands, neither true once `α` is substituted. Reading the `[]`
flags carries no such risk — substitution never touches them — so a var-bearing
clause that needs no element arithmetic still normalizes.

Then ORDER (`order.rs::ClauseOrder`): every DNF axis is sorted by a total
order, factors inside a clause before clauses inside an axis, so a descriptor's
clause list is a function of its clause set and each clause a function of its
factor set — not of the arrival order that built either. A DNF axis denotes a
set but is stored as a `Vec` and every producer appends, so `A ∨ B` and `B ∨ A`
used to reach the interner as two vectors and be handed two `Ty`s for one type
— and a `Ty` IS the identity of a specialization, so which bodies exist was a
function of the schedule (fz-kdt.105). `Conj::pos` grew the same way inside the
clause product, so `A ∧ B` and `B ∧ A` split one overload in two. Factors have
to be sorted first: a clause compares by its stored factor lists, so the clause
order is a function of the clause set only once each clause is a function of
its own factors. Sorting also puts equal factors adjacent, which is where
`A ∧ A = A` collapses. The order is lexicographic over the structure,
compared in place rather than rendered as text: two `Ty`s compare by their
descriptors, recursively, except that a member of a recursive type sorts after
every other type and two members compare by their cluster keys and positions
(`recursive::cmp_members`). A cluster's key names only older types, so the
comparison terminates. It is injective — ties happen only between identical
clauses — because the interner is keyed by `Descr`, so distinct ids have
distinct structure; a comparator that could tie two DIFFERENT clauses would hand
the survivor back to arrival order. Structural address vars order by their
`AddrStep` path, never by the mint-order `TypeVarId` behind them.

Storage order reads NOTHING outside the descriptor and the ids it names. That
is a hard requirement, not a preference: the index lookup below is sound only
while a descriptor's normal form cannot move under it. Closure literals are
where it had to be won. A callable can be interned before its owner exists and
`Types::define_callable_origin` registers the typed origin later, so ordering
two literals by their registered origins would rewrite a stored clause order
the moment a registration landed — and one denotation would then take one id
before the registration and another after. Storage therefore orders two
literals by `FnId` alone. The ACTIVATION relation
(`ClauseOrder::for_activation`, reached through `Types::cmp_activation_ty`)
keeps the origin order — typed module/name/arity for a named function,
recursive owner plus structural occurrence for a generated one, the displayed
label only a projection — and it can, because it runs only over activation
surfaces where every literal's origin is registered and asserted to be.
Two residuals are deliberate: a tie broken by two FREE type vars falls back to
mint order, and so does one broken by two closure literals. The stored order of
a funcs axis is therefore mint order, not source order — nothing reads it as
source order, since `TyCanon` sorts its own rendered clause texts, activation
keys go through the activation relation, and every other reader folds or maps
the axis rather than selecting a clause by position.

Then the EMPTY-CLAUSE DROP, on all five axes: a DNF axis denotes the union of
its clauses, so a clause that denotes nothing is that union's identity
(`A ∨ ∅ = A`) and is filtered out. Each axis asks its own
`emptiness::*_clause_empty` (`crates/fz-types/src/kernel/axis.rs`); the tuple axis takes a memoized
`Types::is_empty` shortcut for the common plain-positive product, injected by
the caller so the rule itself holds no cache. Sweeping all five is also what
makes the bottom collapse below exact AND cheap: an axis with no empty clause
left is empty exactly when it holds no clause at all, so the collapse reads the
descriptor structurally instead of re-running the recursion.

Then ABSORPTION (`crates/fz-types/src/kernel/axis.rs`), one rule for the tuple, list, resource and
map axes. An axis denotes the UNION of its clauses, so a clause the union of
its surviving siblings already covers adds nothing and is dropped
(`A ⊆ B₁ ∨ … ∨ Bₙ ⇒ A ∨ B₁ ∨ … ∨ Bₙ = B₁ ∨ … ∨ Bₙ`), and an axis whose clauses
between them cover the axis IS that axis's top and collapses to it.
Before it, absorption drops every NEGATIVE THE SIBLINGS GIVE BACK
(`axis::drop_negatives_given_back`): a clause `C ∧ ¬N` beside siblings `S` is
`C ∨ S` whenever `C ∧ N ⊆ S`, so the negative takes nothing from the union and
goes. The widened clause then covers the siblings that gave it back, and the
rule below drops them: `{:limit, int} ∨ ({any, any} ∧ ¬{:limit, :infinity} ∧
¬{:limit, int})` is `{any, any} ∧ ¬{:limit, :infinity}`, one id. So a union
that gives back what a difference subtracted is one id with the difference
that never subtracted it, which clause-by-clause narrowing of keyword options
builds. It does NOT join a difference with the carving of its complement:
`{any, any} ∧ ¬{int, int}` and `{¬int, any} ∨ {any, ¬int}` are one set and
still two ids, because the carving has no negative to drop (fz-9zq.62.126.7). The coverage
question is the one below, so open clauses keep a negative unless identity
proves the siblings give it back.
Union coverage is strictly stronger than the pairwise containment it replaces:
`list(int)` is inside `empty_list() ∨ non_empty_list(int)` though neither
sibling holds it alone. Exact duplicates are its degenerate case — once the
first is dropped it stops covering its twin, so one survives. The containment
question goes to the shared calculator, by installing the clauses on an
otherwise contentless descriptor and asking `is_subtype`; there is no per-axis
subsumption rule left. Coverage measured with free variables can change after
substitution, so absorption uses set comparisons on closed parts. Factor
containment and structural equality still prove coverage for open clauses.
Variables in a closure literal's own surface belong to that closure.
Recursive union shortcuts that return an existing operand also require closed
operands. Absorption has to run AFTER the sort: it visits in index
order and drops the FIRST of a mutually-covering pair, so without a canonical
order the schedule would still choose which clause lives.

For plain tuple products, only same-arity siblings can cover a clause. Once
pairwise containment fails, coverage requires at least two such siblings. An
identical type at a sibling position witnesses inclusion in that coordinate's
union. The exact whole-tuple check still decides whether different coordinates
can occur together.

"Semantically equal" here means equal under the relation the CALCULATOR
answers with, and on the resource axis that is narrower than reading a
resource as a set of payloads. `emptiness::resource_clause_empty` decides a
clause carrying negatives by asking whether a SINGLE negative swallows the
payload, never whether their union does, so `resource(:a|:b)` is NOT inside
`resource(:a|:c) ∨ resource(:b|:c)`. A resource clause is absorbed exactly when
one sibling contains it alone — the same shape the list rule uses for its
non-empty fragment — and two resource clauses that partition the payloads
between them are not every resource.

Every axis has ONE spelling of its top: the clause with NO factors, which is
what `Descr::any()` already writes on all five axes. That is the whole point of
the rule — an axis written `[ListSig { empty: true, elem: any }]` and an axis
written `[Conj::top()]` denote the same set, so leaving both spellings in play
hands one set two identities, and `any | [any]` stops being `any`. A single
plain clause that IS the axis top is therefore rewritten to the contentless
clause at the same boundary, and `any_list()` and
`empty_list() ∨ non_empty_list(any, terminator)` land on it. `list(any)` does
not: it holds only the proper lists.

What that costs is that a reader projecting a positive signature off a list or
resource clause has to read a contentless clause as the widest signature
(every list, `resource(any)`) rather than as "no list at all": `Descr::as_pure_list`
and `Descr::pure_resource` take the caller's interned `any` for exactly that,
`list_element_type` and `resource_payload_type` answer `any` there,
and `Types::display` renders each axis top as the widest type a user could
write.

Whether an axis IS its top is one rule (`axis::axis_is_top`) for all five. A
clause with no factors constrains nothing, so an axis carrying one is its top
whatever sits beside it, and that answer belongs to no axis. Otherwise the axis
reads its clauses' positive signatures (`AxisView::plain_top`) and only what
that cannot settle reaches the exact calculator question.

The split falls where it does because a clause carrying a NEGATIVE factor
carves a set no signature comparison can read. A finite union of positive-only
TUPLE clauses is never every tuple — a positive `TupleSig` fixes an arity, and
arity is unbounded — and a finite union of positive-only MAP clauses is never
every map while each clause requires some key, because the maps holding none of
those keys are in no clause. A clause of optional fields only is asked of the
calculator. The one clause that is every map alone is the open map: no field and
every domain `any`. But `{any, any} ∨ ¬{any, any}`
IS every tuple and `%{k: any} ∨ ¬%{k: any}` is every map, so "those axes have no
top to reach" would be false, and the two carvings would intern apart while the
calculator called them equal. The LIST axis answers its positive-only case
exactly — one clause admits `[]`, and the clauses whose element is every value
take every terminator between them — and the
RESOURCE axis likewise — one clause's payload is every value. Neither rule is
set reasoning; both are read off the kernel's own clause-emptiness rule. `top`
minus a union of plain clauses is the single clause negating them all, and
`emptiness::list_clause_empty` calls that empty exactly when one negated
signature admits `[]` and the negated signatures whose element swallows the
fragment take every terminator between them, while `emptiness::resource_clause_empty` calls it empty exactly when
a SINGLE negated payload swallows `any` — which is why two resource clauses
that partition the payloads between them are still not every resource. Both go
to the calculator for the rest, as the CALLABLE axis always does: a positive
arrow fixes an arity, so only a clause carrying a negative can reach every
callable, and nothing in the signatures says when.

A function takes one number of arguments, so arrows of different arities
share no function: their meet is empty (`emptiness::func_clause_empty`,
`PosMeet::Empty`), an arrow subtracted from a clause takes away functions of
its own arity only, and a closure literal is inside an arrow only when it
takes that arrow's number of arguments. Within one arity an arrow whose
result is `any` constrains nothing, so `(int) -> any` is every function of
one argument.

What those two rules ask of a child — "is this every value" — is a question
about the DENOTATION, and `Descr::is_full` is its one implementation:
structural where it can be (`looks_full`), otherwise the exact containment,
guarded by the necessary conditions so the common answer costs no question.
A structural reading ALONE is incomplete, because the callable axis is left
unabsorbed and `f ∨ ¬f` is every callable in two clauses — a descriptor
carrying it denotes everything without looking full. Reading the spelling
instead of the denotation would leave `[x]` and `[any]` two ids and two
canonical forms for one set of lists, the false difference the canon
faithfulness ratchet exists to forbid. The canonical rendering asks the same
function, so the boundary and the oracle cannot disagree about what `any` is.

The CALLABLE axis gets IDEMPOTENCE alone: exact-duplicate clauses are dropped
(`A ∨ A = A`, `dedupe_exact_clauses`, first occurrence kept), which is the rule
the ACTIVATION KEY depends on. It is the one axis absorption does not reach;
`crates/fz-types/src/kernel/axis.rs` carries the one statement of why, and all three of its facts
are measured. A LIT-FREE arrow is the type language's record: `ActivationKey`
keeps a specialization's canonical inputs and result as one arrow's params and
result and reads them back with `Types::arrow_params`, and a resolved `@spec`
is decomposed the same way — while the kernel calls `(any, int) -> any` every
callable, because an arrow whose result is every value constrains nothing a
callable could fail. Collapsing such an arrow to the axis top leaves that
reader `arrow_params` empty and `arrow_result` `None`, which `resolve` and
`contract` both `expect`: a panic (`axis_test`). An activation key escapes only
because its result slot is the unknown `r0` and not `any`; a declared callable
parameter does not. A LIT-BEARING arrow's `args` and `ret` are evidence
`func_clause_empty` never looks at, so two specializations of one lambda are
mutually subtypes and a rule reading the denotation alone would merge them;
`Types::row_column_dominates` is what adds the evidence back, and
`semantic::activation_input_rows_keep_arrows_that_differ_only_where_subtyping_is_blind`
pins that against the planner. A closure literal's CAPTURE LAYOUT is the third,
and it is the one the kernel ENDORSES: the capture-subset rule in
`func_clause_empty` makes `closure[f]([mailbox]) ⊆ closure[f]([any])`, so
absorbing the narrower clause would be exact — and would still erase the
narrower environment, because `Types::callable_clauses` hands transport the
captures of every clause it finds.
`transport_relation_incremental_test::a_nested_source_union_retains_both_environments_of_the_same_function`
is what fails when the axis is absorbed. `TyCanon` still collapses the axis for
RENDERING, where nothing reads the arrow back.

That is also where the arena's remaining callable duplicates come from, and
they are two different populations. Measured over the full arena of
`00420_enum_take_drop_split`, `fz_f98_range_map_converges` and
`json_roundtrip`, counting the SURPLUS ids per canonical class the census
sums: 118 / 11 / 0 are ONE closure literal stored at several surfaces
(construction vars, addressed vars, a ground instantiation), and 5 / 4 / 25 are
lit-free arrows the kernel already calls the whole axis. The rest — 5 / 0 / 2 —
are tuple carvings. Neither callable population can be folded at the boundary
without erasing something a reader takes back out, so the census counts them;
one `Ty` per callable VALUE would mean the surface evidence leaving the type.

The coverage walk and the dedupe only ever remove, and both visit in index
order, so what they leave is still sorted; a saturated axis is REPLACED by the
one clause that spells its top, and one clause is sorted whatever it is. One pass therefore
suffices, and the pass is idempotent: run on an already-normal descriptor it
sorts a sorted list to itself, finds nothing left to drop, absorb or collapse,
and arrives back where it started. That idempotence is what the index lookup
below turns into a shortcut.

`Types::intern` is absorption's authority, and the list normal form's, but not
their only caller: `TyCanon` applies the same functions to the descriptors it
synthesizes itself, because tuple-coordinate widening builds `Descr` values that
never reach the interner and an unabsorbed or unnormalized coordinate would
render two carvings of one type as two types. One function each, so neither
caller can invent a rule the other does not have.

The two callers do not run the list reading over the same clauses. The boundary
skips element arithmetic on a var-bearing clause (above); the rendering reads
the denotation unconditionally, because a rendering is a claim about what a type
IS and substitution never reaches it. So `non_empty_list(α)` and
`non_empty_list(α) \ non_empty_list(int)` are stored as `[α]` and
`[α] & not([int])`, two ids over one denotation, and both canon as
`fp[L] non_empty_list(α0)`. That is the rendering being right: the oracle
counts the pair as ONE denotation holding two ids, which states the residue — a
variable-aware meet the boundary does not have — as a finding, where rendering
them apart would have hidden it as a difference that is not there.

Last, the BOTTOM COLLAPSE: a descriptor that denotes the empty set is replaced
by `Descr::none()` before an id is assigned, so the empty set has exactly one
`Ty` however it was reached, and `Types::is_empty(t)` holds exactly when `t` is
that id. It asks `Descr::looks_empty()`, which the empty-clause drop above
makes exact; reading the descriptor structurally also means it never descends
through interned children, so it can neither mint the id it is about to reject
nor recurse.

The whole pass runs only when the descriptor is not already in the index
(`TypeInterner::lookup`). The invariant that makes the shortcut sound is that
an interned descriptor's normal form is a pure function of the descriptor:
every pass above reads the descriptor's own bytes and the immutable descriptors
of the ids it names, and storage clause order reads nothing outside them
either. A descriptor the index holds was normalized once, so it is its own
normal form and re-deriving it would rewrite it to itself. Asking first keeps
the boundary's cost proportional to the types a compile mints rather than to
how often it asks for them, and it is the common case by a wide margin: on
the target fixtures the overwhelming majority of intern calls are answered by
the index, which is also what keeps the absorption's containment questions to a
small constant per compile.

A descriptor that is not its own normal form misses the index every time it is
written. Where it reaches a recursive type, normalizing it is a recursive
operation, so `Types::intern_reaching_recursion` keeps the type each such
spelling came to (`recursive_normal_forms`) and a spelling met again costs a
table read. A spelling is a key only where its normal form depends on it
alone: no construction in flight (the answer could be that construction's
binder), no cluster committing (its descriptors are not final), and no child a
node of an equation still being solved (the solver reuses node ids).

What clause order canNOT reconcile is a different CARVING of one type:
`{[int], :false} | {[int], :true}` and `{[int], :false | :true}` are one
denotation in two decompositions, and no clause-by-clause rule sees it because
neither carving's clauses contain the other's. The TUPLE NORMALIZER above is
what reconciles them, by rewriting both to the same union of rectangles.

Union-time hygiene is not enough, because clauses are also made
equal AFTER a union — `erase_closure_identity` strips closure brands in place,
turning a legitimate two-brand union into `A ∨ A`, and `funcs = [A, A]` would
otherwise intern as a different `Ty` than `funcs = [A]`. Likewise a positive arrow with an
uninhabited parameter constrains no call and is every function of its arity,
so `normalize_func_clauses` gives it one written form: beside another positive
of the same arity it is dropped, and alone it is written with every parameter
`none` and the result `any`, so `(int, none) -> X` interns as
`(none, none) -> any`. The canonical rendering writes every arrow that holds
all the functions of its arity that same way. That difference is
what the activation key is built from, so idempotence at the boundary is what
makes the key a join homomorphism (fz-kdt.80). A debug-build assert in
`TypeInterner::intern` (`debug_assert_dnf_axes_hygienic`) checks the
empty-clause invariant on all five axes, that the four denotational axes have
nothing left to absorb, and callable idempotence; it runs on an index miss, so
it costs one sweep per distinct descriptor. Its walks count into counters no
test reads, so the work counters tests pin read the same in debug and release. The tuple-emptiness
test (`emptiness::phi_tuple`) returns early on an empty coordinate, and the split it runs drops
negations disjoint from the product (`Descr::is_disjoint` answers that
without building the meet), so it explores only inhabited splits
instead of fanning out `arity^|negs|` branches. `is_disjoint` meets the two
sides' clauses one pair at a time (`dnf::every_meet`) and stops at the first
pair that is inhabited; the clause product is never kept or deduplicated. A
pair that is exactly two plain tuples of one arity is empty when some
coordinate pair is disjoint, and a pair that is exactly two first cells on
known tails is empty when the heads or the tails are disjoint, so neither is
split.

## One implementation, shared trait

Compiler phases use `fz_types::Types` directly or through the traits in
`fz_types::types`. Each instance owns the id space for its `Ty` handles.
The structural `Descr` stays private inside `crates/fz-types/src/kernel/`. See [`type-world`](type-world.md) for the ownership and why
id-equality is what lets facts detect change without hashing.

A `Ty` handle is meaningful only with the implementation value that produced it,
so handles from two `Types` instances are never composed.

The trait is the abstraction boundary for construction, projection, substitution,
nominal disjointness, widening, and equivalence:

- `Types` default methods compose existing hooks (`bool_lit`, `is_equivalent`).
- An implementation supplies the representation primitives: constructors, lattice
  operations, shape projections, subtype/disjointness decisions, and the
  widening/classification hooks.
- The implementation's own tests cover representation mechanics only — DNF
  normalization, axis views, interning — while implementation-agnostic semantics are
  asserted once through the shared conformance and smoke suites.

## Schemes vs concrete facts

Free type variables are meaningful only inside a **type scheme** — a parametric
promise such as `forall a b. (a, b) -> {a, b}`. At a callsite the scheme is
instantiated by collecting a substitution from declared parameter patterns and the
caller's witness types, then applying it to the result pattern:

```text
params  : [a, b]
witness : [1, :ok]
sigma   : a := 1, b := :ok
result  : {a, b}[sigma] = {1, :ok}
```

Witness collection is structural and walks only shapes that preserve correlation
clearly enough to bind variables: tuples positionally, list elements, resource
payloads, callable arrows (args and ret), and map fields where keys align. A
variable can be determined by a nested position, not only a top-level parameter:

```text
param   : (a, b) -> {:cont, b} | {:halt, c}
witness : (integer, {:not_found, int}) ->
            {:cont, {:not_found, int}} | {:halt, {:found, int}}
sigma   : a := integer
          b := {:not_found, int}
          c := {:found, int}
```

This is the load-bearing case for higher-order functions such as
`Enum.reduce_while/3`: the accumulator variable is witnessed by the initial
accumulator and the reducer's `{:cont, b}` payload. The halt payload has its own
variable when the contract allows a search result to differ from the accumulator
type.

Witness collection keeps evidence three-valued so a safe-fallback projection is not
mistaken for proof:

```text
Known     this position produced usable substitution evidence
Unknown   this position produced no evidence; keep walking other positions
Invalid   this position is incompatible with the declared shape
```

**The boundary rule is load-bearing:** a scheme may contain free variables; a
complete executable fact may not. A `Ty` with free variables can live in a declared
spec, an arrow clause, or an underconstrained result, but a *settled* return fact or
activation key must be a known concrete type, a boundary-erased dynamic value, or a
diagnostic — never a free variable, and never `none` standing in for "not proven
yet" (see [`semantic-fixpoint`](semantic-fixpoint.md)). Compiler2 now owns
contract-aware arrow matching; `src/specs` only carries the structural shape
model described in [`specs`](specs.md).

## Brands carry their inner; opaques mint the same brand

`brands` and `opaques` are both **nominal refinements**, but only one of them
still means "pure tag, no structure." A user `@type` — `refines` or `opaque` —
mints a brand over its structural inner: `@type B :: refines U` and
`@type T :: opaque U` both call `mint_brand(inner, tag)`, so a value of either
type IS `U`'s structure with the `brands` slot ALSO narrowed to `{tag}` — the
same values, fewer of them. An opaque type is its inner type; nothing about
`opaque` changes what values inhabit it. The compiler does not hide an opaque's
structure from code outside its declaring module, so `opaque` and `refines`
differ only in the name a reader gives the declaration.

Elixir's `@opaque` and `@typep` attributes are not these brands. Elixir's
compiler treats both exactly as `@type`, and only a static analyser reads one as
opaque or private, so fz declares `@opaque t :: U` and `@typep t :: U` as the
plain alias `@type t :: U`.

The `opaques` axis is reserved for the one shape a brand cannot express: a
nominal tag with NO inner, disjoint from every structural value including its
own bare representation. The compiler mints exactly one of these from source —
`Protocol.t(...)`'s domain marker, `OpaqueTag::ProtocolDomain(ModuleName)` — plus
the closed `BuiltinOpaque` identities (`pid`, `reference`, `c_pointer`) and
`OpaqueTag::ProtocolTarget(ModuleName)`, a nominal protocol-impl receiver. No
expression in the language can produce a value on the `opaques` axis directly;
only a resolved `Protocol.t` reference, a builtin constructor, or a protocol
dispatch receiver does.

```text
mint_brand(binary, "utf8")            : { basic = binary, brands = {utf8} }
plain binary                          : { basic = binary, brands = any     }
protocol_domain_of(Enumerable)        : { opaques = {ProtocolDomain(Enumerable)}, brands = any }
```

An unbranded type's slot is TOP, not empty: `binary` constrains nothing about
brands, so `utf8 <: binary` — dropping the refinement leaves a structural
`binary` — while a plain `binary` is NOT a `utf8`, because `any ⊄ {utf8}`. The
direction is the whole point: a `@spec` position declared `binary` accepts a
`utf8` argument, and a position declared `utf8` rejects a bare `binary`
(`spec/violation`) — the identical rule governs an `opaque`-declared position,
since it resolves through the same brand mechanism. Two distinct protocol-domain
markers are lattice-disjoint, and disjoint from every structural value; a
consumer can only combine the `opaques` axis with structural axes by
constructing a descriptor directly, which no source-level expression does.

A value carries at most ONE brand. That is a rule of the LANGUAGE, not an
artefact: there is no intersection type expression, so `Positive and Even` is
unwritable, and the lattice reads the meet of two brands over one inner as
EMPTY. `Meters or int` is `int`, and `Meters and Feet` is `none`. This is also
the one-brand limit's sharp edge for `opaque`: `@type t :: opaque utf8` mints
`mint_brand(binary, "t")` and REPLACES the `utf8` brand rather than adding to
it, the same as `@type t :: refines utf8` does today. No fixture exercises this
case; it is a known, written-down limit, not a fixed one.

There is no complement operation on a descriptor, and that is by construction:
`not Meters` is "not an int" OR "an int under another brand", two rectangles
where a descriptor holds one, so any `neg` would have to widen to `any` and
forget the brand. Difference is the primitive instead — `Descr::diff` subtracts
the two factors separately. It is EXACT in the three shapes a brand model
produces at one structure: the subtrahend's slot covers ours (`Meters \ int` is
empty), the slots are disjoint (`Meters \ Feet` is `Meters`), and the structures
are syntactically equal (`int \ Meters` is `not(Meters)(int)`). It
OVER-approximates when the slots partly overlap across DIFFERENT structures —
`(int | binary) \ Meters(int)` is the whole `int | binary`, because the exact
answer is two rectangles and a descriptor holds one. That is the safe direction:
every consumer asks `diff(..).is_empty()`, so a too-big difference can only
answer `is_subtype = false` or leave a narrowed branch too wide.
`Descr::neg_structure` is its private helper, the complement of the kind axes
alone.

A bottom therefore arrives in more than one descriptor shape: `Descr::none()`
carries an empty slot, `int and binary` meets at empty kind axes with the slot
still at top, and a tuple with an empty coordinate empties through a structural
axis. They all denote the same set, so `Types::intern` answers every provably
empty descriptor with the one `none` identity, and `Types::is_empty(t)` holds
exactly when `t` is that id. Descriptor arithmetic runs BEFORE interning and
still meets the several shapes, so `Descr::looks_empty()` — never
`== Descr::none()` — stays the descriptor-level bottom test that `union` and
`erase_nominal` ask first, so that no bottom widens or resurrects.

A refinement renders as a refinement, never as a union: `utf8(binary)`,
`not(Meters)(int)`, `(Feet | Meters)(int)`. Rendering it `binary | utf8` would
read as a SUPERTYPE of `binary`, which is the lattice inverted. `display` and
`TyCanon` share the one renderer (`format::brand_refinement`), so the two
surfaces cannot drift.

**Where the encoding is not exact.** A descriptor holds ONE rectangle, and
`union` is the pointwise hull of both factors. That is exact whenever the
operands agree on one factor (`Meters | int`, `Meters | Feet`), but ANY union
whose operands disagree on BOTH factors releases the slot to top and loses the
brand entirely. It takes only one brand to reach: `utf8 | nil` — the shape every
optional `@spec` is written in — admits a bare binary, and so does `utf8 |
integer`. `TypeExpr::Union` is the language's only type combinator, so a brand
cannot yet be trusted at a `@spec` gate beyond the single-brand case. This is a
missed diagnostic, never a miscompile: no runtime test reads the slot, so a
program that slips through the gate runs exactly as the unbranded one would. The
cure is a descriptor holding a union of rectangles — the slot pushed down onto
the per-axis DNF clauses — which is a data-model change; it is a known-wrong pin
in `brand_lattice_law`, see fz-kdt.203.

Because brand inners live in the symbol, **brand questions are answered from the
symbol's own structure** — there is no side map and nothing about a name is
looked up. `mint_brand(inner, name)` is the constructor that establishes a
brand; it is called once, where the name is defined (see
[`type-naming`](type-naming.md)), so the symbol is complete from birth. There is
no constructor for a bare tag with no inner: a refinement of nothing denotes
nothing. A user `opaque` source definition publishes a brand, exactly like
`refines` — only the compiler's own protocol-domain marker publishes a bare
`opaques`-axis tag with no inner. Structs are not opaques: a struct is a map
whose `__struct__` field is the module's atom. Nominal protocol targets use the typed
`OpaqueTag::ProtocolTarget(ModuleName)` variant of the opaque set axis, distinct
from the compiler's own `OpaqueTag::ProtocolDomain(ModuleName)` domain-marker
variant — once user opaques mint brands, those two are the axis's only
producers besides `BuiltinOpaque`.

**Brands carry no runtime witness.** The runtime compares structure and bytes,
so a `utf8` value compares with the binary it wraps. A brand restricts the
structural axes of its descriptor, and releasing the `brands` slot exposes
those same structural axes. Runtime type predicates also ignore brands.

## Two models: typing vs runtime

Two different questions get two different models. Both are decided structurally
from the type value itself — no carrier of nominal maps is threaded into the call:

```text
TYPING question    "is this assignment / dispatch / parameter / FFI legal?"
                   -> brand-AWARE. Brands count. A utf8 parameter rejects a bare
                      binary. is_disjoint / is_subtype use the full lattice.

RUNTIME question   "can these types share a value under strict identity?"
                   -> brand-BLIND. is_value_disjoint tests runtime upper bounds.
```

`is_value_disjoint(a, b)` tests whether conservative bounds for the operands'
runtime values intersect. The runtime envelope releases brands at positive
coordinates and reads a free variable, protocol tag or C pointer there as
`any`. An exclusion uses a lower bound, so a branded coordinate contributes
no exclusion and unresolved type variables and opaque tags contribute no
values. A callable's arity survives in positive positions. An exclusion can
name that arity when it already covers all functions of that arity. Type
promises for parameters, captures and results do not identify a function.
This is the disjointness proof for strict identity and pattern matching.
Loose numeric equality can compare different runtime values as equal. A `pid`, a
`reference` and a destination are runtime kinds of their own and erase to
themselves, so a binary, a tuple or a map is value-disjoint from a reference and
`Types::value_lane` reads such a field as its word under its kind (`Word`). A
`c_pointer` travels as an integer and erases to `any`.

```text
is_value_disjoint(utf8, binary)        = false    (overlap -> == runs)
is_value_disjoint(utf8, int)           = true     (a binary is never an int)
is_value_disjoint(:ok, :error)         = true     (distinct atom singletons)
is_value_disjoint(a, int)             = false    (a type variable can hold an int)
is_value_disjoint(binary, reference)   = true     (a reference is its own kind)
is_value_disjoint(pid, int)            = true     (a pid is never a number)
is_value_disjoint(c_pointer, int)      = false    (a C pointer travels as an integer)
```

## Which predicate, where

The choice of predicate follows the question, not the call site:

```text
== / != fold, pattern-literal match, guard, runtime type test
    ->  is_value_disjoint / runtime_type_predicate   (value; the slot is never read)
@spec narrowing to a clause domain, extern contracts, dispatch planning
    ->  intersect / is_subtype                       (typing; the slot is compared)
```

There is one runtime-equality relation, `is_value_disjoint`, and every value site
consults it; a literal/guard comparison and a pattern-arm prune lower to that same
brand-blind question. The brand slot is a TYPING fact only: a runtime test is
built by `Types::runtime_type_predicate`, which never reads the slot, so no
runtime test can separate a `utf8` from the binary it wraps. A brand is checked
where types are checked — spec positions, dispatch, boundaries — and nowhere
else. `Types::runtime_reading` is the type with every brand erased, at any
depth: the values a runtime test lets through. A spec position admits a value
the test cannot tell from a brand only when it lies inside the declared domain.

## Struct field types

A struct schema has two separate source facts, and the type model joins them:

```text
defstruct [:first, :last, :step]              # field order
@type t :: %Range{first: integer, ...}        # field types
```

A field may also declare a default, as a keyword entry in the list or in the
bare keyword form: `defstruct [:name, rank: 1]`, `defstruct path: nil, modes:
[:raw]`. A default is a literal term (`LiteralTerm`): a number, atom, string,
boolean or nil, or a list, tuple or map of literal terms. It names nothing, so
it reads the same in every module. `StructDef::defaults` holds them by field
name. A struct literal lowers each field it omits from that field's default,
and from nil when the field has none; the default is lowered where the literal
stands, as the expression that writes it.

A field list that is not written that way computes: a default that calls or
names something, or a list built by an expression. `ScopePublisher::struct_def`
evaluates it once, while the module is being defined
(`src/compiler2/definition_time.rs`). The whole field list becomes the body of
a private macro of the module that hands it to `Kernel.Utils.defstruct_fields/1`
(`lib/kernel/utils.fz`), which pairs each field with `Macro.escape/1` of its
default, as Elixir's `Kernel.Utils.defstruct` does. Running that macro gives
back a written field list, which is read as any other. A default therefore
sees the module's aliases and imports and every module already defined, runs
its side effects once, during the compile, and is the same value in every
literal. A default that is a function a module defines by name comes back as
the capture `&Mod.fun/arity` with the module itself in place of its spelling,
which `LiteralTerm::Function` holds, so a capture is evaluated even when it is
written out. A default that cannot be escaped, such as a reference or an
anonymous function, raises `ArgumentError` naming the field, and a default that raises stops the
compile with that raise. A function of the module being defined is not
available to a default: the diagnostic is `resolve/unknown-function` at the
`defstruct`. A field list written as literals evaluates nothing.

In an expression, which is where a `quote` body stands, `defstruct` is a call
by name with the field list as its argument, so a macro declares the struct of
the module it is called in. A list the macro computes is spliced in whole, as
`defstruct unquote(fields)`, and a list an expression builds, as
`defstruct [tag: :shape] ++ unquote(fields)`, is evaluated as a computed field
list is.

A `MapSig` has named `fields` and one `domains` entry per kind of key
(`MapDomain::ALL`: atom, binary, bitstring that is no binary, int, float, pid,
reference, c_pointer, fun, tuple, map, list, resource). A key a field names holds that
field's type and is required unless the field is `optional`. Any other key
holds the domain of its kind, when present; a domain is never required, so the
empty map belongs to every domain. A domain of `any` constrains nothing, so the
open map (`Types::map_top`) is the signature whose every domain is `any`. No
flag marks a map type open or closed: the domains say it.

A written map type that writes at least one kind of key
(`%{binary => integer}`, `%{atom => t}`) holds only keys of the kinds it
writes. `Types::map_of_entries` sets every domain it does not write to `none`,
so a key of another kind is never present: on a `%{binary => integer}`,
`m[:zzz]` is `nil`, a binary key reads `integer | nil`, and a map literal that
carries an atom key violates a spec of that type. A written type that names only
fields (`%{a: integer}`) or nothing (`%{}`) writes no kind, so every domain
stays `any` and it holds other keys too; so does `map_top` and a pattern (a
`%S{}` pattern included), so `%{a: x}` still matches a map that holds more. A
map literal holds the keys it writes and no other (`Types::map_literal_of_entries`,
below). A struct the program builds
holds exactly its declared fields and `__struct__`: every domain is `none`
(`Types::closed_struct_map`; which structs close is in the struct paragraph
below). Entries are read in order, as a literal writes them:
a required entry writes its key and replaces what the key held, and an optional
entry may or may not write it, so the key then holds either value and is still
required if it was. So `%{a: n, a: 1}` holds `a` as `1`, and a map built from
pairs that may be `{:k, 1}` or `{:k, "x"}` holds `:k` as an integer or a binary. The printer names the kinds a type that writes
a kind holds and leaves out the rest. Elixir's checker closes literals, leaves
patterns open and does not read specs; fz closes what writes a key kind and
a struct the program builds, and leaves the rest open.

`@type` writes these as Elixir's type language does: a literal key is a
field, `optional(k) => v` and `required(k) => v` choose whether it may be
absent, and any other key is a type read as optional pairs — the atoms it names
are optional fields and each other kind it covers is a domain
(`Types::map_key_kinds`, `Types::map_of_entries`). A key that is no kind of
key, a type variable, is a resolution error.

Over fields and domains the lattice follows the map rules of the Elixir type
checker (`Module.Types.Descr`): intersection takes the effective type per key
(the other side's domain is the default for a key one side leaves unnamed), and
a clause with a negative is empty only when the negative's domains each contain
the clause's domain and the per-key field differences leave nothing — a negative
that limits a kind of key the clause leaves free cannot cover it, because a key
of that kind outside any finite set always exists. Two domains over one kind of
key with disjoint value types therefore still meet in the maps holding no such
key; a required field against a domain of its kind with a disjoint value type is
empty. A struct type is the record whose `__struct__` field is the
literal atom `Elixir.<Name>` beside the declared fields, so
`%Range{first: integer}` is `%{__struct__: Range, first: integer}`
(`Types::struct_map`). Where the program builds the struct it is closed
over its declared fields (`Types::closed_struct_map`, the same record with
every domain `none`; both share `struct_map_over`):

- a literal `%Range{..}` (`World::struct_literal_ty`);
- an update of a built struct: `refine_map_field` keeps the domains, so
  `%{r | first: 2}` is still closed, and a put of a key `Range` does not
  declare gives a closed map holding that key, which is no `%Range{}`;
- an exception the runtime builds from its `defexception`
  (`World::declared_exception`; a handler clause that binds it waits for
  the definition, see [exceptions](exceptions.md)), and a raised value's
  exception shape when
  the value holds no other key (`World::proven_exception_ty`).

Every other `%Range{}` stays open, holding other keys too:

- a pattern (`World::struct_pattern_ty`): at run time it tests `__struct__`,
  and each field it writes is a map-key question of its own
  ([pattern matching](pattern-matching.md)), so a map built by hand that names `Range`, and a
  `%Range{}` that lost a field or grew a key, still match it (fixture
  `02514`); a closed pattern would compile such a clause away;
- a written type (`@spec`, `@type`, `@callback`, a typed parameter;
  `World::struct_record_ty`): a value is proven to be of it by a `%Range{}`
  pattern, which proves only the open struct, and a written type promises no
  more than is proven (a spec is never tighter than what is computed,
  fz-i89). So it requires only the fields it writes: a `%Range{}` return that
  lost a field may lack it, and a key question about it is asked at run time.
  A closed written type makes a call that passes a map naming
  `Range` that grew a key a `spec/violation`, and a `%Range{}` return that
  grew a key answer `Map.has_key?/2` wrongly; Elixir runs both (fixture
  `02515`);
- a protocol impl's target (`World::module_impl_target_ty`): dispatch reads
  only `__struct__`;
- a map literal that writes `__struct__: Range`: it is a map naming `Range`.

A built struct meeting an open `%Range{}` pattern keeps its closed domains,
so a question about a key `Range` does not declare is decided on a value known
to be built and stays open on a value known only by a pattern or a written
type. Nothing else marks a struct:

- `%Pt{} <: map_top`, and `map_top` is every map.
- Two structs are disjoint because their `__struct__` atoms are.
- `Types::sole_struct` and `Types::struct_modules` read the module back from
  that field.
- Key widening (`widen_literals`, the convergence collapse of map values)
  leaves the `__struct__` field alone, since widening its atom would change
  which struct the type names.

`Types::value_at(map, key)` is the one answer to "what does this map type hold
at this key". The key is a `KeyAt`: `Exact(MapKey)` for an atom (`nil`, `true` and `false` among them) or
integer the source wrote, named by `GroundValue::as_map_key`, `OfType(ty)` for a key known only by its type (a binary, a float,
a pinned variable's type). It answers the value's type WHEN PRESENT and never
adds `nil`: an exact key reads the field that names it, else the domain of its
kind; a type key joins the named fields it can equal with the domains of the
kinds it reaches. A union joins over its members, a map that leaves the key
unconstrained holds `any` (maps are open), a resource answers its payload for
the atom `value`, and a type no member of which can hold the key holds `none`
there. A key whose type names no kind of key (`any`, a type variable) may be any
value, so it reads every slot. A subtracted map narrows an exact key through
the split above, and a key that must be absent holds `none`.
`Types::can_miss(map, key)` says whether some map of the type may lack the key
after subtraction, or a resource is asked for a key other than its payload; an
`OfType` key can always miss. A value that is no map and no resource answers no
read (the runtime refuses it), so it has nothing to miss. A map pattern reads its key as `Exact` when the source wrote an atom or an
integer, and as `OfType` when it wrote a binary (`binary`), a float (`float`)
or a pinned variable (the type the dispatch's input or its enclosing scope holds
the pin at: `calculate_dispatch_reachability` and `project_subject` take that
scope's pin types, by pin, beside the inputs). A pin whose type is unknown, a
boolean or `nil` key, and a key an earlier subject of the same pattern already
read, bind `any`. The reader composes `nil`: a pattern and a function head take
`value_at`; `m[k]` and `m.k` take `value_at` plus `nil` when `can_miss`
(`map_read_ty`, the semantic step both share); a map update is certain to find
its keys when none of them `can_miss`. `Types::map_slot_ty` answers a different
question, the slot a contract names: a named key reads the same entry as
`value_at`, a kind of key holds the line's type for it, and neither adds `nil`.

A map update's literal key is written by `Types::refine_map_field(map, key,
value)`: every map of the result holds `key => value`. A clause with no
positive signature is every map, and the write makes it every map that holds
`key`. An exclusion that limits `key`, by naming it or through the domain of
its kind, described the value `key` held before, so it goes; an exclusion that
leaves `key` unconstrained still holds of the result. Writing `k => :new` into
"any map but those whose atom keys all hold `:new`" admits `%{k: :new}`, and
writing `k` into "any map but those holding `tag: :bad`" still excludes
`tag: :bad`.

`Types::map_entries(map)` answers the enumerating question, "what can this map
hold": one `(key type, value type)` per slot. Each field a map names is a slot
(an atom key's type is that atom, an integer key's is `int`; an optional field
typed `none` must be absent and is no slot), and each kind of key the type
writes, that is each domain not `none`, is a slot of that kind's type. A map
that writes every kind (`%{optional(any) => integer}`) holds one slot for all
of them: any key, with the union of the kinds' value types. A map that writes
no kind of key leaves every domain `any`, so it is the same rule's answer,
`(any, any)`, beside its named keys; so is a clause with no positive signature.
A clause reads through the meet of its positives, and a named slot holds what
survives the clause's negatives. A union lists the slots of each member, so the pairing of a key
with its own value survives it. A type with no map in it holds no slot.
`Types::read_map(map, reading)` lists one
`MapReading` of those slots: `Keys` is a list of the union of the key types,
`Values` a list of the union of the value types, `Entries` a list of the union
of the `{key, value}` pairs. For `%{required(:a) => integer, binary => float}`
the entries are `[{:a, int} | {binary, float}]`, not `[{:a | binary, int |
float}]`. Neither adds anything for absence, and a map that holds no entry reads
as the empty list. A type with no map in it reads as `none`: the read raises, so
it produces no list at all.

A plain map is a map that names no module: `Types::plain_map` is
`map_top \ %{__struct__: atom}`, stored as an optional `__struct__` field that
holds every value but an atom. `Types::map_literal_of_entries` intersects it
into the type of any literal that writes no `__struct__` key, so a literal map
is known not to be a struct. The exclusion shows in the type only of a literal
with a key that is some unknown atom; any other holds no `__struct__` to begin
with. A literal that writes the key is typed by the record alone.

A map literal's type holds the keys the literal writes and no other. An atom or
integer literal key is a required field. Any other key whose type is known (a
binary, a float, a tuple, a variable of known type; `unnamed_key_entries`)
writes its value's type into the domain of each kind its type reaches, and the
values of every such key of one kind join. The kinds no key writes are `none`.
So `%{}` is the empty map alone, `%{"a" => 1, "b" => 2.0}` is
`%{binary => int | float}`, `%{:a => 1, "b" => 2}` is `%{:a: int, binary => int}`,
and `value_at` of either at a binary key answers the joined value type.
`Map.fetch!(%{a: 1}, :b)` is typed as never returning, and `Map.to_list(%{a: 1})`
as `[{:a, int}]` (`map_literal_type_test.rs`). A pattern stays open: `%{a: x}`
and `%{}` match a map or struct that holds more. One
function types a literal with a constant key and a literal built from
variables. A key that is no kind of key leaves the literal bare `map`. A
domain says every key of that kind the map holds is of that type, so
`Map.put`, `Map.merge`, `Map.update` and the like, which settle to the bare
`map`, drop it, and a map update `%{m | k => v}` joins `v` into the kind of `k`.

Runtime test envelopes derive the observable question by clearing positive
field constraints other than `__struct__`; positional tuple storage is derived
later from the settled schema, never unioned into the semantic type. Unknown or
ambiguous field projection stays `any`.

The two runtime envelopes preserve different evidence through the same
polarity-aware structural walk. `runtime_envelope` prepares semantic projection:
it retains record fields and recursively widens unresolved field types,
while preserving callable typing. When the type has no free variables, semantic
projection returns its existing handle, including for recursive types.
`runtime_type_test_envelope` prepares an
observable predicate: it keeps a struct's module and a callable's construction
identity, erasing positive struct fields and callable arrows. A shaped negative
struct remains conservative on that predicate surface because a schema-only
test cannot reject just the excluded field values.

## Proof gates

```text
cargo test --lib compiler2::types   # the interned implementation
cargo test --lib dispatch_matrix    # shared generic dispatch/type-region model
cargo test --lib brand_lattice_law  # the refinement direction, by construction
cargo test value_disjoint_soundness_table
cargo test value_disjoint_nested_in_tuple_is_false
```

The fixture corpus pins that `==`, `case`-match, and guard agree across the execution
paths on branded values (`bsx_nested_eq`, `bsx_nested_match`, `bsx_guard_eq`), and
that the typing side is brand-AWARE in both directions: `brand_refines_its_inner`
passes a branded value to an inner-typed `@spec`, and `brand_rejects_a_bare_inner`
is a `spec/violation` for the bare inner at a brand-typed one.

## Recursive types

`crates/fz-types/src/kernel/recursive.rs`. A recursive type is an ordinary `Ty` whose descriptor
names a member of its own cluster: `μt. :nil | {int, t, t}` is the type whose
descriptor is `:nil | {int, T, T}` with `T` its own id. Walkers that read one
descriptor read it unchanged; a walker that follows children to the bottom
has to stop where it started.

- **Meaning.** A value is finite, so a recursive type denotes the least
  solution of its equations. `X = {int, X}` commits as `none`.
- **Writing one.** `Types::recursive(count, write)` hands `write` one binder
  variable per equation (`recursive::BINDER_TAG`, below the address tag and
  above every closure-surface variable) and solves the bodies it returns.
- **One meaning, one id.** The commit inlines a binder that stands alone in a
  union (`X = X | A` is `X = A`), drops what is empty, absorbs covered
  clauses, and merges nodes that unfold alike by partition refinement. Each
  strongly connected group that remains is a cluster, keyed by its bodies with
  members renamed to canonical binders in an order computed from the bodies.
  Putting the members in normal form can change what they say. Members that
  then say the same become one (`merge_members`): one of them is kept, the
  members that named the others name it instead, and only those are put in
  normal form again, until no two say the same. What is left is read as
  equations (`solve_normal_forms`): a member off the cycle is an ordinary type,
  and a system already solved gives the types it gave before
  (`Recursion::by_key` holds a system under its normal forms and under the
  spelling it arrived in). When the key is new, refinement compares its
  equations with the published recursive descriptors they reach. If every
  equation shares a class with a finished type, the key names those types.
  The ids of members that merged, or of a system that
  turns out to be another one, are never indexed.
  Members are indexed like any other descriptor, so one written-out unfolding
  (`:nil | {int, T, T}`) interns to `T`.
- **Commit window.** `add_cluster` hands every member an id, puts each
  member's descriptor in normal form, solves what those normal forms say if
  they differ from the key, then indexes the members. Until they are
  indexed the interner cannot see a member behind a second id, so while the
  members normalise (`Recursion::committing`) a rewrite that would intern a
  type naming one of them is not applied: tuple fusion keeps the clauses it
  was given (`normalize_tuple_axis`), a list clause keeps its spelling
  (`normalize_list_clauses` via `denotation_names_committing`), and a
  terminator that is or names a member is not split
  (`terminator_names_committing`). Before indexing, `add_cluster` asserts that
  no member reaches itself through a type that is not a member
  (`assert_cycles_stay_in_cluster`), because walkers stop at members and a
  cycle through any other type is never guarded.
- **Questions.** `Descr::is_empty`, `is_subtype` and `is_disjoint` keep one
  table of questions (`Recursion::questions`) once any recursive type exists
  and only for descriptors whose children reach one (`TyAttrs::recursive`).
  A structural key looks up a root-local slot. Intersections can reach the
  same tuple constraints in a different order before interning. For lookup,
  `proof_operand` orders the positive and negative factors separately, then
  orders the tuple alternatives. Tuple positions and equality links stay intact.
  This order uses handles local to the proof table because unfinished equations
  can refer back to one another. The proof walks the original descriptor.
  An ordered operand is borrowed. A reordered copy becomes the stored key
  on a miss. Closing uses the slot directly. Returning to an open question assumes it holds.
  A frame records which open questions its answer used, including assumptions
  inherited from a cached answer. For example, if B used A, a second request
  for B can reuse either verdict while A is open. If A closes false, B must
  be decided again. If A closes true using C, B now depends on C.
  Each conditional slot waits on its deepest assumption, which closes first.
  Discharging the last assumption makes the answer decided for the rest of
  the root. Closing the root clears every slot and keeps each decided answer
  for as long as it stays true (`TyCtx::answer_lifetime`). An answer about
  finished descriptors (no cluster is being committed and no child is a node
  of an equation still being solved) goes to `Questions::lasting`, which
  lasts as long as the types do. An answer that names a node of the equations
  being settled goes to `Questions::settling` until the settle ends: settling
  rewrites a node only into the same set, so the answer holds until then.
  `Interner::truncate`, the one place ids are taken back, forgets those answers
  before an id can name another type. An answer during a commit is kept in the
  same table until the commit ends, since normal form rewrites a member only
  into the same set and members that merge are one set; a meet built during a
  commit is a spelling, which can still change, and is not kept. An answer that
  rested on
  an assumption when its root closed is never kept. A question that misses
  its root-local slot is answered from those tables before it is opened. Each
  descriptor they mention is held once (`Questions::operands`). The emptiness
  walk of a list clause meets the cell types of its positive cells, and meets
  their first cells with their cells (the meet of the union of the two sets,
  `Evidence::meet_with`). A clause with an exact tail is decided by its
  pieces (`split::list_clause_pieces`), which meet the first cells of its
  positive cells and what follows them; for a summary cell that is a
  function of its cells and terminator (`emptiness::Factor::SummaryTails`).
  A meet is a function of its sorted set of factors, so `emptiness::Meets`
  builds each once (`Met::of`) and keeps it for the same lifetime an answer
  about those types gets (`TyCtx::types_lifetime`), and `Interner::truncate`
  forgets the meets over the ids it takes back. A type met again leaves the
  set, and its meet, as they were. Kernel tests
  compare root verdicts with a walk that keeps nothing and recheck decided
  hits in isolation (`settle_questions_test.rs` for a settle's answers).
- **Constructions.** A set operation on a recursive operand, and the interning
  of a descriptor that reaches one, run through `Types::recursive_operation`:
  each construction reserves a binder name. A re-entry gets the interned
  variable for that name. A result mentioning an operation binder supplies
  a body for the equations the kernel solves. A construction that finishes
  without either use spends no arena slot on its binder. A result that still names a
  construction in flight is not remembered past it. Until the construction it
  names settles, `Recursion::constructions` keeps its body and its binder
  answers the same construction asked again, so each is computed once. A key
  over a node still being solved, or begun while a cluster commits, does not
  answer again: its types are not final.
- **Mappers.** A reading of a type as a type (`widen_literals`,
  `runtime_reading`, `structural_surface`, `value_lane_repr`,
  `erase_closure_identity`, `fold_self_nested_closures`, `instantiate`,
  `runtime_envelope`, and addressing in `addressed.rs`) runs on a type that
  reaches recursion through `Types::map_type`, keyed by `recursive::Mapper`:
  the same in-flight protocol as constructions, so the image of a recursive
  type is a recursive type. `Types::memoized` is the memo these readings share,
  and it does not remember an unfinished image. Nested-closure folding returns
  a type unchanged before opening any equations when its settled attributes
  show that no closure literal occurs.
- **Paths.** A walker whose answer depends on the path it is at
  (`convergence_class`, `convergence_class_at`, `convergence_collapse_ty`)
  stops at a member (`Types::is_recursive_member`): the member stands whole
  where the path entered it, being its own fixpoint already.
- **Runtime tests.** `runtime_type_predicate` reads a member in full where it
  is first reached; met again below itself (a back edge), it is read by its
  shapes alone (`Reading::Shapes`: tuple arities, list shapes, callable
  arities), the coarse form every consumer already takes as admitting
  whatever lies below. A type projection in `executable_facts` descends only
  through tuple-of-one-arity types, and a cycle made only of those has no
  finite value, so it never meets its own projection.
- **Display and canon.** A member is written `μt. body` where it is first
  reached and `t` where its body reaches it again, in `format` and in the
  canonical form (`crates/fz-types/src/kernel/canon.rs`) alike.
- **Residual.** Tuple fusion and list arithmetic treat a member as an opaque
  coordinate, so a spelling only those steps would recognise can get a second
  id for one meaning. The commit window avoids the second id by not applying
  the rewrite, so a member's descriptor can stay less fused than the same
  type spelled outside a commit.
  The list-terminator fold (`fold_tail`) is the closure over every tail a
  terminator leads to, visited once each, so a tail that comes back to itself
  folds in one step and mints no unfolding of it.
- **List tails.** A list's terminator holds what ends it and never a list: the
  elements of the lists a tail leads to join the clause's elements, and only
  the non-list ends stay terminators. That is the one normal form of a list
  tail, and `fold_tail` is the one function that computes it. `Types::cons`,
  `possibly_empty_cons` and the list normal form call it on an ordinary tail;
  the solver calls it on each positive list cell of the equation graph before
  the graph is searched for cycles (`unfold_folded`), reading a binder in a
  tail as its right-hand side (`fold_tail_read_by`). This reads the unfolded
  descriptor directly and interns its projections. A terminator that is the
  clause's own binder therefore leaves no cycle: `[] | cons(int, X)` is
  `[int]`, `binary | [int | X]` is `binary | [int | binary | []]`, and
  `μt. int | binary | [t | t]` is `μt. int | binary | [t | int | binary | []]`.
  A tail with several list clauses folds them into one, as `cons` does for a
  tail that is not recursive, so `μt. binary | [int] | [t | t]` allows an int
  before a non-int element, as `cons(x, [int] | binary)` does. A cycle through
  the elements (`μt. int | [t]`) is not a terminator and stays a recursive
  type distinct from `[int]`. A cell folds whatever its clause subtracts:
  with `X = [] | [:a | Y]` and `Y = [] | ([:b | X] - [:b])`, `Y` holds
  `[:b, :a]` and its elements are `:a | :b` (the kernel test
  `a_subtracted_cell_over_a_member_holds_the_members_cells`).

### Callable signatures in input rows

An activation can discard a covered input row only if the surviving row also
retains the contracts available at each position. Two instances of one closure
may have the same captures and different argument or return types. Swapping
them in a tuple leaves the set of reachable signatures unchanged, but changes
what the body can assume about each field.

`Types::row_column_dominates` checks value containment, free variables, and
literal signatures. For inputs that contain a callable signature it also asks
the same type kernel for containment with each complete arrow signature read
as a distinct predicate. This preserves the location of contracts under the
existing tuple, list, map, resource and recursive type operations. The row
store uses mutual coverage to compare its alternatives.
