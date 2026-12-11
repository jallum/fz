# The Addressed Arrow

Every function surface in compiler2 — activation keys, callable surfaces, and
source contracts — speaks one type language: an interned, structurally-addressed
arrow, `(a0, {a1_0, a1_1}, a2) -> r0`. A type variable's canonical identity is
its **structural address** in a signature, not a counter value. Because vars are
addressed the moment a surface is built, the hash-consing interner folds each
alpha-equivalence class to a single integer by construction — so interned
identity *is* the canonical form, and there is no separate normalization pass.

The pieces, and what each owns:

- `crates/fz-types/src/kernel/addressed.rs` — the address vocabulary (`AddrStep`), the var-id
  partition (`ADDRESS_TAG`), and the addressing builders (`address_arrow`,
  `address_inputs`, `own_surface`). This is the construction machinery.
- `identity.rs` — `ActivationKey { root, function, arrow: Ty, seat }`. Dispatch
  identity is the arrow's param side; `seat` is the key's place in a call cycle
  another activation entered, and its `entry` names that activation.
- `semantic.rs` — `CallableSurface { inputs }`, addressed at birth.
- `resolve.rs` — `resolve_spec` resolves an `@spec` and addresses it at the
  binder, emitting params/result/bounds all in the address frame.
- `contract.rs` — `ContractArrow { arrow, bounds }`: one interned arrow plus an
  address-keyed bounds sidecar.
- `crates/fz-types/src/kernel/arrow_match.rs` — `match_arrow`, the trichotomy calculator that decides
  contract application. This is the authority for every *compatibility* question.

## A variable is a structural address

Resolving a signature assigns every variable a canonical id that is its address
in the arrow:

- parameter `i` → `a{i}`; the result slot → `r0`
- component `j` of the slot at address `P` → `P_j` (param 1, field 0 → `a1_0`);
  nesting extends the path
- tuple alternative `k` adds `_u{k}` before its field. When independent variables
  first occur at the same structural address, the binder assigns them successive
  variable slots. For example, in `list(X) minus list(Y)` the two list elements
  keep distinct names. A repeated name uses its original address without taking
  another slot.
- capture `j` of a closure literal at address `P` → `P_c{j}`
- a *name's* canonical id is the address of its **first occurrence** (pre-order:
  params left-to-right, then result); repeats reuse it

```text
foo(a, {b, c}, d)    -->  (a0, {a1_0, a1_1}, a2) -> r0    %{a:a0, b:a1_0, c:a1_1, d:a2}
flibble(t, t) :: t   -->  (a0, a0) -> a0                  %{t:a0}
g(t, {t, u})         -->  (a0, {a0, a1_1}) -> r0          %{t:a0, u:a1_1}
```

The address is the structural *path*, not a sequence position. In `foo`, `d` is
`a2` — "parameter 2," full stop — regardless of how many fields the second
parameter's tuple holds. Adding a field to that tuple never renumbers `d`. A
dense counter cannot express the relationship between the slot `a1` (the whole
second parameter) and its contents `a1_0`/`a1_1`; an address can. Two distinct
positions therefore have distinct addresses by construction. The only way two
slots share an id is a shared *name* — which is deliberate.

`AddrStep` is one step of a path: `Param(i)`, `Result`, `Capture(i)`,
`Field(j)`, `Variant(k)`, `Elem`, `Payload`, `MapField(j)`, or `VarSlot(k)`. A
full address is a `&[AddrStep]` rooted at a `Param` or `Result`.
`address_remap` walks a `Ty`, replacing each variable with the address of its
first occurrence; `address_remap_children` recurses into tuples, lists,
resources, maps, function surfaces, and closure-literal captures.

Address correlation is lexical. The enclosing value has one map, and every
`ArrowSig` pushes a fresh frame recording its args/result and captures. A raw
source generic on a callable surface still consults the enclosing value map, so
a deliberate source-level arg/result correlation keeps its meaning. On a
repeat walk, an established address at the current callable occurrence
restores the enclosing correlation when that address has no other owner.
For example, readdressing the inputs `[(a0_p0 -> int), a0_p0]` preserves
the shared variable. An established address from a different path stays local.
When fresh allocation would reuse an interned address, the walk checks the
original input for addresses held by callable surfaces. This keeps an earlier
signature from assigning its own variable to a slot a later signature retains.
The retained set is collected on first use. A literal capture first consults
the live args/result maps, from inner to outer, so a
generic shared by one callable's arg, result, and capture stays shared. Any
other capture is re-owned at its exact `Capture(i)` path and recorded in that
literal's capture map; repeats within that literal reuse it. The frame is popped at
the end of the signature. Consequently an embedded prior value cannot alias an
independent nested callable merely because both arrived carrying `a0`, and a
sibling cannot inherit the prior sibling's correlation map. Re-addressing
produces the same paths and is idempotent.

## Addressing makes the interner the canonical form

Interning is hash-consing: same structure — variable ids and all — yields the
same integer. That, alone, is **alpha-blind**. `(a5, a5) -> a5` and
`(a9, a9) -> a9` are alpha-equivalent, but their leaf vars differ, so they
intern to two integers; the interner cannot fold them.

Addressing closes the gap at the binder. Every member of an alpha-equivalence
class is built with the *same* ids (`a0`, `a1`, `r0`), so the members are
byte-identical and the interner folds them into one integer — and that integer
is the canonical form.

```text
addressing  canonicalizes variable identity  (assigned once, at the binder)
interning   canonicalizes structure          (hash-consing)
together →  one integer per alpha-equivalence class, by construction
```

Addresses are interned through `Types::address_id`, so `param_alpha(0)` always
yields the same `a0` for a given `Types` instance: structurally identical
signatures build byte-identical arrows.

## Var ids are partitioned by kind

`TypeVarId` carries its kind in tagged ranges. Bit 31 marks a structural
address minted by `address_id`. Other reserved ranges hold recursive binders
and provisional literal results. Closure parameter variables (`fn_id*64+pos`),
resolver variables, and typedef parameters use the untagged range.
`render_var` prints an address by its path (`a0`, `r0`), and a free variable as
`αN`. The calculator reads variables by identity, so alpha-equivalent
addressed arrows still intern together and `(a, b)` still differs from `(a, a)`.

## Two binders address; everything downstream reads

"Canonical at the binder" has two binders.

**The resolver binder** (`resolve.rs::resolve_spec`). The resolver allocates
first-occurrence ids as raw material, then addresses the whole spec scope in one
pass: `address_arrow_with_env(&params, result)` returns the canonical arrow plus
an `original-id -> address-id` map. Names and bounds re-key through that map —
the `when`-clause bounds become an address-keyed `HashMap<TypeVarId, Ty>` — so
nothing escapes un-addressed. Source contracts (`ContractArrow`) are therefore
*born* canonical: two alpha-equivalent specs intern byte-identical.

**The compiler2 key-mint** (`identity.rs::ActivationKey::from_inputs`).
Activation inputs are produced by *inference* with arbitrary unification ids, not
by the resolver. `from_inputs` addresses the whole input vector with
`address_inputs`: the inputs map into the param-address space `(a0, a1, …)` in
one shared pass — distinct positions stay distinct, repeats share — and the
arrow is canonical the instant it is built. `CallableSurface::new` and the
contribution/callsite normalizers (`normalize_contributions`,
`define_callsite_summary`) call the *same* `address_inputs`, so every
compiler2-side surface lands in one canonical frame. The answer depends on the
vector alone and `Types` keeps it per vector, so a vector those callers have
addressed before costs a table read. A vector not seen before is read first:
the walk asks whether any variable would move and builds nothing, taking a
recursive type met again below itself as unchanged. If none would, the vector
is addressed and is returned as it is. Only a vector with a variable to move is
rebuilt. That matters for a recursive type that holds a variable: rebuilding
it solves the recursion again, even when the result is the type it started
from.

The activation key's result side is the addressed result var `r0`
(`types.result_alpha()`) — an unknown to resolve, never a `none()` fallback: a
key is minted from inputs only, dispatch is on inputs, and nothing keys on the
result. The activation's real pending return lives in the `ReturnType` fact
(an `Option`, where "unknown" is distinct from the type `none`). `from_inputs` is the
single mint shared by `World::canonical_activation_key` and every other
key-construction site; `realpha_inputs` carries a key minted elsewhere (a flow
edge, a cloned summary) back onto the canonical addresses, and is idempotent on
an already-addressed arrow.

## The dispatch key is a derived collapse, not the evidence

`canonical_activation_key` mints the precise evidence arrow with `from_inputs`,
then derives the dispatch key with `Types::activation_key_arrow`: ONE per-slot
function on both paths. A recursive body takes the whole structural collapse; a
non-recursive body has no ascent to settle, so its structure is left exactly as
the evidence stated it and only identity is erased -- a literal atom where no
use can tell it from another (`Types::widen_literals`), and a closure brand
where no clause of this body tests the slot (the LOCAL mask) and the body does
not return it (the returned axis). A slot that is
already its own key skips the function (`probe_keys_as_itself`, which includes
`widen_literals(a) == a`). The collapse reads `demand`, which is
`InputDemand::forwarded_dispatch` — this body's own entry dispatch joined with
what every callee it forwards a slot to asks of that slot (fz-kdt.183) — and
`returned` is `InputDemand::returned`, the positions this activation's
published return is built from and the recursion does not supply (fz-kdt.199).
`demand` is a
vector of `DispatchDemand`, not a boolean keep/drop bit: UNDEMANDED subtrees
collapse to their `convergence_class` (`list(τ)`, `[]`, and `[] | [τ]` all key
as one addressed list class), while demanded structure can keep only the part
dispatch observes (for example a tuple tag) and collapse the payload. A
demanded list keeps its ELEMENT at every depth, because the element decides
which callee activation the forward reaches; only freight collapses. A RETURNED
position keeps its addressed convergence class on the second axis — list
families normalise to `list(elem)` with the element kept, and a pure callable
keeps its brand with its literals widened (`ClassReach::Returned`) —
because an activation publishes one return and a returned position the key
erased is a position on which two callers' answers blend. `{:done, acc}` is the
shape: the tag is the question, the payload is the answer, and each axis keeps
its own half. A `Whole` slot has no collapse at all, and forwarding can hand a
`Whole` up; that slot sits outside fz-y6w's termination argument. The returned
axis keeps verbatim only a pure callable, whose self-nesting is folded before
the key is derived. A `Class` slot --
read, but by nothing that tells one literal from another -- keeps its structure
and widens its literals, and a position the returned axis keeps keeps its
literals too: the literal is the answer.
`ListShape(elem_demand)` is
still a recursive convergence key: it preserves the demanded element information
from the whole list-family descriptor, then converges empty/non-empty shape to
the all-list class, so a tail-recursive list walk does not fork one activation
for the initial cons case, another for the possibly-empty tail, or another for
an already-joined equivalent list family. A recursive ascent therefore settles
without erasing the discriminator that chose the clause.

Key != evidence is intentional. The precise arrow stays in the
`ActivationInputs` fact; the collapsed arrow is the `HashMap` dispatch key.
Evidence is never collapsed: what bounds an evidence row that repeats itself is
the clash fold (`World::fold_clashes_against_standing_row`), which turns the
repetition into a recursive type. The key collapse is a bounded-specialization
control, and it is one whole-arrow operation on the interned arrow — not a
per-input pre-pass.

A literal closure or function reference owns its provisional result variable.
Construction tags it with the source target. Addressing records that target
on the result's structural address, so readdressing can recognize the same
placeholder when an established closure and a fresh copy meet. When the key
erases a closure's identity, it leaves the structural result address and
removes the owner. A substituted result uses ordinary addressing. Its
capture-dependent type comes from analysis of the called activation.

After brand erasure, a slot whose closure literal names a function is read at
that function's own parameter variables (`closure_var_id`), captures included: a
known closure is keyed by its literal. The surface the closure was viewed
through -- the contract instantiation `intersect_pos` folds into the literal's
signature and the parameter types a wrapper ABI key is built from -- stays in the
activation's evidence arrow. Two arrows that differ only in that surface are
mutually subtype but intern as two ids; keyed by literal they are one activation
with one executable. The reset runs last because an erased closure carries
per-lambda variables, and resetting before erasure would key two erased lambdas
apart.

## Matching is subsumption — the trichotomy calculator

Every address in a signature is its own interned `Ty`; the arrow sits on top.
Because each slot is a real interned type, matching a contract against a
less-structured activation is a plain type question, answered by
`Types::match_arrow` (`crates/fz-types/src/kernel/arrow_match.rs`). It returns `ArrowMatch`:

- `Known { params, result }` — every bound variable is grounded; the
  instantiated result is a runtime fact.
- `Underconstrained { params, result }` — the arguments fit but some variable
  stayed free; the instantiation is partial.
- `Invalid` — a structural mismatch (arity, missing map key, tuple width,
  incompatible arrow) or a bound violation rules the signature out.

```text
foo(x, y, z)  vs  foo(a, {b, c}, d):
  addresses align slot 1 ↔ slot 1 (no positional zip)
  question: does y subsume the interned {a1_0, a1_1}?
  yes — y binds the tuple, a1_0/a1_1 stay free → Underconstrained
```

`match_arrow` checks arity and then `instantiate_match` walks `(params, args)`
**once**, collecting a two-sided solution (`MatchBounds { lower, upper }`) one
position at a time and merging it in — lowers by union, uppers by meet. A
position's WITNESS is its ARGUMENT: what the call actually supplied there, never
the pattern restated. An uninhabited argument is a row no call can supply and is
`Invalid`; ground disjointness is the structural gate's job, at the end of the
walk. Five behaviors live here that the boolean subsumption surface
(`key_subsumes_with`) cannot express, and are the reason contract matching is
this calculator rather than that one:

1. the `Known`/`Underconstrained`/`Invalid` trichotomy, not a bool;
2. union-on-rebind (`merge_subst_union`) — a variable binding several witnesses
   across positions takes their union, not the first;
3. structural-mismatch → `Invalid` for arrow arity;
4. the same for map-key presence and tuple arity;
5. the POLARITY of a variable's occurrences (below);
6. whether the JOIN behind a variable's lower bound is FINISHED (below).

## Polarity: lowers instantiate, the meet of uppers is the check

Passing `W` where pattern `P` is declared asserts `W ⊆ σ(P)`. Covariant slots
(list element, tuple field, map field, resource payload, arrow RESULT) preserve
that direction and give a variable a LOWER bound; an arrow's PARAMETERS reverse
it — `(w) -> r ⊆ (σp) -> σr` needs `σp ⊆ w` — and give an UPPER bound.
`BindingSide { Unify, Lower, Upper }` carries the direction: it flips (once) at
an arrow's parameters, `Unify` never flips and is the mode the four unifier
callers (`collect_instantiation_subst`) use so template instantiation is
unchanged. The INSTANTIATION is the join of the lower bounds and nothing else —
an upper bound is not evidence about a value, so it never grounds the result,
the parameters, or a variable. `map([a], (a) -> b)` folded against a reducer
whose parameter is typed `any` keeps `a = int` (the list's element), not
`a = any`; and `f(a, (a -> nil)) :: (a -> nil)` at `(int, (any) -> nil)`
publishes `(int) -> nil` — a supertype of every legal answer — rather than the
unsound `(any) -> nil`.

The meet of the uppers is the solvability CHECK: `join(lowers) ⊆ meet(uppers)`
is a NECESSARY condition (over the variables both bounds reached, over the
OBSERVED lowers, before `close_bounds`) for an instantiation to exist —
`merge_subst_meet` intersects an upper bounded by two positions, so folding
`[int]` with a `(binary, int) -> int` reducer has `int ⊄ binary` and is
`Invalid`. A var-carrying argument does not arm the check, because an upper read
from in-flight evidence could ratchet the meet to a false `Invalid` a later
revision revokes. A variable with only upper bounds
has no lower to publish and stays free (`Underconstrained`) — an observable loss
on `f((a) -> nil) :: [a]`, traded for the soundness and precision wins above.

## A partial join is not a fact

A variable's lower bound is the JOIN of its covariant occurrences, and a join
needs every term. Where the walk reaches a NODE it cannot read — every collector
answers `MatchWitness::Unknown`, because the witness carries variables or names
no structure of the pattern's kind — the terms the covariant variables beneath
that node were owed are UNKNOWN, not `none`. `collect_match_subst` records those
variables (`collect_lower_occurrences`, which mirrors the collectors and flips at
an arrow's parameters exactly as they do) into `MatchBounds::undetermined`.
A pattern with no variable has nothing to bind: `collect_match_subst` answers
`Unknown` for it at once, before any collector reads the witness or the pattern.
What `Sigma` holds for such a variable is a PARTIAL join: still a sound lower
bound, but not the solution. `Known` claims a runtime FACT, so a result naming a
partially-joined variable answers `Underconstrained` instead, and
`FunctionContract::apply` drops an `Underconstrained` clause's result while
keeping its parameters.

A parameter is rebuilt only from what its OWN position read. The walk keeps each
position's unread variables, and a position that could not read a variable
another position bound keeps that variable FREE in its parameter rather than
taking the partial join (`withheld_by_position`). A free variable leaves the
column var-carrying, so `instantiate_open_inputs` treats it as evidence still in
flight and narrows nothing by it. `fold([binary], a, (binary, a -> a)) :: a`
seeded `[]` at an opaque reducer publishes the reducer column as
`(binary, a -> a)`, not `(binary, [] -> [])`; the clamped form had callers
analyse the reducer as if the accumulator never grew, and a correct list then
failed a cons match (`01769`). The verdict still asks whether every parameter
closes under the full solution, so no verdict moves.

Publishing the unread variable as its declared bound instead (`any` for
`a: var`) also removes the clamp, but a ground column is no longer in flight:
callers narrow the reducer to its concrete closure literal and the reduce loops
key once per lambda. Measured on the distiller, that is 38,201 requests and
1,168 executables against 37,370 and 1,141 for the free variable. The free
variable's own cost is one executable: a loop reached both with a reducer whose
accumulator is the contract's variable, `(a2_p0, a1) -> a1`, and with a wholly
free one, `(a2_p0, a2_p1) -> a2_r`, keys the two apart.

The unit is the NODE, and that is what a `Known` verdict delivers: no node the
walk visited was wholly unreadable. It is not the stronger claim that every
covariant occurrence was individually read. Two collectors skip a single unread
occurrence while a sibling keeps the node's merged outcome `Known`, so the one
marking site never fires: `collect_map_match` skips a pattern key the witness
does not name, and `collect_arrow_match` skips a pattern clause no witness clause
matches on arity. Both are pinned KNOWN-WRONG in `arrow_match.rs`
(`p5_a_skipped_map_key_…`, `p10_a_skipped_arrow_clause_…`); neither is reachable
from the shipped runtime library, which declares no map-typed and no
multi-clause `@spec`, and fz-kdt.218 owns closing them.

The node unit is coarse in the other direction too: an unreadable node names
every covariant variable beneath it, including one another position already
determined (`an_uninhabited_arrow_clause_still_marks`). That costs precision,
never soundness, and it is measured free — the corpus loses 1189 `Known`
verdicts, and at the consumer that reads them 447 become ABSENT and 817 NOOP.
Only 4 were narrowing a published return, and all 4 were the defect this rule
removes.

One interaction to hold in view: `FunctionContract::apply` unions the results of
a contract's `Known` clauses, so a clause moving `Known → Underconstrained`
REMOVES a term from a multi-clause contract's published result, which
`refine_call_return` then meets into the observed return. That is fz-kdt.190's
half-(a) mechanism. It does not fire on the corpus: no contract loses a term and
no new narrowing of a published return appears.

The fold declares the shape. `reduce_cont([a], b, (a, b -> {:cont, b} | ..))
:: {:done, b} | ..` gives `b` two covariant occurrences:
the SEED, and the reducer arrow's RESULT — the occurrence that says what the
accumulator BECOMES. `Enumerable` hands the reducer over as a bare address var,
so only the seed is readable; reading it alone and calling the answer a fact
publishes `{:done, []}` for a fold that has already walked a `[int]`, and a
`[]`-typed value entering a type-dispatched consumer selects the empty clause.

A variable the walk observed NOWHERE is a different case and stays a fact: it
never enters `Sigma`, `close_bounds` fills it from its DECLARED bound, and a
declaration is not a partial observation. `@spec f(integer) :: a when a: binary`
still answers `Known binary`.

A witness is an OBSERVATION. The alternative — the pattern instantiated by
whatever the argument happened to pin — is not a smaller observation but a
different object, and it is wrong in both directions. It writes the pattern's
own unbound variables back in: `(a, b) -> b` observing `(binary, int) -> int`
comes back as `(a, int) -> int` and `binary` is unrecoverable by anything
downstream. And it replaces whatever the argument said wherever the pattern is
ground: `{int, a}` observing `{int | binary, binary}` comes back as
`{int, binary}`, so the call is accepted whole when only its `int` member
fits. A witness is never narrowed toward its pattern: the argument's own
variables stay honest, and a var-carrying argument cannot arm an upper bound
because its observation is still in flight. Narrowing into a clause domain is a
decision one level up, at `ContractArrow::narrowed_row`, which intersects the
argument with the clause's domain before `match_arrow` binds anything.

## The empty list is not a special case

`[]` gets no rule of its own. The fz-f98.16 empty-list cleaner gave it one — it
dropped, per position, every variable that position had bound through an exact
`[]` witness, on the reasoning that `[]` is a member of every list type so a
binding it pins is noise — and it is gone (fz-kdt.120). The lattice already says
what it was trying to say, and says it in one place.

Through a LIST PATTERN, `[]`'s element reads as `none`, so `[a]` at `[]` binds
`a = none`. That is the BOTTOM lower bound and it is true — `[none]` IS the
empty list — and the join absorbs it the moment any other occurrence
contributes. `([a], [a])` at `([int], [])` is `Known [int]` because
`join(int, none) = int`, not because anything was vetoed. Because the join is
per OCCURRENCE and the veto was per POSITION, the two shapes that used to
disagree now agree: `{[a], [a]}` at `{[], [int]}` and `([a], [a])` at
`([], [int])` both answer `Known [int]`, where the veto let one `[]` inside a
tuple throw away what a sibling field had proved.

Where a variable IS the argument, the binding is evidence and always was. `f(a)
:: a` at `[]` — which is `dbg([])` — observes the whole empty list, and the
whole argument is a fact about the call, so the answer is `Known []` and not the
declared `any`. That was the veto's only real reach, and it was the case where
it was wrong.

It lasted because it also masked the partial join above: a `{:done, []}` rung
binds a fold's accumulator to the seed's own type, and dropping the binding
suppressed the claim without naming why it was wrong. The partial-join rule
marks that rung, and every occurrence the walk cannot read with it, so nothing
is left for a witness-shaped veto to do.

`ContractArrow::apply` is then a thin loop: for each clause, read
`arrow_params`/`arrow_result`, call `match_arrow` with the bounds sidecar, and
fold `Known`/`Underconstrained` param projections into the applied contract,
unioning the per-clause results.

## Captures are leading addressed slots

A closure activation's surface is `(cap0..capK, param0..) -> r0` — the captures
are leading addressed slots and the source-contract params are the suffix. The
suffix carries `a{K}..` addresses in the full arrow frame. `own_surface`
re-addresses that suffix standalone, rebasing it to the canonical `a0`-based
surface frame, so two closures that share a body but differ in captures yield
one own-surface comparable to a standalone `CallableSurface`.
`own_surface_past_captures` accepts captures already expressed in the
activation's addressed frame, decides capture identity by exact prefix equality,
and re-addresses the suffix only when that prefix matches. Addressing raw capture
types standalone is not interchangeable with that frame after activation keying
has erased transported closure identity.

## The backend boundary: value templates

The interned addressed arrow is the only thing that crosses into keying,
transport, and the backend; names and bounds stop at the semantics boundary. The
one thing that must NOT cross is an activation whose argument has no runtime
representation. `is_value_template` is that predicate: a bare type variable, or a
tuple one of whose fields is a bare variable. It is narrower than `has_vars` — a
callable `(a)->a` or a `list(a)` is a representable value (a pointer, a list), so
inner variables do not make the *value* a template. It is the cheap, sound,
syntactic approximation of meaningful-variable groundness.
`key_is_value_template` lifts it over a whole input vector;
`ground_surface_for_template` uses it to redirect a boxed callable's resolution
from a dead generic activation to a real ground sibling, comparing siblings by
their `own_surface` (by address, not raw position).

The predicate reads the SLOT, not the activation. A value-template activation is
a legitimate semantic fact — the analysis of a generic body — and pruning it
where it is minted breaks escaped-lambda capture analysis, which reads exactly
those facts. What is unrepresentable is the argument, so the semantics say so at
the argument: `callee_has_no_inhabitants` makes a closure call through a bare
variable dead, its result the empty type, and the phantom body then lowers as
the unreachable code it is (fz-f98.18).

## Policy: normalize the key, ask the calculator everywhere else

Canonicalization serves exactly one purpose — the hashable dispatch key. Every
*compatibility* question is a subsumption decision on interned types, never a
comparison of normalized forms.

- **Intra-scope is identity.** Two activations that both ground `a1_0` to `int`
  are interned-identical: pointer equality, zero comparison. This is what shrinks
  activation churn — alpha-equivalent signatures are one object.
- **Cross-scope is the calculator.** When a generic caller threads its *own*
  `a1` into a callee's slot, the namespaces differ; compatibility is consistent-Σ
  subsumption (`key_subsumes_with` / `match_arrow`), exactly as hard as it
  truly is.

Names (`a`, `t`) and bounds (`when a: number`) are an ephemeral resolution
environment. They resolve through the name→address map, live through
type-checking and diagnostics, and never enter the interned type.

## Proof points

```text
cargo test --lib compiler2::types::addressed
cargo test --lib compiler2::types::arrow_match
cargo test --lib compiler2::world_test::compiler2_resolve_spec_resolves_types_shapes_and_constraints_against_the_captured_namespace
cargo test --test fixture_matrix spec_ok
cargo test --test fixture_matrix spec_boundary
```
