# Type World

The workspace crate `crates/fz-types` owns the set-theoretic type kernel. A `Ty` is an interned integer
id, and one `Types` instance — held by `World` — is the single authority that mints
and interprets those ids. This is what makes type comparison cheap enough that the
fact engine can detect change by value equality instead of hashing.

## Crate contract

The compiler supplies resolved module names, immutable callable denotations,
and structural dispatch demand. The crate owns the operations on those inputs,
including activation-arrow construction and collapse. It returns handles,
semantic comparisons, projection results, and runtime predicate descriptions.
The compiler owns discovery of demand, reading live runtime values, and fact
publication. The kernel has no dependency on the compiler or fact engine.

Kernel unit tests may inspect descriptors and count interner work. The public
contract tests in `crates/fz-types/tests/contract.rs` exercise handle identity
and canonical rendering across universes, and the order independence of dispatch
demand joins. The adjacent `projection.rs` checks public tuple, list, and map
readers against independently enumerated survivors after subtraction: tuple fields
and list tails equal the union of the survivors' coordinates, map values contain them. The compiler's
dev-dependency enables `test-support` for its cross-layer assertions.

The ground operation tests in `crates/fz-types/tests/primitive_laws.rs` use the
membership tables for disjoint scalar kinds, tagged tuples and maps, list
endings, resource payloads, arrow arities, opaque leaves and type variables. They also check that
splitting tuple or list alternatives for dispatch preserves their correlations.

For two plain ground tuple products without recursive descendants, subtyping
checks equal arity and compares corresponding interned children. Shared child
pairs reuse the comparison cache. Signed clauses and recursive types retain
the descriptor-level decision procedure.

## Tuple fields that share a value

For a variable `x` of type `:a | :b`, the expression `{x, x}` produces
`{:a, :a} | {:b, :b}`. The compiler records the repeated SSA operand with
`Types::tuple_with_equal_fields`. For two independent operands it calls
the ordinary tuple constructor. Comparing their interned type ids tells
us whether their domains match. It takes evidence about the operands to
conclude that their values match.

The tuple signature stores a representative field for each linked field.
A single link therefore describes the integer diagonal just as it describes
two copies of an atom. Projecting either field alone recovers its possible
values. Narrowing one field can narrow its linked sibling. Subtracting a
linked tuple keeps witnesses that miss a field domain or violate a required
equality. When several inequalities compete for values in the same domain,
the solver only asks how many distinct values it can supply up to the number
needed. An unresolved count leaves the candidate branch possible.

## Representation, not naming

`Types` deals in **symbols**: it constructs them (`int`, `list`, `tuple`, `union`,
`mint_brand`, `protocol_domain_of`), combines them (`intersect`, `difference`,
`instantiate`, `refine_widen`), and decides questions about them (`is_subtype`,
`is_disjoint`, `opaque_singleton`). Every method takes and returns symbols. None
takes a source-level type name and resolves it.

That boundary is the design. *What the language calls a symbol* is naming, and
naming is reference-and-definition work that lives in the namespace and the fact
graph (see [`type-naming`](type-naming.md)), not in the kernel. The name a
constructor like `mint_brand(inner, "Mod::t")` accepts is the symbol's own nominal
identity, not a key into a lookup table the kernel consults.

Source type expressions arrive as token payloads whose spans retain their exact
immutable `SourceVersion`; resolution uses those spans only for provenance and
diagnostics, never as type identity. The owner/version split is defined in
[`quoted-source`](quoted-source.md#source-identity-and-provenance).

The payoff of keeping the kernel name-blind: a `Ty` is **self-contained**. Every
question about it is answered from its own structure, with no external map threaded
in. A brand minted `mint_brand(integer, "Meters")` carries the integer kind axes
inside the symbol and narrows the same symbol's brand slot to `{Meters}`, so
`is_subtype(Meters, integer)` reads the answer off the symbol; the kernel never
has to look up what `Meters` refines (see
[`set-theoretic-types`](set-theoretic-types.md)).

## Ty is an id, Types is the interner

```text
Ty(u32)                          a structural type, identified by an id
Types { interner, comparisons }  the arena + hash-cons index, plus a cache
Descr                            the private structural kernel behind an id
```

`interner.intern(descr)` returns the existing id for an equal `Descr` or mints a
new one. Two structurally equal types therefore get the **same** id: equality is a
`u32` compare, and a `Vec<Ty>` compares in O(arity). Each descriptor is stored
once, in the arena; the index is a hash table of ids, found by a descriptor's hash
and confirmed by comparing against the arena. The structural kernel (`dnf`,
`conj`, `bits`, `emptiness`, `split`, `sigs`) is private; callers work through
`Ty` and the `Types` methods.

## What a handle settles once

A `Ty`'s descriptor never changes, so the facts that follow from the descriptor and
its children's facts are computed once, in `Types::intern` (for the members of a
recursive type, as a least fixpoint over the cluster), into two bytes per type
(`crates/fz-types/src/kernel/attrs.rs`, read through `TyCtx::attrs`). The attributes
record variables, closure literals, addressable leaves, atom literals,
recursive members, constructed list tails, and tuple equality links. Queries
such as `Types::has_vars`, `has_open_vars`, and `is_literal_blind` read these bits
without traversing the type. Attributes depend only on the descriptor and its
children's attributes. Mutable world state such as closure registration would
go stale.

A walker that maps a `Ty` to a value memoizes per handle in a `TyMemo`
(`crates/fz-types/src/kernel/memo.rs`, used through `Types::memoized`): `value_lane_repr`,
`structural_surface`, `runtime_reading` and `widen_literals`. The transport
layer memoizes its own whole-value lane counts in `World`. A fact about a handle that
is not itself a type (`Types::value_lane`, the lane a value travels in) is kept in a
`TyMemo` of its own answer: it is computed from comparison answers the kernel already
keeps for the life of the `Types`, builds no type, and so has no unfinished form to
withhold. `Types::clash_fold_join` is kept per ordered pair of handles with its answer (the
folded type, or the `ClashDecline` that says why not) and the folds its walk noted,
which a repeat notes again; its walks finish before it returns, so its answer
never names a construction in flight (a debug assertion states that it is not asked from
inside one). `Types::probe_keys_as_itself` keeps its verdict per type and slot on the
same ground. `Types::take_handle_answer_tally` counts each fact's asks, repeats and
answers held. A walker that only reads children visits each
handle once (`Types::reachable`). Every walk over a descriptor's child types asks
`Descr::children` / `Descr::map_children` (`crates/fz-types/src/kernel/children.rs`), which name each
child with its `ChildRole`, so no walker restates the five axes. The cost of
a walk over a type that shares its parts, such as `{t, t}` nested k deep, is k
handles, not 2^k leaves; `crates/fz-types/src/kernel/walker_cost_test.rs` pins it as descriptor reads.
A walker that depends on context asks the attribute first and returns its input
when nothing below can matter (`convergence_class_at` on a `path_free` type).
`collect_protocol_domain_obligations` still walks positive signatures only, by its
own contract.

## Preserve an identity before constructing a descriptor

The interner is the only persistence boundary for a descriptor whose outer
structure may have changed. It is not a reason to rebuild a descriptor when an
operation has already proved its answer is an input handle. The laws
`union(t, t) = t`, `refine_widen(t, t) = t`, and refining a map field to the
field's existing `Ty` therefore return that `Ty` directly: no descriptor clone,
hash-table probe, or normalization pass is due.

Instantiation follows the same rule. An empty substitution cannot change any
type, and a concrete type contains no substitution site, so both return their
input `Ty` before traversing or cloning its descriptor. A type that may carry a
replacement still takes the ordinary recursive instantiation path.

Activation-key closure erasure follows it too. Its dispatch mask identifies the
parameters whose closure construction identity is freight. If no parameter is
marked `Ignore`, no identity can be erased, so the existing arrow `Ty` returns
before its parameter vector is cloned or its descriptor reaches the interner.

Pure binary algebra has one additional, handle-level result table. Its key is
the operation tag and its immutable operand `Ty`s; its value is the canonical
`Ty` the ordinary operation returned, whether that was an input handle or a
handle from `Types::intern`. A repeated pair therefore returns that handle
before it rebuilds a descriptor.
The table never compares, hashes, or normalizes a `Descr`, and it lives only for
the owning `Types` world. `union` normalizes its operand pair because its exact
result is order-independent. `difference` stays ordered; so does `intersect`
while distinct mutually-subtype ids remain an observable survivor choice.

A union with a recursive operand answers with the operand that already holds
the other, when one does (`Types::recursive_union_standing_operand`). Joined as
descriptors, a μ and a type inside it come back as the μ unfolded one level:
the same set under a new id. Every fixpoint that asks "did the join grow?"
compares ids, so that id would read as growth on every round. Two set-equal
recursive operands answer with the earlier id, so the answer does not depend on
argument order. A union of non-recursive operands keeps every alternative as
the descriptors join them, even one another alternative subsumes:
`closure(f, [&g/2]) | closure(f, [any])` denotes the set `closure(f, [any])`,
and its narrower alternative is a case split a call site compiles its own path
for.

This does not turn constructors into a descriptor cache. `tuple` and `arrow`
receive interned children, but their *outer* clause sets are newly built; only
the interner can decide whether that new descriptor names an existing type.
Likewise, transformations without either a local identity law or a pure
operation-plus-handle key must take the ordinary index-before-normalization
path. There is no second structural equivalence authority beside
`Types::intern`.

## One instance, threaded everywhere

Ids only mean anything against the interner that minted them, so there is exactly
one. `World` owns it as `self.types`; reads go through `world.types()`, writes
through `world.types_mut()`, and the fact engine receives `&mut Types` as a
parameter to `complete` rather than owning one. There is no transient `Types::new()`
in the hot path — a throwaway interner would mint ids that mean nothing against the
ids already stored in facts.

## Why the fact layer cares

`Activation` facts store `FactValue::Inputs(Vec<Ty>)`, and `ActivationKey` embeds
`Vec<Ty>`. Because equal types are equal ids:

- A slot's joined value is compared with `==`; the slot revision bumps only when the
  value truly changes. No content hash, no collision risk.
- Activation keys hash and compare in O(arity), so two callers with the same
  canonical input shape land on the same key automatically.

This is the payoff that lets `fact-engine` use revisions-on-change rather than
fingerprints.

## The lattice operations

The keying and join logic lean on a few `Types` methods, each with a distinct job:

`Types` retains its operand-free core inventory when its world is created:
the lattice constants `any` and `none`, the fixed primitive and structural types,
and the three built-in opaques. They are already-normal-form descriptors, so later
requests return their known `Ty` directly instead of rebuilding and looking up a
descriptor. This also makes the exact law `difference(t, t) = none` a direct handle
return. A type with operands still goes through the sole interning boundary; the core
inventory is not a second normalization or result-cache authority.

`Ty` is issued only after that same interning boundary's bottom collapse, so an
interned type is empty exactly when its handle is the retained `none` handle.
`Types::is_empty` is therefore a handle comparison, not a cached or recursive
descriptor traversal. Descriptor-level emptiness still belongs to normalization,
before a `Ty` exists.

The same identity decides operand-empty constructions at the public construction
boundary: `resource(none)` and `non_empty_list(none)` return `none`, while
`list(none)` returns the retained `empty_list`. Their descriptor builders only
write an already-known non-empty operand; they do not re-inspect it or enter the
interner to rediscover a retained result.

It also resolves binary lattice laws before their operand-pair operation table:
`none ∪ t = t`, `none ∩ t = none`, `none \ t = none`, and `t \ none = t`.
These results are direct handles, not cache entries whose hashes repeat a fact the
world already established.

Likewise, public tuple construction checks each field's handle as it copies it.
If one is `none`, the product returns `none` without building a tuple descriptor
or asking normalization to rediscover that fact; inhabited tuples take no extra
pass over their fields.

Plain-map and nominal-struct construction do the same while they build an
ordered required-field map. They account for replacements, so duplicate keys
retain their last value; if a final required field is `none`, construction
returns `none` without a descriptor or a second pass over the fields.

- **`refine_widen(a, b)`** — finite-height least upper bound. Collapses literal axes
  to their base and merges list shapes (`[] ⊔ nonempty(t) = list(t)`), so a joined
  slot ascends a bounded chain and the fixpoint terminates. This is the join behind
  activation-input facts and return types.
- **`convergence_class(a)`** — the coarse identity class for an UNDEMANDED slot of
  a recursive activation key. The whole list family shares one class, including
  single shapes and joined empty/non-empty shapes; disjoint families (`int` vs a
  tagged tuple) stay distinct. "Undemanded" is transitive: a slot is freight only
  when neither this body nor any callee it forwards the slot to asks about it
  (`InputDemand::forwarded_dispatch`, fz-kdt.183). A demanded list keeps its
  element instead, at every depth — see
  [`type-specialization`](type-specialization.md).
- **`alpha_normalize_vars(a)`** — canonicalizes type-variable ids. Interning
  canonicalizes structure, not variable names, so inputs are alpha-normalized before
  they are stored, and alpha-equivalent shapes land on one id.

## Tiny walkthrough

```text
two callers contribute [list(int)] to one activation:
  refine_widen(list(int), list(int)) -> list(int)   (same id, equality short-circuits)
  joined value == previous value -> slot revision unchanged -> no subscriber wakes

empty evidence then contributes to that same list:
  union(empty_list(), list(int)) -> list(int)       (contained list clause is absorbed at intern)
  activation key == previous key -> no executable or revision is minted
```

## Ownership boundary

`World` owns the only `Types`. The structural `Descr` stays private to the kernel;
everything outside the type module — facts, keys, analysis — sees only `Ty` ids and
the comparisons the interner caches. Naming sits outside this boundary entirely: the
kernel is handed symbols and returns symbols, and the question "what does this source
name denote?" is answered before a `Ty` ever reaches it.

Callable literals follow that rule too. `World` registers the same immutable
typed `FunctionDenotation` allocation that its function interner owns before a
literal can name it. This type lives in `fz_runtime::function_denotation`;
compiler `FunctionRef` pairs its shared allocation with the compiler's `ModuleId`.
Clause and activation comparisons read that origin's module/name/arity or
generated owner/source-occurrence fields. These are source identity data, not
rendered labels; the kernel never decodes a display string to discover a callable.
Runtime `Node` retains the same typed origins for closure comparisons. Interpreter
closure creation registers each used origin from its existing shared allocation;
loading another backend program extends the registry without renumbering live
closures or scanning the program's construction inventory.

Unfolding an equation can expose `[]` as its own list alternative. The solver
uses the ordinary list-axis empty-clause merge before comparing equation
shapes. Two members that name the same list alternatives then share a class
and a type id even when one originally allowed `[]` through another binder.

When all solved equation classes form one cyclic component, their global
class order is already the cluster's canonical order. The solver uses those
shapes as the interning key. Components embedded in a larger graph get a
local partition after their outgoing references resolve.
