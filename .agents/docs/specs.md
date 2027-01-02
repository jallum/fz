# Specs

`src/specs` is no longer a spec semantic engine. It is the shared structural
shape model used by compiler2 while resolving source-level type syntax.

The retained API is intentionally small:

- `ResolvedTypeShape` mirrors source type structure: scalar leaves, literals,
  variables, named type applications, resources, lists, tuples, arrows, unions,
  and struct records.
- `ResolvedStructFieldShape` carries struct-record field names and field shapes.

Compiler2 owns the active contract path:

- `compiler2/type_expr.rs` parses type syntax without consulting the old
  `ModuleTypeEnv`. A function type is written Elixir's way, `(A, B -> R)` or
  `(-> R)`, and parses to `TypeExpr::Arrow`. An arrow after the closing
  parenthesis, `(A, B) -> R`, is refused with the Elixir spelling.
- A type may carry a label, `n :: integer`, in every position that holds one:
  `@spec` and `@callback` arguments and results, `@type` bodies, `when`
  bounds, tuple and list elements, struct-record and map values, and a function
  type's parameters and result. `TypeExprParser::parse_union` reads the label
  (one name, literal or `_`, then `::`) and parses the type after it, so the
  one rule covers every position and the label is dropped: `n :: integer |
  atom` is `integer | atom`, and `@type t :: n :: integer` declares `t` as
  `integer`. Elixir warns when the label is not a variable; fz does not.
- A type variable is a one-letter name, and `when` declares every one, as in
  Elixir, for `@spec` and `extern` alike: `a: var` when it links two
  positions, a bound such as `a: term()` otherwise. `World::resolve_spec`
  refuses, under the variable's first use, one that `when` does not declare
  and a `var` written only once. `var` adds no constraint
  (`SpecDecl::bounds()` in `ast` leaves it out), since a declared variable
  without a bound is already unbounded.
- `term` is a builtin type name for `any`, as in Erlang and Elixir.
- `true`, `false` and `nil` in type position are the atom literals of those
  names (`TypeExpr::AtomLit`), as in Elixir's typespecs, so `@spec f(x) :: true`
  promises exactly `true`. `boolean` is the builtin `true | false`.
- A `@spec` starts a group of clauses for the same function and arity. Each
  successive clause inherits the group's declarations until a new spec starts a
  group. Stacked overloads form alternative complete argument rows. An inherited
  spec resolves names in the namespace where it was written.
- Entry dispatch applies supported parameter types as ordinary matrix
  questions once the declared contract is available. When a guard proves a
  whole overload, the other alternatives add no arms for that clause. Static
  proof can remove the remaining questions. A failed question tries the next
  eligible clause. If none match, dispatch raises `FunctionClauseError`.
  The prototype checks scalar domains and selected whole value kinds. It
  leaves nested element and field types unproved when no exact test is emitted.
- Entry planning reports `spec/guard-conflict` for a clause with a single spec
  and a single tested parameter when the parameter test makes its pattern or
  guard impossible. The diagnostic points to the clause and its controlling
  spec. This check currently runs when entry dispatch is demanded.
- `dynamic` is also `any`. A typespec's `dynamic()` is the statically unknown
  type, and a spec check treats it as `term()`, as Erlang's typespec reference
  says Dialyzer does. `dynamic(T)` is not a typespec, in Elixir or here.
- `iodata` is Elixir's `binary | iolist`, and `iolist` is Elixir's
  `maybe_improper_list(byte | binary | iolist, binary | [])`: the recursive list
  `μt. [integer | binary | t]` whose terminator is `[]` or a binary, so
  `["a" | "b"]` is an `iolist`. `byte` is `integer`, because the lattice has no
  integer ranges.
- `list(T)` and `[T]` are the proper lists, and `nonempty_list(T)` is `list(T)`
  without the empty list. `maybe_improper_list(E, L)`,
  `nonempty_improper_list(E, L)` and `nonempty_maybe_improper_list(E, L)` are
  Elixir's lists with a terminator. `maybe_improper_list()` and
  `nonempty_maybe_improper_list()` default both arguments to `any`.
  `non_empty_list(E, L)` keeps the written tail. The non-empty clause of
  `:lists.reverse/2` uses it to preserve the given tail, including scalar
  endings. The `Kernel.tl/1` and `tail_of/1` contracts use it to name the
  remainder or the ending itself when the removed cell was the last one.
- `none` is the bottom type, the type no value has, and `no_return` is the
  same type, Elixir's name for the result of a function that never returns.
  An extern that never returns writes `:: none` (the extern spelling table in
  `extern_contract.rs`).
- `neg_integer`, `non_neg_integer` and `pos_integer` are `integer`, like
  `byte`. A lib spec spells Elixir's or OTP's name even where fz builds the wider
  `integer` (`map_size/1` and `length/1` answer `non_neg_integer`), so the spec
  becomes exact when integer subranges exist (fz-mue.48).
- A lib spec is at least as precise as Elixir's or OTP's, and tighter where fz
  can prove more: the type predicates answer `true` or `false` by argument,
  and `inspect/1` and `inspect/2` answer `utf8` where Elixir answers `String.t`,
  because the runtime renders a Rust `String`. Where the reference has no
  spec, the lib declares none, except that every lib `defp` declares its domain.
- `number`, `char`, `charlist`, `timeout` and `struct` are `@type`s in the
  prelude (`lib/runtime.fz`), written as Elixir's typespec reference defines
  them; `char` is `integer` for the same reason `byte` is.
- A remote type (`Macro.t()`, `Keyword.t(value)`) resolves through the `@type`
  its lib module declares; a defined module without that `@type` gives
  `resolve/type-alias`, `unknown type name`. The lib declares Elixir's types
  for `Macro` (`t`, `input`, `metadata`), `Macro.Env` (`t`), `Keyword` (`t/0`,
  `t/1`, `key`, `value`), `Enum` (`t`, `element`, `index`), `Range` (`t/2`,
  `step`, `limit`), `MapSet` (`t/1`), `Exception` (`t`), `IO` (`device`,
  `nodata`, `chardata`), `File` (`io_device`), `Access` (`t`, `key`, `value`,
  `container`, `nil_container`), `Process` (`dest`) and `String` (`codepoint`,
  `grapheme`), each with Elixir's body. Where the lib has no type name Elixir's
  body uses, it writes the expansion: `module()` and `node()` are `atom`, and
  `arity()` is `non_neg_integer`. `Process.dest` omits `port()`, a type fz does
  not have. `MapSet.t(value)` ignores `value`, since a map type key cannot be
  a type variable. A type Elixir lacks (`Atom.t`, `Integer.t`) stays unknown.
- `@callback` and `@macrocallback` are read as a `@spec` is (`is_type_attribute_name`
  in `frontdoor.rs` keeps their payload as type tokens; `decode_spec_decl` reads
  them into `ScopeForm::CallbackSpec`), and attach to no function: a callback `run/1`
  and a `def run/1` in the same module are different things. Scoping a module body or a `defimpl` body
  notes each callback in its source's `SourceDeclarations::callbacks` with the
  namespace it was written in and the types and structs its positions name
  (`ScopeSession::note_callbacks`). `CheckDeclarations` waits on each of those
  once, however many declarations name it, then resolves the callback with
  `World::resolve_spec_decl`, so a type nothing declares is `resolve/type-alias`
  and a struct field the struct lacks is `resolve/unknown-struct-field`, under the
  name. A module that writes a callback is defined for the check, as one that
  writes a `@type` is. A callback may name a type declared after it. Not read:
  `@callback` in a `defprotocol`, and `@behaviour` conformance.
- `compiler2/resolve.rs` resolves names against the namespace captured where a
  declaration appeared and returns hard compiler2 `Ty` values plus parallel
  `ResolvedTypeShape` values.
- `compiler2/contract.rs` and the compiler2 type/arrow-matching code consume the
  resolved contract data.
- `Types::close_bounds` is the shared addressed-`TypeVarId` resolver for `when`
  dependencies. It closes only ground acyclic RHS chains; unresolved and cyclic
  components remain symbolic. Contract matching and declared input domains both
  use this one interpretation.
- `FunctionContract` stores resolved protocol-domain marker obligations per
  arrow. The current obligation identity is the resolved protocol's
  `ModuleName`, wrapped as a `ProtocolDomainObligation`; it is
  classified from explicit positive markers in hard `Ty` values plus the
  contract bounds sidecar, not from source refs, negative/complement clauses, or
  protocol impl registries. Protocol-domain arrows can still refine calls, but
  arrows with obligations are skipped for fatal
  `spec/violation` decisions until protocol-domain validation is implemented;
  concrete arrows in the same overload set remain enforceable.
- A call's open inputs are instantiated by each matched arrow's STRUCTURAL
  SURFACE (`ContractArrow::structural`, `Types::structural_surface`): the
  arrow's parameters and bounds with every protocol-domain marker read as `any`,
  the reading the runtime type predicate gives the marker.
  `FunctionContract::apply` returns `matched_arrows` from that surface, and
  `instantiate_open_inputs` (`compiler2/jobs/semantic.rs`) intersects it only
  with a column whose observed type still carries type variables: evidence in
  flight, such as an unannotated lambda's `fp[va0] a0`. That is how a contract
  tells a callable argument what it will be called with: `make_resource(42,
  fn x -> ... end)` keys the lambda on the integer its `(t -> nil)` parameter
  instantiates to. A column that is a union of functions is instantiated one
  function at a time (`Types::callable_alternatives`, `instantiated_or_kept`):
  a function the parameter accepts none of stays in the column as the caller
  holds it, so a zero-argument or one-argument closure handed to a `(-> any)`
  parameter keys the callee on both and the callee's own test meets the
  one-argument closure at run time
  (`a_spec_does_not_drop_the_closure_it_cannot_accept_from_its_callees_key`;
  fixture `02404`). Obligations, enforceability and diagnostics keep reading
  the declared arrow.
- A GROUND column is what the caller has and is never rewritten, whether it is
  `any`, `int | nil` or `int`: the contract answers the call's verdict and
  return, and the callee is keyed on the observed type. A caller that holds
  `any` therefore keys its callee under `any`, whatever the callee's `@spec`
  lists, so the callee's dispatch plan keeps its arm of last resort and a value
  outside every clause raises `FunctionClauseError`. The plan's arm of last
  resort goes only where the caller's own types prove nothing can miss
  (`a_spec_does_not_narrow_the_any_a_caller_holds_into_its_callees_key`,
  `a_caller_that_knows_its_argument_still_trims_the_callees_arm_of_last_resort`
  in `compiler2/jobs/semantic_test.rs`; fixtures `00740` and `00749`). A value
  typed only at runtime (a decoded JSON list) reaches
  `Enum.count(Enumerable.t(a))` as `any` and dispatches on the protocol at
  runtime. A ground column partly outside a clause's domain (`int | nil` into
  an `integer` parameter) is answered on the part inside the domain (below),
  and the matched arrow's parameters instantiate only a column still carrying
  type variables, so the ground column is not refined.
- Arrow matching (`Types::match_arrow`) handles union parameters structurally:
  a union of tuples with DIFFERENT arities matches a witness against the
  alternative of the witness's own width, and a kind collector (tuple, list,
  resource, map, arrow) vetoes a signature unless the witness intersects the
  pattern with that kind's component cleared (`witness_escapes_kind`) — a
  cross-kind union like `:first | {:acc, a}` accepts `:first` through its
  atom member but still rejects `:third`, which no member accepts.
- A call is refused only when its argument row is proven to fail: it fits no
  clause of the contract. `FunctionContract::apply` asks each clause in two
  steps: `ContractArrow::narrow_row` is the one place a witness is narrowed
  to a clause's domain (before the walk), then `Types::match_arrow` runs on the
  narrowed row, then `FunctionContract::admits_instantiated_clause` is the one
  place admission is decided, on the clause as the walk instantiated it.
  - Two questions, one refusal: `narrow_row` asks whether each argument could
    ever be something its parameter accepts, and a "no" proves the call faults.
    `match_arrow` asks whether the clause's type variables can be instantiated
    so every argument fits at once, and a "no" is only "not proven safe": a
    function known only by its arity, `(none -> any)`, or only as a `fun`,
    gives `ap((a -> b), a)` no instantiation, yet the call stands. Such a clause counts as
    matched, publishes no result (the call's type is the callee body's observed
    return) and refines no argument. An extern
    has no body behind its declaration, so for it a "no" to `match_arrow` still
    refuses. A declared `(integer -> integer)` function applied to `:atom`
    through `ap` therefore compiles and fails at run time.
  - Narrowing: every ground column is narrowed to the clause's domain
    (`Types::clause_domain_at_every_instantiation`,
    `Types::narrow_to_clause_domain`), so the clause answers for the part of the
    call that overlaps it. A clause variable is read as the union over every
    instantiation of it (`Types::clause_domain_envelope`): its closed bound (or
    `any` when it has none) where it occurs covariantly, `none` under an
    arrow's parameter, so `(t -> nil)` reads as `(none -> nil)`, the
    arrow every instantiation's callable fits. `{binary, int} | {int, int}` into
    `pick({integer, a})` narrows
    to `{int, int}` and binds `a := int`. A column disjoint from the domain
    refuses the clause. A witness that still carries type variables remains
    open. When both the witness and the domain describe only functions,
    their arities can prove them disjoint even with variables in their arrows.
  - `any` is the widest overlap: it means the call site does not know the
    argument's type, the way Elixir reads a `dynamic()` argument. It narrows to
    the domain, so `resource(t)` applied to a handle typed `any` answers on the
    resource domain, and the callee is still keyed on the `any` the caller
    holds (above). An `any` witness carries no arrow of its own, so where the
    domain reads a variable of the pattern at negative polarity (under an
    arrow's parameter, or under a negation) the column is the pattern
    at its closed bounds (`ContractArrow::domain_as_a_witness`) and not the
    envelope, whose `none` parameter would read back as evidence that the
    argument accepts nothing: `make_resource(1, f)` with `f` typed `any` reads
    the destructor column `(t -> nil)` as `(integer | c_pointer -> nil)`, binds
    `t := integer` from the payload, and the extern's entry test decides at run
    time whether `f` is a function of one argument. An unbounded variable in
    such a pattern stays free, which leaves the column evidence in flight.
  - Admission, function: a function tests its clauses at run time, so a value
    outside the domain meets the callee's arm of last resort
    (`FunctionClauseError`, or the default clause of Kernel arithmetic raising
    `ArithmeticError`); `integer | :weird` into an `integer` parameter is
    accepted. The tests cannot see a brand (typing is brand-aware, the runtime
    is not), so the part of the witness the runtime would let in must lie inside
    the instantiated parameter: `witness ∩ runtime_reading(param) ⊆ param`, where
    `Types::runtime_reading` erases brands at any depth. `binary` into `utf8` is
    refused; `utf8` into `utf8` fits. `bitstring and not binary` into `binary` is
    refused because its witness lies wholly outside the domain; `bitstring` into
    `binary` is accepted, and a partial value meets the clause's runtime test,
    which asks that the bit length be whole bytes, and raises
    `FunctionClauseError`.
  - Worked example, `hd/1` and `tl/1`: `@spec hd(nonempty_maybe_improper_list(a, any)) :: a`
    and `@spec tl(nonempty_maybe_improper_list(a, b)) :: [a] | b` are the
    declarations, and their bodies read the cell through the cons patterns of
    `head_of/1` and `tail_of/1`, behind the guard `fz_list_is_cons/1` (a
    spec-form predicate over `nonempty_maybe_improper_list`, which narrows the
    argument to a non-empty list). For `xs :: [integer]`, `hd(xs)` is keyed
    `Kernel.hd/1([int]) => int`, so `hd(xs) + 1` is keyed `(int, int) => int`, and
    `tl(xs)` is `Kernel.tl/1([int]) => [int]`. An argument typed `any` keeps the
    raise set at `ArgumentError`, because the guard makes the helpers total; a
    literal `hd([])` fits no clause and is a compile-time `spec/violation`.
    Fixture `02108` pins the keys in its call-edge snapshot. A list built from
    items of different types keeps its first cell's type (`[1, :a]` has head
    `int`), so `hd([1, :a])` is keyed on `int` where `tl` and later cells see
    `int | atom`; fixtures `02290`-`02296` pin it on all three paths.
  - Admission, extern: an extern is a raw machine call with no clause tests
    (`FunctionContract::extern_wire` is set), so a column other than `any` must
    fit its instantiated parameter whole: `witness ⊆ param`. The judgement is on
    the instantiated clause because the domain envelope reads a variable under
    an arrow's parameter as `none`, which erases what the parameter constrained:
    with `t := int`, `(int) -> binary` against `(t) -> nil` is refused. A column
    whose parameter still carries variables passes. `any` is narrowed for an
    extern too. A refused row that overlaps the domain is reported wherever the
    call is reached; a disjoint one only where every path faults
    ([semantic-fixpoint.md](semantic-fixpoint.md)).
  - A call with an uninhabited column cannot be made; it is never refused and
    answers nothing.
  - Result (`AppliedFunctionContract::result`): the union, over every clause the
    row overlaps, admitted or not, of each clause's result on its narrowed row.
    Only an extern's is read, since it has no body to say what the part it takes
    returns. `(int | float, int)` against `+/2` is admitted by the `(int, int)`
    clause for `int` and by the `(float, int)` clause for `float`; no separate
    coverage pass exists (`fixtures/01618_spec_polymorphic_clause_set_coverage.fz`).
- A variadic extern's contract carries a tail domain alongside its fixed
  parameters: the type every argument past the declared prefix must belong
  to (`extern_contract::variadic_tail_domain`). `FunctionContract::apply`
  widens the clause's parameter list by repeating the tail domain to the
  observed row's length before calling `match_arrow`, so a longer row is not
  an arity mismatch; a row shorter than the fixed prefix still is. A
  rejected row's diagnostic renders the same widened row
  (`FunctionContract::matched_domain_rows`, reusing
  `ContractArrow::matched_params`): the fixed positions named individually,
  then the tail's one type named once and marked `...`, e.g.
  `(binary, ...int | pid | reference | c_pointer | binary)`.
- Arrow matching is polarity-aware. A `@spec` variable collects LOWER bounds
  from its covariant occurrences (list element, tuple field, map field, resource
  payload, arrow result) and UPPER bounds from its contravariant ones (under an
  arrow's parameters). The instantiation is the JOIN of the lowers and nothing
  else — an upper bound never instantiates anything, so an `any`-typed predicate
  parameter in `filter`/`reject` does not widen the element type, and a variable
  in a contravariant result publishes its lower bound rather than an unsound
  `any`. The MEET of the uppers is the solvability CHECK: `join(lowers) ⊆
  meet(uppers)` is a necessary condition (over the variables both bounds reached,
  over observed lowers, before bound closure) for a solution to exist. A variable
  with only upper bounds stays free (`Underconstrained`).
- A contract RESULT is a fact only when the joins behind its variables are
  finished. A lower bound is the join of a variable's covariant occurrences;
  where the walk reaches a NODE it cannot read — the witness carries variables,
  or names no structure of the pattern's kind — every covariant variable beneath
  it is owed a term it did not get, and what `Sigma` holds is a PARTIAL join.
  (The unit is the node's merged outcome, not the individual occurrence; see
  [`addressed-arrow`](addressed-arrow.md) for the two collectors that skip an
  occurrence without marking it.) The verdict is `Underconstrained`, so
  `FunctionContract::apply` publishes no result for that clause, and each
  parameter is rebuilt only from what its own position read: the reducer column
  keeps the accumulator variable free rather than taking the seed's type. `reduce_cont`'s
  accumulator variable occurs at the SEED and inside the reducer arrow's RESULT;
  `Enumerable` hands the reducer over as a bare address var, so a `[]`-seeded
  fold over `[int]` reads the seed alone and `{:done, []}` would be a claim that
  the fold returns what it started with. A variable the walk observed NOWHERE
  keeps its fact: it never enters `Sigma` and `close_bounds` fills it from its
  declared bound (`@spec f(integer) :: a when a: binary` is `Known binary`).
- The empty list gets no rule of its own. Through a list pattern `[]` reads its
  element as `none`, the bottom lower bound, which the join absorbs — so
  `([a], [a])` at `([int], [])` is `[int]` — and at a bare variable it is the
  whole argument, which is a fact: `@spec dbg(t) :: t when t: any` applied to
  `[]` publishes `[]`, not the declared `any`. Under a structured element
  (`[{a, b}]`, `[[{a, b}]]`, `[%{k: a}]`) the element `none` is read the same
  way: `Types::collect_uninhabited_match` gives every covariant variable
  beneath the pattern the bottom lower bound, so `three([])` against
  `@spec three([{a, a}]) :: [a]` is admitted and answers `[]`
  (`fixtures/01819_*`). The fz-f98.16 cleaner that used
  to drop `[]`-pinned bindings per position is gone (fz-kdt.120); it split those
  two shapes apart and it masked the partial join above, since dropping a
  `{:done, []}` rung's binding suppressed the claim without saying why it was
  wrong.
- A caller reads what the body returned. A declaration of a result never
  narrows or fills in the observed return type. For example, a binary spec
  on `trim/1` gives its clause group an entry question for a value of unknown
  type. A binary that passes the question enters the body and the caller
  reads the body's result. If an integer arrives and no clause can accept it,
  dispatch raises `FunctionClauseError`. A zero-argument function can still
  return a value outside its declared result type, and the caller sees that
  value.
- An extern activation's return evidence is its `FunctionContract` applied to
  the activation's row: an extern has no body to observe, so its declaration is the
  only witness of what it returns. A value outside the declared domain makes
  the call raise, so a row that may fit in part returns what the declaration
  says for the part that fits, and a row no part of which can fit never returns
  (`NoReturnWhy::ContractRejects`). `libc::abs/1`, declared over integers, answers
  `int` for `5 | :a` and never returns for `:a`; both are spec violations at
  their call. Where the row may fit but the declaration names no result
  (`Underconstrained`), the return is `Unknown(ExternWithoutContract)`, rather
  than a placeholder that outlives its own
  refinement (`extern_row_return`, `compiler2/jobs/semantic.rs`; see
  [`semantic-authorities`](semantic-authorities.md), "what does an activation
  return"). `LoweredExtern` carries only the physical wire ABI; the wire's
  param and result types are read from the same `FunctionContract` fact. An
  extern declared `reads: :field` is the one whose answer the row's types
  narrow past the contract: its tuple argument's fields, not the declared
  `any` (see [externs](externs.md#a-call-that-reads-a-field-of-its-tuple-argument)).
- Fatal `spec/violation` diagnostics fire at every callsite of an extern:
  its declaration is its whole definition, and the row it is checked against
  comes straight from the one caller that made it, so a rejection is always
  a real fault, in the declaration or in the call
  (`function_contract_is_enforced` in `compiler2/jobs/semantic.rs`). An
  out-of-domain row therefore never falls through to the settled-`none`
  collapse or a native trap; it is a diagnosed compile-time fact, on every
  door, at the exact call. For an ordinary (non-extern) function the
  diagnostic still fires only at USER callsites. Library (bootstrap)
  callsites are validated for refinement but never diagnosed: shared library
  bodies carry joined activation evidence that can pair uncorrelated users
  into phantom argument combinations, so a correct matcher verdict there
  would be a false diagnostic with a span inside library source. The gate
  keys on the violation span's code and retires when activation evidence
  becomes correlation-sound.

  A row is diagnosed on the columns the caller knows. A column is unknown
  (`column_is_judgeable` is false) when it is `any` or carries a type variable
  evidence still has to solve; a callable column, a closure or a capture, is a
  known value whose own arrow variables are what the contract instantiates. An
  unknown column is evidence neither for nor against, so a row the contract
  refuses is judged again with every unknown column widened to `any`
  (`widen_unknown_columns`) and diagnosed only if it is still refused:
  `x + :bad` is refused for any `x`, `x + 2`, `fold(xs, [], f)` with `f`
  unknown and a row of unknown columns alone are not. This holds for an extern
  too, so `:erlang.element(:a, t)` with `t` unknown is refused. A
  protocol-typed form is not enforced, with unknown columns or without. A
  diagnosed row is one arrival's verdict; the call is a compile error only when
  every arrival is rejected ([`semantic-fixpoint`](semantic-fixpoint.md)).

  Two users of one library reducer no longer share an activation over the
  ELEMENT their lists carry: the element is part of the key wherever demand
  reaches it (fz-kdt.183, see [`type-specialization`](type-specialization.md)),
  so `Enum.reduce([1, 2], …)` and `Enum.reduce(["a", "b"], …)` in one program
  key two activations and publish two returns. That closed the class of false
  diagnostics where a USER callsite was diagnosed for a NEIGHBOUR's evidence —
  `with_index_users_key_apart_by_element.fz` is the reproducer. The CALLABLE
  slot is still blind and a returned tuple FIELD at a recursive key is still
  freight, so joined evidence has not gone away; the
  element axis of it has.
- Private runtime helpers declare the producer-owned parameter and result
  domains they actually consume. Without a contract, a helper's inputs are
  `any`, so constructor-only clauses such as `[]` and `[head | tail]` are
  genuinely partial and correctly warn. The fixture matrix inventories every
  `defp name/arity` under `lib/` and requires a matching `@spec name/arity`,
  while activated fixtures prove those declared domains remove the warnings
  without hiding genuine user fallthroughs.
- A successful group and a fallback group have separate contracts. For
  example, the arithmetic clauses in `lib/kernel.fz` finish with
  `@spec any + any :: no_return()` on the clause that raises
  `ArithmeticError`. Otherwise it would inherit the preceding numeric specs
  and an unknown non-number would miss that clause too. A wrapper such as
  `:binary.copy/1` declares both rows on its one forwarding clause so the
  underlying operation can explain bad inputs. In `:binary.copy/2` the
  explicit `raises:` fallback reuses the successful guard for formatting.
  `send/2` is specced `(pid, t)`: the receiver is a pid, gotten
  from `self()` or `spawn`, and an integer such as `send(1, msg)` is rejected
  the same way.

The old `src/specs` operations were removed with the old-world compiler:
scheme matching, overload-set application, structural correspondence grouping,
and declared-vs-inferred coverage checking no longer live in this module. The
old files `apply.rs`, `match.rs`, `select.rs`, `validate.rs`, and
`specs_test.rs` are gone.

Current proof points:

```text
cargo test --lib compiler2::world_test::compiler2_resolve_spec_resolves_types_shapes_and_constraints_against_the_captured_namespace
cargo test --lib compiler2::types::arrow_match
cargo test --lib -- ground_union_input mixed_arity_tuple_union cross_kind_union
cargo test --test fixture_matrix spec_ok
cargo test --test fixture_matrix spec_violation
cargo test --test fixture_matrix opaque_fn_all_divergent
cargo test --test fixture_matrix spec_violation_between_side_effects
cargo test --test fixture_matrix spec_violation_cross_kind_union
cargo test --test fixture_matrix spec_boundary
cargo test --test fixture_matrix spec_mixed_protocol_concrete_violation
cargo test --test fixture_matrix 00605_libc_abs_arg_outside_declared_domain  # extern row, no library-callsite gate
cargo test --lib compiler2::contract_test::extern_row_outside_its_declared_contract_is_a_spec_violation
cargo test --lib compiler2::contract_test::variadic_extern_violation_names_the_tail_domain_past_the_fixed_params
```

### Proving an argument failure

A separate error operation such as `unwrap({:error, reason})` can have a
`no_return()` row of its own. A catch-all like `any + any` instead covers
the successful inputs too. Only the latter supplies evidence for a refusal.
The known inputs must exclude every returning row and the reached body must
also have answered that it never returns. Another argument of type `any()`
cannot invalidate a proof about a known argument.

The refusal uses the existing per-target proof. A matching local handler
changes a proven raise into a warning. The protected call range excludes
the handler, else, after, and separately lowered functions. The proof reads
the exception and reason at the reached raise, following unique
non-returning calls. A bare rescue, a rescue naming the exception, or an
unguarded catch matching the error and its atom reason can handle it.

### When a mixed argument warrants a warning

`type/possible-argument-error` points to an operand that can reach a call
with both an accepted and an incompatible type. For example, in
`@spec increment(integer() | atom()) :: integer()` followed by
`def increment(x), do: x + 1`, an unknown input that passes the spec
still includes atoms. The warning points to `x` and names the excluded
alternative. A narrower caller or a test can remove it. An unknown
`any()` from a mailbox provides no specific bad alternative. Checking a
message after receipt preserves mailbox order. Moving a test into a
receive head can leave the message queued.

The check reads executable facts after settlement. A type difference by
itself can be an artifact of lost precision. Require a declared parameter
that includes the alternative, a reached incoming value at a join, or an
independently selectable returning clause. For the last case the producer's
entry dispatch must distinguish the inputs at this call. A shared return
that includes `:short` for other calls is insufficient. A non-returning
row covering the returning domain describes the catch-all, while a distinct
error variant remains an intentional input.

The check currently diagnoses source calls with one callee identity.
Protocol obligations, variadic arrows and unresolved alternatives require
other evidence. The existing source-owner restriction for joined runtime
library bodies applies. The warning does not alter entry dispatch, exception
delivery or inferred returns.
