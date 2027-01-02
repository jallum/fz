# Protocols

A protocol is a typed compiler fact, not a generated dispatch module. It bundles
two things:

- a **callback surface** — the function names and arities an implementation must
  provide;
- a **domain type marker** — `Protocol.t(...)`, the protocol-owned opaque type
  name specs can refer to without depending on the current impl set.

fz keeps Elixir's source shape (`defprotocol` / `defimpl`, plus a convenience
module like `Enum`), but the semantic object is a registry fact. The pieces:

- `ProtocolCallback` / `ProtocolImpl` (`src/compiler2/protocol.rs`) — the owned
  facts: which protocol a callback belongs to, and a protocol's per-target impl.
- `ImplTarget` — the module a `defimpl` is *for*, mapped to a concrete type when
  dispatch is checked.
- `resolve_protocol_call` (`jobs/semantic.rs`) — selects the impl at a callsite
  from receiver type facts.

## Source contract

```fz
defprotocol Enumerable do
  @spec reduce(t(a), b, (a, b -> {:cont, b} | {:halt, b})) :: any when a: var, b: var
  def reduce(enumerable, acc, reducer)
end

defimpl Enumerable, for: List do
  def reduce(list, acc, reducer), do: List.reduce(list, acc, reducer)
end
```

A protocol body is a module body. `ScopeSession::publish_protocol`
(`compiler2/source_publish.rs`) walks it as `publish` walks a module's, so an
attribute's value is evaluated and checked, and aliases, imports, statements,
types, a struct, private functions and macros mean there what they mean in a
module. What it adds is the protocol: `t` and `t(a)` are declared before the
walk, each unless the body declares its own, and a `def` is a callback
(`ScopeForm::Callback`), which needs at least one parameter and accepts neither
a body nor a guard. As in Elixir, a `@doc` no callback follows is no warning in
a protocol. Fixtures `02625` and `02626`.

An implementation body is a module body. `ScopeSession::publish_protocol_impl`
(`compiler2/source_publish.rs`) walks it as `publish` walks a module's, so
whatever a module may write, an implementation may: attributes, aliases,
imports, macros, modules, private functions, `defoverridable`, statements. What
it adds is the protocol. `@protocol` and `@for` are bound before the walk, and
after it the public functions are keyed by the protocol's callbacks
(`define_protocol_callbacks`). Fixtures `02620` and `02621`.

`defprotocol Enumerable` publishes a first-class namespace at its lexical path
(a root declaration publishes `Enumerable`, not `Enumerable.Enumerable`). It owns
the required callback names/arities and their public specs. `defimpl` declares
the protocol, the target, and the callback bodies; the callbacks lower into the module
named `Module.concat(protocol, target)`, as in Elixir. `defimpl Enumerable, for: List`
is the module `Enumerable.List`, and `defimpl A, for: B.C` is `A.B.C`, whose atom
is `Elixir.A.B.C`. A module's name is its identity and its atom: calling the atom,
`apply/3`, `__MODULE__` and `__CALLER__.module` all reach this one module. Defining
a module name twice (an impl whose concatenated name equals a `defmodule`, or two
impls that concatenate alike) is a redefinition: the compiler warns `redefining
module A.B.C` (`resolve/module-redefined`) and keeps the later definition in source
order, as Elixir does.

The protocol and the target are each written as an alias path, as `__MODULE__`
with any `.Inner` after it, or as an atom (`parse_module_reference`). Without
`for:` an implementation is for the module it is written in, so a `defimpl`
outside any module needs one (`resolve/implementation-target`). Both names
resolve in the scope the `defimpl` stands in. `register_protocol_impl_providers`
finds the implementations of a module that has not been defined yet, and starts
from the scope that module's body starts in (`World::body_scope`). Fixture
`02678`.

An impl body's `@type`, `@typep` and `@opaque` declarations are declared in the
impl module (`Proto.Target`), the way a module body's are: the impl's own `@spec`
names them bare, another module names one `Enumerable.List.t()`, an unknown type
in one is a `resolve/type-alias` error, and `%__MODULE__{}` in one is
`resolve/not-a-struct` when the impl module has no `defstruct`. Fixtures `02371`
and `02372`.

The runtime library follows Elixir's split: `Enumerable` is the protocol; `Enum`
is the convenience module users call. Low-level control tuples
(`{:cont|:halt|:suspend, acc}`) stay on `Enumerable.reduce/3`; `Enum.reduce/2,3`
returns plain accumulator values.

`MapSet` (`lib/map_set.fz`) is a struct whose `Enumerable` and `Collectable`
impls sit beside it; its `reduce` walks `MapSet.to_list/1`.

`Collectable` is the mirror protocol, in `lib/collectable.fz`, with impls for
`List` and `Map`; `MapSet`'s impl sits in `lib/map_set.fz`. Its one callback
`into/1` returns `{initial, collector}`; `Enum.into/2,3` calls
`collector.(acc, {:cont, x})` per element and then `collector.(acc, :done)`.
The reduction runs under a `try`: when it raises, throws or exits, the
collector is called as `collector.(initial, :halt)` and what was caught goes
on with its own kind through `:erlang.raise/3`. A `for ... into:`
comprehension expands to the same form.

## The owned facts

`World` carries these protocol facts:

- **`ProtocolCallbackMap`** — `function -> ProtocolCallback { protocol }`.
  `define_protocol_callback` fills it while indexing a `defprotocol` surface, so
  a callback function knows the protocol it answers to.
- **`ProtocolImplMap`** — `ProtocolImplKey { protocol, target } -> ProtocolImpl`,
  where a `ProtocolImpl` maps each `(name, arity)` to a
  `ProtocolCallbackImpl { function, owner_module }`. `define_protocol_impl` fills
  it while indexing a `defimpl`.
- **`ProtocolDispatchMap`** — `protocol -> ProtocolDispatch { arms }`, derived
  from the impl registry. Protocol definition publishes the empty dispatch fact;
  each `defimpl` revises this dispatch fact and only this dispatch fact. An
  implementation that writes out every function it defines revises it before its
  body runs (`publish_callbacks`), so an attribute in it can call the
  protocol for a value another implementation takes (fixture `02635`). One whose
  body holds a macro call or an `unquote` fragment, either of which can define a
  callback, revises it once the body has run. Either way the answer
  leaves out what the values the body computed came from, as every answer of a
  scope walk does ([`fact-engine`](fact-engine.md#the-publisher-is-the-jobs-derivation)),
  so a call of the protocol in the body, or a function named by such a call,
  does not have the implementation wait on itself (fixture `02639`).
- **`ProtocolImplProviders`** — the scope-tier discovery surface:
  `protocol -> [(target, impl_module)]`. `register_protocol_impl` records an
  entry per `defimpl` while scoping (no body defined yet). It is the *only* way
  dispatch finds an unloaded impl: a receiver with no arm demands
  `DefineModule(impl_module)` for each overlapping target. A `defimpl` is
  thus independently demandable — its lexical host is never the unit of demand.

`protocol_callback(fn)` answers "is this function a protocol callback?". It reads
the registry, and `derived_protocol_callback` covers two cases the registry does
not hold explicitly: a runtime-library module whose interface declares the
callback, and a function in a module indexed as `ModuleSourceKind::Protocol`.
That is how runtime protocols such as `Enumerable` are recognized without a
user `defprotocol` in the program.

## Implementation targets

An `ImplTarget` is a module identity, never a display string. Builtin targets
are exact top-level source names and map to their concrete value family:

```text
List -> any_list()   Integer -> int   Float -> float   Atom -> atom
BitString -> bitstring   Map -> plain_map
```

`plain_map` is the maps that name no module (`map_top \ %{__struct__: atom}`),
so the `Map` impl takes no struct and a struct's own impl is found first.

A qualified name such as `X.List` is a nominal target unless its own
`StructDefined` fact supplies a struct; sharing a final segment with a builtin
does not classify it as that builtin.

A named source struct (e.g. `Range`) maps to the record whose `__struct__`
field is the module's atom beside its declared fields. That field keeps it
disjoint from a plain map with identical fields and from every other struct. A target
with no `StructDefined` fact remains `OpaqueTag::ProtocolTarget(ModuleName)`
in the existing opaque set algebra. Ordinary named opaque spellings cannot
manufacture protocol targets. Runtime predicates project the typed target
name directly, without recognizing a string prefix.

A struct target names the struct and nothing about its field values: every field is
`any`, whatever the module's `@type t` declares. As in Elixir, an impl is chosen by the
struct's name; `@type t` is documentation and is never a proof about run-time values.
A receiver's precise field types reach the impl from the caller's evidence, through
the intersection with the target.

## Dispatch is receiver/target overlap selection

A protocol callsite is an ordinary call whose callee is a protocol callback
function. When `resolve_function_call` sees `protocol_callback(fn)`, it hands off
to `resolve_protocol_call`, which selects an implementation from the receiver
type — the first argument:

```text
receiver = input_types[0]
for each registered (protocol, target) impl whose target overlaps receiver:
    wait until its impl module is defined
then, for each registered (protocol, target) impl:
    if runtime_type_predicate(receiver) overlaps runtime_type_predicate(impl_target_ty(target))
       and intersect(receiver, impl_target_ty(target)) is non-empty
       and it has this callback:
        collect it
exactly one match  -> activate that impl callback as an ordinary call
                      (the protocol callsite becomes a direct call to the impl)
no match           -> the call only raises: no implementation can take this receiver
many matches       -> every match is activated; the callsite dispatches among them
```

A target is a struct once its module is defined and declares one
(`classify_impl_target` reads `StructDefined`). A receiver given its module
while the program runs reaches the struct targets the program can name: the
backend defines each module whose atom a body writes, and every nameable
module where the program makes an atom from text (`struct_candidates`); each
definition revises `StructDefined`, and the callsite is resolved again with
the struct target among its arms.

The values the receiver type allows beyond the union of the matched targets are
the call's remainder. A non-empty remainder gives the callsite a `LastResort`
(`CallSiteSummary::last_resort`, `LastResort::protocol_undefined`): the call is
a decision even with one match, so it tests its receiver, and a receiver no
implementation takes raises `Protocol.UndefinedError` on every path. A receiver
that overlaps no implementation at all is the whole receiver as remainder: the
summary has no target, the plan has no arm, its first input is demanded whole
for the raise, and the call returns bottom. `Enum.map(5, f)` compiles and
raises, as it does in Elixir. The message
is Elixir's: `protocol P not implemented for <kind>`, a blank line, `Got value:`,
a blank line and the inspected value indented four spaces. The kind is
`Integer`, `Float`, `Atom`, `List`, `Map`, `Tuple`, `BitString`, `Function`,
`PID`, `Reference` for a reference or a resource, or `<Module> (a struct)`.
`runtime::any_value::debug::kind_name`
answers it for the interpreter and compiled code alike. A callsite with an empty
remainder carries no last resort.

The runtime-predicate check is what keeps runtime identity authoritative. A
named struct is a map that names its module and a plain map names none; the
`Enumerable` impl for `Range` therefore does not overlap the `Map` impl just
because the two record shapes have fields. A receiver typed `any` is tested at
run time by the module it names, in either layout, so a struct grown by
`Map.put` still reaches its struct's impl.

Selection is lazy about impl code, and there is a single discovery path: the
**provider index** (`ProtocolImplProviders(protocol)`). Scope time records every
`defimpl` as a `(protocol, target) -> impl_module` entry — built-in impls
co-located with the protocol's own source, and impls in a module the program
never reaches by name, or in the body of another `defimpl` nothing has needed
yet (fixture `02631`), alike. Before reading the dispatch's arms, the job reads
that index and waits on `ModuleDefined(impl_module)` for every target the
receiver overlaps by the same runtime-predicate-plus-intersection test, so the
arm set it then reads is complete. The wait does not depend on whether some arm
already matches: a receiver typed `any` (a `Map.put` result, whose spec says
`any`) could be a value of any implementing type, and each impl it could reach
must be compiled for the runtime dispatch to find it. The impl is the unit of
demand, not the arbitrarily-named module it sits inside, and its lexical host is
never pulled. The scan that records it reads the protocol's and target's names
through the `alias`es and `require`s written above the `defimpl`, in order
(`ScopeDirective::bind_module_names`). The index is read unconditionally, so a `defimpl` scoped later
re-wakes the callsite. There is **no** receiver-type module-name scan: a protocol
call always names the protocol, and that reference scopes its co-located
`defimpl`s, so built-in impls ride in on the protocol. A
single match activates `selected.function` through the ordinary call path — so a
known list receiver at `Enumerable.reduce/3` resolves to the List impl callback
(displayed `Enumerable.List.reduce/3`), and the callsite summary identifies that
concrete callee, no stub and no runtime
lookup table.

## The domain type

`Protocol.t(...)` is a declaration-owned opaque marker. Its declaration carries
its own `NominalKind::ProtocolDomain`, distinct from a user `refines`/`opaque`
`@type` — resolving it mints a pure nominal tag with no inner structure,
`OpaqueTag::ProtocolDomain(protocol)`, never a value's structural brand. Protocol
publication notes `t/0` and `t/1` as normal type declarations; `DeriveTypeDef`
resolves them only when a consumer demands their `TypeDefined` fact. `t/1` keeps
its formal parameter, but the resolved hard type is the same interned marker as
`t/0`; the impl set never widens or revises the type fact.

This keeps the type layer separate from the dispatch layer. A protocol marker is
not a dispatch matrix and is not the union of known implementations. Runtime
dispatch still matches the receiver against implementation-target types directly
inside `resolve_protocol_call`.

Function contracts classify protocol-domain obligations from this resolved
marker, after aliases and bounds have become hard `Ty` values. The durable key is
the marker's protocol `ModuleName`, wrapped as `ProtocolDomainObligation`.
`collect_spec_references` remains a source-publication dependency/wait tool; contract
enforcement must not rewalk source refs or enumerate protocol implementations.

The marker is the obligation, not a set of values: refining a call reads each
contract arrow's structural surface, where the marker is `any`
(`Types::structural_surface`; see `specs.md`).

## Callback surface vs domain

The two are checked in different places. The **callback surface** is the public
functions: every callback the protocol declares must be a `def` of the impl at
the same `(name, arity)`. One that isn't warns under `protocol/missing-callback`,
in Elixir's words, naming the arity the impl defines instead when the name exists
at one. An impl whose body writes every definition out is checked when its
`defimpl` is registered, against its indexed surface, so it is checked whether or
not the program reaches it. An impl whose body holds a macro call or an unquote
fragment says what it defines only once it is defined, and is checked then
(fixture `02622`); one the program never reaches is not. An
impl callback the protocol never declared passes silently; nothing checks for
those. An impl's own `@spec` is never checked against the protocol's `@spec`:
when both declare one for the same callback, fz does not compare their arrows,
and neither does `elixirc`.

This check does not require the protocol to already be indexed at the point the
`defimpl` is registered -- it waits for the protocol's file to index, however
many other files come first, rather than skipping the comparison. A `defimpl`
naming a protocol nothing anywhere ever defines never gets a surface to wait
for; that settles into `resolve/unknown-module` at the `defimpl`'s own line
instead of leaving the wait stuck forever.
The **domain type** is a normal `TypeDefined` dependency: consumers that mention
`P.t(...)` demand `DeriveTypeDef(P.t)` and read the protocol-owned marker. It is
not revised by `defimpl`.

## Where the facts live

```text
source_publish.rs    publish_protocol walks a defprotocol body; apply_callback
                     records each callback (define_protocol_callback)
source_publish.rs    register_protocol_impl (scope tier) hoists each defimpl to a
                     ModuleSourceKind::ProtocolImpl source for the module named Protocol.Target
                     (World::reference_protocol_impl_module), records the impl in
                     the provider index, and warns on a missing callback
                     (declared_callbacks and warn_missing_callbacks, reading
                     World::protocol_callback_surface). The protocol may not be
                     indexed yet -- true whenever it lives in a different file, a
                     library protocol most of all -- so this waits on
                     ExecutionContext::wait_for_module_indexed(protocol), the same
                     escalation Job::DefineModule climbs for any other unresolved
                     module, and runs again once the protocol's surface exists. A
                     protocol name nothing ever defines settles into the ordinary
                     "module is not defined" diagnostic, at the defimpl's own span
                     (register_protocol_impl notes that reference expectation up
                     front); publish_protocol_impl_surface (define tier, run by
                     DefineModule(impl_module)) publishes the impl as a module and revises
                     the dispatch fact
compiler2/protocol.rs  the ProtocolCallback / ProtocolImpl fact shapes + maps;
                     ProtocolDomainObligation, keyed by the protocol's ModuleName
compiler2/resolve.rs  NominalKind::ProtocolDomain mints the domain marker tag
world.rs             define/read protocol facts; impl_target_ty;
                     protocol_impl_providers (the discovery surface)
jobs/semantic.rs     resolve_protocol_call — the receiver-subtype selection above
```

## Proof gates

```text
cargo test --lib compiler2::semantic_analysis_test::compiler2_protocol_impl_resolves_to_owned_module_not_host
cargo test --lib compiler2::semantic_analysis_test::compiler2_root_colocated_protocol_impl_registers_on_scope
cargo test --lib compiler2::drive_test::compiler2_protocol_domain_marker_stays_type_owned_while_dispatch_revises_when_impls_land
```
