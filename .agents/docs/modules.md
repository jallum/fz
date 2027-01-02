# Modules and Namespaces

A module is a unit of naming and definition. The module subsystem owns four
things: stable identity, the lifecycle a module passes through from a bare
reference to optional source plus optional callable interface, the namespace
chain that resolves names inside a scope, and how runtime-library modules enter
a compile. The end-to-end flow that drives these transitions is in
[`pipeline`](pipeline.md); this doc is the data model behind the definition
stratum.

## Identity is allocated on reference

Referencing a module or a function allocates a stable id immediately; defining it
later fills the state behind that id.

- `ModuleId` — `reference(name)` for a top-level/runtime module,
  `reference_child_module(parent, local)` for a nested one. `ModuleId::GLOBAL`
  (`0`) is the top-level scope. `ModuleMap` keys and retains the parsed
  `ModuleName`; an implementation is the module named `Protocol.Target`.
  Source boundaries survive reservation, definition, lookup, function
  denotations, and quoted references, which name a module by its atom.
- `FunctionId` — `reference_function(module, name, arity)`; generated lambdas get
  ids through `reference_generated`.
- `FunctionRef { module, denotation }` pairs a World-local module coordinate
  with the shared immutable `FunctionDenotation`. Its typed source origin owns
  semantic order; local ids key resolution and facts.

A function or module can be *referenced* without being *defined*: a placeholder
id exists, callers can name it, and the surface fills in when its source is
scoped. An uncalled definition stays a cold fact (see [`pipeline`](pipeline.md)).

## The module lifecycle

`ModuleState` is the slot behind a `ModuleId`. Source/body state and interface
state are separate concerns, so the slot may have either, both, or neither:

```text
Placeholder { interface? }             referenced, no source yet
Indexed { source, interface? }         source discovered during code indexing
Scoped { source, base, interface? }    a base namespace head has been chosen
Defined { source, base, interface }    the module body is published
```

A module's stage only moves forward for the same source: indexing a Scoped or
Defined module again from the source it already has (`ModuleState::reconcile`)
keeps the stage and reports no change, so a file's top-level walk that re-runs
after `ModuleDefined` does not un-define the module it was waiting on. A
different source starts the module over at Indexed.

`ModuleSource { code, parent, source, kind }` carries the source facts and
parent ownership edge. `ModuleMap` interns each module by its `ModuleName`, whose atom is the module's
identity in value position; consumers do not reconstruct it from parent and local display spellings.
`kind` is `Body`, `Protocol`, or `ProtocolImpl` (see
[`protocols`](protocols.md)). `ModuleInterface` is the module-owned callable
surface: exported callables are represented by `FunctionId`-backed entries plus
callable kind (`PublicFunction` or `Macro`) and variadic metadata.

Four jobs drive the transitions:

```text
index_code     parse a code contribution; discover_modules registers each nested
               module/protocol as Indexed, then publishes CodeIndexed
scope_code     pick the base namespace, run define_scope over GLOBAL, publish CodeScoped
define_module_interface
               publish an already-known interface for a module that may not have
               source/body state in this compiler run
define_module  scope the module body (or protocol surface) and publish ModuleDefined
```

`define_module` waits for what it needs and asks for it: a child waits on its
parent's `ModuleDefined` (or `CodeScoped` when the parent is global); a
not-yet-pulled runtime module waits on its `CodeIndexed` after
`ensure_runtime_module` submits its source. `define_module` also derives and
publishes `FactKey::ModuleInterface(module)` for source-defined modules.

`require` and `import` refuse a module defined inside the requiring scope's own
body (`World::module_defined_within`, checked in
`ScopeDirective::apply_require` and `apply_import`), as Elixir does: that module is not loaded until the scope that
defines it has finished. The diagnostic is `resolve/module-not-loaded` at the
`require`/`import` span. A module defined earlier outside the requiring
`defmodule` is required normally.

The body of a `def`, `defp` or `defmacro` is not the module's body
(`DirectivePlace`): a module nested above the function is loaded by then, so it
can be imported and required there. One nested below it is refused
(`World::module_is_written_after`), and so is one named in an attribute's value,
which the module's body runs. A definition a macro or an `unquote` wrote
follows the same rule: expansion leaves its inside as written, and the function
it defines expands its own body. Fixtures `02660` to `02663`.

A module cannot import or require itself, nor a module that encloses it, from
its body or from a function: neither definition has ended. The diagnostic is
`resolve/module-not-loaded`, with Elixir's text for each. Fixtures `02664` to
`02666`.

A struct of a module that is still being defined is refused the same way, with
Elixir's text (`cannot access struct M, the struct was not yet defined or the
struct is being accessed in the same context that defines it`) at the struct
literal. It applies to code the body runs while the module is defined: an
expression in the body (fixture `02634`), an attribute's value (`@doc` included), a `defstruct`'s fields, and a `fn` written
in any of them, whether or not the value is used. The module being defined
(`%M{}`, `%__MODULE__{}`) and one defined inside it (`%In{}`, `%M.In{}`,
`%__MODULE__.In{}`, an alias of it) are both refused
(`World::module_is_being_defined_in`, the nested half being
`module_defined_within`). `ScopeSession::refuse_structs_not_yet_defined` runs
first in `attribute_value` and `struct_def`, the two places publication hands
module-body code to the evaluator, so the refusal does not depend on anything
reading the value. `quoted_surface::written_structs` finds the literals and
patterns in the quoted code, skipping what a `quote` holds
(`visit_running_nodes`, which `mentions_unquote` shares). A `def`, `defp` or
`defmacro` head or body, a `@type`, `@spec` or `@callback`, a finished module's
struct, and `%Outer.A{}` in a sibling nested module's body are accepted. The
top level is a script, not a module body, so it is not checked. Fixtures
`02377` to `02379` hold these.

The important split is:

- `FactKey::ModuleDefined(module)` — local body/scoping readiness
- `FactKey::ModuleInterface(module)` — cross-module callable visibility

## Namespaces are a savepoint chain

Name resolution is an append-only chain. A `Namespace` is a `BindingId` — a
savepoint into `NamespaceStore.bindings`. Binding a name pushes a
`{ name, symbol, prev }` and returns the new head; lookup walks from a head
backward and the first matching symbol wins. A `NamespaceSymbol` is a `Module`,
`Function`, `Callable`, `Macro`, `Type`, or `Splice`. A `Splice` binds a name to
a quoted AST snippet that the macro expander substitutes in place when the name
is referenced — a generic primitive that binds a module's attributes (see "A module attribute" below).
A splice binding is interned by what its value says (`semantically_eq` at
`Horizon::Full`), not by the heap that holds it: binding a name to a rebuilt but
equal value on the same head returns the namespace bound before.

```text
bind(head, "add", Function(f))  -> head'      (a new savepoint over head)
lookup(head', "add")            -> Function(f)
bind(head, "t", Type(type_t))    -> head''     (type names use the same chain)
```

This is what lets a scope extend its parent's visibility without copying: a child
scope's base is its parent's head, and entering/leaving a scope is just choosing
which head to bind onto. Type lookups filter for `NamespaceSymbol::Type`, while
value/callable lookups filter for modules/functions/macros, so a type name and a
value name can share spelling without becoming one binding kind.

A `CallableName` asks the chain at most once. Its qualifier is a `ModuleTarget`,
so an alias path written in source (`Unresolved`) stays distinct from a module
named by its atom (`Exact`), which no alias in scope redirects, and `World::callable_name_qualifier` answers which
module a qualified name names. Nothing splits a rendered `Module.function`
string back into a module and a name: a callable that was already resolved
travels as the function itself.

## One answer to "which module does this name mean"

`World::resolve_module_name(head, path)` is the one answer, for every position
a module name is written in: a value, a struct, a call's qualifier, a capture,
the macro expander's remote-call check, a `defimpl`'s protocol and target, the
path an `alias`, `import` or `require` gives, and the prefix of a dotted type
(`Geo.Pt.t`). The rule is Elixir's:

- the first segment is looked up in scope `head`, and the remaining segments
  are walked from the module it binds (`alias Foo.Bar` makes `Bar.Baz` mean
  `Foo.Bar.Baz`; a nested `defmodule Inner` binds `Inner` in its parent);
- a first segment nothing binds means the name is the root module spelled
  that way. `Enum.count(x)` needs no alias, and a root `defmodule Geo.Pt` is
  reached by `Geo.Pt.f()` though nothing binds `Geo`;
- a path written from `Elixir` spells the module's atom, so it asks the scope
  nothing (`ModuleName::written_from_root`). Inside a module that binds
  `String`, `Elixir.String` is still the root `String`, and `Elixir` alone is
  the atom `Elixir`. `alias`, `import` and `require` read such a path the same
  way, and `require Elixir.A.B` binds no name. A declaration does too:
  `defmodule Elixir.Top` inside `M` defines `Top`, not `M.Top`, and binds
  nothing in `M`. No `alias` or `as:` can take the name `Elixir`
  (`resolve/alias-name`). Fixtures `02655` and `02656` pin these.

An `alias` is read in the scope above it, so after `alias Inner, as: I`,
`alias I.Deep` names `Inner.Deep`, and every member of `alias Foo.{Foo, Bar}`
is read before any is bound (fixture `02630`).

### A directive's target is code

The front door parses the target of `alias`, `import` and `require` as any
expression (`parse_directive`), and `ScopeForm::Directive` keeps it as written,
because what it names is known only in the scope it stands in.
`QuotedExpansionCtx::directive_in` expands it there and `read_directive` then
reads a `Directive`, whose modules are `ModuleTarget`s. A module body and a
function body take the same step. So a target can be:

- an alias path, which is not expanded but read in the scope above the
  directive;
- `__MODULE__`, or `__MODULE__.Inner`;
- an atom, `:lists` or `:"Elixir.M"`. `alias` then needs `as:` when no alias
  spells the atom (`resolve/alias-name`);
- a group, `Prefix.{A, B}`, which is one directive for each member;
- whatever a macro spliced there;
- in a function, `@attribute`. A module body has no value for it yet.

Anything else is `resolve/directive-target`, in Elixir's words. Fixture `02677`
holds the accepted forms, and
`a_directive_that_names_no_module_is_refused_in_elixirs_words` the refusals.

`__MODULE__` is the one exception to "adds nothing", and it is a binding like
any other: `World::scope_module` scopes a module (a `defmodule`, a
`defprotocol` or the module a `defimpl` defines) with `__MODULE__` bound to
itself (`namespace::ENCLOSING_MODULE`). A written module name that starts
with it, `%__MODULE__{}` or `__MODULE__.Inner.t()` in a type, therefore walks
the same first-segment rule, with no case of its own in type resolution. The
type parser reads `__MODULE__` as a first segment where a struct record
names its module. Inside a `defimpl` the enclosing module is the impl module
`Protocol.Target`, as in Elixir. `__ENV__.aliases` does not list the binding.
Outside any module nothing binds it, so the name is the unknown root module
`__MODULE__`.

### What a nested module sees

A `defmodule`, `defprotocol` or `defimpl` written inside a module sees what
that module imports, aliases and requires, and what is defined outside any
module. It does not see what the module keeps to itself: its functions, macros,
types and attributes, as in Elixir. `World::scope_module` is the one place a
module's scope is opened, and it opens it on the enclosing scope without those
(`NamespaceStore::without_definitions`), so no lookup has to tell them apart.
A bare `length(x)` in the nested module is therefore `Kernel`'s even when the
outer one defines `length/1` (fixture `02651`), and a bare call of a function
only the outer module defines is refused (fixture `02652`); `Outer.helper(x)`
names it.

The module a name is written inside adds nothing else: inside `defmodule Geo.Pt`,
`Pt` alone is the root module `Pt`, as in Elixir. A qualifier is therefore
always a module, defined or not. One nothing defines is reported when the wait
on its definition goes unanswered (`resolve/unknown-module`), not at
resolution; `lower/unbound` is for an unqualified name nothing binds.

## A module name is a value

In value position a module alias is an atom, as in Elixir. The decoder turns
`{:__aliases__, meta, [:Foo, :Bar]}` into `Expr::Alias(ModuleName)`, keeping
the segments it was written with. `World::module_alias_atom` answers which atom
that is: it resolves the alias through `resolve_module_name`, so a name the
namespace binds (`alias Foo.Bar, as: B` makes `B` mean `Foo.Bar`) gives its
target and any other name gives itself, and returns
`ModuleName::atom_name`, the full path under the `Elixir` root
(`Elixir.Foo.Bar`). Body lowering and guard reification both ask it, so `B` in
an expression and `x == B` in a guard are the same constant atom, typed as that
singleton atom. A name no module defines is still its atom: resolving it mints
a placeholder id and starts no module work. A qualified callee
(`Foo.Bar.f()`) reads the same segments as its `ModuleTarget::Unresolved`
qualifier.

## A module's atom

A module's identity is an atom, as in Elixir. `ModuleName` holds either an
alias path or a bare atom, and `ModuleName::atom_name` and
`ModuleName::from_atom_name` are the one mapping between module and atom, in
both directions:

| module | atom |
| --- | --- |
| `Foo.Bar` (an alias path) | `Elixir.Foo.Bar` |
| `:erlang` (a bare atom, `ModuleName::bare_atom`) | `erlang` |

An atom that starts `Elixir.` followed by a well-formed path is that path's
module. Any other non-empty atom is the bare-atom module of that name, so
`:Foo` is a module distinct from `Foo`. `Elixir.` followed by no path, or an
empty atom, names no module. A bare-atom module prints as `:erlang`
(`ModuleName`'s `Display` and `dotted`, which `parse_dotted` reads back).

`defmodule :name do ... end` parses to `defmodule` whose first argument is the
atom, and `parse_module_name` in `quoted_surface.rs` reads it as the bare-atom
module. Such a module is never nested under its parent and binds no alias in
the namespace; it is reached by its atom. `__MODULE__` in it is that atom.
Only `defmodule` takes a bare atom; protocols and implementations take alias
paths.

`lib/erlang.fz` defines `:erlang` with `float_to_binary/2`, which takes
`decimals: n` for an integer `n` from 0 to 253 and writes the float in fixed
notation (`fz_float_to_fixed_binary`, rounded from the exact value with a tie
going away from zero) and `[:short]`, which is `Float.to_string/1`'s shortest
round-trip text. Any other option or an out-of-range `n` has no clause.
It also defines `raise/3`, which raises `reason` again as the kind it is
given (`:error`, `:throw` or `:exit`) and ignores the stacktrace. `error/1` raises
`reason` with the kind `:error`, as `Kernel.panic/1` does (`01382`); `error/3`
is `error/1` with the argument list and `error_info:` options ignored.

The BIFs `json.erl` calls are source in the same module (`01813`, `01814`):
`element/2`, `binary_part/3` (a negative length counts back from the start; it is
guard-callable, as in Elixir),
`iolist_to_binary/1`, `iolist_size/1`, `integer_to_binary/1` and `/2`,
`atom_to_binary/2` and `binary_to_atom/2` (`:utf8`, `:unicode`, `:latin1`),
`is_map_key/2`,
`binary_to_float/1` and `binary_to_integer/1`. A call they cannot answer raises
`ArgumentError` listing every faulty argument as Erlang's error formatter does
(`is_map_key/2` raises `BadMapError`). `String.to_float/1`,
`String.to_integer/1` and `IO.iodata_to_binary/1` delegate to them as
Elixir's do. An iolist whose tail is a binary is handled by `iolist_to_binary/1`.

`lib/binary.fz` defines `:binary` with `at/2`, `compile_pattern/1`, `copy/1`,
`copy/2`, `match/2`, `match/3` and `referenced_byte_size/1`. `at/2` reads the byte with a
`<<_::binary-size(pos), byte, _::binary>>` match; a position at or past the end
raises `ArgumentError` with the message `argument error`, as OTP's BIF does.
`copy/2` is the extern `fz_binary_copy`, which builds
the result in one buffer; `String.duplicate/2` is `:binary.copy/2`. `copy`
takes a binary and `referenced_byte_size` takes any bitstring, as in OTP. A
subject that is not a bitstring, or a count that is not a non-negative integer,
raises `ArgumentError` with Elixir's per-argument wording; a bitstring whose bit
length is not a multiple of 8, given to `copy`, is reported as
`is a bitstring (expected a binary)` (`01338`). The specs name `binary` and
`bitstring`, so a call whose argument is proven to be something else is refused
at compile time; a value that may be a binary compiles and raises when it runs.

`match/3` takes a non-empty binary, a non-empty list of non-empty binaries, or
a compiled pattern. It tries each position of the scope from the left and, at
the first position where any pattern matches, answers the longest. A
`{:scope, {start, length}}` option limits the search; a negative `length`
counts back from `start`, and the last scope option wins. `compile_pattern/1`
answers `{:bm, patterns}` for one pattern and `{:ac, patterns}` for several,
the tags OTP's compiled patterns carry; `match` reads the pattern list out of
the tuple, so compiling saves no work. A bad subject, pattern or option list
raises `ArgumentError` worded per argument as Elixir words it (`02050`).

`lib/lists.fz` defines `:lists` with `reverse/1`, `reverse/2`, `duplicate/2`,
`map/2`, `foldl/3`, `mapfoldl/3`, `member/2`, `keyfind/3`, `keydelete/3`, `unzip/1` and `sort/2`, clause for clause as OTP's `lists.erl` writes them.
`sort/2` is OTP's merge sort with a function: `fsplit_1/6`, `fsplit_2/6` and their `_1` variants cut the list into
ascending and descending runs, and `fmergel/4`, `rfmergel/4` and the `fmerge2` and `rfmerge2` pairs merge them, so a
run of equal elements keeps its order and the function is called as many times as OTP calls it (`02072`).
`reverse/2`, `member/2` and `keyfind/3` are BIFs in OTP and are written in fz here;
`keyfind/3` raises the `ArgumentError` Elixir words per bad argument (`02061`), while
`keydelete/3` and `unzip/1` fail with `FunctionClauseError` naming `keydelete3/3` and
`unzip/3`, as OTP's private helpers do. `List.wrap/1` in `lib/list.fz` is Elixir's. `map/2` guards
`is_function(f, 1)`, and `foldl/3` and `mapfoldl/3` guard `is_function(f, 2)`; `duplicate/2` guards
`is_integer(n) and n >= 0`. The specs are OTP's, so a call whose arguments are
proven outside them is refused at compile time.

`lib/unicode_util.fz` defines `:unicode_util` with `cp/1` and `gc/1`, the next
codepoint and the next extended grapheme cluster of chardata (a binary, or a list
of codepoints, binaries and chardata, improper tails included). Both answer `[]`
for empty chardata and `{:error, rest}` when `rest` begins with a binary that is
not UTF-8; `gc/1` decides cluster ends by the same rules as
`String.next_grapheme/1`. Fixture 01944 compares every case against Elixir.

`lib/erlang_string.fz` defines `:string` with `take/2,3,4` and `next_codepoint/1`,
clause for clause as OTP's `string.erl` writes them, with the helpers they reach
(`take_l`, `take_lc`, `take_t`, `take_tc`, the `bin_search*` family, `cp_prefix`,
`equal`, `is_empty`). `next_codepoint/1` is `:unicode_util.cp/1`; the takes use
`:unicode_util.gc/1`, `:binary.match/2` over `:binary.compile_pattern/1`,
`:unicode.characters_to_binary/1` and `:lists.member/2`. OTP's `?ASCII_LIST`
macro is written out in each guard that uses it, and its `is_integer(x, 0, 255)`
is `is_integer(x) and x >= 0 and x <= 255`, which Elixir 1.19 on OTP 28 also has
to write. `:lists.member/2` (a BIF in OTP) is written in fz in `lib/lists.fz`.
Fixture 02060 compares every mode of `take` and `next_codepoint` against Elixir.

`lib/unicode.fz` defines `:unicode` with `characters_to_binary/1`, which OTP
implements as a BIF (`erl_unicode.c`) and fz writes as source. A first pass
refuses anything that is not chardata (`ArgumentError`, with the message
Erlang's error formatter gives); a second walks the data once, keeping the
tails of the enclosing lists on a stack and any bytes of a character a binary
left unfinished. It returns the binary, `{:error, encoded, rest}` or
`{:incomplete, encoded, rest}`; `rest` has the shape OTP gives: the data from
the failing element on, wrapped in the lists that held it and, when bytes were
left over, preceded by them. A binary too short to finish the leftover
character is appended to it unchecked, as OTP does, so such an error shows as
one bare binary. The spec admits an improper list only with a binary tail, so a
call proven to pass anything else is refused at compile time where Erlang
raises. `List.to_string/1` is built on it (`01959`).

`lib/maps.fz` defines `:maps` with `to_list/1`, `keys/1`, `values/1`, `put/3`,
`merge/2`, `from_list/1`, `iterator/1`, `iterator/2`, `next/1` and `fold/3`. `to_list/1`,
`keys/1` and `values/1` are each a single runtime walk of the map's entries;
`put/3` is the extern `fz_map_put`, in OTP's argument order
(`put(key, value, map)`); `from_list/1` builds through the extern
`fz_map_from_list` in one call (`Heap::alloc_map_from_pairs`,
`runtime/src/heap/map_from_pairs.rs`); and `merge/2` is
`from_list(to_list(a) ++ to_list(b))`. Each of `to_list/1`, `keys/1`,
`values/1`, `put/3`, `merge/2` and `iterator/1` raises `BadMapError` for a
non-map, behind an `is_map` guard (`merge/2` names the first argument that is
none).

`from_list/1` is OTP's `maps_from_list_1_helper` (`erl_map.c`): one pass checks
and counts the list, then the map is allocated once at its final size. Up to 32
pairs are sorted in a stack array and written as a flat map, with no malloc; more
are placed by key hash into a trie. A key repeated takes the value of its last
pair. The check happens before any element is judged, as in OTP, so a bad
element of an improper list reports the list: a non-list raises `ArgumentError`
"errors were found at the given arguments: 1st argument: not a list" (catch
sees `:badarg`), a list that does not end in `[]` "not a proper list", and a
proper list holding a non-pair a bare "argument error"
(`02173_a_list_with_a_non_pair_element_is_a_bad_argument_to_from_list_and_map_new_for_catch_and_rescue.fz`).
`Map.new/1` is `:maps.from_list/1`. A pair is any 2-tuple, however built
(`02260_a_two_tuple_is_a_pair_to_from_list_however_it_was_built.fz`).

`iterator/1`, `next/1` and `fold/3` are `maps.erl`'s clauses. An iterator is
the improper list `[0 | map]`: the number of entries gone past and the map.
`next/1` answers `{key, value, iterator}` or `:none`, and an iterator it has
already handed out, `{key, value, iterator}` itself, is its own next, so a walk
calls into the runtime once per batch and not once per entry. `fold/3` over a
map and an arity-3 function is `fold_1/4` over `next(iterator(map))`; over
anything else it wraps the walk in a `try` that tags a `next/1` failure with a
fresh `make_ref/0` and raises `BadMapError` for the third argument, as OTP does,
and a function that is not of arity 3 raises `ArgumentError`. Each `try` in `next/1` and `try_next/2` is
`catch :error, :badarg`, as in OTP. `to_list/1` of anything but a map is
`to_list_from_iterator/1` over `next/1`, in a `try` that raises `BadMapError` for the
argument, as OTP's.

`iterator/2` is `maps.erl`'s: `:undefined` is `iterator/1`'s `[0 | map]`; `:ordered`, `:reversed`
and a function of arity 2 are `[keys | map]`, where `keys` is `:lists.sort/2` over `keys/1` with
`:erts_internal.cmp_term/2` `=< 0` (the arguments swapped for `:reversed`) or with the function;
any other order raises `ArgumentError`. `next/1` on such an iterator calls `map_next/3` with the key
list, and a key the map does not hold raises `ArgumentError` there, as OTP does.

`lib/erts_internal.fz` defines `:erts_internal` with `map_next/3` in iterator
mode only, and `cmp_term/2`. `cmp_term/2` is the extern `fz_cmp_term` over `TermComparator::key_order_of`,
the order a flat map keeps its keys in: `-1`, `0` or `1`, an integer before a float, `1` and `1.0` distinct
(`02071`). Its `path` is the number of entries the iterator has gone past, not
the trie path OTP encodes; when `path` is a list of keys it is an ordered iterator's,
and `ordered_batch/3` looks up each of the first 32 keys in the map and ends the batch
with `[rest_of_keys | map]`, or `:none` when no keys remain. It calls the extern `fz_map_next_batch(map, index)`
(`Heap::map_batch`), which answers the `{key, value, next}` tuple of up to
`MAP_BATCH_LEN` (32) entries from entry `index`, each `next` the tuple holding
the following entry; the last one's is `:none`, or the improper list
`[index + 32 | map]` when entries remain. A map of 32 entries or fewer, and
every struct, is one batch. `map_next/3` answers `:none` for `path` equal to the
map's size and raises `ArgumentError` for a `path` that is not an integer from 0
to the size, a non-map, or a mode other than `:iterator`; the extern is only
called with an index below the entry count.

`Map.to_list/1`, `keys/1`, `values/1`, `put/3`, `merge/2` and `new/1` delegate
to `:maps`, as Elixir's `Map` does, and `Map.take/2` and `drop/2` build their
results through `from_list/1`. `Map.filter/2`, `reject/2` and `split_with/2`
walk with `:maps.iterator/1` and `:maps.next/1` and build their results through
`from_list/1`, as Elixir's do; each guards `is_map(map) and is_function(fun, 1)`.
`Map.delete/2` and `Map.get/2` raise
`%BadMapError{}` for a non-map, and every `Map` function that returns a map
says `:: map` in its spec.

`lib/bitwise.fz` defines `Bitwise` with `band/2`, `bor/2`, `bxor/2`, `bnot/1`,
`bsl/2` and `bsr/2` and the operators `&&&`, `|||`, `<<<` and `>>>`. As in
Elixir each delegates to the `:erlang` function of the same name; those
(`lib/erlang.fz`) are the typed clause families over `is_integer` heads that
call one `fz_op_b*` extern, as `Kernel.rem/2` and `Kernel.+/2` do. A guard may
call any of them, and native code computes them in place (`recipe.rs` rows; the
interpreter calls the runtime function). Each is `@doc guard: true`. A
non-integer operand raises `ArithmeticError`. Integers
are 64 bits wide: `bsl/2` and `bsr/2` raise `ArithmeticError` where Elixir would
grow a bignum, a result that needs more than 64 bits (`bsl(1, 63)`,
`bsr(1, -63)`). `bsl` by a negative count shifts right and `bsr` by a negative
count shifts left, as in Elixir (`01818`). `use Bitwise` and the deprecated
`~~~` and `^^^` are not defined.

## A call by name

`f(a)` always names the function `f/1`, as in Elixir, even where a variable
`f` is bound; the closure a variable holds is called with `f.(a)`. Body
lowering (`direct_callee`, `jobs/body.rs`) resolves a bare name as a function
without looking at the scope, and the scope walk (`jobs/scope.rs`) does not
count that name as a use of the variable, so `value = 3; value(1)` warns that
`value` is unused (`01781`).

## A call on a module value

`m.f(a)` whose base is not a module name is a call on the module the value
`m` holds. A field read is the same syntax without the call (`m.f`), and
`m.f.(a)` calls the closure that field holds. Body lowering emits
`LoweredTail::DirectCall` whose callee is
`DirectCallee::ModuleValue { module, function, struct_argument }`: the value
of `m`, lowered before the arguments, the name `f`, and the argument whose
`__struct__` `m` is, when the body says so. The module is not one of the
call's arguments.

Semantic analysis resolves the call from the type of `m`
(`jobs::semantic::resolve_module_value_call`, `module_value_receiver`). The
atoms in the type say which modules the value can be.

When the type lists its atoms, they are the modules. Each atom names a module
absolutely through `ModuleName::from_atom_name` and `World::reference_module`,
and `World::module_public_function` answers that module's public `f/n`; a
qualified callee in source asks the same method.

When the type holds atoms it does not list (`atom`, `any`), the value can be
any module a value can name. `World::nameable_modules` is that set, ordered by module name, so the
order of the callees and of the modules that lack `f/n` is a function of the
set's members and not of when each was noted: every
module whose source the compile has indexed (`source_publish::
publish_module_indexed`), every module a lowered body writes as a value, in
an alias or a struct (`Lowerer::name_module_as_value`), and the module of every
exception any program of the compile can raise (`World::note_raisable`, see
[exceptions](exceptions.md#what-a-handler-can-receive)). The set is the
fact `FactKey::NameableModules`, which the call reads whether or not it holds
anything yet. `nameable_module_callees` waits for each of those modules to be
defined, reads its `ModuleInterface`, and keeps the ones that have a public
`f/n`. It asks for no function body, so a module that lacks `f/n` is defined
for the call and none of its functions is compiled for it.

So every function such a call can enter is one of its targets, analysed with
what the call passes, as a direct call's callee is. A module that arrives in a
message needs nothing like the `UnseenCaller` rule a function value does (see
[semantic fixpoint](semantic-fixpoint.md)).

Each function is then resolved as any direct call is, and its targets carry
the atom that selects them in `CallTargetSummary.selector`. Every direct
callee is planned (`plan_direct_call`) before any is prepared
(`prepare_keyed_call`): preparing mints the callee's activation and waits on
its return, so a call that finds one callee unready prepares none, and no wait
stands without a row of the caller's behind it. A protocol callback among the
callees is resolved by `resolve_protocol_call` after the direct callees are
prepared; that call is all-or-none among its own targets, not with the
module-value call's other callees.

`m` is the module of one of the call's own arguments when the body reads it
from that argument's `__struct__`: `%m{} = s; m.f(s)`, `s.__struct__.f(s)`, or
the same through a `case` on a call's result. Body construction records that
argument's position in `struct_argument` (`jobs::body::record_struct_arguments`):
`m` and the argument come from one source (`origin_source_path` over
`collect_value_origins`), `m` one `__struct__` projection further in. Each
callee is then handed that argument narrowed (`narrow_input`, which protocol
dispatch also narrows its receiver with) to `Types::maps_naming` its selector,
so `Circle.area/1` is analysed on the `%Circle{}` of `Circle | Square` alone
and `KeyError.message/1` on the rescued `%KeyError{}` alone. A module that no
value of the argument names is no callee. A direct callee's surface keeps the
argument as the call holds it: the run-time choice reads `m`, and a narrowed
surface would test the argument's struct again after `m` named it. A protocol
callback's targets keep the surface they are chosen among by. The miss keeps
the unnarrowed arguments. Fixture `02533` pins both spellings on interp, run
and build, and its call-edge snapshot shows each `area/1` analysed on its own
struct.

The values no module claims are the receiver's type less the selectors. When
that is not empty the call has one more target, the miss:
`SelectedCallee::Undefined(UndefinedFunction)`, selected by that remainder,
with no activation and the return type `none`. It carries the function, the
arity and the atoms of the nameable modules that lack the function. The miss
goes through `call_destinations` as any target does and materializes as
`CallTarget::Undefined`.

| type of `m` | the call |
| --- | --- |
| one atom | one target: `CallDestinations::Direct`, and no read of `m` at run time |
| several atoms | one target per atom: `CallDestinations::Dispatch`, whose plan reads `m` as its first input |
| `atom`, `any`, or a listed atom joined with something that is no atom | a target per nameable module that has `f/n`, and the miss |
| a type holding no atom | compile error `type/module-value-call` |
| a listed atom naming no module, or a module without `f/n` | the compile error a qualified call to it gets (`resolve/unknown-module` for `:nosuch.thing(1)`) |

Both executors lower the miss as a raise that shows the value of `m`. Native
lowering (`NativeLowerer::raise_undefined_function`) ends the block in
`Term::RaiseUndefined`, whose codegen calls `fz_raise_undefined_function`; the
interpreter (`ir_interp::backend::raise_undefined_function`) calls
`failure::raise_undefined_function`. The runtime words the exception as Elixir
does:

| value of `m` | raises |
| --- | --- |
| an atom naming a module that lacks the function | `UndefinedFunctionError`, `function M.f/n is undefined or private` |
| any other atom | `UndefinedFunctionError`, `function :a.f/n is undefined (module :a is not available)` |
| `nil` | `UndefinedFunctionError`, `function nil.f/n is undefined` |
| a value that is no atom, `n > 0` | `ArgumentError`, `you attempted to apply a function on V. Modules (the first argument of apply) must always be an atom` |
| a value that is no atom, `n == 0` | `ArgumentError`, `you attempted to apply a function named :f on V. ...` |

An `UndefinedFunctionError` carries `module`, `function`, `arity`, `reason`
(`nil`) and `message`.

A module in a library file the compile never indexed is not nameable, so a
call that reaches it by a computed atom raises "is not available". A map given
such a module under `__struct__` is likewise no struct of it: it prints as a
map and reaches no `defimpl`. A nameable module is the struct it declares for
a map that names it while the program runs (see
[fact engine](fact-engine.md#root-local-struct-schemas)). With no
arguments and parentheses, `m.f()` on a map raises `ArgumentError`; Elixir
reads the field and warns.

A dispatch plan's inputs are the selector and then the arguments
(`CallSiteSummary::arity`). `BackendTail::DirectCall.selector` holds the value
of `m`; both executors read it for the plan and pass only `args` to the
target, so the arguments stay one-for-one with the callee's inputs.

The activation key keeps `m` whole (`jobs::keying`), so callers passing
different modules keep different keys and each key's call has one target.
`e.__struct__.message(e)` is this call: the `__struct__` field of a struct
type is one atom.

`apply(m, :f, [a, b])` is this call too. `Kernel.apply/3` (`lib/kernel.fz`) is
a macro that answers the remote-call node `m.f(a, b)` when the function is an
atom and the arguments are a list, both written at the call. Any other call of
it raises in the macro, and a macro's raise is a compile error at the call
(`lower/unsupported`).

Fixtures `00864` (one module), `00865` (several), `00867` (an atom made at
run time), `02596` (a module received in a message), `01851` (every miss) and
`00870` (`apply/3`) agree with Elixir on interp, run and build; `00866` and
`00871` are the refusals.

## Scoping a body

`define_scope` walks a scope's items in two passes so bodies can reference names
declared later in the same scope:

1. **Reserve.** Bind every local function (as `Function`/`Macro`), every noted
   `@type` name (as `Type`), and every child module / protocol name, so forward
   references resolve in both value and type positions.
2. **Apply, in source order.** Resolve `alias`, `import`, and `require`.
   An `import` or `require`, whatever it selects, waits on
   `FactKey::ModuleInterface(module)` and binds what the interface exports. A
   scope is walked again each time something it needs arrives, so a name must
   bind the same way on every walk: a binding that changed would change the
   source of each expression below it, those that already ran included
   (fixture `02627`). The prelude's `import Kernel, only: [...]` is the one
   exception. `Kernel` is defined on top of the prelude, so the prelude cannot
   wait for it and always binds `Callable` references that `Kernel`'s interface
   is expected to answer (`ScopeDirective::bind_expected_imports`).
   An import of a module the scope already imports replaces what the earlier
   one brought in (`NamespaceStore::replace_imports_of` pushes an
   `ImportsReplaced` entry, then the selected callables bind again), with one
   exception, which is Elixir's rule (`elixir_import.erl`, `import_selected`):
   `import M, except: [...]` with no `only:`, where the scope holds a live
   import of `M` (`NamespaceStore::imports`), binds nothing. It pushes one
   `ImportExcepted { module, name, arity }` entry per listed name
   (`ScopeDirective::except_from_standing_import`), and the live filter
   (`NamespaceStore::live`) drops a binding imported from `M` at
   that name and arity once it has passed such an entry. So the names leave
   what is imported, and a name the earlier import did not bring in stays out:
   after `import L, only: [a: 1, b: 1]`, `import L, except: [b: 1]` leaves
   `a/1` alone. Exceptions add up, and an `ImportsReplaced` for the module
   ends them. Each import binding records the arity its module exports it at,
   which is what the filter compares. An `except:` name the module does not
   export is accepted and leaves nothing out, as in Elixir
   (`elixir_import.erl`), and the standing-import form reads no interface.
   `require` also publishes the required module path into the lexical
   namespace so qualified remote macro calls can resolve the module name. For
   a dotted path such as `Foo.Bar`, the full path is made visible through
   `Foo`; the short name `Bar` still requires an explicit `alias`.
   Separately, `require` binds a required-macro entry in the lexical namespace
   for each selected remote macro `FunctionId` this scope may expand, and an
   `import` of a module (with or without `only:`/`except:`) makes all of that
   module's macros callable the same way. A visible module with neither still
   trips `macro/not-required`.
   A module or protocol declaration binds a name in its declaring scope as
   Elixir's `defmodule` does: a single-segment name binds itself; a dotted name
   nested in a module binds only its first segment, to the parent's child of
   that segment (`defmodule H.T` inside `M` defines `M.H.T` and makes `H.T`
   reach it); a dotted name declared at the root binds nothing, so `Geo.Pt` is
   reached only by its full path and `Pt` stays free for another module.
   Later jobs wait only when they need more than that placeholder:
   macro expansion waits for the provider interface when it must decide whether
   a reserved callable is a macro, and module-interface publication validates
   that each exact expectation was actually exported. Then define each reserved
   function and scope each child module onto the current head.

### One definition stands

The clauses of a function are one definition, wherever they stand in the body.
`read_surface` gathers neighbours of one name and arity into one form, and the
walk joins the forms. The
walk keeps, for each function of the module, a `LocalCallable`: its symbol, how
many of its definitions are reserved and not yet reached, how many a later one
has replaced, and where it stands (`Standing::NotDefined`, `Defined` or
`Overridable`). A defined or overridable function holds its `ReachedDefinition`:
the form, the scopes its clauses were reached in (`ClauseScopes`), what `super`
is in them and its owner module.
`reach_definition` applies the rules as the walk reaches each definition:

| The function is | Arrives | Result |
|---|---|---|
| not defined | a definition | defined |
| defined | `defoverridable name: arity` | overridable |
| overridable | a definition of the same kind | the new definition stands, and the mark is spent |
| defined | a definition of the same kind | its clauses join the function's, in the order reached |
| defined | a definition of another kind (`def`, `defp`, `defmacro`, `defmacrop`), or an `extern` on either side | `resolve/duplicate-function`, pointing at both |
| not defined, or overridable | `defoverridable` | `resolve/overridable` |
| overridable function | a macro, or the reverse | `resolve/overridable` |

`read_surface` also records, in `ScopeSurface::ungrouped`, each clause written
after another function's clause although an earlier clause of its own name and
arity exists. Only another function's clause separates clauses: a statement, a
macro call or an attribute between them does not, as in Elixir, where only a
stored definition moves the "last definition". `discover_modules` emits each
one as `resolve/ungrouped-clauses` through `emit_warning_once`, in Elixir's
words: "clauses with the same name and arity (number of arguments) should be
grouped together", or "clauses with the same name should be grouped together"
when the clause before it has the same name and another arity, followed by
`"def h/1" was previously defined (file:line)` for the first clause. Fixture
`01938` carries the warning text.

A definition with another of the same function still to come is recorded and
not published: its source is never noted, so nothing expands or compiles it.
The definition that stands is published once, and the interface is that
definition's, so a `defp` that replaces a `def` takes the function out of the
interface. A definition a macro expands to is counted when the macro's
fragment is reserved, which is when the walk reaches the macro call; a
replacement that arrives that way, after the default was already published,
replaces the published source.

A definition that replaces an overridable one sees it as `super`.
`publish_super` publishes the replaced definition as a private function named
the way Elixir names it, `name (overridable N)` with `N` counting the
function's replaced definitions, in the namespace and owner module it was
reached in. The replacing definition's namespace binds `super` to it, so
`super(args)` resolves as an ordinary local call, wherever it is written in
that definition, including in an `fn` and in a macro's expansion. A `super`
whose arity differs from the function's, or one written in a definition that
replaces nothing, resolves to nothing and is `lower/unbound`. Each override in
a chain sees the one before it. The replaced definition's source is noted;
like any function, nothing lowers it unless `super` calls it. The walk
publishes it when it reaches the replacing definition, from the same ground,
so its source is an output of that definition's derivation rather than a
derivation of its own (`LocalCallable::superseded`).

`defoverridable` is `ScopeForm::Overridable`, read by `build_form`. It takes
`name: arity` pairs. Fixtures `00872` and `01303` are the oracle fixtures;
`00874` and `00875` are the refusals.

### A bare name with two meanings

Elixir refuses a module that defines `f/n`, has an import of `f/n` from another
module in scope, and uses `f` bare inside a function
(`elixir_import:record/4` and `ensure_no_local_conflict/3`). fz refuses the
same module with `resolve/import-conflict`, "imported Kernel.node/1 conflicts
with local function", at the definition's name
(`World::definition_name_span`). The first failure ends the compile, so a
definition is reported once however many bare uses it has.

Resolving a bare name answers both meanings in one walk of the scope.
`World::lookup_bare_callable` returns a `BareCallable`: `reached`, the binding
resolution picks (the newest of exactly the asked arity); `imported_from`, the
module an `import` took it from; and `rival`, the other meaning the scope holds
for the same name and arity, `Rival::ImportFrom(module)` when a module's own
function is reached and `Rival::LocalDefinition(function)` when an import is.
`World::lookup_callable_namespace` is `reached` alone. `Kernel`'s own forms
have no function for a binding to name, so a reached local whose name and
arity `kernel_imports.rs` lists is set against `Kernel` when the scope's import
of `Kernel` brings the form in. The same walk answers that:
`NamespaceStore::bindings_of` shows a reader every live binding of a name and
returns an `ImportOf` for one importing module, which says whether the scope
imports the module and which arities of the name its live exceptions leave
out. `NamespaceStore::live` is the one filter for entries a later import of
the same module replaced or left out; `named_origins`, `bindings_of`,
`lookup_best_matching` and `imports` all read through it.

Which binding is newer depends on the order the source is written in. The walk
reserves every `def` a fragment writes before it applies the fragment's
directives, so an `import` is newer than a definition written below it, and
reaching a written `def` binds it again in front. Both bindings are in the
scope a function captures in every such order, so the refusal does not depend
on it. An `import` written below the function that uses the name is not in the
scope that function captured, and the use is accepted, as in Elixir.

`World::import_conflict` decides, from a `BareCallable` and the `BareUser`
(the using function and its module), whether the use is one Elixir refuses,
and `World::bare_use_refusal` builds the diagnostic. Three sites ask, each
where a bare name is first read for a function:

- `Lowerer::resolve_runtime_function`, for a bare call or `&name/arity` in a
  body;
- `resolve_guard_callee` (`jobs/dispatch.rs`), for a guard's callee;
- `QuotedExpander::refuse_import_conflict`, for a name lowering cannot answer
  for: one that reaches an imported macro, whose call is expanded away, and any
  bare call or `&name/arity` in a scope that has moved past the one the
  definition captured, after a body's own `import` or in a later clause.

Code a module body runs (an attribute's value, a statement, a struct's
defaults, an `unquote` fragment, a macro call among the module's items) never
calls the module's own definitions by a bare name: they do not exist yet, so an
import of the name answers, whether the definition is written above or below.
`World::module_body_scope` marks the scope of such code with
`Entry::InBodyOf(module)`, each lookup is told of the mark (`Met::in_body_of`),
and `lookup_bare_callable` ranks a definition `is_yet_to_be_defined` names below
every import. With no import of the name the definition is reached only to be
refused: a function as not available, a macro as `macro/own-module-item-call`.
Code outside any module runs in order and calls what is defined above it.
Fixture `02638`.

The exemptions are Elixir's. Code a module body runs (a definition-time
evaluator) is no function. Code outside any module has no module to refuse. A
module's import of its own function is the function, which is how `Kernel`
reaches its own names. A definition owned by another module than the user's is
not the user's module's to answer for. A local macro against an import is a
different Elixir error and is not refused here.

A definition that a macro call produces after the walk reached the using
function is in no scope that function captured: the scope reaches the import
and holds no rival. `import_conflict` then asks the module itself
(`FunctionMap::named` and the kind the definition declared) whether it defines
the name and arity. A function's body is expanded and lowered only after its
module is defined, since code that runs during the definition and calls into
the module is refused as a definition cycle, so every definition is declared
by then.

The same function reached only as `M.f(...)`, a local of another arity than
the import, and a local whose import `import M, except: [f: n]` left out are
accepted, as in Elixir. Fixtures `02396` and `00064` (refused) and `02397`
(accepted) hold this. Three exemptions have a fixture that is refused without
them: `02442` (a nested module reaching its parent's import), `02443`
(`Kernel` calling its own functions) and `02444` (a module body statement).
`02440` records that bare names used outside any module are accepted; a
definition outside a module is not Elixir, so no Elixir program is refused
without that exemption.

`World::callable_origins` is the walk behind `World::imports_named`, which
`quote` reads to record `imports:`. It answers, for each arity of a name in a
scope, every binding newest first as a `CallableOrigin`: `Local(function)` or
`Imported(module)`, with `Kernel` named for each table arity its import brings
in. An `import M, except: [f: n]` records `Entry::ImportExcepted` for each name
it leaves out, which the `ImportOf` of the same walk carries until an import
that replaces the module's bindings ends them.

Clauses of one function join across items, whatever stands between them and
whether they were written, expanded from a macro or made by an unquote fragment
(`ScopeSession::join_clauses`). Each clause is read in the scope it was reached
in, as in Elixir, where a clause is expanded as the module defines it. A
definition's source is a list of items, its clauses and their `@spec`s, and
`ClauseScopes` holds the namespace of the first item and each item from which
on the definition is in another one:

| Reader | Namespace |
|---|---|
| `expand_function_root`, for a clause | `ClauseScopes::at(item)`, with the first as the scope's `captured` namespace |
| contracts and type references, for a `@spec` | `ClauseScopes::at(SpecDecl::item)` |
| every job below expansion | `FunctionSource::namespace()`, the first |

Lowering reads one namespace for the whole function. A clause whose scope has
moved past it is the case a body already is after its own `alias` or `import`
(`World::is_rebound`; a module attribute does not count, because expansion has
already put its value where the read was): expansion writes each module it names as the
module's atom and each call lowering would miss as a remote call. A rescue head
takes such an atom as it takes an alias (`rescue_exception`).

A clause that joins a definition which replaced an overridable one sees the
same `super` as the clauses before it. A function whose clauses were written in
scopes that differ in more than attributes (`World::read_as_one`) is not read as
a type predicate, which is read from the source as written in one namespace;
calls reach it as they reach any function.

A definition is published when the walk has reached every one it reserved, so
written clauses are published once. One a macro adds after that publishes the
function again with every clause so far. Fixtures `01933` and `02589` hold the
join, and `00873` the refusal of another kind.

A `defstruct` form defines the module's `__struct__/0`. Written outside any
module (under `ModuleId::GLOBAL`, the one module with no name) it is refused
with `resolve/struct-outside-module` (fixture `02105`), as Elixir refuses it, so
every struct and every struct diagnostic names a module with a name
(`World::diagnosed_module_name`). The walk reserves it
with the body's other names and applies `def __struct__(), do: %__MODULE__{}`
(`build_struct_function`) where the form stands, through the path a written
`def` takes, so a module's own `__struct__/0` is another clause of it. Whichever
comes second matches nothing and is warned about (fixture `00881`). `Kernel.struct/1`,
`struct/2` and `struct!/2` (`lib/kernel.fz`) start from `module.__struct__()`,
a call on a module value, and replace the fields they are given with
`Map.replace/3` and `Map.replace!/3`. `struct!/2` on a module also takes the last
`:__struct__` pair of its fields: another module than the one named raises
`ArgumentError`, after any `KeyError` for an undeclared key; `struct/2` ignores
the pair. Fixtures `00880` and `01903` agree with Elixir on interp, run and
build.

A non-private function or macro becomes a `ModuleInterfaceCallable`; `defp`
functions stay callable in-module but out of the interface. A qualified call
`M.f(...)` resolves through `World::module_public_function`: once `M`'s
interface is known it answers from the interface, and a name the interface
does not export (a `defp` among them) is `resolve/unknown-import` at the call's
span; before then the call records an expectation that `define_module` checks
when `M` is defined. Fixtures `01300` (call after the module) and `01301`
(call before it) are the refusals. Non-global
modules that do not define `__info__/1` get a synthesized ordinary function
source for their callable interface. The pass returns the finished namespace head
plus the callable interface, which `define_module` freezes onto the module slot.

## Runtime library and the prelude

Runtime-library modules are not a special class. At construction the world
`reference`s each runtime module so its name is a stable id, but it does
**not** submit any source. The first real reference pulls the owning module's
source through `ensure_runtime_module`, which `submit_code`s it as ordinary code;
the same `index_code` / `scope_code` / `define_module` jobs handle it. Runtime
registration happens before named-parent resolution, so a dotted runtime module
such as `String.Chars` owns and indexes its own source instead of waiting for
its ordinary `String` parent.

A runtime module is registered in one place: its `RuntimeModuleSource` entry in
`src/modules/runtime_library.rs`, which names the file under `lib/`. The
prelude binds no name for it: `OptionParser.parse/2` in user code names the
root module `OptionParser` as any unbound name does, and the first call pulls
the source. `lib/elixir_quote.fz` defines `:elixir_quote`, the functions a spliced `quote` calls
(`list/2`, `tail_list/3`). A module named by a bare atom (`:erlang`, `lib/erlang.fz`) has the
registry name `":erlang"`: `:erlang.f(x)` names its module by the atom, and
the first call pulls the source like any other runtime module.

The one place the bootstrap is special is *reading*: `is_bootstrap(code)` (the
prelude plus the runtime modules) is read canonically — definition heads are parsed as
definitions rather than macro calls — because the macros that implement def-heads
are defined in the bootstrap and cannot be bounced through. Everything else is
ordinary user source; see macro-expansion.md.

The prelude (`runtime.fz`) is scoped first as ordinary code: when `scope_code`
sees the prelude it scopes from an empty namespace and saves the resulting head
as the prelude head; every other code contribution then scopes from that head
(and waits on the prelude's `CodeScoped`). So default visibility is a saved
namespace head, not a compiler phase.

Root submission does not force that prelude work by sweeping all code. A root
waits for its entry function facts; the function-source demand selects the
indexed code surface that can publish that entry, and that code's `ScopeCode`
is what pulls `CodeScoped(runtime_prelude)` if needed. The ownership chain is
therefore root -> entry fact -> candidate source surface -> prelude namespace,
never root -> every code contribution.

There is no `.fzi`/`.fzo` store and no separate-compilation sidecar: a program's
module world is the source it submits plus the runtime-library source pulled on
demand. A user module is present only when its source was submitted.

## Where it lives

```text
identity.rs    ModuleId / FunctionId / FunctionRef, ModuleState, ModuleSource,
               ModuleMap, FunctionMap
module_interface.rs
               ModuleInterface, callable entries, exact expectations, ready/pending queries
namespace.rs   NamespaceStore, BindingId (Namespace), NamespaceSymbol
runtime.rs     bootstrap — reference runtime module names; pull source lazily
jobs/source.rs index_code / scope_code / define_module / define_scope / discover_modules
```

## Proof gates

```text
cargo test --lib compiler2::world_test
cargo test --lib compiler2::namespace_test
cargo test --lib compiler2::drive_test::a_call_on_one_module_is_a_direct_call_keyed_by_the_module
cargo test --lib compiler2::drive_test::a_call_on_one_of_two_modules_dispatches_on_the_module_and_passes_only_the_arguments
cargo test --lib compiler2::drive_test::a_replaced_definition_is_never_noted_and_the_interface_follows_the_one_that_stands
cargo test --lib compiler2::drive_test::compiler2_submit_root_pulls_scope_and_seeds_entry_semantics_without_warming_foo
cargo test --lib compiler2::drive_test::compiler2_enum_reduce_selects_list_protocol_impl_and_callable_reducer
```

## A module attribute

`@name value` is a `ScopeForm::Attribute`, ordered among the module's forms.
The value stands beside the name, where a call to `name` would take an
argument (`at_attribute_value` in `frontdoor.rs`): `@a -1` and `@a [:k]` set
`@a`. Anything else reads it, as in Elixir: `@a` alone on its line, `@a - 1`,
`@a[:k]`, `@a.k`. Such an item is an expression, and never takes the next line
as its value. Fixture `02579` holds this.
`@spec` attaches to the next function, past whatever code stands between them,
`@type` is a `ScopeForm::Type` and `@callback` a `ScopeForm::CallbackSpec`, in order
among the module's forms, and any other name is a value attribute, `@doc`,
`@moduledoc` and `@typedoc` among them. The documentation attributes take any expression: a heredoc, a sigil, a
`<>` concatenation, another attribute, a bracketless keyword list
(`@doc since: "1.0"`), `false` and `nil` all work. The value must be a binary,
`false`, `nil` or a list, or the definition is refused with
`lower/invalid-documentation`, which shows the value as `inspect/1` gives it
(fixture `02669`); the compiler keeps no documentation text. A
keyword list adds metadata and is not what the attribute reads as.

`@doc` belongs to the next definition of any kind or the next `@callback`, and
`@typedoc` to the next type: `ScopeSession::take_pending` unbinds it once what
takes it is reached. So a definition's first clause reads its `@doc` and nothing
after that clause does (`ScopeSession::leave_doc_behind`). Nothing takes
`@moduledoc`. The walk warns in Elixir's words when one of the three replaces one
nothing read (`lower/redefined-doc`), when a private definition or type takes
one (`lower/private-doc`), and when a module ends with a `@doc` or `@typedoc`
nothing took or read (`lower/unattached-doc`). `PendingDocs` keeps the code that
could have read one, and searches it only when a warning depends on the answer.
Fixtures `02623`, `02624` and `02676` hold this.

`ScopeSession::apply_attribute` binds
`"@name"` as a `Splice` to the value's quoted code: a written literal is its own
code, and an expression that computes runs once, while the module is defined,
through the definition-time evaluator with `Macro.escape/1`
(`src/compiler2/definition_time.rs`), so it sees the attributes set above it.
Every definition after it records that namespace, so `@name` in its head, guard
or body reads the value nearest above the definition, as in Elixir. The
expander rewrites the read `{:@, _, [{name, _, nil}]}` to that splice; a read
of an attribute never set warns `lower/undefined-attribute` in Elixir's words
and reads `nil`. A macro's quoted `@name` is read in the module the macro
expands in. A nested module, or a `defimpl`, sees the aliases and imports of
the module around it but none of its attributes: its scope starts without them
(see *What a nested module sees*).
Fixtures `01785`, `01786` and `02588` hold these.

What counts as written is decided by `written_literal` (`quoted_surface.rs`),
for an attribute value (`is_written_literal`) and a `defstruct` field default
alike. An alias whose first segment is code, `__MODULE__.Inner`, is not
written, however deep in a list, tuple or keyword it stands (`mentions_code_alias`,
which skips what a `quote` holds): the value runs through the evaluator, which
expands the alias to the module's name, whether or not that module exists.
Fixture `02386`.

