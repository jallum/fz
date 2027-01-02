# Quoted Source

`src/compiler2/source.rs` is the compiler2-owned quoted-source substrate.

## Source Identity And Provenance

`SourceOwner` identifies one logical publication slot. Ordinary named and
unnamed submissions and compiler-owned preludes each receive a distinct owner;
runtime modules reserve their owners before their source is demanded. A
reserved owner has no source version yet.

`SourceVersion` identifies one exact immutable name/text entry in `SourceMap`.
Equal name and text are one entry: `SourceMap::add_code` returns the version
already holding them, so submitting text that is already there (unchanged, or
an edit reverted) gives every span the version it had before. Owners stay
distinct per submission; only the version is shared. That makes each lowered
body, and every fact built from its spans, compare equal to the one already
published, so an unchanged file moves none of its facts.
`CodeMap` holds the owner state and its optional version, but does not copy the
name or text. Materializing a reserved owner adds its text to `SourceMap` and
records the resulting version in the same owner slot. The current ingestion API
creates each ordinary owner together with its version; source replacement is
not exposed.
The front door receives that map and version and reads the registered name/text
directly, so callers cannot pair a version with different source bytes.

Jobs and declaration provenance use `SourceOwner` because they publish for a
logical source. Tokens, diagnostics, and quoted AST metadata use
`SourceVersion` because their byte ranges belong to exact text. Macro results
keep each node's original version independently—quoted nodes retain the macro
definition version while an unquoted subtree retains the caller version—and
keep the lexical publisher's owner separately. A quoted graph remains owned by
its `QuotedSourceRoot`; it is never assigned a synthetic whole-graph version.

A generated lambda's diagnostic `Span` remains exact node provenance, separate
from its code/capture identity. Final quoted-function decoding assigns each
lambda a typed `LambdaOccurrence` in its existing recursive traversal. Immutable
AST clones preserve that occurrence through lowering. The function interner
combines it with its owner's shared `FunctionDenotation`; compiler type ordering
and runtime closure comparison read that same immutable denotation. Two
source-less or same-definition-site macro expansions therefore remain distinct
without making byte ranges, `SourceVersion`, or rendered labels semantic
authority. See [`canonical-form`](canonical-form.md#canonbackendprogram).

## What It Owns

- One source graph lives on one Fz `Process` heap, carried as runtime-shaped
  values only: atoms, lists, tuple structs, maps, and bitstrings.
- A source root is a `Stored` (a word and its kind) over that heap: a heap
  object's pointer under its kind, or a number, atom, boolean or nil as itself.
  A bare number is never boxed on the heap.
- The durable source key is `{heap, root}`:
  `QuotedSourceKey { heap_id, root }`.
- Structural comparison is separate:
  `QuotedSourceRoot::semantically_eq(&other, Horizon)` — a two-sided structural
  walk over both graphs that fast-fails at the first difference. No canonical
  rendering or digest is ever materialized.
- Maps keep the heap's published order: strict structural key order up to 32
  entries, hash-trie node order above. Quoted construction calls the one
  runtime publisher; reads use stored entries directly (`map_entries_stored`
  walks a trie once), with no compiler sort and no dependence on the order. Independently allocated equal composite
  keys occupy one entry, so structural addresses do not depend on allocation.
- Quoted equality erases diagnostic metadata: a `{:__fz_span__, _}` element of
  a list is not compared, wherever the list is, including metadata nested
  inside composite map keys. Runtime map order includes that data, so it
  cannot order this different relation; semantic map equality retains content
  matching without adding another sort or comparator.
- Tuple arity comes from the struct header (`StructShape::Tuple`), and a
  named struct's identity is its schema's module, compared by module because
  schema ids belong to one process's registry.

## Why The Split Matters

- `{heap, root}` answers "which quoted source root is this?"
- `semantically_eq` answers "do these roots contain the same source shape?"
- A rebuilt equivalent graph on a different heap gets a different key but
  compares semantically equal — atoms compare by rendered name, not id, so the
  walk is cross-heap stable.
- `Horizon` selects how deep the comparison descends:
  `Horizon::Full` compares to the leaves (function identity — the body is part
  of the definition), `Horizon::Surface` skips each `do:` body (module/code
  identity — bodies belong to their own per-function facts, so a body-only
  edit leaves the surface unchanged).
- Compiler2 uses that split deliberately:
  code/module source revisions compare at `Horizon::Surface`,
  function-definition revisions compare at `Horizon::Full`. Transport identity
  (a fresh heap from a re-parse) never bumps a revision by itself.

## Source Shape

- AST nodes are Elixir-shaped 3-tuples:
  `{head, meta, tail}`. `meta` is a keyword list, as in Elixir, and `[]` when
  a node carries nothing: `{:%{}, [], [a: 1]}` is the map `%{a: 1}`. Metadata
  of any other shape is refused at the read boundary.
- Untrusted readers obtain that structure only through
  `QuotedSourceCursor::ast_node(&SourceMap)`. That boundary validates the
  node's own optional span and returns it with the node, so nested wrappers
  cannot be consumed before their provenance is checked. It is local to each
  structural read; there is no whole-graph validation pass.
- Most calls use an atom head and `tail = [arg, ...]`.
- Named `def` / `defp` forms have that same ordinary call shape. The lexer and
  front door do not assign either spelling a dedicated grammar node.
- Remote calls and closure calls are allowed to carry a quoted callee AST in
  `head`, not just an atom. That callee AST is the only remote form. An atom
  head is a local name whatever it spells, so `{:"Foo.bar", meta, args}` calls
  a local function literally named `Foo.bar` and is never split into a module
  and a name. Elixir reads the same shape the same way.
- A remote call written without parentheses, `x.field` or `Mod.fun`, quotes as
  `{{:., meta, [x, :field]}, [no_parens: true], []}`, Elixir's call node. The
  front door builds it in `finish_remote_target`, a quote keeps the
  `no_parens` entry (`QuotedSourceMetadata::no_parens`, placed before the
  span as Elixir places it), and decoding reads that node, with no arguments
  and the marker, as the field or zero-argument function the head names. A
  bare `{:., meta, [x, :field]}` is only ever a call's head, never an
  expression of its own; applying the head to arguments (`x.f(1)`,
  `x.f 1`) gives an ordinary call whose meta has no `no_parens`.
- A variable's `tail` is its context: `nil`, a macro's `FunctionId`, or the
  atom `generated`.
- Module aliases use `{:__aliases__, meta, [:Foo, :Bar]}`. Decoding reads one
  as `Expr::Alias` carrying its segments as a `ModuleName`; in value position
  it is the module's atom (see [modules](modules.md)).
- `__MODULE__.Inner` quotes as Elixir does,
  `{:__aliases__, meta, [{:__MODULE__, meta, nil}, :Inner]}`: an alias whose
  first segment is the `__MODULE__` variable (the front door builds it in
  `finish_enclosing_module_alias`, and `%__MODULE__.Inner{}` names its struct
  the same way). Expansion splices `__MODULE__` into the module's atom and
  folds the alias into the atom of the module it names
  (`fold_module_atom_alias`, `quoted_expander.rs`); outside any module the
  `nil` segment drops out. A remote call on such an alias expands the alias
  first, so decoding and the call's module lookup only ever see the atom.
- A struct quotes as `{:%, meta, [name, {:%{}, meta, entries}]}`. The front door
  reads any operand with its dots and calls as `name` (`parse_struct_name`), so
  `%unquote(m){}`, `%G.name(){}` and `%@p{}` all parse. Expansion replaces the
  name like any other expression, and decoding then takes an alias or a
  module's atom, or in a pattern a variable, `_` or a pin; anything else is a
  `parse/struct-name` error. `fixtures/02679_*` checks these against Elixir.
- `Prefix.{A, B}`, the group a directive takes, quotes as Elixir does: a call
  of `{:., meta, [Prefix, :{}]}` on the members (`finish_alias_group`).
- Keyword items are ordinary 2-tuples inside lists.
- FZ `extern` items are quoted as `{:extern, meta, [abi_binary, options_map]}`.
  `options_map` carries the symbol `name`, `variadic`, and token payloads for
  `params`, `return`, and optional `when` constraints.
- `@spec`, `@type`, extern type-position surfaces, and ordinary `::`
  ascription RHS payloads carry compiler2 token payloads produced by the
  frontdoor while it is already walking the source token stream. A token
  payload is Fz-shaped quoted data, not a source string: a list of encoded
  lexer tokens with kind, payload, span bounds, and `space_before`. Quoted
  readers decode those payloads directly through the same `SourceMap` range
  validation as AST metadata; they never re-enter `Lexer` or reconstruct type
  tokens from quoted AST.
- Postfix bracket access quotes through an `Access.get` remote callee form whose
  metadata carries `__fz_from_brackets__`. Decoding recognises the access by
  THAT MARKER, never by the alias: decoding runs before alias resolution, so
  `alias Foo, as: Access` and `alias Foo.Access` present exactly the segments a
  real `Access` would, and matching on segments silently turned every
  user-defined `get/2` into a map index. Elixir draws the same line, with a
  resolved module atom plus `from_brackets: true` in meta. The marker is not
  writable from source. The decoder gives a bracket access `Expr::Index` and
  a `target.name` `Expr::Field`: the two read differently (`v.a` raises
  `BadMapError` for a non-map, `v[k]` asks `Access.get/3`), so no later stage
  has to tell them apart.
- In an expression the expander rewrites a chain of `<>` to one `<<>>`
  construction of every operand, each `::binary` unless it is a literal binary,
  as Elixir does, so a failing operand is named by its place in the chain.
  Elsewhere (a pattern) it rewrites `<>`, and everywhere `++`, to `Kernel.<>` and
  `Kernel.++` calls and stamps each with `__fz_from_operator__`, whose value is
  the operator's atom.
  Pattern decoding reads concatenation by that stamp, or by the bare operator
  head a `def` head still carries (heads are not sugared), and by nothing
  else: a user-written `Kernel.<>(a, b)` or `Kernel.++(a, b)` in a pattern is
  refused. The stamp is the second use of the rule above and is not writable
  from source.
- `cond do` quotes through ordinary
  `{:cond, meta, [[do: [{:->, ...}, ...]]]}` structure.
- Capture refs cover local names, remote names, and bare/operator refs such as
  `&Kernel.+/2` and `&+/2`.
- Source-only sugars may appear in raw quoted source and in raw
  `FunctionSource` facts. `src/compiler2/source_sugar.rs` rewrites them during
  staged function expansion, on the same quoted heap, before
  `DefineFunction` decodes a demanded body.
- Source-sugar rewrites emit ordinary quoted forms: `|>` becomes a normal call
  (a bare name on its right, `x |> hd`, is a call with the piped value alone,
  whether or not a variable of that name is bound, as `Macro.pipe/3` reads it)
  or a subject-bearing `case`, capture placeholders become direct lambdas,
  multi/guarded lambdas become one lambda whose body is a `case`, and operators
  become ordinary helper calls such as `Kernel.++`, `Kernel.--`, `Enum.member?`,
  and `Range.new` (and `Kernel.<>` in a pattern). A range whose ends, and step
  if written, are all integer literals (plain or under a unary minus) is
  instead the `%Range{first:, last:, step:}` struct itself, with step `1` or
  `-1` for `first..last`, as Elixir's `..` macros build it; any other
  `first..last` is `Range.new/2` and `first..last//step` is `Range.new/3`. A
  literal step of `0` is a `parse/range-zero-step` diagnostic at the range,
  raised with `QuotedSourceError::user`, for every `first..last//0`.
- `Kernel.not/1`, `Kernel.and/2`, `Kernel.or/2` and `Kernel.in/2`, called,
  piped or captured (`&Kernel.not/1`), are the primitive operators
  themselves: `rewrite_remote_primitive` and `rewrite_primitive_capture`
  rewrite the remote call or capture into the local operator call (a capture
  becomes a lambda over it), so each has one implementation and `and`/`or`
  still short-circuit. `Kernel` defines no function by those names: a
  definition named like a primitive would call itself. The rewrite matches
  the unexpanded alias `Kernel`. `:erlang.not/1`, `:erlang.and/2` and
  `:erlang.or/2` are ordinary strict functions in `lib/erlang.fz` (both
  operands evaluated, a non-boolean raises `ArgumentError`).
- `for` is rewritten by `rewrite_comprehension` into nested `Enum.reduce`
  calls, one per generator, each lambda threading a generated accumulator
  (`__fz_for_acc`, ordinal = generator depth) inward. The trailing keyword
  lists (`do`, and `into:` or `reduce:`, delivered as separate lists when a
  `do` block follows) are read as one; every earlier argument is a generator
  (`<-` node) or a filter, and the first must be a generator. A `for` the
  rewrite refuses (`uniq:`, a bitstring generator, `into:` with `reduce:`, a
  leading filter, a missing `do`) is a `parse/comprehension` diagnostic at the
  `for`'s span, raised with `QuotedSourceError::user` and routed through
  `emit_surface_read_error`.

  | Piece | Rewrite |
  | --- | --- |
  | `p <- e`, refutable `p` | `Enum.reduce(e, acc, fn elem, acc' -> case elem do p -> STEP; _ -> acc' end end)` |
  | `p <- e`, irrefutable `p` (variable, `_`, `_name`) | `Enum.reduce(e, acc, fn p, acc' -> STEP end)`; no skip arm, which would be a `type/redundant-clause` warning |
  | filter `f` | `if f, do: STEP, else: acc` |
  | innermost, plain | `[body \| acc]`; result `Enum.reverse(...)`, initial `[]` |
  | innermost, `into: c` | `fun.(acc, {:cont, body})`; result `{init, fun} = Collectable.into(c)` then `try do <reduction over initial init> catch kind, reason -> fun.(init, :halt); :erlang.raise(kind, reason, []) else acc -> fun.(acc, :done) end` |
  | innermost, `reduce: a` | `case acc do <the do clauses> end`; initial `a`, result as is |

  `uniq:` (and any unknown option), bitstring generators `<<x <- bin>>`,
  `into:` with `reduce:`, a `reduce:` whose `do` is not a `->` clause list, and
  a `for` with no generator return a `QuotedSourceError` naming the form.
- Remote helper calls are emitted in canonical quoted remote-call shape with
  `{:., meta, [{:__aliases__, meta, [...]}, :fun]}` heads. Dotted atom names are
  not a compiler2 source interchange format.
- Extern-symbol folding for adjacent `ident::ident` names is only valid in
  ordinary expression/capture position. Bitstring segment parsing suppresses
  that folding so forms like `payload::binary-size(len)` stay quoted as
  segment/type AST, not as fake extern-symbol variables.

## Surface Grouping

- Raw quoted source still preserves one top-level form per source clause.
- Compiler2 function surfaces are then composed back into first-class grouped
  quoted roots on that same heap:
  a logical function surface is a quoted list carrying attached `@spec`
  items plus every grouped `def` / `defp` / `defmacro` / `defmacrop`
  clause, or a single `extern` item surface. Definition extraction recognizes
  only `def`, `defp`, `defmacro` and `defmacrop` function heads.
- Grouping is by `{name, arity}` and flushes at the same non-function
  boundaries the legacy item surface exposes.
- A bare head such as `def answer do ... end` is represented by the ordinary
  variable-shaped head tail and extracts as arity zero. `defp` supplies the
  private flag at this extraction boundary; later stages consume
  `FunctionForm` rather than source-head strings.
- That extraction boundary validates every definition before it can publish a
  name or interface entry: ordinary clauses require exactly one `do` body and
  either a local name or a supported binary operator head. Protocol extraction
  is the explicit exception, accepting only a public, bodyless, unguarded
  callback with at least one parameter. Cold functions obey the same checks as
  demanded ones.
- Grouped roots are interned per quoted-source heap. Re-reading the same body
  must yield the same `{heap, root}` for the same logical function surface.
- Protocol-impl callback bodies use that same grouped-root substrate; they are
  not a second special-case function source format.
- `FactKey::FunctionSource(FunctionId)` is the lazy authoritative raw function
  source fact. Source production saves it through the `Fz.Compiler.define`
  compiler-service boundary.
- `FactKey::ExpandedFunctionSource(FunctionId)` is the staged demanded-body
  fact. `ExpandFunctionSource(function)` expands body-local macros and rewrites
  source sugar only when something actually demands that function.
- `src/compiler2/quoted_expander.rs` owns the recursive quoted-source rewrite
  engine. Scope publication and `ExpandFunctionSource(function)` both call that
  same engine; they only differ in which root they start from and which facts
  they publish after expansion settles.
- `FunctionDefined` is derived on demand from `ExpandedFunctionSource`, not
  directly from raw `FunctionSource`.
- `FunctionDefined` now carries a compiler2-owned `FunctionSurface` decoded
  from grouped quoted source. Source-defined functions and generated lambdas
  both use that same callable-surface model.
- Redundant-clause diagnostics run later, once entry dispatch or a body's
  match dispatch actually compiles a `FunctionSurface`'s clauses into a plan
  (see [pattern-matching.md](pattern-matching.md#diagnostics)), not at
  `DefineFunction` time. `DefineFunction` itself only derives the surface and
  publishes it.
- Diagnostics resolve exact versions through the World-held `SourceMap`.
  A fault in code a macro quoted is reported at the call that expanded it; a
  generated span is reserved for diagnostics with no user construct to locate.
- The noted function-source fact must carry enough callable surface to keep
  pre-definition name resolution honest. Today that explicitly includes the
  variadic bit, because lowering may need callable matching before
  `FunctionDefined` exists.

## Bootstrap Coverage

- `src/compiler2/frontdoor.rs` now quotes the compiler-owned bootstrap/runtime
  surface directly, including:
  `extern`,
  runtime-prelude operator import filters such as `only: [+: 2]`,
  `if`,
  `with`,
  `receive ... after`,
  and anonymous `fn ... end`.
- Runtime library sources are expected to reach quoted roots without an old-AST
  fallback path.
- Compiler2 source ingestion lexes each submitted source once. Type fragments,
  attributes, extern signatures, and `::` RHS payloads are transported as
  quoted token payloads from that pass, so there is no fragment re-lexing or
  quoted-AST token reconstruction under synthetic source names such as
  `<quoted-type-alias>`.

## Private Metadata Keys

Metadata is a keyword list. `QuotedSourceBuilder::meta` is its one writer from
the typed `QuotedSourceMetadata`, writing the entries below in this order.
Quote lowering (`jobs/body.rs`, `push_meta`) builds the same list at run time
from ordinary list, tuple and map-literal steps. Readers use
`QuotedSourceCursor::meta_value` (`Keyword.get`), and a stamp added after
construction uses `QuotedSourceBuilder::meta_put` (`Keyword.put`: the key's
old entry goes and the new one is put first).

- `__fz_span__`: diagnostic-only span payload, the map
  `%{start: _, length: _, source_version: _}`; not semantic content, skipped
  by `semantically_eq`. Self-describing: it carries the exact originating
  `SourceVersion` alongside `start`/`length`. Readers accept it only when that
  version and byte range resolve in the authoritative `SourceMap`; malformed
  metadata is an error, while a missing entry is explicit source absence and
  remains `Span::DUMMY`. Source-less generated nodes are never stamped from a
  parent. A node a `quote` builds has no `__fz_span__`: quoted code has no
  place of its own, and takes the span of the macro call that expands it
  (see [macro-expansion.md](macro-expansion.md#where-expanded-code-is-reported)).
- `__fz_from_brackets__`: `true` on the callee the front door builds for
  `lhs[key]` (see Source Shape).
- `counter`: a variable's counter, as Elixir writes it: `{module, n}` from an
  expansion, or an integer from `Macro.unique_var/2` or a minted name (see
  [macro-expansion.md](macro-expansion.md#variable-hygiene)).
- `__fz_from_operator__`: the operator atom on a pattern's `<>` or a `++` call the
  expander made from that operator (see Source Shape).
- `context` and `imports`: Elixir's own quote metadata, the one carrier of how
  a quoted call finds its import (`quote_imports.rs`, after `elixir_quote.erl`).
  `quote` records, on a node named like something its scope imports, `context:`
  (the quote's context) and `imports:` (`[{arity, Module}, ...]`, sorted); it
  adds nothing when the node already lists imports. A variable's tail is the
  quote's context. `&name/arity` of an imported function lists that one
  import, and `import`/`alias`/`require` calls and `quote` itself carry
  `context:`. A definition of the module takes nothing away: in a module that
  defines `length/1`, a quoted `length(x)` still lists `Kernel`, unless the
  module's `import Kernel, except: [length: 1]` leaves it out (fixture
  `02650`). A call of a name the scope does not import carries neither, and
  means what it names where it is inserted. Wherever the code lands, an
  unqualified call whose meta holds `context:` and an `imports:` entry for its
  arity calls that module's function (`QuotedSourceCursor::imported_from`,
  Elixir's `is_import`). Nothing else in the node says where a call goes, and
  the metadata is ordinary data a macro may write or strip: `imports:` naming a
  module or function that does not exist is a call to it, refused as such.
  Compiler-owned Kernel forms are named from `kernel_imports.rs`, Kernel's
  name/arity table, except an arity the scope's `import Kernel, except:` left
  out (`World::callable_origins`).
- `alias`: Elixir's quote metadata on a module name. `quote` records on each
  `__aliases__` node the module its scope gives the name (`alias: Near.In`), or
  `alias: false` when the scope gives it none (`record_module`,
  `quote_imports.rs`); a name rooted at `Elixir` or headed by code carries
  nothing. `module_target` (`quoted_function.rs`) is the one reader of an
  `__aliases__` node, and answers a `ModuleTarget`: `Exact` for a recorded
  module, `Unresolved` for a name with no record, which the scope that reads it
  resolves, and `Quoted` for `alias: false`, which is the module spelled that
  way unless an `alias` of the same macro expansion names it. The expansion
  stamps its `counter` on every `__aliases__`, `alias`, `import` and `require`
  it returns; applying such an `alias`, or a `require` with `as:`, records
  `Entry::QuotedAlias` beside the ordinary binding, and a `Quoted` name reads
  only the records that carry its own counter. Every position resolves a target
  through `World::resolve_module_target` (fixture `02636`).

## Scope Authority

- Compiler2 does not maintain a second mutable compile-env store for quoted
  source.
- `ScopeSnapshot` is the one scope projection carrier:
  `{module_id, namespace_head, function_id?}`.
- `World::project_env_value` (`src/compiler2/env_projection.rs`) projects an
  env and `__ENV__` as Fz-shaped values from the same snapshot. `__MODULE__` in a
  body and the env's `module` field are the one atom `World::module_atom_value`
  returns, as in Elixir.
- A module's atom is its identity, so `__CALLER__.module` unquoted as a call
  target, a struct name or a capture's module names that module through the atom,
  never through the aliases in scope at the insertion site. `ModuleTarget`
  distinguishes unresolved source aliases from exact names, so a namespace alias
  cannot retarget the latter. Source publication
  itself continues to use the live `ScopeSnapshot` for definition ownership.

## Publication Authority

- `src/compiler2/source_publish.rs` is the compiler-owned publication boundary
  for quoted source forms.
- `ScopeSession` is the mutable in-progress scope state for one scope walk:
  it carries the current module, namespace head, pending
  type declarations, reads, outputs, exports, and the revision floor a module
  definition must absorb.
- `jobs/source.rs` schedules jobs and publishes final job facts, but does not
  own source-form rules. It parses/reads quoted source, delegates discovery to
  `source_publish::discover_modules`, delegates scope/module publication to
  `publish_scope` / `publish_protocol_surface`, stages demanded body expansion,
  and derives `FunctionDefined` from `ExpandedFunctionSource`.
- `Fz.Compiler.define(source_root, __ENV__)` is the compiler-service entry into
  this boundary. The first argument is an Fz source root, a `Stored`, on the
  active quoted source heap; the second argument is the caller environment root
  that records the source-session authority. The service reads the source root
  as a scope form and applies it in source order through the live
  `ScopeSession`.
- Literal function forms, protocol-impl callbacks, and synthesized `__info__/1`
  functions are applied as `Fz.Compiler.define` publications with a projected
  `__ENV__`. There is no second raw function-body save path during module
  indexing.
- Source publication notes `@type` declarations, records function/type
  reference wait sets, binds aliases/imports/requires, saves raw grouped
  function roots as `FunctionSource` through `Fz.Compiler.define`, scopes child
  modules, notes protocol-domain type declarations, publishes protocol
  callback/dispatch facts, and records protocol impl callback sources.
- `defimpl` module references resolve through the live namespace, not through a
  second string-qualification helper. Bare nested protocol names such as
  `Collectable` therefore resolve to the declared `Contracts.Collectable`
  module binding, while bare runtime targets such as `List` stay on the
  imported runtime module rather than being re-qualified as child modules.
- Function source expansion is body-only and demand-time. Function heads define
  identity; they are not expression positions and are never macro-expanded.
  Each grouped function source keeps attached attributes and clause heads
  intact while `ExpandFunctionSource(function)` recursively expands only each
  `do:` body when that function is demanded.
- Demand-time body expansion also normalizes source-only sugar recursively.
  Macro-returned AST re-enters the same expansion loop on the same quoted heap,
  so downstream function decoding and lowering never need separate support for
  pipe, placeholder captures, guarded anonymous-function sugar, or source
  operator sugar.
- `%Module{...}` source must decode as a struct literal before `%/2` is
  considered as an operator. That ordering keeps runtime structs such as
  `%Range{}` on the struct path after `Range.new` or the `%Range{}` literal has
  been introduced by source sugar rewriting.
- The prelude's `import Kernel, only: [...]` reserves placeholder function
  bindings before `Kernel` is defined, and a demanded body that calls one waits
  for the provider `ModuleDefined` fact before staged expansion can continue.
  Every other `import` waits for the provider's interface and binds the real
  exported symbol kind. Invoking an imported macro reads its retained `RootBackendProduct`.
- `require Mod` selects the requested macro exports from `ModuleInterface`
  (`only:` or all macros minus `except:`). It binds those function ids as
  required-macro entries in the lexical namespace. It does not import bare names;
  only required remote macro calls such as `Mod.m(...)` are available to source
  expansion. An `import Mod` of any shape also permits every `Mod.m(...)` macro
  call, since an imported module is required.
- Source-order item macro calls expand through the same
  retained `RootBackendProduct(root)` product as expression macros. The returned root is
  read as a source fragment, local definitions are reserved, and the fragment is
  applied immediately in source order.
- Remote calls to user modules may wait for the provider `ModuleDefined` fact
  during staged body expansion so compiler2 can distinguish ordinary functions
  from macros before the demanded body can settle. If the provider exports a
  macro and the current scope neither required nor imported it, source publication emits
  `macro/not-required` instead of letting a macro call leak into body lowering.
  Current-module remote calls use the live source-session callable map instead
  of waiting for the module fact the active job is producing. Runtime helper
  modules introduced by source-sugar rewrites are not eagerly submitted just to
  prove they are not macros.
- Module publication synthesizes a normal `__info__/1` function for non-global
  modules that do not define one. The body is ordinary quoted source
  (`case kind do ... end`) derived from the module exports, so reflection uses
  the same `FunctionSource`/export path as user functions.

## Macro Runtime

- A macro invocation reads `FunctionDefined(function)` and its hidden root's
  `RootBackendProduct(root)`. `Compiler2` retains macro and user root sessions
  in `ProductSessions`; each session's `ProductMemo` owns its backend products.
  Source consumers record typed product reads and waits in the ordinary
  scheduler, whose product readiness comes directly from that memo. Equal
  backend reproduction retains allocation and generation and wakes no consumer.
- A macro root is `RootKind::Macro`. Its input vector is explicit:
  `__CALLER__` followed by capture inputs and user-visible macro arguments, all
  typed as `Any`. That input vector is part of the activation key and the
  published `Activation` fact value.
- A runtime root is `RootKind::Runtime`. Runtime roots reject macro entry
  functions during `SeedRoot`. Compile-time macro roots pull
  `RootBackendProduct` and execute the shared
  interpreter-ready backend handle.
- `LowerFunction` and `PlanEntryDispatch` are shared by runtime functions and
  macros. The difference is the hidden compile-time ABI slot, not a second
  macro-only body or dispatch implementation.
- `quote` / `unquote` lower to normal compiler2 body steps that construct Fz
  values (`Const`, `Tuple`, `List`, `Map`) on the active process heap.
  `unquote` is the only part of a quote that is evaluated while building the
  quoted source value.
- Quoted callable heads are canonicalized against the macro definition
  namespace while lowering `quote`. A quoted `double(...)` inside
  `Helpers.twice/1` becomes `Helpers.double(...)` before the macro returns, so
  expanded source carries the definition-context callable identity downstream
  without a second scoped-expression representation.
- Macro execution lends the owning `QuotedSourceHeap` process to the backend
  interpreter and restores it after the run. Before the process returns to the
  quoted-source heap, runtime-owned pointers such as any transient `ExecCtx` are
  detached again. Macro
  arguments and returns are `Stored` roots over that same heap; the returned
  root becomes another
  `QuotedSourceRoot` over the same owner. There is no AST codec, copied scratch
  heap, or old `CompileTimeEvaluator` on this path.
- `Fz.Compiler` host services are not part of macro executable readiness.
  Source production owns their authority: expanded forms call compiler services
  in source order, and those services publish through the active `ScopeSession`
  instead of mutating `World` from inside interpreter execution.

## Discovery Authority

- `QuotedCodeSource` now carries two compiler2-owned views of one source
  submission:
  the authoritative quoted root and a derived `ScopeSurface` read model.
- `ScopeSurface` is intentionally narrow:
  top-level attrs plus decoded scope forms for `alias`, `import`, `require`,
  compiler services, functions, modules, protocols, protocol impls, structs,
  and macro-call
  surface forms.
- Code/module/protocol discovery facts read those decoded forms directly from
  quoted roots; they no longer store or zip against old parser `Rc<Item>`
  payloads.
- Module bodies and protocol bodies use the same `ScopeSurface` shape as
  top-level code, so nested discovery and protocol-impl callback discovery stay
  in one quoted-source world.
- Function bodies, contracts, and dispatch planning now read compiler2-owned
  `FunctionSurface` data directly rather than old parser function records.

## Rooting Contract

- `QuotedSourceRoot` retains the owning `QuotedSourceHeap` by `Rc`, so the
  heap outlives the `Stored`.
- A `Stored` that names a heap object is never treated as durable without its
  heap owner. A `Stored` that is a number, atom, boolean or nil names no object
  and is the same value on any heap.
- Source the compiler holds is shared. `QuotedSourceRoot::new` (so `subroot`
  too) and each value stored in the heap's interned-list and source-sugar
  caches mark the root shared through `Heap::mark_published_ref_aliased`, and
  every list, tuple or binary the builder stores into a quoted node is shared
  by the field or cell write itself. A map carries no shared mark. A macro run
  that reads any cell of source it was given therefore never rewrites it in
  place: a list built from a matched list is a fresh list. A tuple updated with
  `put_elem` is a fresh tuple whatever its mark, because `fz_tuple_put` always
  copies.
- Equality of roots is `{heap_id, word, kind}`. For a number that is value
  equality on one heap, which is correct wherever a root is a key: a bare number
  carries no span or metadata, so every answer computed from it (the sugar
  rewrite memo, the macro-expansion memo, the interned lists, the
  unchanged-expansion checks) is the same for equal numbers. Floats compare by
  bits, so `0.0` and `-0.0` are two roots.
- The heap is an arena: it grows and is never collected behind a held `Stored`.
  `run_backend_entry_on_process` skips the end-of-quantum collection for a
  macro's completion on the lent process.
- Quoted graphs are built bottom-up on an immutable heap, so they are acyclic
  by construction. The semantic walk treats unsupported runtime-only value
  kinds as a structural error, which `semantically_eq` reports conservatively
  as "not equal" (forcing a revision bump rather than risking a missed change).
