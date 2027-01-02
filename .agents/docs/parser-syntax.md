# Source Syntax Front Doors

`src/parser` is now lexer-only. It owns `lexer.rs`, `Tok`, `Token`, token
spans, spacing metadata, and lexer telemetry. The old AST-building
`Parser`/`items.rs`/`expressions.rs`/`patterns.rs` path has been deleted.

Compiler2 parses source in `src/compiler2/frontdoor.rs`. That front door consumes
the shared lexer tokens and produces `QuotedSourceRoot` values directly, rather
than first building old `ast::Program` / `ast::Item` trees. Runtime bootstrap
sources in `lib/*.fz` also enter compiler2 through this
quoted-source path.

Keep this boundary crisp:

- Add token-shape changes in `src/parser/lexer.rs` and `lexer_test.rs`.
- Add source grammar changes in `src/compiler2/frontdoor.rs` and
  `frontdoor_test.rs`.
- Do not revive `Parser::new`, `parse_program`, `parse_prelude`, or
  `parse_expr_eof`; old callers should move to compiler2 quoted source.

## An atom is a colon and a name

The lexer reads a colon that begins a token as an atom when what follows is an
identifier (`:ok`), a quoted name (`:"a b"`) or an operator spelling Elixir
accepts unquoted (`:+`, `:<>`, `:%{}`, `:..//`; the table is `OPERATOR_ATOMS`
in `lexer.rs`). The longest spelling wins, so `:===` is one atom. A colon after
an identifier never begins a token: `a: -1` is a keyword key, and `::` is
always the double colon, so `x :: integer` and `<<x::8>>` do not read as atoms.
An atom or a keyword key may hold an `@` after its first character
(`:nonode@nohost`, `a@b: 1`). `read_ident` reads every word through its `@`s,
and `bare_word_token` refuses one in a variable, function name, keyword or
alias, so `a@b` is an error and an attribute follows a name only after a space
or an operator (`a+@b`).
A colon with none of those after it is the bare `Colon` token (`+: 2` in an
import filter).

## An item is any expression

`parse_item` reads every item list: a file's top level (`parse_program`), a
`defmodule` body, a `defprotocol` body and a `defimpl` body. An item is one of the definition forms
(`@`-attributes, `alias`, `import`, `require`, `defmodule`, `defstruct`,
`defprotocol`, `defimpl`, `extern`, `defmacro`) or else any expression, as in
Elixir, so `Distill.main(argv)`, `x = 1`, `{a, b} = pair`, `42` and
`if ... do ... end` parse at a file's top level and inside a `defmodule` alike.
What a module body does with an item that is not a definition is the scope's
decision, not the parser's.

`alias`, `import`, `require` and `defmacro` are also expressions: `parse_prefix`
sends the four keywords to `parse_scope_directive_expr`, which reads them with
the item parsers, so a function body or a `quote` holds the same call node a
module body does (`quote do import M; require N end` in a `__using__`, or
`quote do defmacro unquote(name)(unquote_splicing(args)) do ... end end`).
`defmacrop` is an ordinary call in either position. `alias A.{B, C}`
(`parse_alias_group`) reads as a call of `A.{}`; the options are keyword
entries of one list: `alias` takes `as:` and `warn:`, `import` takes `only:`,
`except:` and `warn:`, `require` takes `as:`, `only:`, `except:` and `warn:`
(`parse_directive_options`).

A call at item position is local (`make(:x)`) or remote (`Helpers.define(...)`);
it is read as the expression it is.

The parser cannot tell a statement from a macro call (`def`, `test` and user
macros all lex as plain identifiers), so it does not try: a call-shaped item is
a `ScopeForm::MacroCall` and a non-call item (a literal) is a
`ScopeForm::Statement`. Expansion decides, per `pipeline.md` "A file's
top-level expressions are its `main/0`".

## A name after a dot is any word or operator

As in Elixir (which turns keyword lexing off right after a `.`), the name in
`target.name` may be any reserved word or any operator token, so
`Kernel.not(x)`, `Kernel.and(a, b)` and `Kernel.++(a, b)` parse as remote
calls. `parser::lexer::function_name` is the one table of the function name a
token spells: a reserved word (`keyword_spelling`, the reverse reading of the
`KEYWORDS` table that `classify_source_word` reads forward), else an operator
symbol (`OPERATOR_SPELLINGS`). Each reader keeps its own refusals.
`FrontDoorParser::name_after_dot` reads it for `finish_remote_target` and
refuses `%`, as Elixir does, where it only opens a map or struct:
`Kernel.%(1, 2)` is the syntax error `expected %{ to define a map, got: %(` (any
other token after the `%` gives `syntax error before: `%``), and `&%/2` is not
an operator capture. The operator capture (`&+/2`), the infix operator the
Pratt loop applies and the import filter list (`only: [%: 2]`, which accepts
`%` as Elixir does) read the same table; `infix_binding_power` holds only the
binding powers. `OPERATOR_ATOMS` is a different question (the spellings legal
after a colon, a superset with no tokens such as `**` and `=~`, and without
`::` and `//`) and stays its own list.
A name Kernel does not define (`Kernel.when`, `Kernel.@`) parses and fails at
resolve with "does not export". A field access spelled with a reserved word
(`x.fn`) takes the same path.

## Identifiers and atoms are read by Unicode class

The lexer reads characters, not bytes, for names. A name, atom or keyword key
starts with `_`, an ASCII letter, or a non-ASCII `XID_Start` character, and
continues with `XID_Continue` characters (`unicode-ident`). A non-ASCII
character is a name character only when UTS 39 allows it in identifiers
(`unicode-security`, identifier status Inclusion or Recommended), which is how
Elixir builds its set: the ligature U+FB01, the ordinal indicator U+00AA,
Bopomofo U+3105 and U+0115 are `XID_Start` or `XID_Continue` and are not name
characters (`unexpected character`). The micro sign U+00B5 is a name character
that `read_ident` folds into Greek small mu U+03BC before the NFC and script
checks, so `µ` and `μ` are one variable, atom and keyword key; `source_word`
rejects a name holding U+00B5.

A name takes one `?` or `!` as its last character and ends there: `a?b` is the
name `a?` followed by the name `b`, `a??` is `a?` followed by a `?` that quotes
nothing, and `:a?b` is the atom `:a?` followed by `b`. A variable or function
name cannot start with an uppercase or titlecase letter outside ASCII
(`unexpected character`); an atom (`:Élan`) or keyword key (`Élan: 1`) can, and
so can the allowed titlecase letters U+1FA8 to U+1FAF. Whether a word is an
alias is decided by its first character as written: an ASCII uppercase letter
starts an alias even when NFC composes it into a non-ASCII letter. An alias
holds ASCII letters, digits and underscores only: its first other character, a
non-ASCII character or a `?` or `!` mark, is reported as `invalid character`.
An atom or keyword key spelled like an alias may end in a mark (`:Ab?`,
`[Ab?: 1]`). `source_word` applies the same classes to a quoted name, so the
macro surface and the lexer agree on what one source word is.

Unquoted names, atoms and keyword keys are spelled in NFC
(`unicode-normalization`), so `cafe` plus U+0301 and the single character `é`
are one variable and one atom. `read_ident` is the one place that normalizes;
spans keep the source text as written. Quoted atoms (`:"café"`) and strings keep
the spelling they were written with. `source_word` accepts only a name that is
already NFC, because source text cannot produce a word token spelled otherwise.

A name draws its letters and digits from one script, as Elixir checks it
(`invalid mixed-script identifier found: aа`). The check runs on the NFC
spelling, on each `_`-separated chunk alone, so `hello_мир` is accepted and
`aа` (Latin plus Cyrillic) is not. Script sets are the UTS 39 augmented script
sets (`unicode-security`): Han, Hiragana and Katakana together are Japanese,
Han and Hangul together are Korean, and ASCII digits and `_` belong to every
script, while a non-ASCII digit belongs to its own script. Greek small mu
(`μ`) belongs to every script, and so does a character that UTS 39 restricts
from identifiers when NFC composition produces one; Elixir 1.19 accepts such
a composed name (`e` plus U+0306 is `ĕ`, U+0115). Quoted atoms and strings are
not checked. `read_ident` and `source_word` share `is_single_script`.

## Newline continuation is grammar-owned, not a parser lookahead

Physical newlines are first-class `Tok::Newline` tokens. Whether a newline
ends a statement or continues the previous expression falls out of which
token is on either side of it — the frontdoor parser never peeks past a
newline to guess intent.

- **Trailing eol** (operator/`.` at the END of a line): each infix
  production in `FrontDoorParser::parse_bp` calls `skip_newlines()` right
  after consuming its operator, before parsing the right-hand side. Every
  `Tok::Dot`-consuming production does the same right after consuming the
  dot: `finish_remote_target` and `finish_closure_call` (value/call access),
  `parse_alias_expr` (alias-path chains, e.g. `Foo.\n  Bar`), and
  `parse_upper_path` (the shared path parser behind
  `alias`/`import`/`require`/`defmodule`/protocol module paths). Dot
  consumes trailing eol by construction regardless of what it's chaining —
  this is ordinary trailing-position grammar, unconditional, no
  classification needed. `parse_alias_expr`'s loop guard additionally uses
  `peek_non_newline_from` to look past a newline run before committing to
  consume the dot, since an alias-path dot only continues the chain when an
  uppercase segment follows (unlike remote access, which continues
  unconditionally after any dot).
- **Leading eol** (operator at the START of a line): the lexer decides.
  `parser::lexer::is_infix_only_continuation` classifies each operator/`.`
  token by whether its grammar production can *only* ever be infix/postfix
  (it has no unary/prefix form). `Lexer::tokenize` drops any run of
  `Tok::Newline` immediately preceding such a token, so the parser sees it
  glued to the prior expression exactly as if it had been written on one
  line — no `Tok::Newline` ever reaches `parse_bp` for these. `Tok::Minus`
  and `Tok::Percent` are excluded from that set on purpose: both are dual
  prefix/infix in fz — `parse_prefix` accepts `-` as unary negation and `%`
  as a `%Foo{...}` struct literal, while `infix_bp` gives them subtraction
  and modulo — so a `-` or `%` leading a fresh physical line always starts a
  *new* statement (mirrors Elixir's tokenizer, where a prefix-capable
  operator never swallows a preceding eol; `%` has no modulo in Elixir, so
  that dual role is fz-specific). `|`, `=>` and `<-` are infix-only, as they
  are in Elixir, so a list's `| tail` and a map update's `| key: value` may
  begin a line. Inside the brackets, a line end after the `|` and one before the
  closing `]` or `}` are skipped. `->` is not: a line that begins with `->` after a
  section's first clause is the syntax error `syntax error before: `->``, raised by
  `parse_clause_line` for every clause list, as in Elixir, whose tokenizer
  continues the line before. A `;` does end the clause before it, so after one an
  `fn` or `catch` clause may have no head (`fn -> 0; -> 1 end`), as the first may
  (`fn -> 0 end`). `Tok::Plus` stays infix-only at a line start
  (a leading `+` continues the previous expression), yet the front door's
  prefix parser accepts a `+` inside an expression as unary plus, the call
  `+(n)`, as it does `-`.
- **Statement/`eoe` separation**: a `Tok::Newline` or `Tok::Semi` that reaches
  `parse_bp`'s Pratt loop matches none of its arms, so the loop returns the
  completed left-hand side. Every such sequence then calls
  `require_newline_or_terminator`: another expression, item, or clause is legal
  only after an end of expression; an enclosing `end`/`else`/`after` may follow
  immediately. Spaces alone are never a statement separator, so `a = 1 2` is
  rejected at the `2` instead of becoming a block whose extra expression can
  be discarded downstream. Inline grammar such as call arguments, lambdas,
  and trailing `do` blocks remains inside `parse_bp` and its sub-productions
  before the sequence boundary is checked. A block with multiple separated
  statements is wrapped in `__block__`. The keyword-list parser preserves this
  ownership: it consumes newlines only when the next non-newline token is its
  comma or closing delimiter. A newline after a no-parens keyword call is left
  for the enclosing block, so the next call remains a separate statement.
- **End of expression**: `skip_eoe` reads Elixir's end of expression, newlines,
  then at most one `;`, then newlines, so `a; b`, `a;\nb`, `a\n;b` and a
  leading or trailing `;` are all one separator. A second `;` after only
  newlines is `unexpected token: ";"` at the second `;`. It runs after each
  item in `require_newline_or_terminator`, and at the start of
  `parse_items_until` and `parse_do_section`, which is why `do ; 1 end` and
  `(;1)` are accepted. Every body that reads a `do_section` takes it:
  `do`/`fn`/`case`/`cond`/`receive`/`try` bodies and clauses, the module items
  of `defmodule`, and a parenthesized group, which is `parse_do_section` ending
  at `)` so `(a; b)` is a `__block__` and `(a -> b)` is a clause list. A `;`
  is refused wherever an expression is still open: inside a list, tuple, map
  or call arguments and after an operator. The lexer is unchanged: `;` is `Tok::Semi`.

- **Type attributes**: `@spec`, `@type`, `@typep` and `@opaque` carry their
  type expression as a token payload. Their names are ordinary identifiers;
  `type`, like `spec`, is a variable, function or key name anywhere else, as in
  Elixir. The payload is not a parsed expression, so the front
  door finds its end itself (`FrontDoorParser::type_expression_token_range`).
  A newline ends the payload only outside every bracket and only when the token
  before it can end an expression; after an infix-only operator, a comma or a
  `-`, the expression continues. The enclosing block's `end` always ends it.
  The payload leaves the newlines out, since a type expression never needs one.
  When the payload ends in `::`, the front door reports the missing type at
  the operator before it can try to attach the attribute to a function.

  `@spec` heads (`decode_spec_attribute`) are read from the payload up to the
  first top-level `::` (outside every bracket). A head is `name(T1, ...)` when
  the parenthesised list ends the head; else an infix `T1 <op> T2`, split at the
  top-level operator that binds loosest by `infix_binding_power`, the Pratt
  parser's table (of equal operators a left-associative one splits at the last,
  a right-associative one at the first), so `1..10 + integer` has the head `..`;
  else `not T` or `! T`. The operator is any name `function_name` gives except
  `when`, `<-`, `//`, `=`, `|`, `::`, `^`, `@`, `&` and the reserved words that
  are no operator. `@spec not(boolean)`, `@spec a and b`, `@spec a ++ b` and
  `@spec a .. b` all declare a spec, as in Elixir; `@spec + a` does not.

There is no `starts_expr_continuation` / `peek_after_newlines`-style
lookahead in the parser. Continuation vs. new-statement is a static,
per-token fact resolved once at tokenize time (leading position) or an
ordinary grammar rule (trailing position) — never a runtime guess about
what a future token "looks like".

## Boolean operators

`||`, `&&` and `!` lex as `Tok::OrOr`, `Tok::AndAnd` and `Tok::Bang`. The Pratt
table gives `||` the binding power of `or` and `&&` that of `and`; `!` and `not`
share one prefix reader (`parse_prefix_operator`) that binds tighter than every
binary operator. All six read as ordinary `{:op, meta, args}` calls.

## Bitwise operators

`&&&`, `|||`, `<<<` and `>>>` lex as the single tokens `Tok::AndAndAnd`,
`Tok::OrOrOr`, `Tok::LtLtLt` and `Tok::GtGtGt`, ahead of the two-character
operators they extend, so `<<<<` and `>>>>` do not close or open nested
bitstrings, as in Elixir. The Pratt table gives `&&&` the binding power of
`&&`, `|||` that of `||`, and `<<<` and `>>>` that of `|>`. Each reads as an
ordinary `{:op, meta, args}` call that resolves to the operator `Bitwise`
defines; `def left &&& right` and `@spec integer &&& integer :: integer` define
and spec them as they do `+`. `~~~` and `^^^` are not lexed.

`and`, `or` and `not` are language operators: the body lowering rewrites each
into a `case` whose miss arm halts with `BadBooleanError` (non-boolean left
operand of `and`/`or`) or `ArgumentError` (`not` of a non-boolean). The miss arm
stays in the lowered body even where the operand's type is a boolean, as it does
for any exhaustive `case`. `||`, `&&` and `!` are
`Kernel` macros (`lib/kernel.fz`) over `nil`/`false` patterns, so they answer
the deciding value. `and`, `or` and `not` stay legal in guards, where a
non-boolean operand fails the guard as any guard error does; the two guard
evaluators (`ir_interp/dispatch_exec.rs`, `jobs/native.rs`) apply the same
strictness. The dispatch lowering in
`jobs/native.rs` emits the test only for an operand whose type leaves it open: a
comparison, a `not`, an `and`/`or` and an extern that returns a boolean are
recorded as booleans when they are lowered, so an operand built from them is
branched on directly.

## Macros in guards

Every guard is expanded with `QuotedExpansionCtx::expand_guard`: the guard of a
function head (`jobs/source.rs`), and the guard of every `when` call the
expander reaches (`case`, `receive` and `fn` clauses). A macro that
expands inside a guard keeps working when its expansion is something dispatch
evaluates (operators, literals, variables, function calls, as decided by
`jobs::is_guard_expr`). Any other expansion is refused at the macro call, in
Elixir's words: ``invalid expression in guard, `||` is not allowed in guards``.
This is the one check; `||`, `&&` and `!` are refused by it because they expand
to a `case`.

A `defmacro` head is an ordinary expression, so an operator head such as
`defmacro left || right` parses the same way as a named head
(`parse_defmacro_head`); `quoted_surface::definable_operator_arity` lists the
operators a module may define.

## `when` and trailing `do` belong to expression grammar

`when` is a reserved operator token, but it is not definition grammar. The
front door's Pratt table is its one binary parse authority: it is
right-associative, weaker than `=` and `::`, and stronger than the comma and
clause boundaries owned by enclosing productions. A guarded definition, case
pattern, `with` pattern, or single-argument anonymous clause therefore receives
the same `{:when, meta, [left, guard]}` expression shape. The anonymous-function
reader only packages the distinct multi-argument clause shape
`{:when, meta, [arg1, ..., guard]}` after the expression parser has parsed the
guard; it does not own `when` precedence. The `when` following an `extern`
return type remains a different production: it introduces type-variable
constraints, not a guard expression.
A comma after that return type begins the other tail (`parse_extern_options`):
`borrows: true`, which promises that what the extern is given comes back at most
in its result, alone or ahead of `raises:`, or one of four options: `raises: Alias, message: "text"` (`parse_extern_raises`),
which names the exception a failing extern raises, `delivers: :kind`
(`parse_extern_delivers`), which names the kind of raise the extern hands its
argument to a handler with, `projects: :property` (`parse_extern_projects`),
which names the one property of its argument the extern reads, or
`reads: :field` (`parse_extern_reads`), which says the extern's result is a
field of its tuple argument; see
[externs](externs.md).

Anonymous-function clause heads own the boundary immediately before that
guard. `fn -> body end`, `fn pattern -> body end`, and `fn left, right -> body
end` are one parameter-list family; parenthesized heads remain valid. A bare
list continues through commas and stops before clause-level `when` or `->`, so
`fn left, right when left < right -> left end` wraps one guard around both
parameters. This boundary is deliberately distinct from unparenthesized call
arguments, whose ordinary Pratt expression reader may consume `when` as an
infix operator.

A trailing `do ... end` block belongs to the outermost unparenthesized call.
While the parser reads that call's no-parens arguments, nested unmatched calls
may not consume the block; after the arguments are complete, the outer call
appends one fresh `[do: body]` argument. `, do:` remains ordinary keyword-call
syntax: `outer value: 1, do: 42` has one `[value: 1, do: 42]` argument, while
`def head, do: body` has the already-parsed head followed by that keyword-list
argument.

Every matched delimiter reopens local block ownership for its contents and
restores the enclosing suppression when it closes. Thus
`outer(inner() do body end)` and `outer (inner() do body end)` give the block
to `inner`, as do nested calls inside call arguments and container literals;
`outer inner() do body end` gives it to `outer`.

Whitespace also keeps Elixir's call/grouping distinction: `callee(arg)` is a
parenthesized call, while `callee (arg)` is a no-parens call whose first
argument is the grouped expression `(arg)`. This lets an ordinary identifier
macro receive operator heads such as
`def (left) + (right), do: left + right` without a
definition-only operand parser.

A no-parens call argument may begin with any token an expression begins with:
`Tok::starts_expression` (`src/parser/lexer.rs`) is the one set, and a unit test
pins it to what the prefix parser accepts. Only the tokens that are also infix
operators read spacing: `f -1` and `f +1` are calls while `f - 1` is binary,
and `f %Point{}` is a call while `f % 4` is the modulus.

The clauses of one `fn` take the same number of arguments. The parser reads each
clause alone; `decode_lambda` (`quoted_function.rs`) sees them together and
refuses the first whose count differs from the first clause's, so every
`Expr::Lambda`, one a macro built included, has one arity. A row of another
arity in entry dispatch (`RowPatternArity`) is therefore a compiler bug, and
panics.

## Special forms are ordinary calls

`if`, `case`, `cond`, `with`, `receive`, `quote`, and `unquote` are plain
identifiers to the lexer and the frontdoor Pratt parser. Nothing in
`parse_prefix` or `parse_bp_tail` knows their names; each reaches
`finish_call`, `parse_no_parens_args`, and `attach_trailing_do` the same way
any other call does, so all three call spellings work for all of them:
`case x do ... end`, `case x, do: ...`, and `case(x, do: ...)`. A user
`defmacro` gets the identical treatment — a macro call may take a trailing
`do ... end` (with `else`/`after` sections) exactly as `if` or `case` can,
and receives it as the same `[do: ..., else: ..., after: ...]` keyword-list
argument a built-in special form receives. Only `fn`, `do`, `end`, `else`,
`after`, `when`, `not`, `and`, `or`, and `in` stay reserved; a program may
name a variable or function `if`, `case`, or `receive`, matching Elixir.

Shape rules — `case` needing `->` clauses, `if` needing a `do` section, and
so on — are not parser concerns. They live in `quoted_function.rs`'s
`decode_*` functions, which run after macro expansion and see the same
`[do: ..., else: ...]` shape whether the call came from a built-in form, a
user macro, or a manually built `quote`.

`decode_named_expr` only hands a call to one of these decoders once its
shape clears a minimal bar: a trailing keyword-list argument that actually
holds a `do:` entry, and, for the clause-bodied forms (`case`, `cond`,
`receive`), a `do:` value that itself looks like a clause list. A call
named `if`, `case`, `cond`, `with`, `receive`, or `quote` that falls short
of this — the wrong arity, no keyword list at all, or a keyword list
missing `do:` — is not that special form after all, whatever its name, and
decodes as the ordinary call it looks like, the same way `if(true)` (wrong
arity) always has. It then fails later, at lowering, as an unresolved
callee, matching Elixir's own "undefined function" for a same-shaped
mismatch, rather than as a decode error blamed on the special form's
decoder. This shape bar lives once at the dispatch site, not duplicated
inside each decoder.

## One parser for every trailing `do ... end`

`attach_trailing_do` parses every trailing block the same way, through
`parse_do_block`: a `do` section, an optional `else` section, and an
optional `after` section, each ending at the next section keyword or `end`.
Each section is decided independently by `parse_do_section`, using the same
rule Elixir uses: parse the section's first statement, then look for a
following `->`. Finding one turns the whole section into a list of
`pattern -> body` clauses (`finish_clause_list`, which hands them to the
one clause-list reader below); anything else makes it an
ordinary block, wrapping more than one statement in `__block__`. This one
rule is what lets `if`, `case`, `cond`, `with`, and `receive` share a single
do-block reader despite each wanting a different section shape — `case`'s
`do` is always clause-shaped because its first statement is always a
pattern followed by `->`, while `if`'s `do` is always block-shaped because
it never is. A parenthesized grouping `(...)` gets the same clause check
when it holds one bare clause, e.g. `case(1, do: (1 -> 1))`.

## One clause-list reader

`fn`, the clause-shaped do-sections (`case`, `cond`, `receive`,
`with ... else`) and the parenthesized `(a -> b)` form all read their clauses
through `parse_clause_list`. Only the head differs: `fn` heads are parameter
lists (`parse_param_head`), the others are one pattern expression.

A clause body may span several lines, and Elixir's rule decides which lines
belong to which clause: a line starts a new clause only when it is itself
`head ->`; every other line joins the body of the clause above it. A body of
one line stays a bare expression, and a body of several is a `__block__`,
built by `parse_block_lines`, the same reader that builds every other block.

Each line is read once and classified by the token that follows it
(`parse_clause_line`). A pattern line is a head exactly when `->` follows it.
A parameter line is a head when `,`, `when` or `->` follows its first
expression, or when it opens with a parenthesis group followed by `when` or
`->`; no body line can continue that way. The first clause of a list is
always a head, so a plain line before it keeps the head's own error. A line
that is neither a body line nor a head is reported where it ends, and two
clauses on one line are reported as a missing newline.

An empty body is not an error. A `->` followed by a section terminator, by
newlines then a terminator, or by a `;` then the next head or a terminator,
has no expression after it. `parse_clause_body`, called from
`parse_clause_list` and nowhere else, reads that as the empty `__block__` (the
node an empty `do end` is, so it evaluates to `nil` on every path) and records
the warning `parse/empty-clause-body` with Elixir's text, spanned on the
`->`. The parser has no telemetry handle: it collects its warnings and
`parse_quoted_program` emits them once parsing ends, so a warning is reported
even when a later syntax error refuses the file. `1 ->` and a newline and then
`2 -> :b` stays a syntax error, as in Elixir. So does a `->` directly after a
`->`: the first one gets the warning and the second the error.

An `fn` has at least one clause. `parse_lambda_expr` reads past one `;` between
`fn` and the first clause, and refuses an `end` there. A macro can still build
`{:fn, [], []}`, which `decode_lambda` refuses as
`parse/invalid-function-definition`.

## A no-parens call's own comma is not always its own

`parse_no_parens_args` stops at a comma when `comma_bound` is set, so that
`f(a, b)`'s no-parens-call argument `b` cannot swallow the comma that
belongs to `f`'s own argument list. This flag is inherited through ordinary
expression parsing, so an argument, list/tuple/map element, or keyword-entry
value is comma-bound by the outer construct that contains it. Anything with
its *own* unambiguous close token — a grouping `(...)`,
an anonymous-function clause body, or a `do ... end` block — resets it with
`with_comma_unbound` on entry: nothing inside can be mistaken for a sibling
of whatever comma-separated list happens to contain it, so a bare `if cond,
do: a, else: b` works as a lambda's clause body or inside a `do` block even
when that lambda or block is itself one comma-separated argument or tuple
element. A bare no-parens call used directly as a list, tuple, or call-argument
*element* still needs parentheses around its own `do:`/`else:` tail, matching
Elixir: `{:cont, if(x, do: a, else: b)}`, not `{:cont, if x, do: a, else: b}`.

## String escapes

Strings, heredocs, quoted atoms and character literals read escapes with one
function, `Lexer::read_escape`, which returns an `Escape`: a character, which a
string appends as its UTF-8 encoding, or a byte, which it appends as it is. The
escapes are `\n \t \r \s \0 \a \b \d \e \f \v \\ \" \' \#` and three
code-point and byte forms:

- `\uHHHH` (exactly four hex digits) and `\u{H...}` (one to six) are a code
  point. `"caf\u00e9"` and `"caf\u{e9}"` are both `"café"`, and `"\u{1F600}"` is
  four bytes. A malformed form (`\u`, `\u12`, `\u{}`, `\u{41`, seven digits)
  reports `invalid Unicode escape character, expected \uHHHH or \u{H*}`.
- `\xHH` is one raw byte, read from one or two hex digits: `"\xFF"` is
  `<<255>>`, `"\xe9"` is `<<233>>`, and `"\x414"` is `<<65, 52>>` because only
  two digits are read. A string may therefore hold bytes that are not UTF-8,
  and is the same value as the `<<...>>` spelling of those bytes.
- `\x{H...}` (one to six digits) is a code point like `\u{H...}`: `"\x{e9}"` is
  `<<195, 169>>`. A `\x` with no digit, or a malformed braced form, reports
  `invalid hex escape character, expected \xHH where H is a hexadecimal digit`.

A surrogate or a value above `10FFFF` in either braced form reports `invalid or
reserved Unicode code point`; every escape error underlines the escape from its
backslash. The one-digit `\xH` and the braced `\x{H...}` forms are read and
warned about, with Elixir's text, under `parse/deprecated-hex-escape`: the lexer
keeps each one's span while it reads and `tokenize` emits the warnings when the
source is lexed, so an escape inside a `#{...}` is warned about too.
`Macro.unescape_string/1` warns through `IO.warn`'s hook, which is how a `~s`
or `~c` sigil's escapes are reported at its call. `~S` keeps `\x4` as written,
so it warns of nothing. Any other escaped
character is an `unknown escape` error, where Elixir would take it literally. A
combining character can be written as an escape (`"e\u0301"`) instead of as
bytes.

A quoted atom and a quoted keyword key are names, so their bytes must be UTF-8:
`:"a\xFFb"` reports `invalid encoding in atom: invalid encoding starting at
<<255, 98>>`, while `:"caf\xc3\xa9"` is `:café`.

## Interpolation

A string, a heredoc, a quoted atom, a quoted keyword key and a lowercase sigil
may hold `#{...}`. The lexer gives each one token that carries the literal in
pieces, `Vec<StringPiece>`: a `StringPiece::Text` holds literal bytes and a
`StringPiece::Interpolation` holds the tokens written between the braces and a
final `Eof`, lexed where they stand, so each has its own position. Empty text beside an interpolation is no piece. The tokens are
`Tok::Interpolated` (string and heredoc), `Tok::InterpolatedAtom`,
`Tok::ComputedKwKey` and `Tok::Sigil`. The lexer writes no call and no operator
of its own.

An interpolation holds a block (`parse_interpolation`): expressions separated by
a `;` or a line end, the last of which is its value. An empty one is the empty
block, `nil`, which adds no text. Fixture `02576` holds these.

The front door reads the pieces in one place, `interpolated_binary`, and stores
what Elixir quotes: `"a#{x}b"` is

```elixir
{:<<>>, [], ["a", {:"::", [], [{{:., [], [Kernel, :to_string]}, [from_interpolation: true], [{:x, [], Elixir}]}, {:binary, [], Elixir}]}, "b"]}
```

The callee's module is the atom `Kernel` itself, so an alias in scope does not
rename it, and the call's metadata carries `from_interpolation: true`
(`QuotedSourceMetadata::from_interpolation`), which `quote` keeps. `"#{x}"` is
the same node with one segment. A macro that receives an interpolated string
matches `{:<<>>, _, parts}`.

Where an interpolated string is an operand of `<>` in an expression, the
expander gives the chain the string's fields (`collect_binary_fields` in
`source_sugar.rs`), so `w <> "a#{x}"` is the one construction
`<<w::binary, "a", Kernel.to_string(x)::binary>>`.

A quoted atom or quoted keyword key that interpolates is built when the code
runs, by Elixir's own lowering: `:"k#{i}"` is
`:erlang.binary_to_atom(<<"k", Kernel.to_string(i)::binary>>, :utf8)`
(`interpolated_atom`), so a name that is not UTF-8 raises `ArgumentError` there
rather than at the lexer. The front door reads a `"a#{x}":` key wherever it
reads a `name:` key in an expression and stores the entry as
`{<the call>, value}`. `\#{` keeps the two characters and names an atom
outright.

A type or spec attribute holds no expression, so `token_payload.rs` refuses
each of these tokens there.

## Text read by the front door
 An `extern` ABI string and an extern failure message are read as
UTF-8 text by the front door and reject other bytes.

## Character literals

`?` starts a character literal, a `Tok::Int` holding the code point of the
one character or escape after it: `?a` is 97, `?é` is 233, `?😀` is 128512,
`??` is 63, `?\n` is 10, `?\s` is 32, `?\\` is 92. The escapes are the shared
ones above except the unicode and hex forms: `?\u` and `?\x` are errors, where
the character is written itself (`\x` names a byte, not a character). Whitespace right after the `?` (space, tab,
newline, carriage return) is an error naming the escape to write, where Elixir
accepts it with a warning. A `?` at the end of input is an error. A name that
ends in `?` keeps it (`ready? ?a` is a name and a literal), because names are
read before a `?` can start a token. A combining mark after a literal is a
separate, unexpected character.

## Heredocs are string literals

`"""` opens a heredoc, which lexes to a single `Tok::Binary` holding its lines
with the closing delimiter's indentation stripped, or to a single
`Tok::Interpolated` when it interpolates. It is a string LITERAL, not
a raw string, so it carries both of a literal's behaviours:

- **Escapes are processed.** Source `one\"two` stores `one"two`. A lone `"`
  needs no escape, since only `"""` terminates the heredoc, so a backslash that
  should survive into the text has to be doubled: `"{\\"a\\": 1}"` in the source
  stores `"{\"a\": 1}"`.
- **Interpolation runs.** `"a#{1 + 1}b"` inside a heredoc stores `a2b`.
  `\#{x}` suppresses it and stores `#{x}`; `dbg` re-escapes a literal `#{` when
  it renders, so a round trip looks doubled and is not.

A heredoc is one expression among those a documentation attribute (`@doc`,
`@moduledoc`, `@typedoc`) takes, so documentation that quotes fz syntax is
executable text: a doc explaining interpolation contains `#{...}` and will
interpolate it. Escape the sigil in prose that describes it, or write the doc as
a `~S` sigil, which keeps every byte.

## Sigils are expressions

`~` followed by a letter starts a sigil, which the lexer reads whole into one
`Tok::Sigil(Sigil { name, pieces, modifiers })`; no delimiter is a token of its
own.

- **Name.** One lowercase letter, or an uppercase letter followed by uppercase
  letters and digits. A lowercase letter after the name is a lex error
  (`~sigil`, `~Ab`).
- **Delimiters.** `/ | " ' ( [ { <` close at `/ | " ' ) ] } >`, and a triple
  quote (`"` or `'`) opens a heredoc that closes at the same three quotes on a
  line of its own, with that line's indentation stripped. Delimiters do not
  nest: the first closing delimiter ends the body.
- **Modifiers.** The ASCII letters and digits right after the closing
  delimiter.
- **Raw body.** The lexer keeps every escape as written. The one exception is a
  backslash before the closing delimiter: it is dropped and the delimiter is
  text (a heredoc's backslash before its three quotes keeps the quotes). A
  backslash and the character after it are a pair, so `\\` does not escape what
  follows.
- **Interpolation.** A lowercase sigil splits `#{...}` out of its body into
  `StringPiece::Interpolation` pieces, as a string does. An uppercase sigil
  keeps `#{...}` as text, and `\#{` stays text with its backslash in a
  lowercase one. `pieces` is never empty: an empty body is one empty
  `StringPiece::Text`.

The front door (`parse_sigil_call`) builds `sigil_x(<<pieces>>, modifiers)`: the
pieces are the bitstring `interpolated_binary` builds for a string, and the
modifiers are a list of their character codes, as Elixir quotes it. Which `sigil_x/2` runs is ordinary macro
resolution: Kernel's `sigil_s`, `sigil_S`, `sigil_c`, `sigil_C`, `sigil_w` and
`sigil_W` are imported through `lib/runtime.fz`, and a module defines its own
with `defmacro sigil_x(term, modifiers)`. A sigil with no macro is an
undefined-function error naming `sigil_x/2`. A sigil is an expression and a
pattern, never a type or spec token (`token_payload` rejects it).

A macro reads the body's escapes with `Macro.unescape_string/1`, whose reader
is `runtime/src/escape.rs`, the reader the lexer's string literals use. The
lexer is strict (an unknown escape is an error) and `unescape_string` is
lenient (an unknown escape leaves its character, a backslash and a newline
vanish), as in Elixir.

## Captures

`parse_capture_expr` reads `&` as a prefix operator with one operand. Only
two spellings are not expressions and are read from tokens: `&N` with no
space before the integer (the capture argument), and `&op/N` for an operator
such as `&+/2` (`parse_operator_capture`). Every other operand is parsed by
`parse_bp(CAPTURE_OPERAND_BP)`, bp 5: tighter than `when` (4) and `<-` (2),
and including `=` and every binary operator, `/` among them. So
`&Mod.f/1` and `&name/1` come out as `(& [(/ [target, arity])])`, while
`& &1.f`, `&{&1, &2}`, `&[&1]`, `&"#{&1}"` and `&(&1 + 1)` come out as `&`
around the body. The parser does not decide between function reference and
body; `rewrite_capture` in `source_sugar.rs` does, via
`is_function_ref_payload`.
