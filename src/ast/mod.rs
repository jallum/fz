use crate::modules::identity::ModuleName;
use crate::parser::lexer::{Tok, Token};
use crate::source::Span;
use std::collections::BTreeMap;
use std::sync::Arc;

/// A module name as code gives it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleTarget {
    /// A name written in the scope that reads it, which says what it means.
    Unresolved(ModuleName),
    /// A module named outright: by its atom, or by the scope of the `quote`
    /// that wrote the name.
    Exact(ModuleName),
    /// A name a `quote` wrote in a scope that gave it no meaning. Only an
    /// alias the same macro expansion made can give it one.
    Quoted {
        name: ModuleName,
        expansion: Option<VarCounter>,
    },
}

impl ModuleTarget {
    /// The name as given, before any scope is asked.
    pub fn name(&self) -> &ModuleName {
        match self {
            Self::Unresolved(name) | Self::Exact(name) | Self::Quoted { name, .. } => name,
        }
    }

    /// The module `path` below this one.
    pub fn descendant(self, path: impl IntoIterator<Item = String>) -> Self {
        let descend = |name: ModuleName| path.into_iter().fold(name, |name, segment| name.child(segment));
        match self {
            Self::Unresolved(name) => Self::Unresolved(descend(name)),
            Self::Exact(name) => Self::Exact(descend(name)),
            Self::Quoted { name, expansion } => Self::Quoted {
                name: descend(name),
                expansion,
            },
        }
    }
}

impl std::fmt::Display for ModuleTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.name().fmt(f)
    }
}

/// A source callable name: the callable's own identifier, and the module path
/// it was written under when it was written under one. The qualifier is a
/// `ModuleTarget`, so an alias spelling stays separate from an exact reflected
/// identity and the resolver never recovers one from the other by splitting
/// display text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableName {
    pub module: Option<ModuleTarget>,
    pub name: String,
}

/// A call spelled as a name that is not a function: the compiler lowers it
/// where it is written, as a raise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RaisingForm {
    /// `__raise__(exception, reason)` raises the exception as an error whose
    /// Erlang reason is `reason`, any term.
    Raise,
    /// `__reraise__()` continues, as it arrived, the raise the enclosing
    /// `catch` or `rescue` clause was delivered.
    Reraise,
}

impl CallableName {
    /// The raising form this callee spells when called with `arity` arguments.
    pub fn raising_form(&self, arity: usize) -> Option<RaisingForm> {
        if self.module.is_some() {
            return None;
        }
        match (self.name.as_str(), arity) {
            ("__raise__", 2) => Some(RaisingForm::Raise),
            ("__reraise__", 0) => Some(RaisingForm::Reraise),
            _ => None,
        }
    }

    /// The callee a call on `expr` with `arity` arguments names, or `None`
    /// when the target is not a name at all. It is the one reading of a call's
    /// target: body lowering, guard collection, guard reification and the
    /// guard capture walk all ask here, so they cannot disagree about which
    /// shapes are calls. A qualifier that is `ModuleTarget::Exact` names its
    /// module outright.
    pub fn for_call(expr: &Expr, arity: usize) -> Option<Self> {
        match expr {
            Expr::FnRef { name, arity: declared } => (*declared == arity).then(|| name.clone()),
            Expr::Field(module, name) => match &module.node {
                Expr::Atom(module) if !fz_runtime::module_name::is_alias_namespace_atom(module) => Some(Self {
                    module: Some(ModuleTarget::Exact(ModuleName::from_atom_name(module)?)),
                    name: name.clone(),
                }),
                _ => Self::from_expr(expr),
            },
            _ => Self::from_expr(expr),
        }
    }

    pub fn source(name: impl Into<String>) -> Self {
        Self {
            module: None,
            name: name.into(),
        }
    }

    /// `Kernel.-/1`, the function unary minus is.
    pub fn negation() -> Self {
        Self {
            module: Some(ModuleTarget::Unresolved(ModuleName::from_segments(vec![
                "Kernel".to_string(),
            ]))),
            name: "-".to_string(),
        }
    }

    pub fn from_expr(expr: &Expr) -> Option<Self> {
        let mut path = Vec::new();
        let mut current = expr;
        loop {
            match current {
                Expr::Var(var) => {
                    path.push(var.name.clone());
                    path.reverse();
                    let name = path.pop()?;
                    let module = (!path.is_empty()).then(|| ModuleTarget::Unresolved(ModuleName::from_segments(path)));
                    return Some(Self { module, name });
                }
                Expr::Alias(alias) => {
                    path.reverse();
                    let name = path.pop()?;
                    return Some(Self {
                        module: Some(alias.clone().descendant(path)),
                        name,
                    });
                }
                Expr::Atom(atom) if fz_runtime::module_name::is_alias_namespace_atom(atom) => {
                    path.reverse();
                    let name = path.pop()?;
                    let module = path
                        .into_iter()
                        .fold(ModuleName::from_atom_name(atom)?, |module, segment| {
                            module.child(segment)
                        });
                    return Some(Self {
                        module: Some(ModuleTarget::Exact(module)),
                        name,
                    });
                }
                Expr::Field(target, name) => {
                    path.push(name.clone());
                    current = &target.node;
                }
                _ => return None,
            }
        }
    }
}

impl std::fmt::Display for CallableName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(module) = &self.module {
            write!(f, "{module}.")?;
        }
        f.write_str(&self.name)
    }
}

/// A `Vec<Token>` representing a type expression whose resolution is deferred
/// until compiler2 resolves it against the captured namespace.
#[derive(Debug, Clone, PartialEq)]
pub struct TypeExprBody(pub Vec<Token>);

/// The name a rescue or catch clause binds to the raise's stacktrace. It is a
/// special form, not a hygienic variable: wherever it is written, a macro's
/// quote included, it reads the binding of the clause that encloses it.
pub const STACKTRACE: &str = "__STACKTRACE__";

/// The name a macro reads its caller's env by. It is a special form, not a
/// hygienic variable: a macro that emits a macro, through a quote, reads the
/// `__CALLER__` of the macro it emitted.
pub const CALLER: &str = "__CALLER__";

/// Whether `name` is a special form that reads the enclosing scope, so that
/// no quote's context separates the writer from the reader.
pub fn is_scope_special_form(name: &str) -> bool {
    name == STACKTRACE || name == CALLER
}

/// A variable's full identity: its spelling, and where that spelling was
/// written. Two `Var`s with the same `name` but a different `context` never
/// resolve to the same binding — that is what makes macro expansion
/// hygienic. Every map that resolves a variable by name is keyed by `Var`,
/// never by the bare `String`, so a macro's own binding can never shadow or
/// be shadowed by a same-spelled binding written somewhere else.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var {
    pub name: String,
    pub context: VarContext,
}

impl Var {
    pub fn user(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            context: VarContext::user(),
        }
    }
}

impl std::fmt::Display for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)
    }
}

/// Where a variable's name was written, as Elixir records it: a context atom
/// (`nil` for code the user wrote, the quoting module for code a `quote`
/// wrote, the compiler pass for a name the compiler minted) and, once a macro
/// expansion has claimed it, a counter. Two variables are the same variable
/// when their name, context and counter agree. An expansion gives every
/// variable its macro's module quoted a counter of its own, so a macro's
/// variables never meet the caller's or another expansion's.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarContext {
    pub context: Option<AtomName>,
    pub counter: Option<VarCounter>,
}

impl VarContext {
    /// A variable the user wrote: context `nil`, no counter.
    pub const fn user() -> Self {
        VarContext {
            context: None,
            counter: None,
        }
    }

    /// The `k`-th name compiler pass `pass` minted, as Elixir's `&1` is
    /// `{:_&, [counter: n], :elixir_fn}`: the pass is the context, so the name
    /// is no variable the user writes.
    pub fn minted(pass: &str, k: i64) -> Self {
        VarContext {
            context: Some(AtomName::from(pass)),
            counter: Some(VarCounter::Integer(k)),
        }
    }

    pub fn is_user(&self) -> bool {
        self.context.is_none() && self.counter.is_none()
    }
}

/// The counter that makes a variable private to one origin, as Elixir's
/// `counter` meta holds it. `Module { module, n }` is the `n`-th expansion
/// whose caller is `module`; `Integer(n)` is `Macro.unique_var/2`'s, drawn
/// from `:erlang.unique_integer/0`. The two shapes never compare equal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarCounter {
    Module { module: AtomName, n: i64 },
    Integer(i64),
}

pub use fz_runtime::process::AtomName;

/// Wraps an AST node with the source span that produced it. Every Expr
/// and Pattern reference in the AST is `Spanned<…>`; the outer enum
/// values themselves are unwrapped so pattern matching stays clean.
#[derive(Debug, Clone)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    pub fn new(node: T, span: Span) -> Self {
        Self { node, span }
    }

    /// Synthesize a Spanned with no source position. Used by tests and by
    /// generated nodes that have no original span.
    pub fn dummy(node: T) -> Self {
        Self {
            node,
            span: Span::DUMMY,
        }
    }
}

#[derive(Debug, Clone)]
pub enum Expr {
    // literals
    Int(i64),
    Float(f64),
    /// fz-axu.10 (L2) — raw bytes of the quoted binary literal. Pre-L2
    /// this used Rust text storage; widened so byte payloads written as
    /// `"..."` can flow through to L3 desugaring without losing precision.
    /// The L3 pass validates UTF-8 and mints a `utf8`-branded bitstring;
    /// bare binaries skip the brand.
    Binary(Vec<u8>),
    Atom(String),
    Bool(bool),
    Nil,

    // identifier reference
    Var(Var),

    /// A module alias (`Foo.Bar`, `B`). In value position it is the atom of
    /// the module it resolves to.
    Alias(ModuleTarget),

    /// Explicit function reference: `&name/arity` (fz-swt.5).
    /// `name` carries its module qualifier when it has one. Lowers to a thin
    /// `Prim::MakeFnRef` over the fn matching `(name, arity)` exactly, rather
    /// than the bare-name path's "first defined wins".
    FnRef {
        name: CallableName,
        arity: usize,
    },

    /// fz-g58.2.6 — capture expression `&(...)`. The body may contain
    /// `CaptureArg` placeholders; the whole form desugars to a `Lambda` whose
    /// params are the placeholders, in fz-g58.15 (Arc 3). Until then it parses
    /// but neither evaluates nor lowers.
    Capture(Box<Spanned<Expr>>),
    /// fz-g58.2.6 — capture placeholder `&N` (1-based), only meaningful inside
    /// a `Capture` body. Desugars to the Nth lambda parameter in fz-g58.15.
    CaptureArg(usize),

    // collections
    List(Vec<Spanned<Expr>>, Option<Box<Spanned<Expr>>>), // [a, b, c | tail]
    Tuple(Vec<Spanned<Expr>>),
    /// Bitstring literal: `<< field, field, ... >>` where each field carries a value
    /// (an arbitrary expression) and a type/size/endian/signedness/unit spec.
    Bitstring(Vec<BitField<Spanned<Expr>>>),
    Map(Vec<(Spanned<Expr>, Spanned<Expr>)>),
    /// %{m | k => v, ...} — functional update; each key must already exist.
    MapUpdate(Box<Spanned<Expr>>, Vec<(Spanned<Expr>, Spanned<Expr>)>),
    /// `%Mod{field: value, ...}` — named struct construction.
    Struct {
        module: ModuleTarget,
        fields: Vec<(String, Spanned<Expr>)>,
    },
    /// `target.name`: selects `name` of `target`. Read as a value it is a field
    /// read, and as a call target it names a function of a module.
    Field(Box<Spanned<Expr>>, String),
    /// `m[k]` — bracket access, which `Access.get/3` answers: the value `k`
    /// holds, or nil when `m` has none.
    Index(Box<Spanned<Expr>>, Box<Spanned<Expr>>),

    // named call: target(args...) — target is an expr, usually Var. This is
    // distinct from anonymous-function call.
    Call(Box<Spanned<Expr>>, Vec<Spanned<Expr>>),
    // anonymous-function call: target.(args...)
    ClosureCall(Box<Spanned<Expr>>, Vec<Spanned<Expr>>),
    /// Call-argument type ascription: `expr :: TypeExpr`. Consumed by extern
    /// lowering.
    Ascribe(Box<Spanned<Expr>>, TypeExprBody),

    // operators
    BinOp(BinOp, Box<Spanned<Expr>>, Box<Spanned<Expr>>),
    UnOp(UnOp, Box<Spanned<Expr>>),

    // control flow
    If(Box<Spanned<Expr>>, Box<Spanned<Expr>>, Option<Box<Spanned<Expr>>>),
    Case(Option<Box<Spanned<Expr>>>, Vec<MatchClause>),
    Cond(Vec<(Spanned<Expr>, Spanned<Expr>)>),
    With(Vec<WithBinding>, Box<Spanned<Expr>>, Vec<MatchClause>),
    /// fz-5vj — selective `receive do … after … end`. Each clause matches
    /// against a message popped from the mailbox; the optional `after`
    /// clause fires when no message matches within `timeout` milliseconds.
    /// See `docs/receive-matched.md §6, §7`.
    Receive {
        clauses: Vec<MatchClause>,
        after: Option<Box<AfterClause>>,
    },
    /// `try do … rescue … catch … else … after … end`. The body runs under a
    /// handler; a raise in it reaches the first rescue or catch clause that
    /// takes it, and the clause's value is the value of the whole expression.
    /// A raise no clause takes continues outward unchanged, with its kind. `else` clauses match the
    /// body's value outside that protection; `after` runs once on the way out,
    /// whichever way the rest ended, and its value is discarded.
    Try {
        body: Box<Spanned<Expr>>,
        rescue: Vec<RescueClause>,
        catch: Vec<CatchClause>,
        else_clauses: Vec<MatchClause>,
        after: Option<Box<Spanned<Expr>>>,
        form: TryForm,
    },

    // bindings
    // pattern = expr (rebinds names; immutable, just shadows)
    Match(Spanned<Pattern>, Box<Spanned<Expr>>),

    // sequence of expressions; result is the last
    Block(Vec<Spanned<Expr>>),

    // anonymous fn: `fn p1 -> b1; p2 when g -> b2 end`. A non-empty list of
    // clauses, mirroring Elixir's `fn`. A single unguarded clause lowers and
    // evals directly; multi-clause and guarded forms desugar to a
    // pattern-matrix lambda in fz-g58.15 (Arc 3).
    Lambda {
        occurrence: LambdaOccurrence,
        clauses: Vec<LambdaClause>,
    },

    // macro support (fz-ul4.10):
    /// `quote do: <e>` / `quote do <e> end`. Holds the quoted-source cursor
    /// for `<e>` itself, not a decoded `Expr`, plus every `unquote(...)`
    /// inside it, already decoded in walk order and sharing the enclosing
    /// function's `LambdaOccurrences` counter. Decoding stops at the quote's
    /// own shape; an `unquote`'s content is ordinary code and decodes
    /// eagerly, alongside it. Lowering (compiler2 jobs/body.rs) walks the
    /// cursor directly, taking the next decoded splice at each `unquote` and
    /// binding each call to its callable.
    Quote(QuoteForm, crate::compiler2::QuotedSourceCursor, Vec<Spanned<Expr>>),
    /// `unquote(<e>)`. Only meaningful inside a Quote; outside, evaluation
    /// errors. The macro expansion pass (.10.3) is also responsible for
    /// rejecting any leftover Unquote nodes after expansion completes.
    Unquote(Box<Spanned<Expr>>),
}

impl Expr {
    /// The expressions a tuple, list or map literal is built from, in the order
    /// they are written. `None` for any other expression.
    pub fn aggregate_parts(&self) -> Option<Vec<&Spanned<Expr>>> {
        match self {
            Expr::Tuple(items) => Some(items.iter().collect()),
            Expr::List(items, tail) => Some(items.iter().chain(tail.as_deref()).collect()),
            Expr::Map(entries) => Some(entries.iter().flat_map(|(key, value)| [key, value]).collect()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Neq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    Or,
    Cons, // |  (head | tail)

    // Elixir-aligned operators. Like Cons, these never reach IR
    // lowering: the frontend desugar pass (src/frontend/macros.rs) rewrites
    // them into ordinary calls or constructions first.
    ListConcat,   // ++   list concatenation
    ListSubtract, // --   list subtraction
    BinConcat,    // <>   binary concatenation
    Range,        // ..   a..b
    RangeStep,    // //   (a..b)//step — valid only with a Range on the left
    In,           // in   membership (desugars to Enum.member?)
    NotIn,        // not in
}

impl BinOp {
    /// The Kernel function an arithmetic operator is, so a body and a guard
    /// both resolve the operator through the namespace.
    pub fn arithmetic_function(self) -> Option<&'static str> {
        match self {
            Self::Add => Some("+"),
            Self::Sub => Some("-"),
            Self::Mul => Some("*"),
            Self::Div => Some("/"),
            Self::Rem => Some("%"),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone)]
pub struct MatchClause {
    pub pattern: Spanned<Pattern>,
    pub guard: Option<Spanned<Expr>>,
    pub body: Spanned<Expr>,
    /// Span of the whole clause: `pattern when guard -> body`.
    pub span: Span,
}

pub use fz_runtime::function_denotation::LambdaOccurrence;

#[derive(Debug, Clone)]
pub struct LambdaClause {
    pub params: Vec<Spanned<Pattern>>,
    pub guard: Option<Spanned<Expr>>,
    pub body: Spanned<Expr>,
    /// Span of the whole clause: `params [when guard] -> body`.
    pub span: Span,
}

/// fz-5vj — `after <timeout_ms> -> <body>` tail clause on a `receive`.
/// `timeout` is an arbitrary expression so users can write `after 0`,
/// `after 500`, `after some_var`, etc. Semantics: `0` skips parking
/// entirely (peek-only); `infinity` (an atom, checked by the runtime)
/// means no timer.
#[derive(Debug, Clone)]
pub struct AfterClause {
    pub timeout: Spanned<Expr>,
    pub body: Spanned<Expr>,
    /// Span of the full `after <expr> -> <body>` clause; threaded into
    /// `ReceiveAfter.span` for diagnostics.
    pub span: Span,
}

/// One `rescue` clause, in one of the five head shapes Elixir admits:
/// `e`, `Alias`, `[A, B]`, `e in Alias`, `e in [A, B]`.
#[derive(Debug, Clone)]
pub struct RescueClause {
    /// The variable the exception is bound to, when the head names one.
    pub binding: Option<Spanned<Var>>,
    /// The exceptions the clause takes, each with the span of the name as
    /// written. Empty takes every exception, the way a bare variable does.
    pub exceptions: Vec<Spanned<ModuleTarget>>,
    pub body: Spanned<Expr>,
    /// Span of the whole clause: `head -> body`.
    pub span: Span,
}

/// One `catch` clause: `kind, value when guard -> body`. A clause written
/// with one head, `value -> body`, is a clause for throws, so its kind is the
/// atom pattern `:throw`.
#[derive(Debug, Clone)]
pub struct CatchClause {
    pub kind: Spanned<Pattern>,
    pub value: Spanned<Pattern>,
    pub guard: Option<Spanned<Expr>>,
    pub body: Spanned<Expr>,
    /// Span of the whole clause: `heads when guard -> body`.
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum WithBinding {
    /// `pattern <- expr` or `pattern when guard <- expr`
    Match {
        pattern: Spanned<Pattern>,
        guard: Option<Box<Spanned<Expr>>>,
        expr: Spanned<Expr>,
    },
    /// arbitrary expression in the with-chain (rare)
    Bare(Spanned<Expr>),
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard,
    Var(Var),
    Int(i64),
    Float(f64),
    /// fz-axu.10 (L2) — see `Expr::Binary`. Carries raw bytes; L3 narrows
    /// to UTF-8 + utf8 brand for matching against branded subjects.
    Binary(Vec<u8>),
    Atom(String),
    Bool(bool),
    Nil,
    Tuple(Vec<Spanned<Pattern>>),
    List(Vec<Spanned<Pattern>>, Option<Box<Spanned<Pattern>>>), // [a, b | rest]
    Map(Vec<(Spanned<Pattern>, Spanned<Pattern>)>),
    Struct {
        module: ModuleTarget,
        fields: Vec<(String, Spanned<Pattern>)>,
    },
    /// fz-5vj — `^name` pinned variable. The matcher compares the
    /// scrutinee against the value bound to `name` in the enclosing
    /// scope (snapshotted at pattern-match time for `receive`).
    Pinned(Var),
    /// Any atom: what Elixir's `%m{}` demands of the `__struct__` it binds.
    AnyAtom,
    /// `p1 = p2`: both patterns match the same subject.
    Both(Box<Spanned<Pattern>>, Box<Spanned<Pattern>>),
    /// Bitstring pattern: `<< field, field, ... >>`. Each field's `value` is a
    /// Pattern (binds variables or matches a literal); the spec governs how
    /// many bits to consume and how to interpret them.
    Bitstring(Vec<PatternField>),
}

// ----------------------------------------------------------------------
// Bitstring fields (shared between expressions and patterns)
// ----------------------------------------------------------------------

/// One field of a bitstring, as an expression constructs it or a pattern reads
/// it: `V` is its value, `S` the sizes its spec may name.
#[derive(Debug, Clone)]
pub struct BitField<V, S = BitSize> {
    pub value: V,
    pub spec: BitFieldSpec<S>,
}

/// A field of a bitstring pattern.
pub type PatternField = BitField<Spanned<Pattern>, PatternBitSize>;

/// The most bytes one integer field of a literal holds. Seven bytes is the
/// widest big-endian unsigned value that is always a small integer.
const LITERAL_FIELD_BYTES: usize = 7;

/// The integer fields a literal binary spells: one big-endian unsigned field
/// per run of up to `LITERAL_FIELD_BYTES` bytes, none for the empty literal.
/// A bitstring pattern over these fields tests `<<"ab">>` exactly as it tests
/// `<<0x6162 :: 16>>`.
pub fn binary_literal_fields(bytes: &[u8], span: crate::source::Span) -> Vec<PatternField> {
    bytes
        .chunks(LITERAL_FIELD_BYTES)
        .map(|run| BitField {
            value: Spanned::new(
                Pattern::Int(run.iter().fold(0, |value, &byte| (value << 8) | i64::from(byte))),
                span,
            ),
            spec: BitFieldSpec {
                size: Some(PatternBitSize::Literal(8 * run.len() as u32)),
                ..BitFieldSpec::default()
            },
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct BitFieldSpec<S = BitSize> {
    pub ty: BitType,
    pub size: Option<S>,
    pub endian: Endian,
    pub signed: bool,
    pub unit: Option<u32>,
}

impl<S> Default for BitFieldSpec<S> {
    fn default() -> Self {
        Self {
            ty: BitType::Integer,
            size: None,
            endian: Endian::Big,
            signed: false,
            unit: None,
        }
    }
}

pub use fz_runtime::bitstr::{BitType, Endian};

/// What builds a piece of quoted code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuoteForm {
    /// A `quote`. What it builds is a macro's to hand out: a node has no place
    /// in the source, and each `unquote` is checked to be quoted code.
    Quote,
    /// A definition that holds an `unquote`, as the module body reads it. What
    /// it builds is the definition as written, metadata and all.
    Fragment,
}

/// What the program text says about a segment's size, without the value a
/// run-time size reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitSizeKnowledge {
    /// No `size(..)`: the type's default, or the rest of the binary.
    Absent,
    Literal(u32),
    /// A size read at run time.
    Runtime,
    /// As long as a pinned binary: whole bytes.
    ByteSizeOf,
}

/// The bits a segment spans beyond the whole bytes it spans, as far as the
/// program text says; `None` where a run-time size or a bitstring of unknown
/// alignment leaves it open. A segment of whole bytes is `Some(0)`.
/// `source_is_binary` says whether the value an unsized `bits` segment holds is
/// a binary. A `utf` segment is always whole bytes, and an unsized `binary` is
/// whole bytes. `bits_past_whole_bytes` sums them.
pub fn bit_remainder(ty: BitType, size: BitSizeKnowledge, unit: Option<u32>, source_is_binary: bool) -> Option<u64> {
    let unit = u64::from(unit.unwrap_or(ty.default_unit()));
    let default_bits = match ty {
        BitType::Utf8 | BitType::Utf16 | BitType::Utf32 => return Some(0),
        BitType::Integer => Some(8),
        BitType::Float => Some(64),
        BitType::Binary => return bit_remainder_of_binary(size, unit),
        BitType::Bits => None,
    };
    match size {
        BitSizeKnowledge::Absent => match ty {
            BitType::Bits => source_is_binary.then_some(0),
            _ => default_bits.map(|size| size * unit % 8),
        },
        BitSizeKnowledge::Literal(size) => Some(u64::from(size) * unit % 8),
        BitSizeKnowledge::Runtime => unit.is_multiple_of(8).then_some(0),
        BitSizeKnowledge::ByteSizeOf => Some(0),
    }
}

/// The bits a run of segments spans past a whole byte, given what each one
/// spans (`bit_remainder`); `None` when any of them leaves it open. The one sum
/// behind a construction's type, a match's subject and a running offset.
pub fn bits_past_whole_bytes(remainders: impl IntoIterator<Item = Option<u64>>) -> Option<u64> {
    remainders
        .into_iter()
        .try_fold(0, |total, bits| bits.map(|bits| (total + bits) % 8))
}

fn bit_remainder_of_binary(size: BitSizeKnowledge, unit: u64) -> Option<u64> {
    match size {
        BitSizeKnowledge::Absent | BitSizeKnowledge::ByteSizeOf => Some(0),
        BitSizeKnowledge::Literal(size) => Some(u64::from(size) * unit % 8),
        BitSizeKnowledge::Runtime => unit.is_multiple_of(8).then_some(0),
    }
}

/// The size a construction names for a field.
#[derive(Debug, Clone)]
pub enum BitSize {
    /// `::8`, `::16`, `::size(42)` with a literal
    Literal(u32),
    /// `::size(n)` where n is an in-scope variable name
    Var(Spanned<Var>),
    /// `::size(n * 2 - 1)`: any other expression over names in scope.
    Expr(Box<Spanned<Expr>>),
}

/// The size a pattern names for a field.
#[derive(Debug, Clone)]
pub enum PatternBitSize {
    /// `::8`, `::16`, `::size(42)` with a literal
    Literal(u32),
    /// `::size(n)` where n is a name bound before the pattern began or by an
    /// earlier field of it
    Var(Spanned<Var>),
    /// `::size(^n)`: only the binding `n` had before the pattern began, even
    /// when an earlier field of the same bitstring binds a variable `n`.
    Pinned(Spanned<Var>),
    /// `::size(n * 2 - 1)`: any other expression over names in scope. Its names
    /// are earlier fields of the same bitstring or names bound before the
    /// pattern began, and an expression that errors fails the match. Each
    /// `^name` written in it is a variable of its own, which `pins` maps to the
    /// name whose binding from before the pattern began it reads.
    Expr {
        expr: Box<Spanned<Expr>>,
        pins: BTreeMap<Var, Var>,
    },
    /// A pinned `binary` segment with no size of its own: it is exactly as long
    /// as the binary the pinned variable holds, so `<<^p::binary, rest::binary>>`
    /// is `p` followed by the remainder. Only a pattern has one.
    ByteSizeOf(Var),
}

impl From<BitSize> for PatternBitSize {
    fn from(size: BitSize) -> Self {
        match size {
            BitSize::Literal(bits) => PatternBitSize::Literal(bits),
            BitSize::Var(name) => PatternBitSize::Var(name),
            BitSize::Expr(expr) => PatternBitSize::of_expr(*expr),
        }
    }
}

impl PatternBitSize {
    /// The size a pattern's `size(expr)` names. A pin is a pattern's own
    /// form, so it is taken out of the expression here and no reader of the
    /// size ever meets a call to `^`.
    fn of_expr(expr: Spanned<Expr>) -> Self {
        if let Some(name) = pinned_variable(&expr.node) {
            return PatternBitSize::Pinned(Spanned::new(name.clone(), expr.span));
        }
        let mut pins = BTreeMap::new();
        let expr = Box::new(name_pins(expr, &mut pins));
        PatternBitSize::Expr { expr, pins }
    }
}

/// The variable `^name` pins, when `expr` is a pin.
fn pinned_variable(expr: &Expr) -> Option<&Var> {
    let Expr::Call(target, args) = expr else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let pin = CallableName::for_call(&target.node, 1).is_some_and(|name| name.module.is_none() && name.name == "^");
    match &arg.node {
        Expr::Var(name) if pin => Some(name),
        _ => None,
    }
}

/// `expr` with each pin read as a variable minted for it, which `pins` maps to
/// the name it pins. No pattern binds a minted variable, so `^n` and `n` in one
/// size are two variables.
fn name_pins(expr: Spanned<Expr>, pins: &mut BTreeMap<Var, Var>) -> Spanned<Expr> {
    if let Some(name) = pinned_variable(&expr.node) {
        let minted = Var {
            name: name.name.clone(),
            context: VarContext::minted("^", pins.len() as i64),
        };
        pins.insert(minted.clone(), name.clone());
        return Spanned::new(Expr::Var(minted), expr.span);
    }
    let mut name_boxed = |inner: Box<Spanned<Expr>>| Box::new(name_pins(*inner, pins));
    let node = match expr.node {
        Expr::BinOp(op, left, right) => Expr::BinOp(op, name_boxed(left), name_boxed(right)),
        Expr::UnOp(op, inner) => Expr::UnOp(op, name_boxed(inner)),
        Expr::Ascribe(inner, ty) => Expr::Ascribe(name_boxed(inner), ty),
        Expr::Call(target, args) => Expr::Call(target, args.into_iter().map(|arg| name_pins(arg, pins)).collect()),
        other => other,
    };
    Spanned::new(node, expr.span)
}

impl From<BitFieldSpec> for BitFieldSpec<PatternBitSize> {
    fn from(spec: BitFieldSpec) -> Self {
        BitFieldSpec {
            ty: spec.ty,
            size: spec.size.map(PatternBitSize::from),
            endian: spec.endian,
            signed: spec.signed,
            unit: spec.unit,
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnClause {
    pub params: Vec<Spanned<Pattern>>,
    pub guard: Option<Spanned<Expr>>,
    pub body: Spanned<Expr>,
    /// The spec group in force for this clause, shared by its successive
    /// clauses. Each spec keeps the item that declares it.
    pub specs: Arc<[SpecDecl]>,
    /// Exception constructed by a declared argument failure clause.
    pub declared_failure: Option<ModuleTarget>,
    /// Span of the whole clause: from the `fn`/`defmacro` keyword through
    /// the body's last token.
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SpecDecl {
    pub name: String,
    /// Which of its definition's items wrote it, and so which scope its type
    /// names are read in.
    pub item: usize,
    /// Per-parameter type-expression body tokens. `param_body_tokens.len()`
    /// gives the declared arity (used for parse-time arity-vs-fn checks).
    pub param_body_tokens: Vec<TypeExprBody>,
    /// Result type-expression body tokens.
    pub result_body_tokens: TypeExprBody,
    /// Optional constrained type variables from `when t: Bound`.
    pub constraints: Vec<(String, TypeExprBody)>,
}

impl SpecDecl {
    /// The `when` entries that bound their variable. Elixir's `t: var`
    /// declares `t` a type variable with no bound, which is what a variable
    /// without an entry already is, so it bounds nothing.
    pub fn bounds(&self) -> impl Iterator<Item = &(String, TypeExprBody)> {
        self.constraints.iter().filter(|(_, bound)| !bound.declares_no_bound())
    }
}

impl TypeExprBody {
    /// Elixir's `var`, the bound of a type variable that has none.
    pub fn declares_no_bound(&self) -> bool {
        matches!(self.0.as_slice(), [token] if matches!(token.tok, Tok::Ident(ref name) if name == "var"))
    }
}

#[derive(Debug, Clone)]
pub struct TypeAliasDecl {
    pub name: String,
    pub name_span: Span,
    /// Whether `@typep` declares it.
    pub is_private: bool,
    /// Formal type parameters from `@type name(t, u) :: ...`.
    /// Empty for monomorphic aliases.
    pub params: Vec<String>,
    /// Raw type-expression tokens for the body, terminated by but not
    /// including the trailing newline / eof / end.
    pub body_tokens: TypeExprBody,
    /// Span of the whole `@type ... :: ...` declaration.
    pub span: Span,
}

/// What wrote a `try`: the keyword itself, or a function definition whose body
/// carries `rescue`, `catch`, `else` or `after` beside its `do`, which Elixir
/// reads as a `try` around the body. Diagnostics name the form as it was
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TryForm {
    Try,
    Definition(DefinitionForm),
}

impl TryForm {
    /// The definition form named `keyword`, if it is one.
    pub fn definition(keyword: &str) -> Option<Self> {
        DefinitionForm::of(keyword).map(Self::Definition)
    }

    pub fn keyword(self) -> &'static str {
        match self {
            Self::Try => "try",
            Self::Definition(form) => form.keyword(),
        }
    }
}

/// A keyword that defines a function: whether the function is a macro, and
/// whether it is private to its module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionForm {
    Def,
    Defp,
    Defmacro,
    Defmacrop,
}

impl DefinitionForm {
    pub fn of(keyword: &str) -> Option<Self> {
        Some(match keyword {
            "def" => Self::Def,
            "defp" => Self::Defp,
            "defmacro" => Self::Defmacro,
            "defmacrop" => Self::Defmacrop,
            _ => return None,
        })
    }

    pub fn keyword(self) -> &'static str {
        match self {
            Self::Def => "def",
            Self::Defp => "defp",
            Self::Defmacro => "defmacro",
            Self::Defmacrop => "defmacrop",
        }
    }

    pub fn is_macro(self) -> bool {
        matches!(self, Self::Defmacro | Self::Defmacrop)
    }

    pub fn is_private(self) -> bool {
        matches!(self, Self::Defp | Self::Defmacrop)
    }
}

#[cfg(test)]
mod ast_test;
