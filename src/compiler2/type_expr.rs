//! Compiler2-owned syntactic type-expression parse.
//!
//! A type expression — an `@spec` argument or result, an `@type` body, a
//! parameter annotation, an extern signature — is parsed from its
//! `TypeExprBody` tokens into a purely *syntactic* tree. Names stay bare
//! [`TypeExpr::Name`]: the parser never decides whether a name is a builtin
//! scalar, a declared alias, or a free type variable, and it consults no
//! environment. That classification is a *resolution* question, answered
//! against the namespace captured where the declaration appears (see
//! `fz-rh2.12.1`/`.3`), not a parse-time one.
//!
//! This is the in-house replacement for the old-world `crate::type_expr`
//! parser, which welds a `ModuleTypeEnv` into the grammar — name-vs-var and
//! arity are decided mid-parse there. That coupling is exactly the
//! whole-program assumption the incremental compiler rejects, so the grammar
//! comes in-house clean and resolution-free.
//!
//! `parse_type_def_body` is consumed by scoping (fz-rh2.12.1); the reference
//! walk (fz-rh2.12.12) and resolver (fz-rh2.12.3) consume the rest.

use super::namespace::ENCLOSING_MODULE;
use crate::diag::diagnostic::DiagCode;
use crate::diag::{Diagnostic, codes};
use crate::parser::lexer::{Tok, Token};
use crate::source::Span;

/// A syntactic type expression. Every user name — scalar, alias, or
/// variable — is a [`TypeExpr::Name`] until resolution classifies it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    /// A name in type position: `integer`, `t`, `SomeModule.t`, `t(float)`.
    /// `path` holds the dotted segments; `args` the optional `(...)`
    /// application. Builtins, aliases, and free variables all arrive here.
    /// `span` covers the name as written, the whole dotted path, so a name
    /// resolution refuses is reported under it.
    Name {
        path: Vec<String>,
        args: Vec<TypeExpr>,
        span: Span,
    },
    /// `[T]`.
    List(Box<TypeExpr>),
    /// `[]` — the empty-list type.
    EmptyList,
    /// `{T, U, …}`.
    Tuple(Vec<TypeExpr>),
    /// A function type: Elixir's `(A, B -> R)` and `(-> R)`, or fz's
    /// `(A, B) -> R` and `() -> R`.
    Arrow {
        params: Vec<TypeExpr>,
        result: Box<TypeExpr>,
    },
    /// `A | B | …`.
    Union(Vec<TypeExpr>),
    /// `%Mod{field: T, …}`. `span` covers the whole record, from `%` to
    /// `}`, as a struct literal's does.
    StructRecord {
        module: Vec<String>,
        span: Span,
        fields: Vec<(String, TypeExpr)>,
    },
    /// `%{k => v, …}` — the structural map type, parity with `[T]` for
    /// lists. Keys stay syntactic here; resolution reads each as a literal
    /// field or as the kinds of key a type covers.
    Map(Vec<MapTypePair>),
    /// `:ok`, and the literals `nil`, `true` and `false`, which are the atoms
    /// of those names.
    AtomLit(String),
    /// `42`.
    IntLit(i64),
    /// `2.5`, stored as its bit pattern to match the lattice's float key.
    FloatLit(u64),
    /// `_`.
    Wildcard,
}

/// One entry of a map type: `key => value`, `required(key) => value` or
/// `optional(key) => value`. `required` is the default and writes the same
/// entry as no wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MapTypePair {
    pub key: TypeExpr,
    pub optional: bool,
    pub value: TypeExpr,
}

impl MapTypePair {
    fn required(key: TypeExpr, value: TypeExpr) -> Self {
        Self {
            key,
            optional: false,
            value,
        }
    }
}

/// How an `@type` declaration wraps its inner type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NominalKind {
    /// `@type t :: <type>` — a transparent alias.
    Plain,
    /// `@type B :: refines T` — a brand over the structural inner `T`.
    Refines,
    /// `@type T :: opaque U` — a brand over the structural inner `U`, exactly
    /// like `Refines`. A value of `T` is a value of `U`; hiding `U`'s
    /// structure from code outside the declaring module is unbuilt.
    Opaque,
    /// The synthetic `Protocol.t` domain marker `note_protocol_domain_type`
    /// installs. Resolves to a bare nominal tag with no inner structure — no
    /// source expression can produce this kind directly.
    ProtocolDomain,
}

/// The parsed body of an `@type` declaration: a nominal kind over an inner
/// type expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDefBody {
    pub kind: NominalKind,
    pub inner: TypeExpr,
}

impl TypeExpr {
    /// Visits every one-segment name in source order, with the span it is
    /// written at: the names a type variable can be spelled with.
    pub fn visit_bare_names(&self, visit: &mut impl FnMut(&str, Span)) {
        match self {
            TypeExpr::Name { path, args, span } => {
                if let [name] = path.as_slice() {
                    visit(name, *span);
                }
                args.iter().for_each(|arg| arg.visit_bare_names(visit));
            }
            TypeExpr::List(inner) => inner.visit_bare_names(visit),
            TypeExpr::Tuple(elems) | TypeExpr::Union(elems) => {
                elems.iter().for_each(|elem| elem.visit_bare_names(visit))
            }
            TypeExpr::Arrow { params, result } => {
                params.iter().for_each(|param| param.visit_bare_names(visit));
                result.visit_bare_names(visit);
            }
            TypeExpr::StructRecord { fields, .. } => fields.iter().for_each(|(_, field)| field.visit_bare_names(visit)),
            TypeExpr::Map(entries) => entries.iter().for_each(|pair| {
                pair.key.visit_bare_names(visit);
                pair.value.visit_bare_names(visit);
            }),
            TypeExpr::EmptyList
            | TypeExpr::AtomLit(_)
            | TypeExpr::IntLit(_)
            | TypeExpr::FloatLit(_)
            | TypeExpr::Wildcard => {}
        }
    }
}

/// A type expression that cannot be read, or that names what is not there,
/// with the offending span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeExprError {
    pub code: DiagCode,
    pub msg: String,
    pub span: Span,
}

impl TypeExprError {
    pub(crate) fn diagnostic(self) -> Diagnostic {
        Diagnostic::error(self.code, self.msg, self.span)
    }
}

/// Parses a complete type expression, requiring every token be consumed (a
/// trailing `Eof` is allowed).
pub fn parse_type_expr(tokens: &[Token]) -> Result<TypeExpr, TypeExprError> {
    let mut parser = TypeExprParser { tokens, pos: 0 };
    let expr = parser.parse_union()?;
    parser.expect_end()?;
    Ok(expr)
}

/// Parses the body of an `@type` declaration: an optional `refines` / `opaque`
/// nominal prefix over an inner type expression.
pub fn parse_type_def_body(tokens: &[Token]) -> Result<TypeDefBody, TypeExprError> {
    let (kind, rest) = match tokens.first().map(|token| &token.tok) {
        Some(Tok::Ident(word)) if word == "refines" => (NominalKind::Refines, &tokens[1..]),
        Some(Tok::Ident(word)) if word == "opaque" => (NominalKind::Opaque, &tokens[1..]),
        _ => (NominalKind::Plain, tokens),
    };
    if matches!(kind, NominalKind::Refines | NominalKind::Opaque) && is_empty_body(rest) {
        let span = tokens.first().map(|token| token.span).unwrap_or(Span::DUMMY);
        return Err(TypeExprError {
            code: codes::RESOLVE_TYPE_ALIAS,
            msg: "a nominal `@type` body requires an inner type".to_string(),
            span,
        });
    }
    let inner = parse_type_expr(rest)?;
    Ok(TypeDefBody { kind, inner })
}

fn is_empty_body(tokens: &[Token]) -> bool {
    tokens.iter().all(|token| matches!(token.tok, Tok::Eof))
}

struct TypeExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> TypeExprParser<'a> {
    fn peek(&self) -> &'a Tok {
        self.tokens.get(self.pos).map(|token| &token.tok).unwrap_or(&Tok::Eof)
    }

    fn peek_span(&self) -> Span {
        self.tokens
            .get(self.pos)
            .or_else(|| self.tokens.last())
            .map(|token| token.span)
            .unwrap_or(Span::DUMMY)
    }

    fn bump(&mut self) {
        self.pos += 1;
    }

    /// The span from `start` through the last token consumed.
    fn span_from(&self, start: Span) -> Span {
        self.tokens
            .get(self.pos.saturating_sub(1))
            .map_or(start, |last| start.merge(last.span))
    }

    fn at_end(&self) -> bool {
        matches!(self.peek(), Tok::Eof)
    }

    fn err(&self, msg: impl Into<String>) -> TypeExprError {
        TypeExprError {
            code: codes::RESOLVE_TYPE_ALIAS,
            msg: msg.into(),
            span: self.peek_span(),
        }
    }

    fn expect(&mut self, want: &Tok, ctx: &str) -> Result<(), TypeExprError> {
        if std::mem::discriminant(self.peek()) == std::mem::discriminant(want) {
            self.bump();
            Ok(())
        } else {
            Err(self.err(format!("expected {}, got {}", ctx, self.peek())))
        }
    }

    fn expect_end(&mut self) -> Result<(), TypeExprError> {
        if self.at_end() {
            Ok(())
        } else {
            Err(self.err(format!("unexpected trailing token {}", self.peek())))
        }
    }

    /// A type, with the label that may precede it: `n :: integer | atom`
    /// annotates the whole union, as Elixir's `::` binds loosest. Every
    /// position that holds a type reads it through here, so a label is
    /// accepted in all of them or in none.
    fn parse_union(&mut self) -> Result<TypeExpr, TypeExprError> {
        self.skip_label();
        let first = self.parse_primary()?;
        if !matches!(self.peek(), Tok::Bar) {
            return Ok(first);
        }
        let mut elems = vec![first];
        while matches!(self.peek(), Tok::Bar) {
            self.bump();
            elems.push(self.parse_primary()?);
        }
        Ok(TypeExpr::Union(elems))
    }

    /// Consumes `label ::`. The label says what the position is for and
    /// means nothing to the type: a name, a literal or `_`, as Elixir accepts
    /// (it warns when the label is not a variable).
    fn skip_label(&mut self) {
        let is_label = matches!(
            self.peek(),
            Tok::Ident(_) | Tok::Upper(_) | Tok::Int(_) | Tok::Atom(_) | Tok::Underscore
        );
        let colon_colon_follows = matches!(
            self.tokens.get(self.pos + 1).map(|token| &token.tok),
            Some(Tok::ColonColon)
        );
        if is_label && colon_colon_follows {
            self.bump();
            self.bump();
        }
    }

    fn parse_primary(&mut self) -> Result<TypeExpr, TypeExprError> {
        match self.peek() {
            Tok::LBrack => self.parse_list(),
            Tok::LBrace => self.parse_tuple(),
            Tok::LParen => self.parse_paren_or_arrow(),
            Tok::Percent => self.parse_struct_record(),
            Tok::PercentLBrace => self.parse_map(),
            Tok::Underscore => {
                self.bump();
                Ok(TypeExpr::Wildcard)
            }
            Tok::Atom(name) => {
                self.bump();
                Ok(TypeExpr::AtomLit(name.clone()))
            }
            Tok::Int(n) => {
                self.bump();
                Ok(TypeExpr::IntLit(*n))
            }
            Tok::Float(f) => {
                self.bump();
                Ok(TypeExpr::FloatLit(f.to_bits()))
            }
            Tok::Nil | Tok::True | Tok::False => {
                let literal = match self.peek() {
                    Tok::Nil => "nil",
                    Tok::True => "true",
                    _ => "false",
                };
                self.bump();
                Ok(TypeExpr::AtomLit(literal.to_string()))
            }
            Tok::Ident(name) | Tok::Upper(name) => {
                let start = self.peek_span();
                self.bump();
                self.parse_name(name.clone(), start)
            }
            other => Err(self.err(format!("expected a type expression, got {}", other))),
        }
    }

    /// Parses a (possibly dotted) name with an optional type-argument
    /// application: `t`, `t(float)`, `SomeModule.t`, `SomeModule.t(float)`. No
    /// classification or arity check — that is resolution's job.
    fn parse_name(&mut self, first: String, start: Span) -> Result<TypeExpr, TypeExprError> {
        let mut path = vec![first];
        while matches!(self.peek(), Tok::Dot) {
            self.bump();
            match self.peek() {
                Tok::Ident(segment) | Tok::Upper(segment) => {
                    self.bump();
                    path.push(segment.clone());
                }
                other => return Err(self.err(format!("expected a name segment after `.`, got {}", other))),
            }
        }
        let span = self.span_from(start);
        let args = if matches!(self.peek(), Tok::LParen) {
            self.parse_args()?
        } else {
            Vec::new()
        };
        Ok(TypeExpr::Name { path, args, span })
    }

    fn parse_args(&mut self) -> Result<Vec<TypeExpr>, TypeExprError> {
        self.expect(&Tok::LParen, "`(`")?;
        let mut args = Vec::new();
        if !matches!(self.peek(), Tok::RParen) {
            args.push(self.parse_union()?);
            while matches!(self.peek(), Tok::Comma) {
                self.bump();
                args.push(self.parse_union()?);
            }
        }
        self.expect(&Tok::RParen, "`)` after type arguments")?;
        Ok(args)
    }

    fn parse_list(&mut self) -> Result<TypeExpr, TypeExprError> {
        self.expect(&Tok::LBrack, "`[`")?;
        if matches!(self.peek(), Tok::RBrack) {
            self.bump();
            return Ok(TypeExpr::EmptyList);
        }
        let elem = self.parse_union()?;
        self.expect(&Tok::RBrack, "`]`")?;
        Ok(TypeExpr::List(Box::new(elem)))
    }

    fn parse_tuple(&mut self) -> Result<TypeExpr, TypeExprError> {
        self.expect(&Tok::LBrace, "`{`")?;
        let mut elems = Vec::new();
        if !matches!(self.peek(), Tok::RBrace) {
            elems.push(self.parse_union()?);
            while matches!(self.peek(), Tok::Comma) {
                self.bump();
                elems.push(self.parse_union()?);
            }
        }
        self.expect(&Tok::RBrace, "`}`")?;
        Ok(TypeExpr::Tuple(elems))
    }

    fn parse_paren_or_arrow(&mut self) -> Result<TypeExpr, TypeExprError> {
        self.expect(&Tok::LParen, "`(`")?;
        let mut elems = Vec::new();
        if !matches!(self.peek(), Tok::RParen | Tok::Arrow) {
            elems.push(self.parse_union()?);
            while matches!(self.peek(), Tok::Comma) {
                self.bump();
                elems.push(self.parse_union()?);
            }
        }
        if matches!(self.peek(), Tok::Arrow) {
            self.bump();
            let result = self.parse_union()?;
            self.expect(&Tok::RParen, "`)` closing the function type")?;
            return Ok(TypeExpr::Arrow {
                params: elems,
                result: Box::new(result),
            });
        }
        self.expect(&Tok::RParen, "`)`")?;
        if matches!(self.peek(), Tok::Arrow) {
            return Err(self.err("a function type writes its arrow inside the parentheses: `(A, B -> R)`, or `(-> R)` with no parameters"));
        }
        if elems.len() == 1 {
            Ok(elems.pop().unwrap())
        } else {
            Err(self.err("parentheses hold one type or a function type `(A, B -> R)`; a tuple is `{T, U}`"))
        }
    }

    fn parse_struct_record(&mut self) -> Result<TypeExpr, TypeExprError> {
        let start = self.peek_span();
        self.expect(&Tok::Percent, "`%`")?;
        let module = self.parse_module_path()?;
        self.expect(&Tok::LBrace, "`{` after struct-record module")?;
        let mut fields = Vec::new();
        if !matches!(self.peek(), Tok::RBrace) {
            loop {
                let name = self.parse_field_name()?;
                let ty = self.parse_union()?;
                fields.push((name, ty));
                if !matches!(self.peek(), Tok::Comma) {
                    break;
                }
                self.bump();
            }
        }
        self.expect(&Tok::RBrace, "`}` after struct-record fields")?;
        Ok(TypeExpr::StructRecord {
            module,
            span: self.span_from(start),
            fields,
        })
    }

    /// `%{k => v, …}`, mirroring the value-level map literal's two key
    /// forms (`frontdoor.rs::parse_map_entries`): an atom-shorthand `key:`
    /// (bare atom/ident followed by `:`, or the pre-lexed `KwKey`) and the
    /// canonical `key => value` for any other key expression.
    fn parse_map(&mut self) -> Result<TypeExpr, TypeExprError> {
        self.expect(&Tok::PercentLBrace, "`%{`")?;
        let mut pairs = Vec::new();
        if !matches!(self.peek(), Tok::RBrace) {
            loop {
                pairs.push(self.parse_map_pair()?);
                if !matches!(self.peek(), Tok::Comma) {
                    break;
                }
                self.bump();
            }
        }
        self.expect(&Tok::RBrace, "`}` after map fields")?;
        Ok(TypeExpr::Map(pairs))
    }

    fn parse_map_pair(&mut self) -> Result<MapTypePair, TypeExprError> {
        if let Tok::KwKey(name) = self.peek() {
            self.bump();
            let value = self.parse_union()?;
            return Ok(MapTypePair::required(TypeExpr::AtomLit(name.clone()), value));
        }
        if let Tok::Atom(name) | Tok::Ident(name) = self.peek()
            && matches!(self.tokens.get(self.pos + 1).map(|token| &token.tok), Some(Tok::Colon))
        {
            self.bump();
            self.bump();
            let value = self.parse_union()?;
            return Ok(MapTypePair::required(TypeExpr::AtomLit(name.clone()), value));
        }
        let (optional, key) = self.parse_map_key()?;
        self.expect(&Tok::FatArrow, "`=>` after map key")?;
        let value = self.parse_union()?;
        Ok(MapTypePair { key, optional, value })
    }

    /// A map key as written before `=>`: a type, or that type wrapped in
    /// `required(…)` or `optional(…)`. The wrapper is read only in key
    /// position, so it names no type anywhere else.
    fn parse_map_key(&mut self) -> Result<(bool, TypeExpr), TypeExprError> {
        let wrapper = match self.peek() {
            Tok::Ident(word) if word == "optional" => Some(true),
            Tok::Ident(word) if word == "required" => Some(false),
            _ => None,
        };
        let wraps_a_key = matches!(self.tokens.get(self.pos + 1).map(|token| &token.tok), Some(Tok::LParen));
        let Some(optional) = wrapper.filter(|_| wraps_a_key) else {
            return Ok((false, self.parse_union()?));
        };
        self.bump();
        self.bump();
        let key = self.parse_union()?;
        self.expect(&Tok::RParen, "`)` closing the map key")?;
        Ok((optional, key))
    }

    fn parse_module_path(&mut self) -> Result<Vec<String>, TypeExprError> {
        let mut segments = match self.peek() {
            Tok::Upper(name) => {
                self.bump();
                vec![name.clone()]
            }
            Tok::Ident(name) if name == ENCLOSING_MODULE => {
                self.bump();
                vec![name.clone()]
            }
            other => return Err(self.err(format!("expected a module name, got {}", other))),
        };
        while matches!(self.peek(), Tok::Dot) {
            self.bump();
            match self.peek() {
                Tok::Upper(segment) => {
                    self.bump();
                    segments.push(segment.clone());
                }
                other => return Err(self.err(format!("expected a module segment after `.`, got {}", other))),
            }
        }
        Ok(segments)
    }

    /// A struct-record field name. The `name:` shorthand lexes as a single
    /// `KwKey` that carries its own colon; a bare atom or ident keeps the
    /// colon as a separate token.
    fn parse_field_name(&mut self) -> Result<String, TypeExprError> {
        match self.peek() {
            Tok::KwKey(name) => {
                self.bump();
                Ok(name.clone())
            }
            Tok::Atom(name) | Tok::Ident(name) => {
                self.bump();
                self.expect(&Tok::Colon, "`:` after struct field name")?;
                Ok(name.clone())
            }
            other => Err(self.err(format!("expected a struct field name, got {}", other))),
        }
    }
}
