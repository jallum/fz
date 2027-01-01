use std::borrow::Cow;
use std::fmt::{self, Display, Formatter};
use std::mem::discriminant;
use std::rc::Rc;

use crate::diag::{
    Diagnostic,
    codes::{PARSE_EMPTY_CLAUSE_BODY, PARSE_EXPECTED_TOKEN},
};
use crate::dispatch_matrix::ProjectedProperty;
use crate::parser::lexer::{Lexer, Sigil, StringPiece, Tok, Token, function_name, is_infix_only_continuation};
use crate::source::{SourceVersion, Span};
use crate::telemetry::RawSpanTelemetry;
use fz_runtime::any_value::Stored;
use fz_runtime::failure::RaiseKind;

use super::namespace::ENCLOSING_MODULE;
use super::token_payload;
use super::{QuotedSourceBuilder, QuotedSourceError, QuotedSourceHeap, QuotedSourceMetadata, QuotedSourceRoot};

/// Elixir ranks `&` below every binary operator except `when`, `<-` and
/// `\\`, so its operand takes everything tighter than `when` (4): `=` (5)
/// and up. `/` is among them, which keeps `&Mod.f/1` whole.
const CAPTURE_OPERAND_BP: u8 = 5;

#[derive(Debug)]
pub struct FrontDoorError {
    pub msg: String,
    pub span: Span,
}

impl FrontDoorError {
    fn syntax(msg: impl Into<String>, span: Span) -> Self {
        Self { msg: msg.into(), span }
    }

    pub fn to_diagnostic(&self) -> Diagnostic {
        Diagnostic::error(PARSE_EXPECTED_TOKEN, self.msg.clone(), self.span)
    }
}

impl Display for FrontDoorError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "frontdoor parse error: {}", self.msg)
    }
}

impl From<QuotedSourceError> for FrontDoorError {
    fn from(value: QuotedSourceError) -> Self {
        Self::syntax(value.to_string(), Span::DUMMY)
    }
}

pub fn parse_quoted_program<T: RawSpanTelemetry + ?Sized>(
    sources: &crate::source::SourceMap,
    source_version: SourceVersion,
    tel: &T,
) -> Result<QuotedSourceRoot, FrontDoorError> {
    let source = sources.code(source_version);
    let source_name = Rc::<str>::from(source.name.as_deref().unwrap_or("<unnamed>"));
    let tokens = Lexer::with_source_version_and_name(&source.bytes, source_version, source_name)
        .tokenize(tel)
        .map_err(|error| FrontDoorError::syntax(error.msg, error.span))?;
    let mut parser = FrontDoorParser::new(&tokens);
    let root = parser.parse_program();
    crate::diag::driver::emit_through(tel, &parser.warnings);
    root
}

struct FrontDoorParser<'t> {
    toks: &'t [Token],
    pos: usize,
    builder: QuotedSourceBuilder,
    allow_trailing_do: bool,
    allow_extern_symbol_folding: bool,
    emit_type_payloads: bool,
    comma_bound: bool,
    saw_no_parens_call: bool,
    warnings: Vec<Diagnostic>,
}

/// What a clause head looks like and how its lines are told apart from body
/// lines.
#[derive(Clone, Copy)]
enum ClauseKind {
    /// `fn` heads: a parameter list with an optional `when`.
    Params,
    /// `case`, `receive`, `cond`, `with ... else` and `(a -> b)` heads: one
    /// pattern expression.
    Pattern,
}

impl ClauseKind {
    fn missing_separator(self) -> &'static str {
        match self {
            ClauseKind::Params => "unexpected anonymous-function clause without a newline",
            ClauseKind::Pattern => "unexpected clause without a newline",
        }
    }
}

/// Binding power at which a `fn` parameter is read: above `when`, below
/// every expression form a parameter can take.
const PARAM_BP: u8 = 5;

struct ClauseHead {
    patterns: Stored,
    span: Span,
}

enum ClauseLine<'t> {
    Head(ClauseHead),
    Body(ParsedExpr<'t>),
}

/// What an extern declares after its return type.
enum ExternOption {
    Raises {
        exception: Stored,
        reason: Option<Stored>,
        /// The fixed text a `C` extern's failure carries; an `fz` extern
        /// words its own.
        message: Option<Stored>,
    },
    Delivers(Stored),
    Projects(Stored),
    Reads(Stored),
}

enum StructName {
    Path(Vec<String>),
    /// `__MODULE__` and the `.Upper` segments after it, if any.
    EnclosingModule(Vec<String>),
    /// A variable (`%module{}`), `_` or a pinned variable (`%^module{}`): the
    /// quoted form Elixir reads, which only a pattern can use.
    Binder(StructBinder),
}

enum StructBinder {
    Variable(String),
    Underscore,
    /// The pinned name, and where the pin stands.
    Pinned(String, Span),
}

struct BlockEnd {
    body: Stored,
    /// Where the last body line ends.
    span: Span,
    next_head: Option<ClauseHead>,
}

#[derive(Clone)]
struct ParsedExpr<'t> {
    root: Stored,
    span: Span,
    call_head: Option<Cow<'t, str>>,
    callable_head: bool,
    /// The bare `{:., meta, [target, :name]}` head of a remote `target.name`.
    /// `root` is Elixir's no-parens call node around it; applying the head to
    /// arguments uses this instead.
    remote_head: Option<Stored>,
}

impl<'t> ParsedExpr<'t> {
    fn plain(root: Stored, span: Span) -> Self {
        Self {
            root,
            span,
            call_head: None,
            callable_head: false,
            remote_head: None,
        }
    }

    fn direct_name(root: Stored, span: Span, name: Cow<'t, str>) -> Self {
        Self {
            root,
            span,
            call_head: Some(name),
            callable_head: true,
            remote_head: None,
        }
    }

    fn remote_target(head: Stored, no_parens_call: Stored, span: Span) -> Self {
        Self {
            root: no_parens_call,
            span,
            call_head: None,
            callable_head: true,
            remote_head: Some(head),
        }
    }

    /// The callee a call written after this expression applies its arguments to.
    fn callee_root(&self) -> Stored {
        self.remote_head.unwrap_or(self.root)
    }
}

impl<'t> FrontDoorParser<'t> {
    fn new(toks: &'t [Token]) -> Self {
        let heap = Rc::new(QuotedSourceHeap::new());
        Self::building_into(toks, heap.builder())
    }

    /// A parser over `toks` that builds into an existing heap, for reading a
    /// stretch of tokens nested inside the ones another parser is reading.
    fn building_into(toks: &'t [Token], builder: QuotedSourceBuilder) -> Self {
        Self {
            toks,
            pos: 0,
            builder,
            allow_trailing_do: true,
            allow_extern_symbol_folding: true,
            emit_type_payloads: true,
            comma_bound: false,
            saw_no_parens_call: false,
            warnings: Vec::new(),
        }
    }

    fn parse_program(&mut self) -> Result<QuotedSourceRoot, FrontDoorError> {
        let items = self.parse_items_until(&[Tok::Eof], &[], Self::parse_item)?;
        Ok(self.builder.root(self.builder.list(&items)))
    }

    fn parse_items_until(
        &mut self,
        terminators: &[Tok],
        module_path: &[String],
        parse_one: fn(&mut Self, &[String]) -> Result<Stored, FrontDoorError>,
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut items = Vec::new();
        self.skip_eoe()?;
        while !terminators.iter().any(|terminator| self.peek_is(terminator)) {
            items.push(parse_one(self, module_path)?);
            self.require_newline_or_terminator(terminators, "unexpected item without a newline")?;
        }
        Ok(items)
    }

    /// An item of a file or a module body: one of the forms below, or else
    /// any expression, as in Elixir.
    fn parse_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        match self.peek() {
            Tok::At if self.at_attribute_value(2) => self.parse_attribute_item(module_path),
            Tok::Alias => self.parse_alias(),
            Tok::Import => self.parse_import_like("import", Tok::Import),
            Tok::Require => self.parse_import_like("require", Tok::Require),
            Tok::Defmodule => self.parse_module(module_path),
            Tok::Defstruct => self.parse_struct_item(module_path),
            Tok::Defprotocol => self.parse_protocol_item(module_path),
            Tok::Defimpl => self.parse_protocol_impl_item(module_path),
            Tok::Extern => self.parse_extern_item(),
            Tok::Defmacro => self.parse_defmacro_item(module_path),
            _ => Ok(self.parse_expr(module_path, &[])?.root),
        }
    }

    /// Whether the token at `offset`, which follows `@name`, begins a value the
    /// attribute is set to. It does where it would begin the argument of a call
    /// to `name`, with parentheses or without; otherwise `@name` is read.
    fn at_attribute_value(&self, offset: usize) -> bool {
        self.starts_no_parens_arg_at(offset) || (*self.peek_at(offset) == Tok::LParen && !self.space_before_at(offset))
    }

    /// `@name value`. A type or spec attribute holds its tokens, read by the
    /// type reader; any other attribute, documentation included, holds an
    /// expression, its value.
    fn parse_attribute_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::At, "`@`")?;
        let (name, value) = match self.bump() {
            Tok::Ident(name) if is_type_attribute_name(name) => {
                let name = name.clone();
                (name, self.type_expression_payload()?)
            }
            Tok::Ident(name) => {
                let name = name.clone();
                (name, self.parse_attribute_value(module_path)?)
            }
            other => return Err(self.error(format!("expected an attribute name after `@`, got {:?}", other))),
        };
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(self.builder.call(&format!("@{name}"), &meta, &[value]))
    }

    /// An attribute's value: an expression, or keyword entries written
    /// without brackets, as `@doc since: "1.0"` writes them.
    fn parse_attribute_value(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        if self.at_keyword_key() {
            return self.parse_keyword_list_expr(module_path, &[], &Tok::Eof);
        }
        Ok(self.parse_expr(module_path, &[])?.root)
    }

    fn parse_defmacro_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Defmacro, "`defmacro`")?;
        let head = self.with_trailing_do_suppressed(|parser| parser.parse_defmacro_head(module_path))?;
        let kw = self.parse_defmacro_body(module_path)?;
        let meta = self.meta(start.merge(self.prev_span()))?;
        Ok(self.builder.call("defmacro", &meta, &[head, kw]))
    }

    fn parse_protocol_body_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        match self.peek() {
            Tok::At => self.parse_attribute_item(module_path),
            Tok::Ident(name) if name == "def" => self.parse_item_macro_call(module_path),
            other => self.err(format!(
                "compiler2 quoted front door expected protocol callback or attribute, got {:?}",
                other
            )),
        }
    }

    fn parse_item_macro_call(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let expr = self.parse_expr(module_path, &[])?;
        if !self.builder.root(expr.root).cursor().trusted_builder_ast_call()? {
            return self.err("expected an item-level macro call");
        }
        Ok(expr.root)
    }

    /// `alias`, `import`, `require` and `defmacro` where an expression stands,
    /// as in a function body or a `quote`: the same call node a module's item
    /// list holds, read by the same item parsers.
    fn parse_scope_directive_expr(&mut self, start: Span) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let root = self.parse_item(&[])?;
        Ok(ParsedExpr::plain(root, start.merge(self.prev_span())))
    }

    /// `alias Foo.Bar`, `alias Foo.Bar, as: B` and `alias Foo.{Bar, Baz.Qux}`,
    /// each with the options `alias` takes.
    fn parse_alias(&mut self) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Alias, "`alias`")?;
        let path = self.parse_upper_path_before_group("alias")?;
        let meta = self.meta(start)?;
        let target = if self.peek_is(&Tok::Dot) {
            self.parse_alias_group(&path, &meta)?
        } else {
            self.builder.alias(&meta, &segments_ref(&path))
        };
        let mut args = vec![target];
        args.extend(self.parse_directive_options("alias", &["as", "warn"], &meta)?);
        Ok(self.builder.call("alias", &meta, &args))
    }

    /// The `.{Bar, Baz.Qux}` after `Foo`: Elixir's call of `Foo.{}` on the
    /// aliases the group names.
    fn parse_alias_group(&mut self, prefix: &[String], meta: &QuotedSourceMetadata) -> Result<Stored, FrontDoorError> {
        self.expect(&Tok::Dot, "`.`")?;
        self.expect(&Tok::LBrace, "`{`")?;
        let mut members = Vec::new();
        self.skip_newlines();
        while !self.peek_is(&Tok::RBrace) {
            let member = self.parse_upper_path("alias group")?;
            members.push(self.builder.alias(meta, &segments_ref(&member)));
            self.skip_newlines();
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        self.expect(&Tok::RBrace, "`}`")?;
        let prefix = self.builder.alias(meta, &segments_ref(prefix));
        let callee = self.builder.ast_node(
            self.builder.atom("."),
            meta,
            self.builder.list(&[prefix, self.builder.atom("{}")]),
        );
        Ok(self.builder.call_callee(callee, meta, &members))
    }

    fn parse_import_like(&mut self, head: &str, head_tok: Tok) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&head_tok, &format!("`{head}`"))?;
        let path = self.parse_upper_path(head)?;
        let meta = self.meta(start)?;
        let alias = self.builder.alias(&meta, &segments_ref(&path));
        let mut args = vec![alias];
        let allowed: &[&str] = if head == "import" {
            &["only", "except", "warn"]
        } else {
            &["as", "only", "except", "warn"]
        };
        args.extend(self.parse_directive_options(head, allowed, &meta)?);
        Ok(self.builder.call(head, &meta, &args))
    }

    /// The `, key: value` options of an `alias`, `import` or `require`, as the
    /// one keyword-list argument Elixir quotes them as, or no argument when
    /// none are written. `allowed` names the keys the directive takes.
    fn parse_directive_options(
        &mut self,
        head: &str,
        allowed: &[&str],
        meta: &QuotedSourceMetadata,
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut entries = Vec::new();
        while self.eat(&Tok::Comma) {
            self.skip_newlines();
            let key = match self.bump() {
                Tok::KwKey(key) if allowed.contains(&key.as_str()) => key.clone(),
                other => {
                    return Err(self.error(format!(
                        "expected one of {} after `{head}` comma, got {:?}",
                        allowed
                            .iter()
                            .map(|key| format!("`{key}:`"))
                            .collect::<Vec<_>>()
                            .join(", "),
                        other
                    )));
                }
            };
            let value = match key.as_str() {
                "only" | "except" => self.parse_import_filter()?,
                "warn" => self.parse_warn_value()?,
                _ => self.parse_alias_nickname(&key, meta)?,
            };
            entries.push(self.builder.keyword(&key, value));
        }
        if entries.is_empty() {
            return Ok(Vec::new());
        }
        Ok(vec![self.builder.list(&entries)])
    }

    /// `only:` and `except:` take a list of `name: arity`, or `only:` the kind
    /// of callable: `:macros`, `:functions` or `:sigils`.
    fn parse_import_filter(&mut self) -> Result<Stored, FrontDoorError> {
        if let Tok::Atom(kind) = self.peek().clone() {
            self.advance();
            if matches!(kind.as_str(), "macros" | "functions" | "sigils") {
                return Ok(self.builder.atom(&kind));
            }
            return self.err(format!("expected `:macros`, `:functions` or `:sigils`, got `:{kind}`"));
        }
        self.parse_arity_kw_list()
    }

    fn parse_warn_value(&mut self) -> Result<Stored, FrontDoorError> {
        match self.bump() {
            Tok::True => Ok(self.builder.bool(true)),
            Tok::False => Ok(self.builder.bool(false)),
            other => self.err(format!("expected `true` or `false` after `warn:`, got {:?}", other)),
        }
    }

    fn parse_alias_nickname(&mut self, key: &str, meta: &QuotedSourceMetadata) -> Result<Stored, FrontDoorError> {
        match self.bump() {
            Tok::Upper(name) => Ok(self.builder.alias(meta, &[name.as_str()])),
            other => self.err(format!(
                "expected uppercase alias nickname after `{key}:`, got {:?}",
                other
            )),
        }
    }

    fn parse_module(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Defmodule, "`defmodule`")?;
        let (name_path, name) = self.parse_module_name()?;
        let meta = self.meta(start)?;
        self.expect(&Tok::Do, "`do`")?;
        self.skip_newlines();
        let mut nested_path = module_path.to_vec();
        nested_path.extend(name_path.iter().cloned());
        let items = self.parse_items_until(&[Tok::End], &nested_path, Self::parse_item)?;
        self.expect(&Tok::End, "`end`")?;
        let body = self.builder.list(&items);
        let kw = self.builder.list(&[self.builder.keyword("do", body)]);
        Ok(self.builder.call("defmodule", &meta, &[name, kw]))
    }

    /// The name a `defmodule` gives: an alias path, or a bare atom, which is
    /// the module's own name as in `defmodule :erlang`. The path is what the
    /// body nests under, and the node is the quoted form of the name.
    fn parse_module_name(&mut self) -> Result<(Vec<String>, Stored), FrontDoorError> {
        if let Tok::Atom(atom_name) = self.peek().clone() {
            self.advance();
            let node = self.builder.atom(&atom_name);
            return Ok((vec![format!(":{atom_name}")], node));
        }
        let start = self.cur_span();
        let path = self.parse_upper_path("module")?;
        let meta = self.meta(start)?;
        let alias = self.builder.alias(&meta, &segments_ref(&path));
        Ok((path, alias))
    }

    /// `defstruct [:a, b: 1]` or the bare keyword form `defstruct a: nil, b: 1`.
    /// A field is an atom, or a keyword entry whose value is its default.
    fn parse_struct_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Defstruct, "`defstruct`")?;
        let fields = if self.eat(&Tok::LBrack) {
            self.skip_newlines();
            let fields = self.parse_struct_fields(module_path, &Tok::RBrack)?;
            self.expect(&Tok::RBrack, "`]`")?;
            fields
        } else {
            self.parse_struct_fields(module_path, &Tok::Newline)?
        };
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(self.builder.call("defstruct", &meta, &[self.builder.list(&fields)]))
    }

    fn parse_struct_fields(&mut self, module_path: &[String], terminator: &Tok) -> Result<Vec<Stored>, FrontDoorError> {
        let mut fields = Vec::new();
        while !self.peek_is(terminator) {
            fields.push(self.parse_struct_field(module_path)?);
            if terminator == &Tok::RBrack {
                self.skip_newlines();
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(fields)
    }

    fn parse_struct_field(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        match self.bump() {
            Tok::Atom(name) | Tok::Ident(name) => Ok(self.builder.atom(name)),
            Tok::KwKey(name) => {
                let default = self.parse_expr(module_path, &[])?;
                Ok(self.builder.keyword(name, default.root))
            }
            other => Err(self.error(format!("expected struct field name, got {:?}", other))),
        }
    }

    fn parse_protocol_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Defprotocol, "`defprotocol`")?;
        let name_path = self.parse_upper_path("protocol")?;
        let meta = self.meta(start)?;
        let alias = self.builder.alias(&meta, &segments_ref(&name_path));
        self.expect(&Tok::Do, "`do`")?;
        self.skip_newlines();
        let mut items = Vec::new();
        while !self.peek_is(&Tok::End) {
            items.push(self.parse_protocol_body_item(module_path)?);
            self.require_newline_or_terminator(&[Tok::End], "unexpected protocol item without a newline")?;
        }
        self.expect(&Tok::End, "`end`")?;
        let span = start.merge(self.prev_span());
        let body_meta = self.meta(span)?;
        let kw = self
            .builder
            .list(&[self.builder.keyword("do", self.builder.list(&items))]);
        Ok(self.builder.call("defprotocol", &body_meta, &[alias, kw]))
    }

    fn parse_protocol_impl_item(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Defimpl, "`defimpl`")?;
        let protocol_path = self.parse_upper_path("protocol")?;
        self.expect(&Tok::Comma, "`,`")?;
        match self.bump() {
            Tok::KwKey(key) if key == "for" => {}
            other => return Err(self.error(format!("expected `for:` in defimpl, got {:?}", other))),
        }
        let target_path = self.parse_upper_path("implementation target")?;
        let meta = self.meta(start)?;
        let protocol_alias = self.builder.alias(&meta, &segments_ref(&protocol_path));
        let target_alias = self.builder.alias(&meta, &segments_ref(&target_path));
        self.expect(&Tok::Do, "`do`")?;
        self.skip_newlines();
        let items = self.parse_items_until(&[Tok::End], module_path, Self::parse_item)?;
        self.expect(&Tok::End, "`end`")?;
        let span = start.merge(self.prev_span());
        let body_meta = self.meta(span)?;
        let kw = self.builder.list(&[
            self.builder.keyword("for", target_alias),
            self.builder.keyword("do", self.builder.list(&items)),
        ]);
        Ok(self.builder.call("defimpl", &body_meta, &[protocol_alias, kw]))
    }

    fn parse_extern_item(&mut self) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        self.expect(&Tok::Extern, "`extern`")?;
        let abi = match self.bump() {
            Tok::Binary(bytes) => std::str::from_utf8(bytes)
                .map(str::to_owned)
                .map_err(|error| self.error(format!("extern ABI string must be valid UTF-8: {error}")))?,
            other => return Err(self.error(format!("expected ABI string after `extern`, got {:?}", other))),
        };
        match self.peek() {
            Tok::Ident(name) if name == "defp" => {
                self.advance();
            }
            other => {
                return Err(self.error(format!("expected `defp` after extern ABI string, got {:?}", other)));
            }
        }
        let name = self.parse_extern_name()?;
        self.expect(&Tok::LParen, "`(`")?;
        let mut params = Vec::new();
        let mut variadic = false;
        self.skip_newlines();
        if !self.peek_is(&Tok::RParen) {
            loop {
                if self.eat(&Tok::Ellipsis) {
                    if params.is_empty() {
                        return self.err("extern variadic `...` must follow at least one fixed parameter");
                    }
                    variadic = true;
                    self.skip_newlines();
                    if !self.peek_is(&Tok::RParen) {
                        return self.err("extern variadic `...` must be the final parameter");
                    }
                    break;
                }
                let param = self.collect_balanced_tokens_until(&[Tok::Comma, Tok::RParen])?;
                if param.is_empty() {
                    return self.err("expected extern parameter type");
                }
                params.push(token_payload::encode_tokens(&self.builder, param)?);
                if !self.eat(&Tok::Comma) {
                    break;
                }
                self.skip_newlines();
                if self.eat(&Tok::Ellipsis) {
                    variadic = true;
                    self.skip_newlines();
                    if !self.peek_is(&Tok::RParen) {
                        return self.err("extern variadic `...` must be the final parameter");
                    }
                    break;
                }
            }
        }
        self.expect(&Tok::RParen, "`)`")?;
        self.expect(&Tok::ColonColon, "`::`")?;
        let ret = self.collect_balanced_tokens_until(&[Tok::Comma, Tok::When, Tok::Newline, Tok::Eof, Tok::End])?;
        if ret.is_empty() {
            return self.err("expected extern return type after `::`");
        }
        let ret = token_payload::encode_tokens(&self.builder, ret)?;
        let (borrows, option) = if self.eat(&Tok::Comma) {
            self.parse_extern_options(&abi)?
        } else {
            (false, None)
        };
        let mut constraints = Vec::new();
        if self.eat(&Tok::When) {
            loop {
                let (var, colon_consumed) = match self.bump() {
                    Tok::Ident(name) => (name, false),
                    Tok::KwKey(name) => (name, true),
                    other => return Err(self.error(format!("expected type variable after `when`, got {:?}", other))),
                };
                if !colon_consumed {
                    self.expect(&Tok::Colon, "`:`")?;
                }
                let ty = self.collect_balanced_tokens_until(&[Tok::Comma, Tok::Newline, Tok::Eof, Tok::End])?;
                if ty.is_empty() {
                    return self.err(format!("expected constraint type expression after `{var}:`"));
                }
                constraints.push((var, token_payload::encode_tokens(&self.builder, ty)?));
                if !self.eat(&Tok::Comma) {
                    break;
                }
                self.skip_newlines();
            }
        }
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        let constraints = constraints
            .iter()
            .map(|(name, ty)| self.builder.keyword(name, *ty))
            .collect::<Vec<_>>();
        let mut entries = vec![
            (self.builder.atom("name"), self.builder.utf8_binary(&name)),
            (self.builder.atom("params"), self.builder.list(&params)),
            (self.builder.atom("return"), ret),
            (self.builder.atom("variadic"), self.builder.bool(variadic)),
            (self.builder.atom("private"), self.builder.bool(true)),
        ];
        if !constraints.is_empty() {
            entries.push((self.builder.atom("when"), self.builder.list(&constraints)));
        }
        if borrows {
            entries.push((self.builder.atom("borrows"), self.builder.bool(true)));
        }
        match option {
            Some(ExternOption::Raises {
                exception,
                reason,
                message,
            }) => {
                entries.push((self.builder.atom("raises"), exception));
                if let Some(reason) = reason {
                    entries.push((self.builder.atom("reason"), reason));
                }
                if let Some(message) = message {
                    entries.push((self.builder.atom("message"), message));
                }
            }
            Some(ExternOption::Delivers(kind)) => entries.push((self.builder.atom("delivers"), kind)),
            Some(ExternOption::Projects(property)) => entries.push((self.builder.atom("projects"), property)),
            Some(ExternOption::Reads(what)) => entries.push((self.builder.atom("reads"), what)),
            None => {}
        }
        Ok(self.builder.call(
            "extern",
            &meta,
            &[self.builder.utf8_binary(&abi), self.builder.map(&entries)],
        ))
    }

    /// What an extern says after its return type: `borrows: true`, when what it
    /// is given comes back at most in its result, or one other option. One that
    /// borrows can still fail, so `raises:` may follow it. `projects:` and
    /// `reads:` already say as much, and `delivers:` says the opposite.
    fn parse_extern_options(&mut self, abi: &str) -> Result<(bool, Option<ExternOption>), FrontDoorError> {
        self.skip_newlines();
        if !matches!(self.peek(), Tok::KwKey(key) if key == "borrows") {
            return Ok((false, Some(self.parse_extern_option(abi)?)));
        }
        self.advance();
        if !self.eat(&Tok::True) {
            let got = describe_token(self.bump());
            return self.err(format!(
                "`borrows:` takes `true`: an extern that does not say so may keep or pass on what it is given, got {got}"
            ));
        }
        if !self.eat(&Tok::Comma) {
            return Ok((true, None));
        }
        self.skip_newlines();
        match self.bump() {
            Tok::KwKey(key) if key == "raises" => Ok((true, Some(self.parse_extern_raises(abi)?))),
            other => Err(self.error(format!(
                "only `raises:` goes with `borrows: true`, got {}",
                describe_token(other)
            ))),
        }
    }

    /// The one option an extern may carry besides `borrows:`: `raises:`
    /// for a result that can fail, `delivers:` for a call that hands its
    /// argument to the nearest handler, `projects:` for a call that reads
    /// one property of its argument and nothing else, or `reads:` for a call
    /// that lists the keys, values or entries of its map.
    fn parse_extern_option(&mut self, abi: &str) -> Result<ExternOption, FrontDoorError> {
        match self.bump() {
            Tok::KwKey(key) if key == "raises" => self.parse_extern_raises(abi),
            Tok::KwKey(key) if key == "delivers" => self.parse_extern_delivers(),
            Tok::KwKey(key) if key == "projects" => self.parse_extern_projects(),
            Tok::KwKey(key) if key == "reads" => self.parse_extern_reads(),
            other => Err(self.error(format!(
                "expected `borrows:`, `raises:`, `delivers:`, `projects:` or `reads:` after the extern return type, got {}",
                describe_token(other)
            ))),
        }
    }

    /// The kind a `delivers:` extern raises with: `:error`, `:throw` or `:exit`.
    fn parse_extern_delivers(&mut self) -> Result<ExternOption, FrontDoorError> {
        match self.bump() {
            Tok::Atom(kind) if RaiseKind::from_name(kind).is_some() => {
                Ok(ExternOption::Delivers(self.builder.atom(kind)))
            }
            other => Err(self.error(format!(
                "`delivers:` names the kind a handler receives, `:error`, `:throw` or `:exit`, got {}",
                describe_token(other)
            ))),
        }
    }

    /// The property a `projects:` extern reads: `:arity`, `:tuple_size`,
    /// `:map_size` or `:byte_size`.
    fn parse_extern_projects(&mut self) -> Result<ExternOption, FrontDoorError> {
        match self.bump() {
            Tok::Atom(name) if ProjectedProperty::from_name(name).is_some() => {
                Ok(ExternOption::Projects(self.builder.atom(name)))
            }
            other => Err(self.error(format!(
                "`projects:` names the property the extern reads, `:arity`, `:tuple_size`, `:map_size` or `:byte_size`, got {}",
                describe_token(other)
            ))),
        }
    }

    /// What a `reads:` extern returns: `:field`, a field of its tuple argument,
    /// or `:keys`, `:values` or `:entries`, the list of that part of its map.
    fn parse_extern_reads(&mut self) -> Result<ExternOption, FrontDoorError> {
        match self.bump() {
            Tok::Atom(name) if crate::function_surface::ExternReads::from_name(name).is_some() => {
                Ok(ExternOption::Reads(self.builder.atom(name)))
            }
            other => Err(self.error(format!(
                "`reads:` names what the extern returns, `:field`, `:keys`, `:values` or `:entries`, got {}",
                describe_token(other)
            ))),
        }
    }

    /// The tail `raises: Exception, reason: :atom, message: "text"` of an
    /// extern whose result can fail: the exception a body raises, the Erlang
    /// reason a `catch` binds for it when it has one, and what it says. An `fz`
    /// extern raises from the runtime, which words the message from its
    /// arguments, so it declares the exception alone.
    fn parse_extern_raises(&mut self, abi: &str) -> Result<ExternOption, FrontDoorError> {
        let exception = self.parse_extern_exception()?;
        if abi == "fz" {
            return Ok(ExternOption::Raises {
                exception,
                reason: None,
                message: None,
            });
        }
        self.expect_message_follows()?;
        let reason = if matches!(self.peek(), Tok::KwKey(key) if key == "reason") {
            self.advance();
            let reason = self.parse_extern_reason()?;
            self.expect_message_follows()?;
            Some(reason)
        } else {
            None
        };
        match self.bump() {
            Tok::KwKey(key) if key == "message" => {}
            other => {
                return Err(self.error(format!(
                    "expected `message:` after `raises:`, got {}",
                    describe_token(other)
                )));
            }
        }
        let message = self.parse_extern_message()?;
        Ok(ExternOption::Raises {
            exception,
            reason,
            message: Some(message),
        })
    }

    /// The comma that leads to the rest of a `raises:` tail, whose last part
    /// is always its `message:`.
    fn expect_message_follows(&mut self) -> Result<(), FrontDoorError> {
        self.skip_newlines();
        if !self.eat(&Tok::Comma) {
            return Err(FrontDoorError::syntax(
                "`raises:` needs a `message:` after it: fz exceptions carry no default message",
                self.prev_span(),
            ));
        }
        self.skip_newlines();
        Ok(())
    }

    /// The Erlang reason a `reason:` names: an atom such as `:badarith`.
    fn parse_extern_reason(&mut self) -> Result<Stored, FrontDoorError> {
        match self.bump() {
            Tok::Atom(name) => Ok(self.builder.atom(name)),
            other => Err(self.error(format!(
                "`reason:` names the Erlang reason a `catch` binds, an atom such as `:badarith`, got {}",
                describe_token(other)
            ))),
        }
    }

    fn parse_extern_exception(&mut self) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        if !matches!(self.peek(), Tok::Upper(_)) {
            let got = describe_token(self.peek());
            return Err(self.error(format!(
                "`raises:` names an exception module such as `ArithmeticError`, got {got}"
            )));
        }
        let path = self.parse_upper_path("raises")?;
        let meta = self.meta(start.merge(self.prev_span()))?;
        Ok(self.builder.alias(&meta, &segments_ref(&path)))
    }

    /// The message is fixed text, so a string that interpolates is refused
    /// the way an interpolating `@doc` is.
    fn parse_extern_message(&mut self) -> Result<Stored, FrontDoorError> {
        let bytes = match self.bump() {
            Tok::Binary(bytes) => bytes,
            Tok::Interpolated(_) => {
                return Err(self.error(
                    "`message:` takes a literal string, and this one interpolates: \
                     an exception message is fixed text in the declaration",
                ));
            }
            other => {
                return Err(self.error(format!(
                    "`message:` takes a literal string, got {}",
                    describe_token(other)
                )));
            }
        };
        let text = std::str::from_utf8(bytes)
            .map_err(|error| self.error(format!("extern failure message must be valid UTF-8: {error}")))?;
        Ok(self.builder.utf8_binary(text))
    }

    /// A macro head is an ordinary expression, so `defmacro left || right`
    /// reads exactly as `def left + right` does. The one exception is a
    /// macro that shares its name with a keyword (`defmacro defmodule(...)`),
    /// which starts as a plain name.
    fn parse_defmacro_head(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        let start = self.cur_span();
        let first = match self.keyword_macro_name() {
            Some(name) => {
                self.advance();
                let meta = self.meta(start)?;
                let root = self.builder.user_variable(name, &meta);
                ParsedExpr::direct_name(root, start, Cow::Borrowed(name))
            }
            None => self.parse_prefix(module_path, &[])?,
        };
        Ok(self.parse_bp_tail(first, 0, module_path, &[])?.root)
    }

    fn keyword_macro_name(&self) -> Option<&'static str> {
        Some(match self.peek() {
            Tok::Defmacro => "defmacro",
            Tok::Defmodule => "defmodule",
            Tok::Defprotocol => "defprotocol",
            Tok::Defimpl => "defimpl",
            Tok::Defstruct => "defstruct",
            Tok::Alias => "alias",
            Tok::Import => "import",
            Tok::Require => "require",
            Tok::Extern => "extern",
            _ => return None,
        })
    }

    /// A `defmacro`'s body keyword list: `, do: expr`, or a `do ... end` block
    /// with any `rescue`, `catch`, `else` or `after` sections it carries, read
    /// as a `def`'s trailing block is.
    fn parse_defmacro_body(&mut self, module_path: &[String]) -> Result<Stored, FrontDoorError> {
        if self.eat(&Tok::Comma) {
            match self.bump() {
                Tok::KwKey(key) if key == "do" => {}
                other => return Err(self.error(format!("expected `do:` after `,`, got {:?}", other))),
            }
            let body = self.parse_expr(module_path, &[])?.root;
            return Ok(self.builder.list(&[self.builder.keyword("do", body)]));
        }
        self.expect(&Tok::Do, "`do`")?;
        self.parse_do_block(module_path, &[])
    }

    fn parse_expr(&mut self, module_path: &[String], scope: &[String]) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.skip_newlines();
        self.parse_bp(0, module_path, scope)
    }

    fn parse_bp(
        &mut self,
        min_bp: u8,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.saw_no_parens_call = false;
        let lhs = self.parse_prefix(module_path, scope)?;
        self.parse_bp_tail(lhs, min_bp, module_path, scope)
    }

    fn parse_bp_tail(
        &mut self,
        mut lhs: ParsedExpr<'t>,
        min_bp: u8,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        loop {
            // No newline-continuation lookahead here by construction: the
            // lexer has already swallowed any newline that precedes a
            // token which can only ever be infix/postfix (see
            // `is_infix_only_continuation` in the lexer). A `Newline` that
            // still reaches this point means a real statement boundary, so
            // none of the arms below match it and the loop falls through
            // to `break`, handing the boundary to the caller's
            // `skip_newlines` (the block/`eoe` layer).
            if self.peek_is(&Tok::LParen) && !self.space_before_at(0) {
                lhs = self.finish_call(lhs, module_path, scope)?;
                continue;
            }
            if self.peek_is(&Tok::Dot) && self.peek_is_at(1, &Tok::LParen) {
                lhs = self.finish_closure_call(lhs, module_path, scope)?;
                continue;
            }
            if self.peek_is(&Tok::Dot) && self.names_enclosing_module(&lhs) && self.dot_then_upper() {
                lhs = self.finish_enclosing_module_alias(lhs)?;
                continue;
            }
            if self.peek_is(&Tok::Dot) {
                lhs = self.finish_remote_target(lhs)?;
                continue;
            }
            if self.peek_is(&Tok::LBrack) && !self.space_before_at(0) {
                lhs = self.finish_bracket_access(lhs, module_path, scope)?;
                continue;
            }
            if self.peek_is(&Tok::Eq) {
                let lbp = 5;
                if lbp < min_bp {
                    break;
                }
                self.advance();
                self.skip_newlines();
                let rhs = self.parse_bp(lbp, module_path, scope)?;
                let span = lhs.span.merge(rhs.span);
                let meta = self.meta(span)?;
                lhs = ParsedExpr::plain(self.builder.call("=", &meta, &[lhs.root, rhs.root]), span);
                continue;
            }
            if self.peek_is(&Tok::Not) && self.peek_is_at(1, &Tok::In) {
                let lbp = 70;
                let rbp = 71;
                if lbp < min_bp {
                    break;
                }
                self.advance();
                self.advance();
                self.skip_newlines();
                let rhs = self.parse_bp(rbp, module_path, scope)?;
                let span = lhs.span.merge(rhs.span);
                let meta = self.meta(span)?;
                lhs = ParsedExpr::plain(self.builder.call("not in", &meta, &[lhs.root, rhs.root]), span);
                continue;
            }
            if lhs.callable_head && self.starts_no_parens_arg() {
                let mut args =
                    self.with_trailing_do_suppressed(|parser| parser.parse_no_parens_args(module_path, scope))?;
                self.attach_trailing_do(&mut args, module_path, scope)?;
                let span = lhs.span.merge(self.prev_span());
                let meta = self.meta(span)?;
                let root = if let Some(name) = lhs.call_head {
                    self.builder.call(&name, &meta, &args)
                } else {
                    self.builder.call_callee(lhs.callee_root(), &meta, &args)
                };
                lhs = ParsedExpr::plain(root, span);
                self.saw_no_parens_call = true;
                continue;
            }
            if lhs.callable_head && self.allow_trailing_do && self.peek_is(&Tok::Do) {
                let mut args = Vec::new();
                self.attach_trailing_do(&mut args, module_path, scope)?;
                let span = lhs.span.merge(self.prev_span());
                let meta = self.meta(span)?;
                let root = if let Some(name) = lhs.call_head {
                    self.builder.call(&name, &meta, &args)
                } else {
                    self.builder.call_callee(lhs.callee_root(), &meta, &args)
                };
                lhs = ParsedExpr::plain(root, span);
                self.saw_no_parens_call = true;
                continue;
            }
            let Some((lbp, rbp)) = infix_binding_power(self.peek()) else {
                break;
            };
            if lbp < min_bp {
                break;
            }
            if self.emit_type_payloads && self.peek_is(&Tok::ColonColon) {
                self.advance();
                let rhs_tokens = self.collect_type_fragment_tokens(rbp)?;
                if rhs_tokens.is_empty() {
                    return self.err("expected type expression after `::`");
                }
                let rhs = token_payload::encode_tokens(&self.builder, rhs_tokens)?;
                let span = lhs.span.merge(self.prev_span());
                let meta = self.meta(span)?;
                lhs = ParsedExpr::plain(self.builder.call("::", &meta, &[lhs.root, rhs]), span);
                continue;
            }
            let op = function_name(self.peek()).expect("an infix token names a function");
            self.advance();
            self.skip_newlines();
            let rhs = if op == "when" && self.at_keyword_key() {
                let start = self.cur_span();
                let root = self.parse_keyword_list_expr(module_path, scope, &Tok::Eof)?;
                ParsedExpr::plain(root, start.merge(self.prev_span()))
            } else {
                self.parse_bp(rbp, module_path, scope)?
            };
            let span = lhs.span.merge(rhs.span);
            let meta = self.meta(span)?;
            lhs = ParsedExpr::plain(self.builder.call(op, &meta, &[lhs.root, rhs.root]), span);
        }
        Ok(lhs)
    }

    fn parse_prefix(&mut self, module_path: &[String], scope: &[String]) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let start = self.cur_span();
        if matches!(self.peek(), Tok::Alias | Tok::Import | Tok::Require | Tok::Defmacro) {
            return self.parse_scope_directive_expr(start);
        }
        match self.bump() {
            Tok::Int(value) => Ok(ParsedExpr::plain(self.builder.int(*value), start)),
            Tok::Float(value) => Ok(ParsedExpr::plain(self.builder.float(*value), start)),
            Tok::Binary(bytes) => Ok(ParsedExpr::plain(
                self.builder.bitstring(bytes, (bytes.len() * 8) as u64),
                start,
            )),
            Tok::True => Ok(ParsedExpr::plain(self.builder.bool(true), start)),
            Tok::False => Ok(ParsedExpr::plain(self.builder.bool(false), start)),
            Tok::Nil => Ok(ParsedExpr::plain(self.builder.nil(), start)),
            Tok::Atom(name) => Ok(ParsedExpr::plain(self.builder.atom(name), start)),
            Tok::At => {
                let name = match self.bump() {
                    Tok::Ident(name) => name.clone(),
                    other => return self.err(format!("expected an attribute name after `@`, got {:?}", other)),
                };
                let span = start.merge(self.prev_span());
                let meta = self.meta(span)?;
                let attribute = self.builder.user_variable(&name, &meta);
                Ok(ParsedExpr::plain(self.builder.call("@", &meta, &[attribute]), span))
            }
            Tok::Underscore => {
                let meta = self.meta(start)?;
                Ok(ParsedExpr::plain(self.builder.user_variable("_", &meta), start))
            }
            Tok::Ident(name) => {
                let mut name = Cow::Borrowed(name.as_str());
                if self.allow_extern_symbol_folding
                    && self.peek_is(&Tok::ColonColon)
                    && self.prev_span().end == self.cur_span().start
                {
                    self.advance();
                    match self.bump() {
                        Tok::Ident(second) => {
                            name = Cow::Owned(format!("{name}::{second}"));
                        }
                        other => {
                            return self.err(format!("expected name after `{}::`, got {:?}", name, other));
                        }
                    }
                }
                let meta = self.meta(start)?;
                let root = self.builder.user_variable(&name, &meta);
                Ok(ParsedExpr::direct_name(root, start.merge(self.prev_span()), name))
            }
            Tok::Upper(name) => self.parse_alias_expr(name, start),
            Tok::Sigil(sigil) => self.parse_sigil_call(sigil, start, module_path, scope),
            Tok::Interpolated(pieces) => Ok(ParsedExpr::plain(
                self.interpolated_binary(pieces, start, module_path, scope)?,
                start,
            )),
            Tok::InterpolatedAtom(pieces) => Ok(ParsedExpr::plain(
                self.interpolated_atom(pieces, start, module_path, scope)?,
                start,
            )),
            Tok::LParen => {
                let root = self.with_matched_do_boundary(|parser| {
                    parser.with_comma_unbound(|parser| {
                        parser.parse_do_section(ClauseKind::Pattern, &[Tok::RParen], module_path, scope)
                    })
                })?;
                self.expect(&Tok::RParen, "`)`")?;
                Ok(ParsedExpr::plain(root, start.merge(self.prev_span())))
            }
            Tok::LBrack => self.with_matched_do_boundary(|parser| parser.parse_list_literal(module_path, scope, start)),
            Tok::LBrace => {
                self.with_matched_do_boundary(|parser| parser.parse_tuple_literal(module_path, scope, start))
            }
            Tok::PercentLBrace => {
                self.with_matched_do_boundary(|parser| parser.parse_map_literal(module_path, scope, start))
            }
            Tok::Percent => self.with_matched_do_boundary(|parser| parser.parse_struct_expr(module_path, scope, start)),
            Tok::LBitstr => {
                self.with_matched_do_boundary(|parser| parser.parse_bitstring_literal(module_path, scope, start))
            }
            // The magnitude 2^63 fits no integer, but negated it is `i64::MIN`,
            // so the literal is read here, where the sign is known.
            Tok::Minus if matches!(self.peek(), Tok::MinIntMagnitude) => {
                self.advance();
                Ok(ParsedExpr::plain(
                    self.builder.int(i64::MIN),
                    start.merge(self.prev_span()),
                ))
            }
            Tok::MinIntMagnitude => Err(FrontDoorError::syntax(
                "number too large to fit in target type".to_string(),
                start,
            )),
            Tok::Minus => {
                let inner = self.parse_bp(120, module_path, scope)?;
                let span = start.merge(inner.span);
                let meta = self.meta(span)?;
                Ok(ParsedExpr::plain(self.builder.call("-", &meta, &[inner.root]), span))
            }
            Tok::Plus => self.parse_prefix_operator("+", start, module_path, scope),
            Tok::Not => self.parse_prefix_operator("not", start, module_path, scope),
            Tok::Bang => self.parse_prefix_operator("!", start, module_path, scope),
            Tok::Fn => self.with_matched_do_boundary(|parser| parser.parse_lambda_expr(module_path, scope, start)),
            Tok::Amp => self.parse_capture_expr(module_path, scope, start),
            Tok::Caret => self.parse_pin_expr(module_path, scope, start),
            // In an expression, which is where a `quote` body stands,
            // `defstruct` is a call by name: its field list is an ordinary
            // argument, so it can be built with `unquote`.
            Tok::Defstruct => {
                let meta = self.meta(start)?;
                let root = self.builder.user_variable("defstruct", &meta);
                Ok(ParsedExpr::direct_name(root, start, Cow::Borrowed("defstruct")))
            }
            other => Err(FrontDoorError::syntax(
                format!("expected an expression, got {:?}", other),
                start,
            )),
        }
    }

    /// A sigil is the call Elixir quotes it as: `~c"a#{x}"b` is
    /// `sigil_c(<<"a", Kernel.to_string(x)::binary>>, ~c"b")`, whose second
    /// argument is the modifier characters as a list of codes. Ordinary import
    /// resolution then finds the `sigil_c` macro.
    fn parse_sigil_call(
        &mut self,
        sigil: &'t Sigil,
        span: Span,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let meta = self.meta(span)?;
        let body = self.interpolated_binary(&sigil.pieces, span, module_path, scope)?;
        let modifiers: Vec<Stored> = sigil
            .modifiers
            .bytes()
            .map(|c| self.builder.int(i64::from(c)))
            .collect();
        let modifiers = self.builder.list(&modifiers);
        let call = self
            .builder
            .call(&format!("sigil_{}", sigil.name), &meta, &[body, modifiers]);
        Ok(ParsedExpr::plain(call, span))
    }

    /// The string `pieces` spell, as Elixir quotes it: one `<<>>` whose
    /// literal pieces are binaries and whose interpolations are
    /// `Kernel.to_string(expr)::binary` segments. A string, a heredoc, a
    /// sigil's body and the name of an interpolated atom are all read here.
    fn interpolated_binary(
        &mut self,
        pieces: &'t [StringPiece],
        span: Span,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Stored, FrontDoorError> {
        let meta = self.meta(span)?;
        let mut segments = Vec::new();
        for piece in pieces {
            segments.push(match piece {
                StringPiece::Text(bytes) => self.builder.bitstring(bytes, (bytes.len() * 8) as u64),
                StringPiece::Interpolation(tokens) => {
                    let value = self.parse_interpolation(tokens, module_path, scope)?;
                    let text = self.interpolation_to_string(value, &meta);
                    let binary = self.builder.user_variable("binary", &meta);
                    self.builder.call("::", &meta, &[text, binary])
                }
            });
        }
        Ok(self.builder.call("<<>>", &meta, &segments))
    }

    /// `Kernel.to_string(value)` as an interpolation calls it: the module is
    /// the atom itself, so no alias in scope can rename it, and the call is
    /// marked `from_interpolation`.
    fn interpolation_to_string(&self, value: Stored, meta: &QuotedSourceMetadata) -> Stored {
        let target = [self.builder.atom("Elixir.Kernel"), self.builder.atom("to_string")];
        let callee = self.builder.call(".", meta, &target);
        let from_interpolation = QuotedSourceMetadata {
            from_interpolation: true,
            ..meta.clone()
        };
        self.builder.call_callee(callee, &from_interpolation, &[value])
    }

    /// The atom whose name `pieces` spell, built when the code runs:
    /// `:erlang.binary_to_atom(<the string>, :utf8)`, which is Elixir's own
    /// lowering of `:"k#{i}"` and of the key `"k#{i}":`.
    fn interpolated_atom(
        &mut self,
        pieces: &'t [StringPiece],
        span: Span,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Stored, FrontDoorError> {
        let meta = self.meta(span)?;
        let name = self.interpolated_binary(pieces, span, module_path, scope)?;
        let target = [self.builder.atom("erlang"), self.builder.atom("binary_to_atom")];
        let callee = self.builder.call(".", &meta, &target);
        Ok(self
            .builder
            .call_callee(callee, &meta, &[name, self.builder.atom("utf8")]))
    }

    /// The block a `#{...}` holds, read from its own tokens. An empty one is
    /// an empty block, whose value is `nil`.
    fn parse_interpolation(
        &mut self,
        tokens: &'t [Token],
        module_path: &[String],
        scope: &[String],
    ) -> Result<Stored, FrontDoorError> {
        let mut inner = FrontDoorParser::building_into(tokens, self.builder.clone());
        inner.emit_type_payloads = self.emit_type_payloads;
        inner.allow_extern_symbol_folding = self.allow_extern_symbol_folding;
        let block = inner.parse_interpolated_block(module_path, scope);
        self.warnings.append(&mut inner.warnings);
        block
    }

    fn parse_interpolated_block(&mut self, module_path: &[String], scope: &[String]) -> Result<Stored, FrontDoorError> {
        self.skip_eoe()?;
        let block = self.parse_block_lines(
            None,
            &[Tok::Eof],
            "unexpected token in an interpolation",
            None,
            module_path,
            scope,
        )?;
        Ok(block.body)
    }

    fn parse_prefix_operator(
        &mut self,
        name: &str,
        start: Span,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let inner = self.parse_bp(120, module_path, scope)?;
        let span = start.merge(inner.span);
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call(name, &meta, &[inner.root]), span))
    }

    fn finish_call(
        &mut self,
        lhs: ParsedExpr<'t>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.expect(&Tok::LParen, "`(`")?;
        let mut args =
            self.with_matched_do_boundary(|parser| parser.parse_paren_call_args(&Tok::RParen, module_path, scope))?;
        self.expect(&Tok::RParen, "`)`")?;
        self.attach_trailing_do(&mut args, module_path, scope)?;
        let span = lhs.span.merge(self.prev_span());
        let meta = self.meta(span)?;
        let root = if let Some(name) = lhs.call_head {
            self.builder.call(&name, &meta, &args)
        } else {
            self.builder.call_callee(lhs.callee_root(), &meta, &args)
        };
        Ok(ParsedExpr::plain(root, span))
    }

    fn finish_closure_call(
        &mut self,
        lhs: ParsedExpr<'t>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.expect(&Tok::Dot, "`.`")?;
        self.skip_newlines();
        self.expect(&Tok::LParen, "`(`")?;
        let mut args =
            self.with_matched_do_boundary(|parser| parser.parse_paren_call_args(&Tok::RParen, module_path, scope))?;
        self.expect(&Tok::RParen, "`)`")?;
        self.attach_trailing_do(&mut args, module_path, scope)?;
        let dot_span = lhs.span.merge(self.prev_span());
        let dot_meta = self.meta(dot_span)?;
        let callee = self
            .builder
            .ast_node(self.builder.atom("."), &dot_meta, self.builder.list(&[lhs.root]));
        let call_meta = self.meta(dot_span)?;
        let root = self.builder.call_callee(callee, &call_meta, &args);
        Ok(ParsedExpr::plain(root, dot_span))
    }

    fn finish_remote_target(&mut self, lhs: ParsedExpr<'t>) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.expect(&Tok::Dot, "`.`")?;
        self.skip_newlines();
        let field = match self.bump() {
            Tok::Ident(name) | Tok::Upper(name) => name.clone(),
            other => match self.name_after_dot(other) {
                Some(name) => name.to_string(),
                None if *other == Tok::Percent => return Err(self.percent_after_dot_error()),
                None => return Err(self.error(format!("expected name after `.`, got {:?}", other))),
            },
        };
        let span = lhs.span.merge(self.prev_span());
        let meta = self.meta(span)?;
        let tail = self.builder.list(&[lhs.root, self.builder.atom(&field)]);
        let head = self.builder.ast_node(self.builder.atom("."), &meta, tail);
        let no_parens = QuotedSourceMetadata {
            no_parens: true,
            ..self.meta(span)?
        };
        let root = self.builder.call_callee(head, &no_parens, &[]);
        Ok(ParsedExpr::remote_target(head, root, span))
    }

    /// Elixir names a map opener only when `(` follows the `%`.
    fn percent_after_dot_error(&self) -> FrontDoorError {
        let msg = if self.peek_is(&Tok::LParen) {
            "expected %{ to define a map, got: %("
        } else {
            "syntax error before: `%`"
        };
        FrontDoorError::syntax(msg, self.prev_span())
    }

    fn finish_bracket_access(
        &mut self,
        lhs: ParsedExpr<'t>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.expect(&Tok::LBrack, "`[`")?;
        let key = self.with_matched_do_boundary(|parser| parser.parse_expr(module_path, scope))?;
        self.expect(&Tok::RBrack, "`]`")?;
        let span = lhs.span.merge(self.prev_span());
        let meta = self.meta(span)?;
        // The callee carries a marker no source text can write. Recognising
        // this access by its `Access` alias alone is not sound: decoding runs
        // before alias resolution, so `alias Foo, as: Access` looks identical
        // and a user's `get/2` was silently turned into an index.
        let callee_meta = QuotedSourceMetadata {
            from_brackets: true,
            ..self.meta(span)?
        };
        let callee = self.builder.ast_node(
            self.builder.atom("."),
            &callee_meta,
            self.builder
                .list(&[self.builder.alias(&meta, &["Access"]), self.builder.atom("get")]),
        );
        let root = self.builder.call_callee(callee, &meta, &[lhs.root, key.root]);
        Ok(ParsedExpr::plain(root, span))
    }

    fn names_enclosing_module(&self, lhs: &ParsedExpr<'t>) -> bool {
        lhs.call_head.as_deref() == Some(ENCLOSING_MODULE)
    }

    fn dot_then_upper(&self) -> bool {
        self.peek_is(&Tok::Dot) && matches!(self.peek_non_newline_from(1), Tok::Upper(_))
    }

    /// `__MODULE__.Inner`: Elixir's alias node whose first segment is the
    /// `__MODULE__` variable, which expansion folds into the module's atom.
    fn finish_enclosing_module_alias(&mut self, lhs: ParsedExpr<'t>) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let rest = self.parse_dotted_upper_segments()?;
        let span = lhs.span.merge(self.prev_span());
        let meta = self.meta(span)?;
        let root = self.enclosing_module_alias(&meta, lhs.root, &rest);
        Ok(ParsedExpr::plain(root, span))
    }

    fn enclosing_module_alias(&self, meta: &QuotedSourceMetadata, module: Stored, rest: &[String]) -> Stored {
        let mut segments = vec![module];
        segments.extend(rest.iter().map(|segment| self.builder.atom(segment)));
        self.builder
            .ast_node(self.builder.atom("__aliases__"), meta, self.builder.list(&segments))
    }

    /// The `.Upper` segments that follow, each dot allowed a trailing newline.
    fn parse_dotted_upper_segments(&mut self) -> Result<Vec<String>, FrontDoorError> {
        let mut segments = Vec::new();
        while self.dot_then_upper() {
            self.advance();
            self.skip_newlines();
            match self.bump() {
                Tok::Upper(name) => segments.push(name.clone()),
                _ => unreachable!("guarded by dot_then_upper"),
            }
        }
        Ok(segments)
    }

    fn parse_alias_expr(&mut self, first: &'t str, start: Span) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let mut path = vec![first];
        while self.peek_is(&Tok::Dot) && matches!(self.peek_non_newline_from(1), Tok::Upper(_)) {
            self.advance();
            self.skip_newlines();
            match self.bump() {
                Tok::Upper(name) => path.push(name.as_str()),
                _ => unreachable!("guarded by peek_non_newline_from"),
            }
        }
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.alias(&meta, &path), span))
    }

    fn parse_list_literal(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let mut items = Vec::new();
        self.skip_newlines();
        if self.peek_is(&Tok::RBrack) {
            self.expect(&Tok::RBrack, "`]`")?;
            return Ok(ParsedExpr::plain(
                self.builder.empty_list(),
                start.merge(self.prev_span()),
            ));
        }
        loop {
            if self.at_keyword_key() {
                items.extend(self.parse_keyword_entries(
                    module_path,
                    scope,
                    &Tok::RBrack,
                    "unexpected expression after keyword list",
                )?);
                self.skip_newlines();
                if self.eat(&Tok::Bar) {
                    return self.err("unexpected list tail after keyword list");
                }
                break;
            } else {
                items.push(self.parse_expr(module_path, scope)?.root);
            }
            self.skip_newlines();
            if self.eat(&Tok::Bar) {
                self.skip_newlines();
                let tail = self.parse_expr(module_path, scope)?.root;
                self.skip_newlines();
                self.expect(&Tok::RBrack, "`]`")?;
                let span = start.merge(self.prev_span());
                let root = self.improper_list(&items, tail, span)?;
                return Ok(ParsedExpr::plain(root, span));
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        self.expect(&Tok::RBrack, "`]`")?;
        Ok(ParsedExpr::plain(
            self.builder.list(&items),
            start.merge(self.prev_span()),
        ))
    }

    fn parse_tuple_literal(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let mut items = Vec::new();
        self.skip_newlines();
        if !self.peek_is(&Tok::RBrace) {
            if self.at_keyword_key() {
                return self.err("unexpected keyword list inside tuple");
            }
            loop {
                items.push(
                    self.with_comma_bound(|parser| parser.parse_expr(module_path, scope))?
                        .root,
                );
                self.skip_newlines();
                if !self.eat(&Tok::Comma) {
                    break;
                }
                self.skip_newlines();
                if self.at_keyword_key() {
                    items.push(self.parse_keyword_list_expr(module_path, scope, &Tok::RBrace)?);
                    break;
                }
            }
        }
        self.expect(&Tok::RBrace, "`}`")?;
        let span = start.merge(self.prev_span());
        let root = if items.len() == 2 {
            self.builder.tuple(&items)
        } else {
            let meta = self.meta(span)?;
            self.builder.call("{}", &meta, &items)
        };
        Ok(ParsedExpr::plain(root, span))
    }

    fn parse_map_literal(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let entries = self.parse_map_entries(module_path, scope, true)?;
        self.expect(&Tok::RBrace, "`}`")?;
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call("%{}", &meta, &entries), span))
    }

    fn parse_struct_expr(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let name = self.parse_struct_name()?;
        self.expect(&Tok::LBrace, "`{`")?;
        let entries = self.parse_map_entries(module_path, scope, false)?;
        self.expect(&Tok::RBrace, "`}`")?;
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        let alias = match name {
            StructName::Path(path) => self.builder.alias(&meta, &segments_ref(&path)),
            StructName::Binder(binder) => self.struct_binder_node(binder, &meta)?,
            StructName::EnclosingModule(rest) => {
                let module = self.builder.user_variable(ENCLOSING_MODULE, &meta);
                if rest.is_empty() {
                    module
                } else {
                    self.enclosing_module_alias(&meta, module, &rest)
                }
            }
        };
        let map = self.builder.call("%{}", &meta, &entries);
        Ok(ParsedExpr::plain(self.builder.call("%", &meta, &[alias, map]), span))
    }

    fn struct_binder_node(&self, binder: StructBinder, meta: &QuotedSourceMetadata) -> Result<Stored, FrontDoorError> {
        Ok(match binder {
            StructBinder::Variable(name) => self.builder.user_variable(&name, meta),
            StructBinder::Underscore => self.builder.user_variable("_", meta),
            StructBinder::Pinned(name, span) => {
                let meta = self.meta(span)?;
                let variable = self.builder.user_variable(&name, &meta);
                self.builder.call("^", &meta, &[variable])
            }
        })
    }

    /// The struct a `%Name{}` names: a module path, `__MODULE__` for the
    /// module the expression stands in, or, in a pattern, a variable, `_` or a
    /// pin that stands for the module.
    fn parse_struct_name(&mut self) -> Result<StructName, FrontDoorError> {
        match self.peek() {
            Tok::Underscore => {
                self.advance();
                return Ok(StructName::Binder(StructBinder::Underscore));
            }
            Tok::Caret => {
                let caret = self.cur_span();
                self.advance();
                return match self.bump() {
                    Tok::Ident(name) => {
                        let pin = caret.merge(self.prev_span());
                        Ok(StructName::Binder(StructBinder::Pinned(name.clone(), pin)))
                    }
                    other => self.err(format!("expected a variable after `^`, got {:?}", other)),
                };
            }
            Tok::Ident(name) if name != ENCLOSING_MODULE => {
                let name = name.clone();
                self.advance();
                return Ok(StructName::Binder(StructBinder::Variable(name)));
            }
            _ => {}
        }
        if matches!(self.peek(), Tok::Ident(name) if name == ENCLOSING_MODULE) {
            self.advance();
            return Ok(StructName::EnclosingModule(self.parse_dotted_upper_segments()?));
        }
        self.parse_upper_path("struct").map(StructName::Path)
    }

    fn parse_bitstring_literal(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let segments = self.with_extern_symbol_folding_suppressed(|parser| {
            parser.with_type_payloads_suppressed(|parser| {
                let mut segments = Vec::new();
                parser.skip_newlines();
                if parser.peek_is(&Tok::RBitstr) {
                    return Ok(segments);
                }
                loop {
                    if parser.at_keyword_key() {
                        return parser.err("unexpected keyword list inside bitstring");
                    }
                    segments.push(
                        parser
                            .with_comma_bound(|parser| parser.parse_expr(module_path, scope))?
                            .root,
                    );
                    parser.skip_newlines();
                    if !parser.eat(&Tok::Comma) {
                        break;
                    }
                    parser.skip_newlines();
                }
                Ok(segments)
            })
        })?;
        self.expect(&Tok::RBitstr, "`>>`")?;
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call("<<>>", &meta, &segments), span))
    }

    fn parse_lambda_expr(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        self.skip_eoe()?;
        match self.peek() {
            Tok::End => return self.err("syntax error before: `end`"),
            Tok::Eof => return self.err("expected `end`, got Eof"),
            _ => {}
        }
        let head = self.parse_param_head(None, module_path, scope)?;
        let clauses = self.parse_clause_list(ClauseKind::Params, head, &[Tok::End, Tok::Eof], module_path, scope)?;
        self.expect(&Tok::End, "`end`")?;
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call("fn", &meta, &clauses), span))
    }

    /// The parameters of one `fn` clause, up to but not including its `->`:
    /// `(a, b)`, bare `a, b`, `()` or nothing, each with an optional `when`
    /// guard around the whole list. `first` is a parameter the caller has
    /// already read.
    fn parse_param_head(
        &mut self,
        first: Option<ParsedExpr<'t>>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ClauseHead, FrontDoorError> {
        let clause_start = first.as_ref().map_or_else(|| self.cur_span(), |first| first.span);
        let params = if first.is_none() && self.eat(&Tok::LParen) {
            let params = self.parse_exprs_until(&Tok::RParen, module_path, scope)?;
            self.expect(&Tok::RParen, "`)`")?;
            params
        } else {
            self.parse_bare_lambda_params(first, module_path, scope)?
        };
        if self.eat(&Tok::When) {
            let guard = self.parse_expr(module_path, scope)?;
            let span = clause_start.merge(guard.span);
            let when_meta = self.meta(span)?;
            let mut when_args = params;
            when_args.push(guard.root);
            let patterns = self.builder.list(&[self.builder.call("when", &when_meta, &when_args)]);
            Ok(ClauseHead { patterns, span })
        } else {
            let patterns = self.builder.list(&params);
            Ok(ClauseHead {
                patterns,
                span: clause_start,
            })
        }
    }

    fn parse_bare_lambda_params(
        &mut self,
        first: Option<ParsedExpr<'t>>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        if first.is_none() && self.peek_is(&Tok::Arrow) {
            return Ok(Vec::new());
        }

        let mut params = Vec::new();
        let mut next = first;
        loop {
            // `when` belongs to the clause, not its final parameter. Its
            // binding power is lower than every parameter expression form,
            // so parsing at `PARAM_BP` leaves it for `parse_param_head` to
            // package around the complete parameter list.
            let param = match next.take() {
                Some(param) => param,
                None => self.parse_bp(PARAM_BP, module_path, scope)?,
            };
            params.push(param.root);
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(params)
    }

    fn parse_capture_expr(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        if let Tok::Int(index) = self.peek()
            && *index >= 1
            && start.end == self.cur_span().start
        {
            let index = match self.bump() {
                Tok::Int(index) => *index,
                _ => unreachable!("guarded by peek"),
            };
            let span = start.merge(self.prev_span());
            let meta = self.meta(span)?;
            return Ok(ParsedExpr::plain(
                self.builder.call("&", &meta, &[self.builder.int(index)]),
                span,
            ));
        }

        if function_name(self.peek()).is_some() && !self.peek_is(&Tok::Percent) && self.peek_is_at(1, &Tok::Slash) {
            return self.parse_operator_capture(start);
        }

        let operand = self.parse_bp(CAPTURE_OPERAND_BP, module_path, scope)?;
        let span = start.merge(operand.span);
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call("&", &meta, &[operand.root]), span))
    }

    /// `&+/2`: the operator is a name, not an expression, so it is the one
    /// capture target the expression parser cannot read.
    fn parse_operator_capture(&mut self, start: Span) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let op = self.bump();
        let name = function_name(op).expect("checked operator token");
        let meta = self.meta(start)?;
        let target = self.builder.user_variable(name, &meta);
        self.expect(&Tok::Slash, "`/` in capture")?;
        let arity = match self.bump() {
            Tok::Int(arity) if *arity >= 0 => *arity,
            other => return Err(self.error(format!("expected capture arity after `&{name}/`, got {:?}", other))),
        };
        let span = start.merge(self.prev_span());
        let meta = self.meta(span)?;
        let slash = self.builder.call("/", &meta, &[target, self.builder.int(arity)]);
        Ok(ParsedExpr::plain(self.builder.call("&", &meta, &[slash]), span))
    }

    fn parse_pin_expr(
        &mut self,
        module_path: &[String],
        scope: &[String],
        start: Span,
    ) -> Result<ParsedExpr<'t>, FrontDoorError> {
        let inner = self.parse_bp(120, module_path, scope)?;
        let span = start.merge(inner.span);
        let meta = self.meta(span)?;
        Ok(ParsedExpr::plain(self.builder.call("^", &meta, &[inner.root]), span))
    }

    fn parse_exprs_until(
        &mut self,
        terminator: &Tok,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut items = Vec::new();
        self.skip_newlines();
        if self.peek_is(terminator) {
            return Ok(items);
        }
        loop {
            items.push(
                self.with_comma_bound(|parser| parser.parse_expr(module_path, scope))?
                    .root,
            );
            self.skip_newlines();
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(items)
    }

    /// A call's own first argument is not yet ambiguous with anything else in
    /// its list, so it may be a bare no-parens call that consumes commas of
    /// its own -- `f(with a <- b, do: x)` gives `with` both the binding and
    /// the `do:` tail, and `f` still sees one argument. From the second
    /// argument on, a comma could belong to either the call being parsed or
    /// something nested inside it, so Elixir requires parentheses there
    /// instead of guessing; `parse_expr` under `with_comma_bound` reproduces
    /// that by handing a nested no-parens call the same boundary.
    fn parse_paren_call_args(
        &mut self,
        terminator: &Tok,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut args = Vec::new();
        self.skip_newlines();
        if self.peek_is(terminator) {
            return Ok(args);
        }
        if self.at_keyword_key() {
            args.push(self.parse_keyword_list_expr(module_path, scope, terminator)?);
            return Ok(args);
        }
        args.push(
            self.with_comma_unbound(|parser| parser.parse_expr(module_path, scope))?
                .root,
        );
        self.skip_newlines();
        while self.eat(&Tok::Comma) {
            self.skip_newlines();
            if self.at_keyword_key() {
                args.push(self.parse_keyword_list_expr(module_path, scope, terminator)?);
                break;
            }
            args.push(
                self.with_comma_bound(|parser| parser.parse_expr(module_path, scope))?
                    .root,
            );
            self.skip_newlines();
        }
        Ok(args)
    }

    fn parse_no_parens_args(
        &mut self,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        if self.at_keyword_key() {
            let kw = self.parse_keyword_list_expr(module_path, scope, &Tok::Eof)?;
            return Ok(vec![kw]);
        }

        let mut args = vec![
            self.with_comma_unbound(|parser| parser.parse_expr(module_path, scope))?
                .root,
        ];
        if self.comma_bound {
            return Ok(args);
        }

        while self.eat(&Tok::Comma) {
            self.skip_newlines();
            if self.at_keyword_key() {
                args.push(self.parse_keyword_list_expr(module_path, scope, &Tok::Eof)?);
                return Ok(args);
            }
            args.push(
                self.with_comma_unbound(|parser| parser.parse_expr(module_path, scope))?
                    .root,
            );
        }
        Ok(args)
    }

    /// Newline-separated expressions up to a terminator, as one expression
    /// or a `__block__` of several. `first` is the line the caller has
    /// already read. With `clause_kind`, the block is a clause body: a line
    /// that turns out to be the head of the next clause ends it and is handed
    /// back in `next_head`.
    fn parse_block_lines(
        &mut self,
        first: Option<ParsedExpr<'t>>,
        terminators: &[Tok],
        missing_separator: &str,
        clause_kind: Option<ClauseKind>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<BlockEnd, FrontDoorError> {
        let mut exprs = Vec::new();
        let mut last_span = self.cur_span();
        let mut first_span = None;
        let mut next = first;
        let mut next_head = None;
        loop {
            if let Some(line) = next.take() {
                last_span = line.span;
                first_span.get_or_insert(line.span);
                exprs.push(line.root);
                self.require_newline_or_terminator(terminators, missing_separator)?;
            }
            if terminators.iter().any(|terminator| self.peek_is(terminator)) {
                break;
            }
            match clause_kind {
                None => next = Some(self.parse_expr(module_path, scope)?),
                Some(kind) => match self.parse_clause_line(kind, module_path, scope)? {
                    ClauseLine::Head(head) => {
                        next_head = Some(head);
                        break;
                    }
                    ClauseLine::Body(line) => next = Some(line),
                },
            }
        }
        let block_span = first_span.map_or(last_span, |first| first.merge(last_span));
        let body = self.block_body(exprs, block_span)?;
        Ok(BlockEnd {
            body,
            span: last_span,
            next_head,
        })
    }

    fn block_body(&mut self, mut exprs: Vec<Stored>, span: Span) -> Result<Stored, FrontDoorError> {
        if exprs.len() == 1 {
            return Ok(exprs.pop().expect("single block expr"));
        }
        let meta = self.meta(span)?;
        Ok(self.builder.call("__block__", &meta, &exprs))
    }

    /// Attaches a trailing `do ... end` block to a call as a fresh
    /// `[do: ..., else: ..., after: ...]` argument. Elixir never folds the
    /// do-block into a preceding keyword-list argument, even when that
    /// argument came from keyword-call sugar (`echo(label: :work) do 42 end`
    /// is arity-2 `echo([label: :work], [do: 42])`, not arity-1
    /// `echo([label: :work, do: 42])`) -- so this always appends, matching
    /// both call surfaces (parenthesized and no-parens) and Elixir's own
    /// attachment rule. Every call goes through this one parser for its
    /// trailing block, so a user macro sees `else`/`after` sections exactly
    /// as `if`, `case`, `cond`, `with` and `receive` do.
    fn attach_trailing_do(
        &mut self,
        args: &mut Vec<Stored>,
        module_path: &[String],
        scope: &[String],
    ) -> Result<(), FrontDoorError> {
        if !self.allow_trailing_do || !self.peek_is(&Tok::Do) {
            return Ok(());
        }
        self.advance();
        args.push(self.with_comma_unbound(|parser| parser.parse_do_block(module_path, scope))?);
        Ok(())
    }

    /// The body of a trailing `do ... end`, as `[do: ..., rescue: ...,
    /// catch: ..., else: ..., after: ...]`. The `do` token itself has already
    /// been consumed. Like Elixir's parser, this accepts the sections in any
    /// order and keeps a repeated section as a repeated entry: the form that
    /// receives the block decides which sections it takes and reports a
    /// duplicate, so the message can name the form.
    fn parse_do_block(&mut self, module_path: &[String], scope: &[String]) -> Result<Stored, FrontDoorError> {
        const SECTIONS: [(Tok, &str, ClauseKind); 4] = [
            (Tok::Rescue, "rescue", ClauseKind::Pattern),
            (Tok::Catch, "catch", ClauseKind::Params),
            (Tok::Else, "else", ClauseKind::Pattern),
            (Tok::After, "after", ClauseKind::Pattern),
        ];
        const TERMINATORS: [Tok; 5] = [Tok::Rescue, Tok::Catch, Tok::Else, Tok::After, Tok::End];
        let do_body = self.parse_do_section(ClauseKind::Pattern, &TERMINATORS, module_path, scope)?;
        let mut kw_entries = vec![self.builder.keyword("do", do_body)];
        'sections: loop {
            for (token, name, kind) in &SECTIONS {
                if self.eat(token) {
                    let body = self.parse_do_section(*kind, &TERMINATORS, module_path, scope)?;
                    kw_entries.push(self.builder.keyword(name, body));
                    continue 'sections;
                }
            }
            break;
        }
        self.expect(&Tok::End, "`end`")?;
        Ok(self.builder.list(&kw_entries))
    }

    /// One `do`/`rescue`/`catch`/`else`/`after` section, decided the way Elixir decides it:
    /// a `->` right after the first statement makes the whole section a
    /// list of `pattern -> body` clauses; anything else makes it an
    /// ordinary block (one expression, or several joined with
    /// `__block__`). An empty section is an empty block, matching a bare
    /// `do end`. A section whose clauses take a parameter-style head
    /// (`catch kind, value when guard ->`) is read with `ClauseKind::Params`,
    /// where a `,` after the first expression also starts a clause.
    fn parse_do_section(
        &mut self,
        kind: ClauseKind,
        terminators: &[Tok],
        module_path: &[String],
        scope: &[String],
    ) -> Result<Stored, FrontDoorError> {
        self.skip_eoe()?;
        if terminators.iter().any(|terminator| self.peek_is(terminator)) {
            let meta = self.meta(self.cur_span())?;
            return Ok(self.builder.call("__block__", &meta, &[]));
        }
        if matches!(kind, ClauseKind::Params) && self.peek_is(&Tok::Arrow) {
            let head = self.parse_param_head(None, module_path, scope)?;
            let clauses = self.parse_clause_list(kind, head, terminators, module_path, scope)?;
            return Ok(self.builder.list(&clauses));
        }
        let first = self.parse_expr(module_path, scope)?;
        if self.peek_is(&Tok::Arrow) {
            return self.finish_clause_list(kind, first, terminators, module_path, scope);
        }
        if matches!(kind, ClauseKind::Params) && self.peek_is(&Tok::Comma) {
            let head = self.parse_param_head(Some(first), module_path, scope)?;
            let clauses = self.parse_clause_list(kind, head, terminators, module_path, scope)?;
            return Ok(self.builder.list(&clauses));
        }
        let end = self.parse_block_lines(
            Some(first),
            terminators,
            "unexpected second expression without a newline",
            None,
            module_path,
            scope,
        )?;
        Ok(end.body)
    }

    /// A list of `pattern -> body` clauses, given the first pattern already
    /// parsed (that is how the caller learned a clause list, rather than a
    /// block, was starting). Used for a `do`/`else`/`after` section that
    /// turns out to be clause-shaped, and for a grouping `(...)` whose
    /// content is a clause rather than a plain expression, e.g. the `do:
    /// (1 -> 1)` spelling of a `case`.
    fn finish_clause_list(
        &mut self,
        kind: ClauseKind,
        first_pattern: ParsedExpr<'t>,
        terminators: &[Tok],
        module_path: &[String],
        scope: &[String],
    ) -> Result<Stored, FrontDoorError> {
        let head = self.pattern_head(first_pattern);
        let clauses = self.parse_clause_list(kind, head, terminators, module_path, scope)?;
        Ok(self.builder.list(&clauses))
    }

    fn pattern_head(&mut self, pattern: ParsedExpr<'t>) -> ClauseHead {
        ClauseHead {
            patterns: self.builder.list(&[pattern.root]),
            span: pattern.span,
        }
    }

    /// The one clause-list reader, for `fn`, the do-block sections and the
    /// parenthesised `(a -> b)` form. A clause is a head, `->`, and a body of
    /// newline-separated lines. After the first, a line starts a new clause
    /// only when it is itself a head (`->` follows it); every other line
    /// joins the body of the clause above it. Each line is read once and
    /// classified by the token that follows it. `first` is the head of the
    /// first clause, already read.
    fn parse_clause_list(
        &mut self,
        kind: ClauseKind,
        first: ClauseHead,
        terminators: &[Tok],
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut clauses = Vec::new();
        let mut head = first;
        loop {
            self.expect(&Tok::Arrow, "`->`")?;
            let arrow = self.prev_span();
            let end = self
                .with_comma_unbound(|parser| parser.parse_clause_body(kind, arrow, terminators, module_path, scope))?;
            let meta = self.meta(head.span.merge(end.span))?;
            clauses.push(self.builder.call("->", &meta, &[head.patterns, end.body]));
            match end.next_head {
                Some(next) => head = next,
                None => return Ok(clauses),
            }
        }
    }

    /// The body after a clause's `->`. A body that is missing, or is only a
    /// `;`, is the empty `__block__` with Elixir's warning; a `;` directly
    /// before the next head ends the empty body and hands that head on. A `->`
    /// there leaves the body empty too, and is itself a syntax error, since
    /// nothing ended the clause it would follow.
    fn parse_clause_body(
        &mut self,
        kind: ClauseKind,
        arrow: Span,
        terminators: &[Tok],
        module_path: &[String],
        scope: &[String],
    ) -> Result<BlockEnd, FrontDoorError> {
        self.skip_newlines();
        let had_semi = self.peek_is(&Tok::Semi);
        if had_semi {
            self.skip_eoe()?;
        }
        if terminators.iter().any(|t| self.peek_is(t)) {
            return self.empty_clause_body(arrow);
        }
        if had_semi {
            return self.empty_clause_body_before_next_head(kind, arrow, module_path, scope);
        }
        if self.peek_is(&Tok::Arrow) {
            self.empty_clause_body(arrow)?;
            return self.err("syntax error before: `->`");
        }
        let first_line = self.parse_expr(module_path, scope)?;
        self.parse_block_lines(
            Some(first_line),
            terminators,
            kind.missing_separator(),
            Some(kind),
            module_path,
            scope,
        )
    }

    fn empty_clause_body_before_next_head(
        &mut self,
        kind: ClauseKind,
        arrow: Span,
        module_path: &[String],
        scope: &[String],
    ) -> Result<BlockEnd, FrontDoorError> {
        let ClauseLine::Head(next) = self.parse_clause_line(kind, module_path, scope)? else {
            return self.err("unexpected token after empty clause body");
        };
        let mut end = self.empty_clause_body(arrow)?;
        end.next_head = Some(next);
        Ok(end)
    }

    fn empty_clause_body(&mut self, arrow: Span) -> Result<BlockEnd, FrontDoorError> {
        self.warnings.push(Diagnostic::warning(
            PARSE_EMPTY_CLAUSE_BODY,
            "an expression is always required on the right side of ->. Please provide a value after ->",
            arrow,
        ));
        let meta = self.meta(arrow)?;
        let body = self.builder.call("__block__", &meta, &[]);
        Ok(BlockEnd {
            body,
            span: arrow,
            next_head: None,
        })
    }

    /// Reads one line of a clause body and says whether it is a body line or
    /// the head of the next clause. A pattern line is a head exactly when
    /// `->` follows it. A parameter line is a head when `,`, `when` or `->`
    /// follows its first expression, since no body line can continue that
    /// way; a line opening with a parenthesis group is a head when the group
    /// is followed by `when` or `->`. A line that opens with `->` heads a
    /// parameter clause without parameters when a `;` ended the line before. A
    /// line end alone does not, as in Elixir, whose tokenizer drops the line
    /// end before `->`, so there it is a syntax error.
    fn parse_clause_line(
        &mut self,
        kind: ClauseKind,
        module_path: &[String],
        scope: &[String],
    ) -> Result<ClauseLine<'t>, FrontDoorError> {
        self.with_comma_unbound(|parser| {
            if parser.peek_is(&Tok::Arrow) {
                if matches!(kind, ClauseKind::Params) && parser.follows_semicolon() {
                    return Ok(ClauseLine::Head(parser.parse_param_head(None, module_path, scope)?));
                }
                return parser.err("syntax error before: `->`");
            }
            match kind {
                ClauseKind::Pattern => {
                    let line = parser.parse_expr(module_path, scope)?;
                    if parser.peek_is(&Tok::Arrow) {
                        Ok(ClauseLine::Head(parser.pattern_head(line)))
                    } else {
                        Ok(ClauseLine::Body(line))
                    }
                }
                ClauseKind::Params => {
                    if parser.paren_group_heads_clause() {
                        return Ok(ClauseLine::Head(parser.parse_param_head(None, module_path, scope)?));
                    }
                    let first = parser.parse_bp(PARAM_BP, module_path, scope)?;
                    if parser.peek_is(&Tok::Comma) || parser.peek_is(&Tok::When) || parser.peek_is(&Tok::Arrow) {
                        return Ok(ClauseLine::Head(parser.parse_param_head(
                            Some(first),
                            module_path,
                            scope,
                        )?));
                    }
                    Ok(ClauseLine::Body(parser.parse_bp_tail(first, 0, module_path, scope)?))
                }
            }
        })
    }

    /// Whether the parenthesis group at the cursor is followed by `when` or
    /// `->`, which makes it the parameter list of a clause rather than the
    /// start of an expression.
    fn paren_group_heads_clause(&self) -> bool {
        if !self.peek_is(&Tok::LParen) {
            return false;
        }
        let mut depth = 0_u32;
        for offset in 0.. {
            match self.peek_at(offset) {
                Tok::LParen => depth += 1,
                Tok::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_at(offset + 1), Tok::When | Tok::Arrow);
                    }
                }
                Tok::Eof => return false,
                _ => {}
            }
        }
        unreachable!("the scan ends at Eof")
    }

    fn parse_arity_kw_list(&mut self) -> Result<Stored, FrontDoorError> {
        self.expect(&Tok::LBrack, "`[`")?;
        let mut entries = Vec::new();
        self.skip_newlines();
        if !self.peek_is(&Tok::RBrack) {
            loop {
                let name = match self.bump() {
                    Tok::KwKey(name) => name.clone(),
                    other if function_name(other).is_some() => {
                        let name = function_name(other).expect("checked operator token").to_string();
                        self.expect(&Tok::Colon, "`:` after operator name in import/require filter list")?;
                        name
                    }
                    other => {
                        return Err(self.error(format!(
                            "expected `name:` entry in import/require filter list, got {:?}",
                            other
                        )));
                    }
                };
                let arity = match self.bump() {
                    Tok::Int(arity) if *arity >= 0 => *arity,
                    other => {
                        return Err(self.error(format!(
                            "expected non-negative arity after `{}:`, got {:?}",
                            name, other
                        )));
                    }
                };
                entries.push(self.builder.tuple(&[self.builder.atom(&name), self.builder.int(arity)]));
                self.skip_newlines();
                if !self.eat(&Tok::Comma) {
                    break;
                }
                self.skip_newlines();
            }
        }
        self.expect(&Tok::RBrack, "`]`")?;
        Ok(self.builder.list(&entries))
    }

    fn parse_map_entries(
        &mut self,
        module_path: &[String],
        scope: &[String],
        allow_update: bool,
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut entries = Vec::new();
        self.skip_newlines();
        if self.peek_is(&Tok::RBrace) {
            return Ok(entries);
        }

        if allow_update && !self.at_keyword_key() {
            let base = self.parse_expr(module_path, scope)?;
            if self.eat(&Tok::Bar) {
                self.skip_newlines();
                let updates = self.parse_map_entry_list(module_path, scope)?;
                let span = base.span.merge(self.prev_span());
                let meta = self.meta(span)?;
                let updates = self.builder.list(&updates);
                entries.push(self.builder.call("|", &meta, &[base.root, updates]));
                return Ok(entries);
            }
            self.expect(&Tok::FatArrow, "`=>`")?;
            let value = self.parse_expr(module_path, scope)?;
            entries.push(self.builder.tuple(&[base.root, value.root]));
            self.skip_newlines();
            if self.eat(&Tok::Comma) {
                self.skip_newlines();
                entries.extend(self.parse_map_entry_list(module_path, scope)?);
            }
            return Ok(entries);
        }

        self.parse_map_entry_list(module_path, scope)
    }

    /// The entries of a map up to its closing brace: `key => value` entries,
    /// then any keyword entries. A map literal and the part of an update
    /// after its bar read the same entries.
    fn parse_map_entry_list(
        &mut self,
        module_path: &[String],
        scope: &[String],
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut entries = Vec::new();
        loop {
            if self.at_keyword_key() {
                entries.extend(self.parse_keyword_entries(
                    module_path,
                    scope,
                    &Tok::RBrace,
                    "unexpected expression after keyword list",
                )?);
                break;
            }
            entries.push(self.parse_map_entry(module_path, scope)?);
            self.skip_newlines();
            if !self.eat(&Tok::Comma) {
                break;
            }
            self.skip_newlines();
        }
        Ok(entries)
    }

    fn parse_map_entry(&mut self, module_path: &[String], scope: &[String]) -> Result<Stored, FrontDoorError> {
        if self.at_keyword_key() {
            return self.parse_keyword_entry_expr(module_path, scope);
        }

        let key = self.parse_expr(module_path, scope)?;
        self.expect(&Tok::FatArrow, "`=>`")?;
        let value = self.parse_expr(module_path, scope)?;
        Ok(self.builder.tuple(&[key.root, value.root]))
    }

    fn parse_keyword_entries(
        &mut self,
        module_path: &[String],
        scope: &[String],
        terminator: &Tok,
        positional_msg: &str,
    ) -> Result<Vec<Stored>, FrontDoorError> {
        let mut entries = Vec::new();
        loop {
            entries.push(self.parse_keyword_entry_expr(module_path, scope)?);
            if !self.continue_keyword_entries(terminator, positional_msg)? {
                break;
            }
        }
        Ok(entries)
    }

    fn parse_keyword_list_expr(
        &mut self,
        module_path: &[String],
        scope: &[String],
        terminator: &Tok,
    ) -> Result<Stored, FrontDoorError> {
        let entries = self.parse_keyword_entries(
            module_path,
            scope,
            terminator,
            "unexpected expression after keyword list",
        )?;
        Ok(self.builder.list(&entries))
    }

    fn parse_keyword_entry_expr(&mut self, module_path: &[String], scope: &[String]) -> Result<Stored, FrontDoorError> {
        let key = match self.bump() {
            Tok::KwKey(name) => self.builder.atom(name),
            Tok::ComputedKwKey(pieces) => {
                let span = self.prev_span();
                self.interpolated_atom(pieces, span, module_path, scope)?
            }
            other => return Err(self.error(format!("expected keyword entry, got {:?}", other))),
        };
        let value = self.parse_expr(module_path, scope)?;
        Ok(self.builder.tuple(&[key, value.root]))
    }

    /// Whether the next token is a keyword key, written `name:` or
    /// `"a#{x}":`.
    fn at_keyword_key(&self) -> bool {
        matches!(self.peek(), Tok::KwKey(_) | Tok::ComputedKwKey(_))
    }

    fn continue_keyword_entries(&mut self, terminator: &Tok, positional_msg: &str) -> Result<bool, FrontDoorError> {
        if self.peek_is(&Tok::Newline) {
            let after_newlines = self.peek_non_newline_from(0);
            let stays_in_keyword_list =
                matches!(after_newlines, Tok::Comma) || discriminant(after_newlines) == discriminant(terminator);
            if !stays_in_keyword_list {
                return Ok(false);
            }
        }
        self.skip_newlines();
        if !self.eat(&Tok::Comma) {
            return Ok(false);
        }
        self.skip_newlines();
        if self.peek_is(terminator) {
            return Ok(false);
        }
        if !self.at_keyword_key() {
            return self.err(positional_msg);
        }
        Ok(true)
    }

    fn improper_list(&self, items: &[Stored], tail: Stored, span: Span) -> Result<Stored, FrontDoorError> {
        let Some((last, prefix)) = items.split_last() else {
            return self.err("improper list requires at least one head");
        };
        let meta = self.meta(span)?;
        let mut rendered = prefix.to_vec();
        rendered.push(self.builder.call("|", &meta, &[*last, tail]));
        Ok(self.builder.list(&rendered))
    }

    /// An alias path that stops before a `.{` group.
    fn parse_upper_path_before_group(&mut self, context: &str) -> Result<Vec<String>, FrontDoorError> {
        let mut path = Vec::new();
        match self.bump() {
            Tok::Upper(name) => path.push(name.clone()),
            other => {
                return Err(self.error(format!("expected uppercase {context} path, got {:?}", other)));
            }
        }
        while self.peek_is(&Tok::Dot) && !self.peek_is_at(1, &Tok::LBrace) {
            self.advance();
            self.skip_newlines();
            match self.bump() {
                Tok::Upper(name) => path.push(name.clone()),
                other => {
                    return Err(self.error(format!(
                        "expected uppercase segment after `.` in {context} path, got {:?}",
                        other
                    )));
                }
            }
        }
        Ok(path)
    }

    fn parse_upper_path(&mut self, context: &str) -> Result<Vec<String>, FrontDoorError> {
        let path = self.parse_upper_path_before_group(context)?;
        if self.peek_is(&Tok::Dot) {
            self.advance();
            return self.err(format!("expected uppercase segment after `.` in {context} path"));
        }
        Ok(path)
    }

    fn parse_extern_name(&mut self) -> Result<String, FrontDoorError> {
        let first = match self.bump() {
            Tok::Ident(name) => name.clone(),
            other => return Err(self.error(format!("expected function name, got {:?}", other))),
        };
        if self.eat(&Tok::ColonColon) {
            let second = match self.bump() {
                Tok::Ident(name) => name.as_str(),
                other => {
                    return Err(self.error(format!(
                        "expected extern symbol name after `{}::`, got {:?}",
                        first, other
                    )));
                }
            };
            Ok(format!("{first}::{second}"))
        } else {
            Ok(first)
        }
    }

    fn collect_balanced_tokens_until(&mut self, terminators: &[Tok]) -> Result<&'t [Token], FrontDoorError> {
        self.skip_newlines();
        let start = self.pos;
        let mut parens = 0_u32;
        let mut brackets = 0_u32;
        let mut braces = 0_u32;
        let mut bitstrings = 0_u32;
        while !self.peek_is(&Tok::Eof) {
            let tok = self.peek();
            let at_top_level = parens == 0 && brackets == 0 && braces == 0 && bitstrings == 0;
            if at_top_level
                && terminators
                    .iter()
                    .any(|terminator| discriminant(terminator) == discriminant(tok))
            {
                break;
            }
            match tok {
                Tok::LParen => parens += 1,
                Tok::RParen if parens > 0 => parens -= 1,
                Tok::LBrack => brackets += 1,
                Tok::RBrack if brackets > 0 => brackets -= 1,
                Tok::LBrace => braces += 1,
                Tok::RBrace if braces > 0 => braces -= 1,
                Tok::LBitstr => bitstrings += 1,
                Tok::RBitstr if bitstrings > 0 => bitstrings -= 1,
                _ => {}
            }
            self.advance();
        }
        if self.pos == start {
            return Ok(&[]);
        }
        Ok(&self.toks[start..self.pos])
    }

    fn collect_type_fragment_tokens(&mut self, min_bp: u8) -> Result<&'t [Token], FrontDoorError> {
        let start = self.pos;
        let mut parens = 0_u32;
        let mut brackets = 0_u32;
        let mut braces = 0_u32;
        let mut bitstrings = 0_u32;
        while !self.peek_is(&Tok::Eof) {
            let tok = self.peek();
            let at_top_level = parens == 0 && brackets == 0 && braces == 0 && bitstrings == 0;
            if at_top_level {
                if matches!(
                    tok,
                    Tok::Comma
                        | Tok::Newline
                        | Tok::Eof
                        | Tok::End
                        | Tok::Do
                        | Tok::RParen
                        | Tok::RBrack
                        | Tok::RBrace
                        | Tok::RBitstr
                        | Tok::Arrow
                ) {
                    break;
                }
                if self.peek_is(&Tok::Eq) && 5 < min_bp {
                    break;
                }
                if self.peek_is(&Tok::Not) && self.peek_is_at(1, &Tok::In) && 70 < min_bp {
                    break;
                }
                if let Some((lbp, _)) = infix_binding_power(tok)
                    && lbp < min_bp
                {
                    break;
                }
            }
            match tok {
                Tok::LParen => parens += 1,
                Tok::RParen if parens > 0 => parens -= 1,
                Tok::LBrack => brackets += 1,
                Tok::RBrack if brackets > 0 => brackets -= 1,
                Tok::LBrace => braces += 1,
                Tok::RBrace if braces > 0 => braces -= 1,
                Tok::LBitstr => bitstrings += 1,
                Tok::RBitstr if bitstrings > 0 => bitstrings -= 1,
                _ => {}
            }
            self.advance();
        }
        Ok(&self.toks[start..self.pos])
    }

    fn meta(&self, span: Span) -> Result<QuotedSourceMetadata, FrontDoorError> {
        Ok(QuotedSourceMetadata {
            from_brackets: false,
            from_interpolation: false,
            no_parens: false,
            // The lexer's byte-offset span travels verbatim into the quoted
            // heap; no line/column is computed here (fz-hyj).
            span: Some(span),
            counter: None,
        })
    }

    fn peek(&self) -> &'t Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, off: usize) -> &'t Tok {
        self.toks
            .get(self.pos + off)
            .map(|token| &token.tok)
            .unwrap_or(&Tok::Eof)
    }

    fn peek_is(&self, expected: &Tok) -> bool {
        discriminant(self.peek()) == discriminant(expected)
    }

    fn peek_is_at(&self, off: usize, expected: &Tok) -> bool {
        discriminant(self.peek_at(off)) == discriminant(expected)
    }

    /// Look ahead from `self.pos + off`, skipping over any `Newline` tokens,
    /// and return the first non-newline token found (or `Eof` at end of input).
    /// Used where a construct needs to decide whether its own delimiter
    /// continues across a line break before committing to consume it. Alias
    /// paths look for an uppercase segment after `.`, while keyword lists
    /// consume trailing newlines only before their comma or closing delimiter.
    fn peek_non_newline_from(&self, off: usize) -> &'t Tok {
        let mut i = self.pos + off;
        while let Some(token) = self.toks.get(i) {
            if !matches!(token.tok, Tok::Newline) {
                return &token.tok;
            }
            i += 1;
        }
        &Tok::Eof
    }

    fn cur_span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        if self.pos == 0 {
            Span::DUMMY
        } else {
            self.toks[self.pos - 1].span
        }
    }

    fn bump(&mut self) -> &'t Tok {
        let tok = &self.toks[self.pos].tok;
        self.advance();
        tok
    }

    /// Step past the current token; at end of input the position stays on the
    /// final token.
    fn advance(&mut self) {
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
    }

    fn eat(&mut self, expected: &Tok) -> bool {
        if self.peek_is(expected) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &Tok, label: &str) -> Result<(), FrontDoorError> {
        if self.eat(expected) {
            Ok(())
        } else {
            self.err(format!("expected {}, got {:?}", label, self.peek()))
        }
    }

    fn skip_newlines(&mut self) {
        while self.peek_is(&Tok::Newline) {
            self.advance();
        }
    }

    fn require_newline_or_terminator(
        &mut self,
        terminators: &[Tok],
        missing_separator: &str,
    ) -> Result<(), FrontDoorError> {
        if terminators.iter().any(|terminator| self.peek_is(terminator)) {
            return Ok(());
        }
        if !self.peek_is(&Tok::Newline) && !self.peek_is(&Tok::Semi) {
            return self.err(format!("{missing_separator}: {:?}", self.peek()));
        }
        self.skip_eoe()?;
        Ok(())
    }

    /// Whether a `;` separates the cursor from the line before it, with or
    /// without line ends beside it.
    fn follows_semicolon(&self) -> bool {
        self.toks[..self.pos]
            .iter()
            .rev()
            .find(|token| !matches!(token.tok, Tok::Newline))
            .is_some_and(|token| matches!(token.tok, Tok::Semi))
    }

    fn skip_eoe(&mut self) -> Result<(), FrontDoorError> {
        self.skip_newlines();
        if self.peek_is(&Tok::Semi) {
            self.advance();
            self.skip_newlines();
            if self.peek_is(&Tok::Semi) {
                return self.err("unexpected token: \";\"");
            }
        }
        Ok(())
    }

    /// A type attribute's payload: the tokens of its type expression, without
    /// the line ends that continue it.
    fn type_expression_payload(&mut self) -> Result<Stored, FrontDoorError> {
        let range = self.type_expression_token_range()?;
        let tokens = self.toks[range]
            .iter()
            .filter(|token| !matches!(token.tok, Tok::Newline));
        if let Some(Token {
            tok: Tok::ColonColon,
            span,
            ..
        }) = tokens.clone().next_back()
        {
            return Err(FrontDoorError::syntax("expected type expression after `::`", *span));
        }
        Ok(token_payload::encode_tokens(&self.builder, tokens)?)
    }

    /// The tokens of a type attribute's payload, read to the end of its
    /// expression: a line end inside brackets, or after a token that cannot
    /// end an expression, continues it, as it does in Elixir. The enclosing
    /// block's `end` always ends it.
    fn type_expression_token_range(&mut self) -> Result<std::ops::Range<usize>, FrontDoorError> {
        self.skip_newlines();
        let start = self.pos;
        let mut depth = 0usize;
        loop {
            match self.peek() {
                Tok::Eof => break,
                Tok::End if depth == 0 => break,
                Tok::Newline if depth == 0 && self.expression_may_end_here(start) => break,
                Tok::LParen | Tok::LBrack | Tok::LBrace | Tok::PercentLBrace | Tok::LBitstr => depth += 1,
                Tok::RParen | Tok::RBrack | Tok::RBrace | Tok::RBitstr => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.advance();
        }
        if self.pos == start {
            return self.err("expected attribute payload");
        }
        Ok(start..self.pos)
    }

    fn expression_may_end_here(&self, start: usize) -> bool {
        self.pos == start || !leaves_expression_open(&self.toks[self.pos - 1].tok)
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T, FrontDoorError> {
        Err(self.error(msg))
    }

    fn error(&self, msg: impl Into<String>) -> FrontDoorError {
        FrontDoorError::syntax(msg, self.cur_span())
    }

    fn with_trailing_do_suppressed<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.allow_trailing_do;
        self.allow_trailing_do = false;
        let out = f(self);
        self.allow_trailing_do = old;
        out
    }

    fn with_matched_do_boundary<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.allow_trailing_do;
        self.allow_trailing_do = true;
        let out = f(self);
        self.allow_trailing_do = old;
        out
    }

    fn with_extern_symbol_folding_suppressed<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.allow_extern_symbol_folding;
        self.allow_extern_symbol_folding = false;
        let out = f(self);
        self.allow_extern_symbol_folding = old;
        out
    }

    fn with_type_payloads_suppressed<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.emit_type_payloads;
        self.emit_type_payloads = false;
        let out = f(self);
        self.emit_type_payloads = old;
        out
    }

    fn with_comma_bound<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.comma_bound;
        self.comma_bound = true;
        let out = f(self);
        self.comma_bound = old;
        out
    }

    fn with_comma_unbound<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, FrontDoorError>,
    ) -> Result<T, FrontDoorError> {
        let old = self.comma_bound;
        self.comma_bound = false;
        let out = f(self);
        self.comma_bound = old;
        out
    }

    fn space_before_at(&self, off: usize) -> bool {
        self.toks.get(self.pos + off).map(|t| t.space_before).unwrap_or(false)
    }

    fn starts_no_parens_arg(&self) -> bool {
        self.starts_no_parens_arg_at(0)
    }

    fn starts_no_parens_arg_at(&self, offset: usize) -> bool {
        if !self.space_before_at(offset) {
            return false;
        }
        match self.peek_at(offset) {
            Tok::Minus | Tok::Plus => !self.space_before_at(offset + 1),
            // `x % y` and `x %y` are the modulus; `x %Point{}` and
            // `x %__MODULE__{}` start a struct argument.
            Tok::Percent => {
                !self.space_before_at(offset + 1)
                    && match self.peek_at(offset + 1) {
                        Tok::Upper(_) => true,
                        Tok::Ident(name) => name == ENCLOSING_MODULE || *self.peek_at(offset + 2) == Tok::LBrace,
                        _ => false,
                    }
            }
            Tok::KwKey(_) | Tok::ComputedKwKey(_) => true,
            tok => tok.starts_expression(),
        }
    }

    /// What a token after `.` names, as in Elixir: any reserved word, and any
    /// operator, because `Kernel.not(x)` and `Kernel.++(a, b)` call the
    /// functions those spellings name.
    /// `%` is the exception: it only opens a map or struct.
    fn name_after_dot(&self, tok: &Tok) -> Option<&'static str> {
        if *tok == Tok::Percent {
            return None;
        }
        function_name(tok)
    }
}

/// The binding powers of an infix token: `(left, right)`. A left-binding power
/// below the right is left-associative. The front door's expression parser and
/// the `@spec` head splitter read this one table.
pub(crate) fn infix_binding_power(tok: &Tok) -> Option<(u8, u8)> {
    Some(match tok {
        Tok::When => (4, 4),
        Tok::LArrow => (2, 3),
        Tok::Or => (20, 21),
        Tok::OrOr => (20, 21),
        Tok::OrOrOr => (20, 21),
        Tok::And => (30, 31),
        Tok::AndAnd => (30, 31),
        Tok::AndAndAnd => (30, 31),
        Tok::EqEq => (40, 41),
        Tok::NotEq => (40, 41),
        Tok::EqEqEq => (40, 41),
        Tok::NotEqEq => (40, 41),
        Tok::Lt => (50, 51),
        Tok::LtEq => (50, 51),
        Tok::Gt => (50, 51),
        Tok::GtEq => (50, 51),
        Tok::Pipe => (60, 61),
        Tok::LtLtLt => (60, 61),
        Tok::GtGtGt => (60, 61),
        Tok::In => (70, 71),
        Tok::ColonColon => (80, 81),
        Tok::SlashSlash => (81, 80),
        Tok::PlusPlus => (91, 90),
        Tok::MinusMinus => (91, 90),
        Tok::Concat => (91, 90),
        Tok::DotDot => (91, 90),
        Tok::Plus => (100, 101),
        Tok::Minus => (100, 101),
        Tok::Star => (110, 111),
        Tok::Slash => (110, 111),
        Tok::Percent => (110, 111),
        _ => return None,
    })
}

/// The attributes whose payload is a type expression. `@typep` and `@opaque`
/// declare a type as `@type` does: Elixir's compiler treats all three alike,
/// and only a static analyser reads a type as private or opaque. `@callback`
/// and `@macrocallback` are written as a `@spec` is.
fn is_type_attribute_name(name: &str) -> bool {
    matches!(
        name,
        "spec" | "type" | "typep" | "opaque" | "callback" | "macrocallback"
    )
}

/// Whether a line end after `tok` continues the expression: after an infix
/// operator or a comma, the expression is not finished.
fn leaves_expression_open(tok: &Tok) -> bool {
    is_infix_only_continuation(tok) || matches!(tok, Tok::Comma | Tok::Minus)
}

fn segments_ref(segments: &[String]) -> Vec<&str> {
    segments.iter().map(String::as_str).collect()
}

/// A token as a diagnostic names it: a keyword key as written, an atom with
/// its colon, anything else as its variant.
fn describe_token(token: &Tok) -> String {
    match token {
        Tok::KwKey(key) => format!("`{key}:`"),
        Tok::ComputedKwKey(_) => "an interpolated keyword key".to_string(),
        Tok::Interpolated(_) => "a string that interpolates".to_string(),
        Tok::InterpolatedAtom(_) => "an atom that interpolates".to_string(),
        Tok::Atom(name) => format!("the atom `:{name}`"),
        other => format!("{other:?}"),
    }
}
