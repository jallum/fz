use fz_runtime::any_value::Stored;

use crate::parser::lexer::{Tok, Token};
use crate::source::SourceMap;

use super::source::{QuotedSourceBuilder, QuotedSourceCursor, QuotedSourceError};

pub(crate) fn encode_tokens<'a>(
    builder: &QuotedSourceBuilder,
    tokens: impl IntoIterator<Item = &'a Token>,
) -> Result<Stored, QuotedSourceError> {
    let encoded = tokens
        .into_iter()
        .map(|token| encode_token(builder, token))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(builder.list(&encoded))
}

pub(crate) fn decode_tokens(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Vec<Token>, QuotedSourceError> {
    cursor.list_iter().map(|item| decode_token(&item?, sources)).collect()
}

fn encode_token(builder: &QuotedSourceBuilder, token: &Token) -> Result<Stored, QuotedSourceError> {
    let (kind, payload) = encode_tok(builder, &token.tok)?;
    Ok(builder.tuple(&[
        builder.atom(kind),
        payload,
        builder.int(token.span.start as i64),
        builder.int(token.span.end as i64),
        builder.bool(token.space_before),
        builder.int(token.span.source_version.as_u32() as i64),
    ]))
}

fn encode_tok(builder: &QuotedSourceBuilder, tok: &Tok) -> Result<(&'static str, Stored), QuotedSourceError> {
    let nil = || builder.nil();
    Ok(match tok {
        Tok::Int(value) => ("int", builder.int(*value)),
        Tok::MinIntMagnitude => ("min_int_magnitude", nil()),
        Tok::Float(value) => ("float", builder.float(*value)),
        Tok::Atom(value) => ("atom", builder.utf8_binary(value)),
        Tok::Ident(value) => ("ident", builder.utf8_binary(value)),
        Tok::Upper(value) => ("upper", builder.utf8_binary(value)),
        Tok::KwKey(value) => ("kw_key", builder.utf8_binary(value)),
        Tok::ComputedKwKey(_) | Tok::Interpolated(_) | Tok::InterpolatedAtom(_) => {
            return Err(QuotedSourceError::new(
                "an interpolation cannot appear in a type or spec attribute: it is an expression",
            ));
        }
        Tok::Sigil(_) => {
            return Err(QuotedSourceError::new(
                "a sigil cannot appear in a type or spec attribute: it is an expression",
            ));
        }
        Tok::Binary(bytes) => {
            let items = bytes
                .iter()
                .map(|byte| builder.int(i64::from(*byte)))
                .collect::<Vec<_>>();
            ("binary", builder.list(&items))
        }
        Tok::True => ("true", nil()),
        Tok::False => ("false", nil()),
        Tok::Nil => ("nil", nil()),
        Tok::Fn => ("fn", nil()),
        Tok::Extern => ("extern", nil()),
        Tok::Defmacro => ("defmacro", nil()),
        Tok::Defmodule => ("defmodule", nil()),
        Tok::Defstruct => ("defstruct", nil()),
        Tok::Defprotocol => ("defprotocol", nil()),
        Tok::Defimpl => ("defimpl", nil()),
        Tok::Alias => ("alias", nil()),
        Tok::Import => ("import", nil()),
        Tok::Require => ("require", nil()),
        Tok::Do => ("do", nil()),
        Tok::End => ("end", nil()),
        Tok::Else => ("else", nil()),
        Tok::When => ("when", nil()),
        Tok::In => ("in", nil()),
        Tok::Not => ("not", nil()),
        Tok::And => ("and", nil()),
        Tok::Or => ("or", nil()),
        Tok::After => ("after", nil()),
        Tok::Rescue => ("rescue", nil()),
        Tok::Catch => ("catch", nil()),
        Tok::LParen => ("l_paren", nil()),
        Tok::RParen => ("r_paren", nil()),
        Tok::LBrack => ("l_brack", nil()),
        Tok::RBrack => ("r_brack", nil()),
        Tok::LBrace => ("l_brace", nil()),
        Tok::RBrace => ("r_brace", nil()),
        Tok::LBitstr => ("l_bitstr", nil()),
        Tok::RBitstr => ("r_bitstr", nil()),
        Tok::PercentLBrace => ("percent_l_brace", nil()),
        Tok::Comma => ("comma", nil()),
        Tok::Dot => ("dot", nil()),
        Tok::Ellipsis => ("ellipsis", nil()),
        Tok::Semi => ("semi", nil()),
        Tok::Colon => ("colon", nil()),
        Tok::ColonColon => ("colon_colon", nil()),
        Tok::Arrow => ("arrow", nil()),
        Tok::FatArrow => ("fat_arrow", nil()),
        Tok::LArrow => ("l_arrow", nil()),
        Tok::Pipe => ("pipe", nil()),
        Tok::Bar => ("bar", nil()),
        Tok::Caret => ("caret", nil()),
        Tok::Underscore => ("underscore", nil()),
        Tok::Eq => ("eq", nil()),
        Tok::EqEq => ("eq_eq", nil()),
        Tok::NotEq => ("not_eq", nil()),
        Tok::EqEqEq => ("eq_eq_eq", nil()),
        Tok::NotEqEq => ("not_eq_eq", nil()),
        Tok::AndAnd => ("and_and", nil()),
        Tok::OrOr => ("or_or", nil()),
        Tok::AndAndAnd => ("and_and_and", nil()),
        Tok::OrOrOr => ("or_or_or", nil()),
        Tok::LtLtLt => ("lt_lt_lt", nil()),
        Tok::GtGtGt => ("gt_gt_gt", nil()),
        Tok::Bang => ("bang", nil()),
        Tok::Lt => ("lt", nil()),
        Tok::LtEq => ("lt_eq", nil()),
        Tok::Gt => ("gt", nil()),
        Tok::GtEq => ("gt_eq", nil()),
        Tok::Plus => ("plus", nil()),
        Tok::Minus => ("minus", nil()),
        Tok::Star => ("star", nil()),
        Tok::Slash => ("slash", nil()),
        Tok::Percent => ("percent", nil()),
        Tok::At => ("at", nil()),
        Tok::Amp => ("amp", nil()),
        Tok::PlusPlus => ("plus_plus", nil()),
        Tok::MinusMinus => ("minus_minus", nil()),
        Tok::Concat => ("concat", nil()),
        Tok::DotDot => ("dot_dot", nil()),
        Tok::SlashSlash => ("slash_slash", nil()),
        Tok::Newline => ("newline", nil()),
        Tok::Eof => ("eof", nil()),
    })
}

pub(crate) fn decode_token(cursor: &QuotedSourceCursor, sources: &SourceMap) -> Result<Token, QuotedSourceError> {
    if cursor.tuple_arity() != Some(6) {
        return Err(QuotedSourceError::new("encoded token expects a 6-tuple"));
    }
    let kind = cursor.tuple_item(0)?.atom_name()?;
    let tok = decode_tok(&kind, &cursor.tuple_item(1)?)?;
    let start = decode_u32(&cursor.tuple_item(2)?, "token start")?;
    let end = decode_u32(&cursor.tuple_item(3)?, "token end")?;
    let space_before = decode_bool(&cursor.tuple_item(4)?, "token space_before")?;
    let source_version = decode_u32(&cursor.tuple_item(5)?, "token source version")?;
    let span = sources
        .checked_span(source_version, start, end)
        .ok_or_else(|| QuotedSourceError::new("encoded token span does not resolve in the source map"))?;
    Ok(Token {
        tok,
        span,
        space_before,
    })
}

fn decode_tok(kind: &str, payload: &QuotedSourceCursor) -> Result<Tok, QuotedSourceError> {
    Ok(match kind {
        "int" => Tok::Int(payload.int_value()?),
        "min_int_magnitude" => Tok::MinIntMagnitude,
        "float" => Tok::Float(payload.float_value()?),
        "atom" => Tok::Atom(payload.utf8_binary_text()?),
        "ident" => Tok::Ident(payload.utf8_binary_text()?),
        "upper" => Tok::Upper(payload.utf8_binary_text()?),
        "kw_key" => Tok::KwKey(payload.utf8_binary_text()?),
        "binary" => Tok::Binary(decode_bytes(payload)?),
        "true" => Tok::True,
        "false" => Tok::False,
        "nil" => Tok::Nil,
        "fn" => Tok::Fn,
        "extern" => Tok::Extern,
        "defmacro" => Tok::Defmacro,
        "defmodule" => Tok::Defmodule,
        "defstruct" => Tok::Defstruct,
        "defprotocol" => Tok::Defprotocol,
        "defimpl" => Tok::Defimpl,
        "alias" => Tok::Alias,
        "import" => Tok::Import,
        "require" => Tok::Require,
        "do" => Tok::Do,
        "end" => Tok::End,
        "else" => Tok::Else,
        "when" => Tok::When,
        "in" => Tok::In,
        "not" => Tok::Not,
        "and" => Tok::And,
        "or" => Tok::Or,
        "after" => Tok::After,
        "rescue" => Tok::Rescue,
        "catch" => Tok::Catch,
        "l_paren" => Tok::LParen,
        "r_paren" => Tok::RParen,
        "l_brack" => Tok::LBrack,
        "r_brack" => Tok::RBrack,
        "l_brace" => Tok::LBrace,
        "r_brace" => Tok::RBrace,
        "l_bitstr" => Tok::LBitstr,
        "r_bitstr" => Tok::RBitstr,
        "percent_l_brace" => Tok::PercentLBrace,
        "comma" => Tok::Comma,
        "dot" => Tok::Dot,
        "ellipsis" => Tok::Ellipsis,
        "semi" => Tok::Semi,
        "colon" => Tok::Colon,
        "colon_colon" => Tok::ColonColon,
        "arrow" => Tok::Arrow,
        "fat_arrow" => Tok::FatArrow,
        "l_arrow" => Tok::LArrow,
        "pipe" => Tok::Pipe,
        "bar" => Tok::Bar,
        "caret" => Tok::Caret,
        "underscore" => Tok::Underscore,
        "eq" => Tok::Eq,
        "eq_eq" => Tok::EqEq,
        "eq_eq_eq" => Tok::EqEqEq,
        "not_eq_eq" => Tok::NotEqEq,
        "and_and" => Tok::AndAnd,
        "or_or" => Tok::OrOr,
        "and_and_and" => Tok::AndAndAnd,
        "or_or_or" => Tok::OrOrOr,
        "lt_lt_lt" => Tok::LtLtLt,
        "gt_gt_gt" => Tok::GtGtGt,
        "bang" => Tok::Bang,
        "not_eq" => Tok::NotEq,
        "lt" => Tok::Lt,
        "lt_eq" => Tok::LtEq,
        "gt" => Tok::Gt,
        "gt_eq" => Tok::GtEq,
        "plus" => Tok::Plus,
        "minus" => Tok::Minus,
        "star" => Tok::Star,
        "slash" => Tok::Slash,
        "percent" => Tok::Percent,
        "at" => Tok::At,
        "amp" => Tok::Amp,
        "plus_plus" => Tok::PlusPlus,
        "minus_minus" => Tok::MinusMinus,
        "concat" => Tok::Concat,
        "dot_dot" => Tok::DotDot,
        "slash_slash" => Tok::SlashSlash,
        "newline" => Tok::Newline,
        "eof" => Tok::Eof,
        other => return Err(QuotedSourceError::new(format!("unknown encoded token kind `{other}`"))),
    })
}

fn decode_u32(cursor: &QuotedSourceCursor, label: &str) -> Result<u32, QuotedSourceError> {
    u32::try_from(cursor.int_value()?).map_err(|_| QuotedSourceError::new(format!("{label} must fit in u32")))
}

fn decode_bool(cursor: &QuotedSourceCursor, label: &str) -> Result<bool, QuotedSourceError> {
    match cursor.atom_name()?.as_str() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(QuotedSourceError::new(format!(
            "{label} expected true/false, got `{other}`"
        ))),
    }
}

fn decode_bytes(cursor: &QuotedSourceCursor) -> Result<Vec<u8>, QuotedSourceError> {
    cursor
        .list_items()?
        .into_iter()
        .map(|item| {
            let value = item.int_value()?;
            u8::try_from(value)
                .map_err(|_| QuotedSourceError::new(format!("encoded binary byte must fit in u8, got {value}")))
        })
        .collect()
}
