//! Facet and literal sub-parsers for [`super::parse_spec::SpecParser`].

#![forbid(unsafe_code)]

use crate::lexer::decode_string_literal;
use crate::token::{Keyword, TokenKind};

use super::error::GrammarParseError;
use super::ir::{BitOrder, CharClass, Endianness, GExpr, GExprId, GrammarFacet, ScalarType};
use super::parse_spec::SpecParser;

impl SpecParser<'_> {
    pub(super) fn parse_atomic_primary(&mut self) -> Result<GExprId, GrammarParseError> {
        let tok = self.cur();
        match tok.kind {
            TokenKind::StringLit => {
                self.bump();
                let raw = self
                    .source
                    .get(tok.span.start.0 as usize..tok.span.end.0 as usize)
                    .unwrap_or("");
                let decoded =
                    decode_string_literal(raw).ok_or_else(|| GrammarParseError::InvalidString {
                        offset: tok.span.start.0,
                        message: "malformed string literal escape".to_owned(),
                    })?;
                Ok(self.push_expr(GExpr::Literal(decoded)))
            }
            TokenKind::Ident(sym) => {
                let word = self.interner.resolve(sym).unwrap_or("");
                if word == "sep" {
                    return Err(self.unexpected("grammar primary (not `sep`)"));
                }
                if word == "bytes" && self.peek_at(1) == TokenKind::LParen {
                    return self.parse_bytes_lit();
                }
                let expr = match word {
                    "alpha" => GExpr::CharClass(CharClass::Alpha),
                    "digit" => GExpr::CharClass(CharClass::Digit),
                    "alnum" => GExpr::CharClass(CharClass::Alnum),
                    "space" => GExpr::CharClass(CharClass::Space),
                    "any" => GExpr::CharClass(CharClass::Any),
                    other => match ScalarType::from_name(other) {
                        Some(sc) => GExpr::Scalar(sc),
                        None => GExpr::RuleRef(sym),
                    },
                };
                self.bump();
                Ok(self.push_expr(expr))
            }
            _ => Err(self.unexpected("string literal, identifier, or `(`")),
        }
    }

    fn parse_bytes_lit(&mut self) -> Result<GExprId, GrammarParseError> {
        self.bump(); // `bytes`
        self.expect_kind(TokenKind::LParen, "`(`")?;
        let mut bytes = Vec::new();
        while self.peek() != TokenKind::RParen {
            let val = self.parse_signed_int()?;
            let b = u8::try_from(val).map_err(|_| GrammarParseError::InvalidFacet {
                facet: "bytes".to_owned(),
                offset: self.cur().span.start.0,
                reason: "byte literal out of 0..=255 range",
            })?;
            bytes.push(b);
            if self.peek() == TokenKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_kind(TokenKind::RParen, "`)`")?;
        Ok(self.push_expr(GExpr::BytesLit(bytes)))
    }

    pub(super) fn parse_item_facets(&mut self) -> Result<(u32, u32), GrammarParseError> {
        let start = u32::try_from(self.facets.len()).unwrap_or(u32::MAX);
        let mut count = 0u32;
        while self.peek() == TokenKind::Kw(Keyword::With) {
            self.bump();
            let facet = self.parse_single_facet()?;
            self.facets.push(facet);
            count += 1;
        }
        Ok((start, count))
    }

    fn parse_single_facet(&mut self) -> Result<GrammarFacet, GrammarParseError> {
        let (fname_sym, span) = self.expect_ident("grammar facet name")?;
        let fname = self.interner.resolve(fname_sym).unwrap_or("").to_owned();
        self.expect_kind(TokenKind::LParen, "`(`")?;
        let facet = match fname.as_str() {
            "bits" => {
                let n = self.parse_signed_int()?;
                let bits = u16::try_from(n)
                    .ok()
                    .filter(|&b| (1..=64).contains(&b))
                    .ok_or_else(|| GrammarParseError::InvalidFacet {
                        facet: fname.clone(),
                        offset: span.start.0,
                        reason: "bit width must be in 1..=64",
                    })?;
                GrammarFacet::Bits(bits)
            }
            "endian" => GrammarFacet::Endian(self.parse_endian_atom(span.start.0)?),
            "bitorder" => GrammarFacet::BitOrder(self.parse_bitorder_atom(span.start.0)?),
            "length" => {
                let (field, _) = self.expect_ident("length count field name")?;
                GrammarFacet::Length(field)
            }
            "tagged" => self.parse_tagged_args(span.start.0)?,
            "at" => {
                const MAX_AT_BYTE_OFFSET: u64 = (i64::MAX as u64) / 8;
                let n = self.parse_signed_int()?;
                let off = u64::try_from(n)
                    .ok()
                    .filter(|&o| o <= MAX_AT_BYTE_OFFSET)
                    .ok_or_else(|| GrammarParseError::InvalidFacet {
                        facet: fname.clone(),
                        offset: span.start.0,
                        reason: "`at` offset must be non-negative and within bit-offset range",
                    })?;
                GrammarFacet::At(off)
            }
            "terminated" => {
                let n = self.parse_signed_int()?;
                let byte = u8::try_from(n).map_err(|_| GrammarParseError::InvalidFacet {
                    facet: fname.clone(),
                    offset: span.start.0,
                    reason: "`terminated` sentinel must be in 0..=255",
                })?;
                GrammarFacet::Terminated(byte)
            }
            "alt" => {
                let (witness, _) = self.expect_ident("alternative witness name")?;
                GrammarFacet::HintAlt(witness)
            }
            _ => {
                return Err(GrammarParseError::InvalidFacet {
                    facet: fname,
                    offset: span.start.0,
                    reason: "unknown grammar facet",
                });
            }
        };
        self.expect_kind(TokenKind::RParen, "`)`")?;
        Ok(facet)
    }

    fn parse_endian_atom(&mut self, offset: u32) -> Result<Endianness, GrammarParseError> {
        let tok = self.cur();
        let TokenKind::Atom(sym) = tok.kind else {
            return Err(self.unexpected("`#big` or `#little`"));
        };
        self.bump();
        match self.interner.resolve(sym) {
            Some("big") => Ok(Endianness::Big),
            Some("little") => Ok(Endianness::Little),
            _ => Err(GrammarParseError::InvalidFacet {
                facet: "endian".to_owned(),
                offset,
                reason: "expected `#big` or `#little`",
            }),
        }
    }

    fn parse_bitorder_atom(&mut self, offset: u32) -> Result<BitOrder, GrammarParseError> {
        let tok = self.cur();
        let TokenKind::Atom(sym) = tok.kind else {
            return Err(self.unexpected("`#msb` or `#lsb`"));
        };
        self.bump();
        match self.interner.resolve(sym) {
            Some("msb") => Ok(BitOrder::Msb),
            Some("lsb") => Ok(BitOrder::Lsb),
            _ => Err(GrammarParseError::InvalidFacet {
                facet: "bitorder".to_owned(),
                offset,
                reason: "expected `#msb` or `#lsb`",
            }),
        }
    }

    fn parse_tagged_args(&mut self, offset: u32) -> Result<GrammarFacet, GrammarParseError> {
        let (tag_field, _) = self.expect_ident("tag field name")?;
        let mut tags = Vec::new();
        while self.peek() == TokenKind::Comma {
            self.bump();
            if self.peek() == TokenKind::RParen {
                break;
            }
            tags.push(self.parse_signed_int()?);
        }
        if tags.is_empty() {
            return Err(GrammarParseError::InvalidFacet {
                facet: "tagged".to_owned(),
                offset,
                reason: "`tagged` requires at least one constant tag value",
            });
        }
        Ok(GrammarFacet::Tagged { tag_field, tags })
    }

    fn parse_signed_int(&mut self) -> Result<i64, GrammarParseError> {
        let neg = if self.peek() == TokenKind::Minus {
            self.bump();
            true
        } else {
            false
        };
        let tok = self.expect_kind(TokenKind::IntLit, "integer literal")?;
        let raw = self
            .source
            .get(tok.span.start.0 as usize..tok.span.end.0 as usize)
            .unwrap_or("");
        let clean: String = raw.chars().filter(|&c| c != '_').collect();
        let parsed = if let Some(hex) = clean
            .strip_prefix("0x")
            .or_else(|| clean.strip_prefix("0X"))
        {
            u64::from_str_radix(hex, 16)
        } else if let Some(oct) = clean
            .strip_prefix("0o")
            .or_else(|| clean.strip_prefix("0O"))
        {
            u64::from_str_radix(oct, 8)
        } else if let Some(bin) = clean
            .strip_prefix("0b")
            .or_else(|| clean.strip_prefix("0B"))
        {
            u64::from_str_radix(bin, 2)
        } else {
            clean.parse::<u64>()
        };
        let overflow_err = || GrammarParseError::InvalidFacet {
            facet: "int".to_owned(),
            offset: tok.span.start.0,
            reason: "integer literal overflows i64",
        };
        let mag = parsed.map_err(|_| overflow_err())?;
        const I64_MIN_MAG: u64 = (i64::MAX as u64) + 1;
        let max_mag = if neg { I64_MIN_MAG } else { i64::MAX as u64 };
        if mag > max_mag {
            return Err(overflow_err());
        }
        Ok(if neg {
            mag.wrapping_neg() as i64
        } else {
            mag as i64
        })
    }

    pub(super) fn expr_contains_binary_marker(&self, root: GExprId) -> bool {
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            let Some(expr) = self.exprs.get(id.0 as usize) else {
                continue;
            };
            match expr {
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    let s = *start as usize;
                    let e = s.saturating_add(*len as usize);
                    if let Some(kids) = self.children.get(s..e) {
                        stack.extend_from_slice(kids);
                    }
                }
                GExpr::Item {
                    primary,
                    sep,
                    facets_start,
                    facets_len,
                    ..
                } => {
                    let fs = *facets_start as usize;
                    let fe = fs.saturating_add(*facets_len as usize);
                    if self
                        .facets
                        .get(fs..fe)
                        .is_some_and(|sl| sl.iter().any(GrammarFacet::is_binary_facet))
                    {
                        return true;
                    }
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::BytesLit(_) => return true,
                GExpr::Scalar(sc) if sc.is_binary_only() => return true,
                GExpr::Literal(_) | GExpr::CharClass(_) | GExpr::Scalar(_) | GExpr::RuleRef(_) => {}
            }
        }
        false
    }
}
