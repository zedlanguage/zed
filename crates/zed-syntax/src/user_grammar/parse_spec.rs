//! Strictly iterative parser for Zed embedded grammar declarations:
//! - `struct Name grammar { GAlt }`
//! - `type Name = Utf8String matching grammar { GAlt };`
//! - `type Name = Alt1 | Alt2 | ...;`

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};

use crate::lexer::lex;
use crate::token::{Keyword, Token, TokenKind};

use super::error::GrammarParseError;
use super::ir::{
    GExpr, GExprId, GrammarFacet, RepeatKind, RuleKind, UserGrammarRule, UserGrammarSpec,
};

/// Parses one or more embedded user grammar declarations from Zed source text.
pub fn parse_user_grammar_spec(source: &str) -> Result<UserGrammarSpec, GrammarParseError> {
    let mut interner = Interner::new();
    let tokens = lex(FileId(0), source, &mut interner)?;
    let mut parser = SpecParser {
        source,
        tokens,
        pos: 0,
        interner,
        rules: Vec::new(),
        exprs: Vec::new(),
        children: Vec::new(),
        facets: Vec::new(),
    };
    parser.parse_all()?;
    if parser.rules.is_empty() {
        return Err(GrammarParseError::EmptySpec);
    }
    Ok(UserGrammarSpec {
        interner: parser.interner,
        rules: parser.rules,
        exprs: parser.exprs,
        children: parser.children,
        facets: parser.facets,
    })
}

struct GroupFrame {
    alts: Vec<GExprId>,
    seq: Vec<GExprId>,
    pending_capture: Option<SymId>,
    pending_sep_item: Option<PendingSepItem>,
}

struct PendingSepItem {
    capture: Option<SymId>,
    primary: GExprId,
    repeat: RepeatKind,
}

pub(super) struct SpecParser<'a> {
    pub(super) source: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    pub(super) interner: Interner,
    rules: Vec<UserGrammarRule>,
    pub(super) exprs: Vec<GExpr>,
    pub(super) children: Vec<GExprId>,
    pub(super) facets: Vec<GrammarFacet>,
}

impl SpecParser<'_> {
    pub(super) fn cur(&self) -> Token {
        self.tokens.get(self.pos).copied().unwrap_or(Token {
            kind: TokenKind::Eof,
            span: Span::synthetic(),
        })
    }

    pub(super) fn peek(&self) -> TokenKind {
        self.cur().kind
    }

    pub(super) fn peek_at(&self, delta: usize) -> TokenKind {
        self.tokens
            .get(self.pos.saturating_add(delta))
            .map_or(TokenKind::Eof, |t| t.kind)
    }

    pub(super) fn bump(&mut self) -> Token {
        let tok = self.cur();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(super) fn unexpected(&self, expected: &'static str) -> GrammarParseError {
        let tok = self.cur();
        GrammarParseError::UnexpectedToken {
            offset: tok.span.start.0,
            expected,
            found: self.describe_token(tok),
        }
    }

    fn describe_token(&self, tok: Token) -> String {
        match tok.kind {
            TokenKind::Ident(s) => {
                format!("identifier `{}`", self.interner.resolve(s).unwrap_or(""))
            }
            TokenKind::Atom(s) => format!("atom `#{}`", self.interner.resolve(s).unwrap_or("")),
            other => other.describe().to_owned(),
        }
    }

    pub(super) fn expect_kind(
        &mut self,
        kind: TokenKind,
        expected: &'static str,
    ) -> Result<Token, GrammarParseError> {
        if self.peek() == kind {
            Ok(self.bump())
        } else {
            Err(self.unexpected(expected))
        }
    }

    pub(super) fn expect_ident(
        &mut self,
        expected: &'static str,
    ) -> Result<(SymId, Span), GrammarParseError> {
        let tok = self.cur();
        if let TokenKind::Ident(sym) = tok.kind {
            self.bump();
            Ok((sym, tok.span))
        } else {
            Err(self.unexpected(expected))
        }
    }

    fn is_ident_word(&self, sym: SymId, word: &str) -> bool {
        self.interner.resolve(sym) == Some(word)
    }

    pub(super) fn push_expr(&mut self, expr: GExpr) -> GExprId {
        let id = GExprId(u32::try_from(self.exprs.len()).unwrap_or(u32::MAX));
        self.exprs.push(expr);
        id
    }

    fn parse_all(&mut self) -> Result<(), GrammarParseError> {
        while self.peek() != TokenKind::Eof {
            match self.peek() {
                TokenKind::Kw(Keyword::Struct) => self.parse_struct_grammar()?,
                TokenKind::Kw(Keyword::Type) => self.parse_type_grammar()?,
                _ => return Err(self.unexpected("`struct` or `type` grammar declaration")),
            }
        }
        Ok(())
    }

    fn parse_struct_grammar(&mut self) -> Result<(), GrammarParseError> {
        let start = self.bump().span;
        let (name, _) = self.expect_ident("struct grammar name")?;
        self.expect_kind(TokenKind::Kw(Keyword::Grammar), "`grammar`")?;
        self.expect_kind(TokenKind::LBrace, "`{`")?;
        let body = self.parse_galt_iterative(TokenKind::RBrace)?;
        let close = self.expect_kind(TokenKind::RBrace, "`}`")?;
        let kind = if self.expr_contains_binary_marker(body) {
            RuleKind::BinaryStruct
        } else {
            RuleKind::StructPhrase
        };
        self.rules.push(UserGrammarRule {
            name,
            kind,
            body,
            span: start.merge(close.span),
        });
        Ok(())
    }

    fn parse_type_grammar(&mut self) -> Result<(), GrammarParseError> {
        let start = self.bump().span;
        let (name, _) = self.expect_ident("type grammar name")?;
        self.expect_kind(TokenKind::Eq, "`=`")?;
        if let TokenKind::Ident(first_sym) = self.peek()
            && self.is_ident_word(first_sym, "Utf8String")
            && self.peek_at(1) == TokenKind::Kw(Keyword::Matching)
        {
            self.bump();
            self.bump();
            self.expect_kind(TokenKind::Kw(Keyword::Grammar), "`grammar`")?;
            self.expect_kind(TokenKind::LBrace, "`{`")?;
            let body = self.parse_galt_iterative(TokenKind::RBrace)?;
            self.expect_kind(TokenKind::RBrace, "`}`")?;
            let semi = self.expect_kind(TokenKind::Semi, "`;`")?;
            self.rules.push(UserGrammarRule {
                name,
                kind: RuleKind::Token,
                body,
                span: start.merge(semi.span),
            });
            return Ok(());
        }
        let mut alts = Vec::new();
        loop {
            let (alt_sym, _) = self.expect_ident("union member rule name")?;
            alts.push(self.push_expr(GExpr::RuleRef(alt_sym)));
            if self.peek() == TokenKind::Pipe {
                self.bump();
            } else {
                break;
            }
        }
        let semi = self.expect_kind(TokenKind::Semi, "`;`")?;
        let body = if alts.len() == 1 {
            alts[0]
        } else {
            let c_start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
            let c_len = u32::try_from(alts.len()).unwrap_or(u32::MAX);
            self.children.extend(alts);
            self.push_expr(GExpr::Choice {
                start: c_start,
                len: c_len,
            })
        };
        self.rules.push(UserGrammarRule {
            name,
            kind: RuleKind::Union,
            body,
            span: start.merge(semi.span),
        });
        Ok(())
    }

    fn parse_galt_iterative(
        &mut self,
        stop_delim: TokenKind,
    ) -> Result<GExprId, GrammarParseError> {
        let mut frames = vec![GroupFrame {
            alts: Vec::new(),
            seq: Vec::new(),
            pending_capture: None,
            pending_sep_item: None,
        }];
        loop {
            let is_top = frames.len() == 1;
            let cur_stop = if is_top {
                stop_delim
            } else {
                TokenKind::RParen
            };
            let cur_tok = self.peek();
            if cur_tok == cur_stop {
                let completed = self.finish_group_frame(&mut frames)?;
                if is_top {
                    return Ok(completed);
                }
                self.bump();
                self.attach_primary_to_top(&mut frames, completed)?;
                continue;
            }
            if cur_tok == TokenKind::Pipe {
                self.bump();
                self.finish_seq_into_alts(&mut frames)?;
                continue;
            }
            if cur_tok == TokenKind::Eof {
                return Err(self.unexpected("grammar item or closing delimiter"));
            }
            let capture = if let TokenKind::Ident(field_sym) = cur_tok
                && self.peek_at(1) == TokenKind::Colon
            {
                self.bump();
                self.bump();
                Some(field_sym)
            } else {
                None
            };
            if self.peek() == TokenKind::LParen {
                self.bump();
                if let Some(top) = frames.last_mut() {
                    top.pending_capture = capture;
                }
                frames.push(GroupFrame {
                    alts: Vec::new(),
                    seq: Vec::new(),
                    pending_capture: None,
                    pending_sep_item: None,
                });
                continue;
            }
            let primary = self.parse_atomic_primary()?;
            self.finish_item_after_primary(&mut frames, capture, primary)?;
        }
    }

    fn attach_primary_to_top(
        &mut self,
        frames: &mut Vec<GroupFrame>,
        primary: GExprId,
    ) -> Result<(), GrammarParseError> {
        let pending_sep = frames.last_mut().and_then(|f| f.pending_sep_item.take());
        if let Some(psi) = pending_sep {
            let (f_start, f_len) = self.parse_item_facets()?;
            let item = self.push_expr(GExpr::Item {
                capture: psi.capture,
                primary: psi.primary,
                repeat: psi.repeat,
                sep: Some(primary),
                facets_start: f_start,
                facets_len: f_len,
            });
            if let Some(top) = frames.last_mut() {
                top.seq.push(item);
            }
            return Ok(());
        }
        let capture = frames.last_mut().and_then(|f| f.pending_capture.take());
        self.finish_item_after_primary(frames, capture, primary)
    }

    fn finish_item_after_primary(
        &mut self,
        frames: &mut Vec<GroupFrame>,
        capture: Option<SymId>,
        primary: GExprId,
    ) -> Result<(), GrammarParseError> {
        let repeat = match self.peek() {
            TokenKind::Star => {
                self.bump();
                RepeatKind::ZeroOrMore
            }
            TokenKind::Plus => {
                self.bump();
                RepeatKind::OneOrMore
            }
            TokenKind::Question => {
                self.bump();
                RepeatKind::Optional
            }
            _ => RepeatKind::One,
        };
        let sep = if let TokenKind::Ident(sym) = self.peek()
            && self.is_ident_word(sym, "sep")
        {
            self.bump();
            if self.peek() == TokenKind::LParen {
                self.bump();
                if let Some(top) = frames.last_mut() {
                    top.pending_sep_item = Some(PendingSepItem {
                        capture,
                        primary,
                        repeat,
                    });
                }
                frames.push(GroupFrame {
                    alts: Vec::new(),
                    seq: Vec::new(),
                    pending_capture: None,
                    pending_sep_item: None,
                });
                return Ok(());
            }
            Some(self.parse_atomic_primary()?)
        } else {
            None
        };
        let (f_start, f_len) = self.parse_item_facets()?;
        let item = self.push_expr(GExpr::Item {
            capture,
            primary,
            repeat,
            sep,
            facets_start: f_start,
            facets_len: f_len,
        });
        if let Some(top) = frames.last_mut() {
            top.seq.push(item);
        }
        Ok(())
    }

    fn finish_seq_into_alts(&mut self, frames: &mut [GroupFrame]) -> Result<(), GrammarParseError> {
        let Some(top) = frames.last_mut() else {
            return Err(self.unexpected("grammar sequence"));
        };
        if top.seq.is_empty() {
            return Err(self.unexpected("grammar item before `|`"));
        }
        let seq_items = std::mem::take(&mut top.seq);
        let seq_id = self.make_seq(seq_items);
        top.alts.push(seq_id);
        Ok(())
    }

    fn finish_group_frame(
        &mut self,
        frames: &mut Vec<GroupFrame>,
    ) -> Result<GExprId, GrammarParseError> {
        let Some(mut frame) = frames.pop() else {
            return Err(self.unexpected("grammar group"));
        };
        if frame.seq.is_empty() {
            return Err(self.unexpected("non-empty grammar alternative"));
        }
        let last_seq = self.make_seq(frame.seq);
        frame.alts.push(last_seq);
        if frame.alts.len() == 1 {
            Ok(frame.alts[0])
        } else {
            let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(frame.alts.len()).unwrap_or(u32::MAX);
            self.children.extend(frame.alts);
            Ok(self.push_expr(GExpr::Choice { start, len }))
        }
    }

    fn make_seq(&mut self, items: Vec<GExprId>) -> GExprId {
        if items.len() == 1 {
            items[0]
        } else {
            let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(items.len()).unwrap_or(u32::MAX);
            self.children.extend(items);
            self.push_expr(GExpr::Seq { start, len })
        }
    }
}
