//! `O(n)` recursive-descent and Pratt parser with linear error recovery.
//!
//! Pure value-to-value pipeline: `(FileId, &str, &mut Interner) -> ParseOutput`.
//! Precomputes a flat `O(n)` bracket-matching index so paren/brace lookahead
//! runs in `O(1)` without backtracking node leaks or quadratic rescans.

mod decl;
mod expr;
mod expr_postfix;
mod expr_primary;
mod pat;
mod stmt;
mod ty;

use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};

use crate::ast::{AstArena, DeclId, ExprId, PatId, TypeId};
use crate::lexer::lex_recovering;
use crate::token::{Keyword, SyntaxError, Token, TokenKind};

/// Output of parsing a Zed module: flat arena, top-level declarations, and all errors.
#[derive(Clone, Debug)]
pub struct ParseOutput {
    /// Arena owning all parsed AST nodes.
    pub arena: AstArena,
    /// Top-level declaration handles in source order.
    pub top_decls: Vec<DeclId>,
    /// All lexical and syntactic errors encountered.
    pub errors: Vec<SyntaxError>,
}

/// Parses a complete Zed compilation unit with full linear error recovery.
#[must_use]
pub fn parse_module(file: FileId, source: &str, interner: &mut Interner) -> ParseOutput {
    let lexed = lex_recovering(file, source, interner);
    let mut parser = Parser::new(source, &lexed.tokens, interner, lexed.errors);
    let mut top_decls = Vec::new();
    while !parser.at_eof() {
        let before = parser.pos;
        let decl_id = parser.parse_decl();
        top_decls.push(decl_id);
        if parser.pos == before && !parser.at_eof() {
            parser.bump();
        }
    }
    ParseOutput {
        arena: parser.arena,
        top_decls,
        errors: parser.errors,
    }
}

/// Parses a single Zed expression.
#[must_use]
pub fn parse_expr(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (AstArena, ExprId, Vec<SyntaxError>) {
    let lexed = lex_recovering(file, source, interner);
    let mut parser = Parser::new(source, &lexed.tokens, interner, lexed.errors);
    let expr_id = parser.parse_expr();
    if !parser.at_eof() {
        let tok = parser.current();
        parser.error_unexpected("end of expression", tok);
    }
    (parser.arena, expr_id, parser.errors)
}

/// Parses a single Zed type expression.
#[must_use]
pub fn parse_type(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (AstArena, TypeId, Vec<SyntaxError>) {
    let lexed = lex_recovering(file, source, interner);
    let mut parser = Parser::new(source, &lexed.tokens, interner, lexed.errors);
    let ty_id = parser.parse_type();
    if !parser.at_eof() {
        let tok = parser.current();
        parser.error_unexpected("end of type", tok);
    }
    (parser.arena, ty_id, parser.errors)
}

/// Parses a single Zed pattern.
#[must_use]
pub fn parse_pat(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (AstArena, PatId, Vec<SyntaxError>) {
    let lexed = lex_recovering(file, source, interner);
    let mut parser = Parser::new(source, &lexed.tokens, interner, lexed.errors);
    let pat_id = parser.parse_pat();
    if !parser.at_eof() {
        let tok = parser.current();
        parser.error_unexpected("end of pattern", tok);
    }
    (parser.arena, pat_id, parser.errors)
}

/// Maximum recursive syntax nesting depth for expressions, types, and declarations.
pub(crate) const MAX_PARSE_DEPTH: u32 = 384;
/// Maximum recursive pattern nesting depth (lightweight frames safely support deep or-patterns).
pub(crate) const MAX_PAT_DEPTH: u32 = 1024;

/// Internal recursive-descent and Pratt parser cursor.
pub(crate) struct Parser<'a> {
    pub(crate) source: &'a str,
    pub(crate) tokens: &'a [Token],
    pub(crate) matching_close: Vec<u32>,
    pub(crate) pos: usize,
    pub(crate) interner: &'a mut Interner,
    pub(crate) arena: AstArena,
    pub(crate) errors: Vec<SyntaxError>,
    last_error_pos: Option<usize>,
    depth: u32,
}

impl<'a> Parser<'a> {
    fn new(
        source: &'a str,
        tokens: &'a [Token],
        interner: &'a mut Interner,
        errors: Vec<SyntaxError>,
    ) -> Self {
        let matching_close = precompute_matching_close(tokens);
        Self {
            source,
            tokens,
            matching_close,
            pos: 0,
            interner,
            arena: AstArena::new(),
            errors,
            last_error_pos: None,
            depth: 0,
        }
    }

    /// Increments the nesting depth counter, emitting [`SyntaxError::NestingTooDeep`]
    /// and returning `false` if [`MAX_PARSE_DEPTH`] would be exceeded.
    pub(crate) fn enter_depth(&mut self) -> bool {
        self.enter_depth_limit(MAX_PARSE_DEPTH)
    }

    /// Increments the nesting depth counter against an explicit `limit`.
    pub(crate) fn enter_depth_limit(&mut self, limit: u32) -> bool {
        if self.depth >= limit {
            let span = self.current().span;
            self.push_error(SyntaxError::NestingTooDeep { limit, span });
            return false;
        }
        self.depth += 1;
        true
    }

    /// Decrements the nesting depth counter on exit from a guarded rule.
    pub(crate) fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Returns the index of the matching `)`, `]`, or `}` for `open` in `O(1)`.
    pub(crate) fn find_matching_paren(&self, open: usize) -> Option<usize> {
        let idx = *self.matching_close.get(open)?;
        (idx != u32::MAX).then_some(idx as usize)
    }

    pub(crate) fn current(&self) -> Token {
        self.tokens.get(self.pos).copied().unwrap_or(Token {
            kind: TokenKind::Eof,
            span: Span::synthetic(),
        })
    }

    pub(crate) fn peek(&self) -> TokenKind {
        self.current().kind
    }

    pub(crate) fn peek_at(&self, offset: usize) -> TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map_or(TokenKind::Eof, |t| t.kind)
    }

    pub(crate) fn at(&self, kind: TokenKind) -> bool {
        self.peek() == kind
    }

    pub(crate) fn at_kw(&self, kw: Keyword) -> bool {
        self.peek() == TokenKind::Kw(kw)
    }

    pub(crate) fn at_eof(&self) -> bool {
        self.peek() == TokenKind::Eof
    }

    pub(crate) fn bump(&mut self) -> Token {
        let tok = self.current();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(crate) fn eat(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }

    pub(crate) fn eat_kw(&mut self, kw: Keyword) -> Option<Token> {
        self.eat(TokenKind::Kw(kw))
    }

    pub(crate) fn expect(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            let found = self.current();
            self.error_unexpected(kind.describe(), found);
            None
        }
    }

    pub(crate) fn expect_ident(&mut self, expected: &'static str) -> Option<(SymId, Span)> {
        match self.peek() {
            TokenKind::Ident(sym) => {
                let tok = self.bump();
                Some((sym, tok.span))
            }
            _ => {
                let found = self.current();
                self.error_unexpected(expected, found);
                None
            }
        }
    }

    pub(crate) fn slice(&self, span: Span) -> &'a str {
        self.source
            .get(span.start.as_usize()..span.end.as_usize())
            .unwrap_or("")
    }

    pub(crate) fn intern_span(&mut self, span: Span) -> SymId {
        let text = self.slice(span);
        self.interner.intern(text)
    }

    pub(crate) fn prev_span(&self) -> Span {
        self.pos
            .checked_sub(1)
            .and_then(|i| self.tokens.get(i))
            .map_or_else(|| self.current().span, |t| t.span)
    }

    pub(crate) fn push_error(&mut self, err: SyntaxError) {
        if self.last_error_pos == Some(self.pos) {
            return;
        }
        self.last_error_pos = Some(self.pos);
        self.errors.push(err);
    }

    pub(crate) fn expect_close(
        &mut self,
        open: &'static str,
        open_span: Span,
        close_kind: TokenKind,
    ) -> Option<Token> {
        if self.at(close_kind) {
            Some(self.bump())
        } else {
            let span = self.current().span;
            self.push_error(SyntaxError::UnclosedDelimiter {
                open,
                close: close_kind.describe(),
                open_span,
                span,
            });
            None
        }
    }

    pub(crate) fn error_unexpected(&mut self, expected: &'static str, found: Token) {
        let found_str = match found.kind {
            TokenKind::Eof => "end of file".to_owned(),
            _ => {
                let s = self.slice(found.span);
                if s.is_empty() {
                    found.kind.describe().to_owned()
                } else {
                    s.to_owned()
                }
            }
        };
        self.push_error(SyntaxError::UnexpectedToken {
            expected,
            found: found_str,
            span: found.span,
        });
    }

    /// Strict `O(1)`-per-skipped-token synchronization to the next declaration
    /// boundary (`;` consumed, or before `}` / annotation / declaration keyword).
    pub(crate) fn sync_to_decl(&mut self) {
        while !self.at_eof() {
            match self.peek() {
                TokenKind::Semi => {
                    self.bump();
                    return;
                }
                TokenKind::RBrace
                | TokenKind::Annot(_)
                | TokenKind::Kw(
                    Keyword::Import | Keyword::Struct | Keyword::Type | Keyword::Local,
                ) => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// Strict `O(1)`-per-skipped-token synchronization to the next statement
    /// boundary inside a block.
    pub(crate) fn sync_to_stmt(&mut self) {
        while !self.at_eof() {
            match self.peek() {
                TokenKind::Semi => {
                    self.bump();
                    return;
                }
                TokenKind::RBrace => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// Strict `O(1)`-per-skipped-token synchronization inside a comma-separated
    /// delimited list (`(...)`, `[...]`, `{...}`).
    ///
    /// Returns `true` if a `,` separator was consumed so parsing may continue on
    /// the next item, or `false` when the closing delimiter, `}`, `;` (for non-brace
    /// lists), or EOF is reached without consuming it.
    pub(crate) fn sync_to_delim_item(&mut self, close: TokenKind) -> bool {
        let mut depth = 0usize;
        while !self.at_eof() {
            let k = self.peek();
            if depth == 0 {
                if k == TokenKind::Comma {
                    self.bump();
                    return true;
                }
                if k == close || k == TokenKind::RBrace {
                    return false;
                }
                if k == TokenKind::Semi && close != TokenKind::RBrace {
                    return false;
                }
            }
            match k {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    if let Some(m) = self.find_matching_paren(self.pos) {
                        self.pos = m + 1;
                        continue;
                    }
                    depth += 1;
                }
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            self.bump();
        }
        false
    }

    /// Advances past malformed header tokens (`if`/`match`/`for`) in `O(1)` per
    /// token until the opening `{` of the body (or `;`/`}`/EOF).
    pub(crate) fn sync_to_block_start(&mut self) {
        while !self.at_eof() {
            match self.peek() {
                TokenKind::LBrace | TokenKind::RBrace | TokenKind::Semi => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// Consumes `,` to continue a delimited list, or recovers in `O(1)` per
    /// token when malformed tokens remain before `close`.
    ///
    /// Emits a single `UnexpectedToken` only when the current item reported no
    /// error yet and we are not at an enclosing boundary (`;`, `}`, EOF) that
    /// `expect_close` will diagnose as `UnclosedDelimiter`.
    pub(crate) fn finish_delim_item(
        &mut self,
        close: TokenKind,
        err_before: usize,
        expected_sep: &'static str,
    ) -> bool {
        if self.eat(TokenKind::Comma).is_some() {
            return true;
        }
        if self.at(close)
            || self.at_eof()
            || (close != TokenKind::RBrace
                && matches!(self.peek(), TokenKind::Semi | TokenKind::RBrace))
        {
            return false;
        }
        if self.errors.len() == err_before {
            let found = self.current();
            self.error_unexpected(expected_sep, found);
        }
        self.sync_to_delim_item(close)
    }

    /// Recovers past trailing malformed header tokens in `if`/`match`/`for`
    /// before the body `{`, avoiding duplicate errors at `;`/`}`/EOF.
    pub(crate) fn recover_before_block(&mut self, err_before: usize) {
        if matches!(
            self.peek(),
            TokenKind::LBrace | TokenKind::RBrace | TokenKind::Semi | TokenKind::Eof
        ) {
            return;
        }
        if self.errors.len() == err_before {
            let found = self.current();
            self.error_unexpected("`{`", found);
        }
        self.sync_to_block_start();
    }
}

/// Precomputes matching closer indices for `(`, `[`, and `{` in a single `O(n)` pass.
fn precompute_matching_close(tokens: &[Token]) -> Vec<u32> {
    let mut close = vec![u32::MAX; tokens.len()];
    let mut stack: Vec<(usize, TokenKind)> = Vec::new();
    for (idx, tok) in tokens.iter().enumerate() {
        match tok.kind {
            TokenKind::LParen => stack.push((idx, TokenKind::RParen)),
            TokenKind::LBracket => stack.push((idx, TokenKind::RBracket)),
            TokenKind::LBrace => stack.push((idx, TokenKind::RBrace)),
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                if let Some(&(open_idx, expected)) = stack.last()
                    && expected == tok.kind
                {
                    stack.pop();
                    close[open_idx] = u32::try_from(idx).unwrap_or(u32::MAX);
                }
            }
            _ => {}
        }
    }
    close
}
