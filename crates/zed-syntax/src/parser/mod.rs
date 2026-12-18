//! `O(n)` recursive-descent and Pratt parser with linear error recovery.
//!
//! Pure value-to-value pipeline: `(FileId, &str, &mut Interner) -> ParseOutput`.
//! Precomputes a flat `O(n)` bracket-matching index so paren/brace lookahead
//! runs in `O(1)` without backtracking node leaks or quadratic rescans.

mod decl;
mod decl_spec;
mod display;
mod display_lookahead;
mod dot_bind;
mod dot_destruct;
mod else_expr;
mod expr;
mod expr_postfix;
mod expr_primary;
#[path = "gen.rs"]
mod gen_parse;
mod grammar_block;
mod if_expr;
mod param_arg;
mod pat;
mod recover;
mod remap;
mod stmt;
mod ty;
mod ty_ext;
mod ty_range;

use zed_intern::{Interner, SymId};
use zed_span::{FileId, Span};

use crate::ast::{AstArena, DeclId, ExprId, PatId, SyntaxMode, TypeId};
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

/// Parses a complete Zed compilation unit with full linear error recovery
/// under default [`SyntaxMode::DotAssign`].
#[must_use]
pub fn parse_module(file: FileId, source: &str, interner: &mut Interner) -> ParseOutput {
    parse_module_with_mode(file, source, interner, SyntaxMode::DotAssign)
}

/// Parses a complete Zed compilation unit under an explicit [`SyntaxMode`].
#[must_use]
pub fn parse_module_with_mode(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    mode: SyntaxMode,
) -> ParseOutput {
    parse_module_with_prelude(file, source, interner, mode, None)
}

/// Parses a user unit with an optional compiler-linked `DotAssign` prelude suffix.
/// Both portions share one token stream, source coordinate system, and AST arena.
#[must_use]
pub fn parse_module_with_prelude(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    mode: SyntaxMode,
    prelude_start: Option<u32>,
) -> ParseOutput {
    let lexed = lex_recovering(file, source, interner);
    parse_module_from_lexed(
        source,
        &lexed.tokens,
        lexed.errors,
        interner,
        mode,
        prelude_start,
    )
}

/// Parses a Zed module from an already-lexed token stream without re-lexing.
#[must_use]
pub(crate) fn parse_module_from_lexed(
    source: &str,
    tokens: &[Token],
    errors: Vec<SyntaxError>,
    interner: &mut Interner,
    mode: SyntaxMode,
    prelude_start: Option<u32>,
) -> ParseOutput {
    let mut parser = Parser::new_with_mode(source, tokens, interner, errors, mode);
    parser.arena.set_linked_prelude_start(prelude_start);
    let mut top_decls = Vec::with_capacity((tokens.len() / 16).max(4));
    while !parser.at_eof() {
        if prelude_start.is_some_and(|off| parser.current().span.start.0 >= off) {
            parser.mode = SyntaxMode::DotAssign;
        }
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

/// Parses a single Zed expression under default [`SyntaxMode::DotAssign`].
#[must_use]
pub fn parse_expr(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> (AstArena, ExprId, Vec<SyntaxError>) {
    parse_expr_with_mode(file, source, interner, SyntaxMode::DotAssign)
}

/// Parses a single Zed expression under an explicit [`SyntaxMode`].
#[must_use]
pub fn parse_expr_with_mode(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    mode: SyntaxMode,
) -> (AstArena, ExprId, Vec<SyntaxError>) {
    let lexed = lex_recovering(file, source, interner);
    let mut parser = Parser::new_with_mode(source, &lexed.tokens, interner, lexed.errors, mode);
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
///
/// A braced `if`, `loop`, or `for` level is charged one unit and uses about 6.2 KiB of native
/// stack in an unoptimized build, so 288 levels stay below a 2 MiB thread stack.
pub(crate) const MAX_PARSE_DEPTH: u32 = 288;
/// Maximum recursive pattern nesting depth (lightweight frames safely support deep or-patterns).
pub(crate) const MAX_PAT_DEPTH: u32 = 1024;

/// Pre-decoded nested interpolation segments passed explicitly to hole subparsers.
pub(crate) type InterpPlan = Vec<(usize, usize, Option<Vec<crate::lexer::RawStringSegment>>)>;

/// Internal recursive-descent and Pratt parser cursor.
pub(crate) struct Parser<'a> {
    pub(crate) source: &'a str,
    pub(crate) tokens: &'a [Token],
    pub(crate) matching_close: Vec<u32>,
    pub(crate) pos: usize,
    pub(crate) interner: &'a mut Interner,
    pub(crate) arena: AstArena,
    pub(crate) errors: Vec<SyntaxError>,
    pub(crate) interp_plan: InterpPlan,
    pub(crate) interp_cursor: usize,
    pub(crate) mode: SyntaxMode,
    pub(crate) in_block_depth: u32,
    pub(crate) in_match_arm: bool,
    pub(crate) loop_frames: Vec<dot_bind::LoopFrame>,
    pub(crate) last_error_pos: Option<usize>,
    depth: u32,
}

impl<'a> Parser<'a> {
    fn new(
        source: &'a str,
        tokens: &'a [Token],
        interner: &'a mut Interner,
        errors: Vec<SyntaxError>,
    ) -> Self {
        Self::new_with_mode(source, tokens, interner, errors, SyntaxMode::DotAssign)
    }

    fn new_with_mode(
        source: &'a str,
        tokens: &'a [Token],
        interner: &'a mut Interner,
        errors: Vec<SyntaxError>,
        mode: SyntaxMode,
    ) -> Self {
        let mut p = Self::new_at_depth(source, tokens, interner, errors, 0);
        p.mode = mode;
        p.arena.set_syntax_mode(mode);
        p
    }

    pub(crate) fn new_at_depth(
        source: &'a str,
        tokens: &'a [Token],
        interner: &'a mut Interner,
        errors: Vec<SyntaxError>,
        depth: u32,
    ) -> Self {
        Self::new_with_arena(source, tokens, interner, AstArena::new(), errors, depth)
    }

    pub(crate) fn new_with_arena(
        source: &'a str,
        tokens: &'a [Token],
        interner: &'a mut Interner,
        arena: AstArena,
        errors: Vec<SyntaxError>,
        depth: u32,
    ) -> Self {
        let matching_close = precompute_matching_close(tokens);
        let mode = arena.syntax_mode();
        Self {
            source,
            tokens,
            matching_close,
            pos: 0,
            interner,
            arena,
            errors,
            interp_plan: Vec::new(),
            interp_cursor: 0,
            mode,
            in_block_depth: 0,
            in_match_arm: false,
            loop_frames: Vec::new(),
            last_error_pos: None,
            depth,
        }
    }

    /// Consumes pre-decoded segments for a nested string token `(start, end)` in
    /// `O(1)` amortized time using the strictly monotonic cursor.
    pub(crate) fn take_planned_segments(
        &mut self,
        start: usize,
        end: usize,
    ) -> Option<Vec<crate::lexer::RawStringSegment>> {
        while self
            .interp_plan
            .get(self.interp_cursor)
            .is_some_and(|e| e.0 < start)
        {
            self.interp_cursor += 1;
        }
        let entry = self.interp_plan.get_mut(self.interp_cursor)?;
        if entry.0 == start && entry.1 == end {
            self.interp_cursor += 1;
            entry.2.take()
        } else {
            None
        }
    }

    pub(crate) const fn depth(&self) -> u32 {
        self.depth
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

    pub(crate) fn with_delim_match_arm<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.in_match_arm;
        self.in_match_arm = false;
        let out = f(self);
        self.in_match_arm = prev;
        out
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
}

/// Precomputes matching closer indices for `(`, `[`, and `{` in a single `O(n)` pass.
fn precompute_matching_close(tokens: &[Token]) -> Vec<u32> {
    let mut close = vec![u32::MAX; tokens.len()];
    let mut stack: Vec<(usize, TokenKind)> = Vec::with_capacity(32);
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
