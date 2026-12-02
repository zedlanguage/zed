//! Linear `O(1)`-per-skipped-token error recovery helpers for [`Parser`].

use crate::parser::Parser;
use crate::token::{Keyword, Token, TokenKind};

impl Parser<'_> {
    fn is_at_col1(&self, tok: Token) -> bool {
        let start = tok.span.start.as_usize();
        start == 0 || matches!(self.source.as_bytes().get(start - 1), Some(b'\n' | b'\r'))
    }

    fn advance_balanced_delim(&mut self, k: TokenKind, depth: &mut usize) -> bool {
        match k {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                if let Some(m) = self.find_matching_paren(self.pos) {
                    self.pos = m + 1;
                    return true;
                }
                *depth += 1;
            }
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                *depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        false
    }

    /// Strict `O(1)`-per-skipped-token synchronization to the next declaration
    /// boundary (`;` consumed, or before `}` / annotation / declaration keyword /
    /// column-1 top-level item token), jumping matched delimiter groups in `O(1)`.
    pub(crate) fn sync_to_decl(&mut self) {
        let mut depth = 0usize;
        while !self.at_eof() {
            let k = self.peek();
            if depth == 0 {
                if k == TokenKind::Semi {
                    self.bump();
                    return;
                }
                if matches!(
                    k,
                    TokenKind::RBrace
                        | TokenKind::Annot(_)
                        | TokenKind::Kw(
                            Keyword::Import | Keyword::Struct | Keyword::Type | Keyword::Local,
                        )
                ) {
                    return;
                }
                if self.is_at_col1(self.current())
                    && !matches!(
                        k,
                        TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace
                    )
                {
                    return;
                }
            }
            if !self.advance_balanced_delim(k, &mut depth) {
                self.bump();
            }
        }
    }

    /// Strict `O(1)`-per-skipped-token synchronization to the next statement
    /// boundary inside a block, jumping matched delimiter groups in `O(1)`.
    pub(crate) fn sync_to_stmt(&mut self) {
        let mut depth = 0usize;
        while !self.at_eof() {
            let k = self.peek();
            if depth == 0 {
                if k == TokenKind::Semi {
                    self.bump();
                    return;
                }
                if matches!(
                    k,
                    TokenKind::RBrace
                        | TokenKind::Kw(
                            Keyword::Initial | Keyword::While | Keyword::Until | Keyword::Break
                        )
                ) {
                    return;
                }
            }
            if !self.advance_balanced_delim(k, &mut depth) {
                self.bump();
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
            if !self.advance_balanced_delim(k, &mut depth) {
                self.bump();
            }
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
