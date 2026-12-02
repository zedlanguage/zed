//! `O(1)`-jump lookahead predicates for block-bodied declaration heads and
//! parenthesized parameter lists shared by [`super::display`].

use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    pub(super) fn kind_at(&self, idx: usize) -> Option<TokenKind> {
        self.tokens.get(idx).map(|t| t.kind)
    }

    /// Returns `true` when `start` begins a block-bodied nested function or method.
    pub(super) fn looks_like_block_bodied_decl_at(&self, start: usize) -> bool {
        if !matches!(self.kind_at(start), Some(TokenKind::Ident(_))) {
            return false;
        }
        let mut cur = start + 1;
        let is_method = self.kind_at(cur) == Some(TokenKind::Dot)
            && matches!(self.kind_at(cur + 1), Some(TokenKind::Ident(_)));
        if is_method {
            cur += 2;
        }
        if self.kind_at(cur) == Some(TokenKind::LParen) {
            let Some(close) = self.find_matching_paren(cur) else {
                return false;
            };
            if !self.looks_like_param_list_at(cur, close) {
                return false;
            }
            cur = close + 1;
        } else if !is_method {
            return false;
        }
        match self.kind_at(cur) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::Arrow) => self.looks_like_ret_type_then_block(cur + 1),
            _ => false,
        }
    }

    fn looks_like_ret_type_then_block(&self, start: usize) -> bool {
        let mut k = start;
        let mut expect_atom = true;
        while let Some(tok) = self.tokens.get(k) {
            if expect_atom {
                match tok.kind {
                    TokenKind::Bang => k += 1,
                    TokenKind::Minus => {
                        if !matches!(
                            self.tokens.get(k + 1).map(|t| t.kind),
                            Some(TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit)
                        ) {
                            return false;
                        }
                        k += 2;
                        expect_atom = false;
                    }
                    TokenKind::Ident(_)
                    | TokenKind::Underscore
                    | TokenKind::WildAtom
                    | TokenKind::Atom(_)
                    | TokenKind::Kw(Keyword::True | Keyword::False)
                    | TokenKind::IntLit
                    | TokenKind::RatLit
                    | TokenKind::FloatLit
                    | TokenKind::StringLit => {
                        k += 1;
                        expect_atom = false;
                    }
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                        let Some(close) = self.find_matching_paren(k) else {
                            return false;
                        };
                        k = close + 1;
                        expect_atom = false;
                    }
                    _ => return false,
                }
            } else {
                match tok.kind {
                    TokenKind::LBrace => {
                        return self
                            .find_matching_paren(k)
                            .and_then(|close| self.tokens.get(close + 1))
                            .is_none_or(|t| {
                                !matches!(
                                    t.kind,
                                    TokenKind::Comma
                                        | TokenKind::Dot
                                        | TokenKind::QuestionDot
                                        | TokenKind::ColonColon
                                )
                            });
                    }
                    TokenKind::Dot
                    | TokenKind::Pipe
                    | TokenKind::Amp
                    | TokenKind::Backslash
                    | TokenKind::Arrow
                    | TokenKind::PartialArrow => {
                        k += 1;
                        expect_atom = true;
                    }
                    TokenKind::LParen | TokenKind::LBracket => {
                        let Some(close) = self.find_matching_paren(k) else {
                            return false;
                        };
                        k = close + 1;
                    }
                    _ => return false,
                }
            }
        }
        false
    }

    /// Returns `true` when `tokens[open..=close]` matches a `Param` list
    /// (`()` or comma-separated `[positional] ident [: Type] [= Expr]` items).
    pub(super) fn looks_like_param_list_at(&self, open: usize, close: usize) -> bool {
        let mut i = open + 1;
        while i < close {
            if self.tokens.get(i).map(|t| t.kind) == Some(TokenKind::Kw(Keyword::Positional)) {
                i += 1;
            }
            if !matches!(
                self.tokens.get(i).map(|t| t.kind),
                Some(TokenKind::Ident(_))
            ) {
                return false;
            }
            i += 1;
            if i == close {
                return true;
            }
            match self.tokens.get(i).map(|t| t.kind) {
                Some(TokenKind::Comma) => i += 1,
                Some(TokenKind::Colon | TokenKind::Eq) => {
                    i += 1;
                    while i < close {
                        match self.tokens.get(i).map(|t| t.kind) {
                            Some(TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace) => {
                                let Some(inner_close) = self.find_matching_paren(i) else {
                                    return false;
                                };
                                i = inner_close + 1;
                            }
                            Some(TokenKind::Comma) => {
                                i += 1;
                                break;
                            }
                            _ => i += 1,
                        }
                    }
                }
                _ => return false,
            }
        }
        i == close
    }
}
