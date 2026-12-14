//! Parameter-list (including nested tuple-destructuring `TupleParam`) and
//! call-argument (including `SortArg` `asc`/`desc`) parsing (`syntax.peg:74-79,190-195`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::ast::{CallArg, DeclId, ExprId, Param, Pat, PatId, SortDir};
use crate::parser::Parser;
use crate::token::{Keyword, Token, TokenKind};

impl Parser<'_> {
    /// Parses a parenthesized parameter list (`syntax.peg:74-79`), returning
    /// the flat [`Param`] list alongside `(param_idx, PatId)` entries for any
    /// tuple-destructuring parameters.
    pub(crate) fn parse_param_list(&mut self) -> (Vec<Param>, Vec<(u32, PatId)>) {
        let Some(open_tok) = self.expect(TokenKind::LParen) else {
            return (Vec::new(), Vec::new());
        };
        let open_span = open_tok.span;
        let mut params = Vec::new();
        let mut param_pats = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let erased = matches!(self.peek(), TokenKind::Annot(name) if self.interner.resolve(name) == Some("erased"));
            if erased {
                self.bump();
            }
            let p_start = self.current().span;
            if !erased && self.at(TokenKind::LParen) {
                let Some(pat) = self.parse_tuple_param() else {
                    if !self.sync_to_delim_item(TokenKind::RParen) {
                        break;
                    }
                    continue;
                };
                let ty = if self.eat(TokenKind::Colon).is_some() {
                    Some(self.parse_type())
                } else {
                    None
                };
                let span = p_start.merge(self.prev_span());
                let idx = u32::try_from(params.len()).unwrap_or(u32::MAX);
                let placeholder = self.interner.intern("_");
                params.push(Param {
                    name: placeholder,
                    ty,
                    default: None,
                    span,
                });
                param_pats.push((idx, pat));
            } else {
                let Some((name, _)) = self.expect_ident("parameter name") else {
                    if !self.sync_to_delim_item(TokenKind::RParen) {
                        break;
                    }
                    continue;
                };
                let ty = if self.eat(TokenKind::Colon).is_some() {
                    Some(self.parse_type())
                } else {
                    None
                };
                let default = if self.eat(TokenKind::Eq).is_some() {
                    Some(self.with_delim_match_arm(|this| this.parse_expr()))
                } else {
                    None
                };
                let span = p_start.merge(self.prev_span());
                if erased {
                    self.arena.mark_erased_param(span);
                }
                params.push(Param {
                    name,
                    ty,
                    default,
                    span,
                });
            }
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        (params, param_pats)
    }

    /// Parses a tuple-destructuring parameter `(Target, Target, ...)` with
    /// arbitrary tuple nesting (`syntax.peg:77`, depth-guarded by `enter_depth`).
    fn parse_tuple_param(&mut self) -> Option<PatId> {
        let open_span = self.current().span;
        if !self.enter_depth() {
            return None;
        }
        let err_start = self.errors.len();
        self.bump(); // `(`
        let mut elems = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            if let Some(elem) = self.parse_tuple_param_elem() {
                elems.push(elem);
            } else if !self.sync_to_delim_item(TokenKind::RParen) {
                break;
            } else {
                continue;
            }
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        self.leave_depth();
        if elems.len() < 2 {
            if self.errors.len() == err_start {
                let span = open_span.merge(self.prev_span());
                self.error_unexpected(
                    "at least two tuple parameter elements",
                    Token {
                        kind: TokenKind::RParen,
                        span,
                    },
                );
            }
            return None;
        }
        let span = open_span.merge(self.prev_span());
        Some(self.arena.alloc_pat(Pat::Tuple(elems), span))
    }

    fn parse_tuple_param_elem(&mut self) -> Option<PatId> {
        let tok = self.current();
        match tok.kind {
            TokenKind::Ident(sym) => {
                self.bump();
                Some(self.arena.alloc_pat(Pat::Name(sym), tok.span))
            }
            TokenKind::Underscore => {
                self.bump();
                Some(self.arena.alloc_pat(Pat::Wild, tok.span))
            }
            TokenKind::LParen => self.parse_tuple_param(),
            _ => {
                self.error_unexpected("parameter name, `_`, or tuple pattern", tok);
                None
            }
        }
    }

    /// Parses a parenthesized call-argument list (`syntax.peg:190-195`),
    /// returning arguments alongside `(arg_idx, SortDir)` entries for any
    /// `asc` / `desc` `SortArg` modifiers.
    pub(crate) fn parse_call_args(&mut self) -> (Vec<CallArg>, Vec<(u32, SortDir)>) {
        let open_span = self.bump().span; // `(`
        let (args, sort_dirs) = self.with_delim_match_arm(|this| {
            let mut args = Vec::new();
            let mut sort_dirs = Vec::new();
            while !this.at(TokenKind::RParen) && !this.at_eof() {
                let err_before = this.errors.len();
                let arg_start = this.current().span;
                if this.peek() == TokenKind::DotDotDot {
                    let tok = this.bump();
                    if !args.is_empty() && this.at(TokenKind::RParen) {
                        args.push(CallArg {
                            label: None,
                            value: None,
                            span: tok.span,
                        });
                        break;
                    }
                    this.error_unexpected("argument", tok);
                    if !this.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                        break;
                    }
                    continue;
                }
                let (label, value, dir) = if let Some(sym) = this.take_call_arg_label() {
                    this.bump(); // `:`
                    let val = if matches!(this.peek(), TokenKind::Comma | TokenKind::RParen) {
                        None
                    } else {
                        Some(this.parse_expr())
                    };
                    (Some(sym), val, None)
                } else if let Some(dir) = match this.peek() {
                    TokenKind::Kw(Keyword::Asc) => Some(SortDir::Asc),
                    TokenKind::Kw(Keyword::Desc) => Some(SortDir::Desc),
                    _ => None,
                } {
                    this.bump(); // `asc` | `desc`
                    let val = if matches!(this.peek(), TokenKind::Comma | TokenKind::RParen) {
                        None
                    } else {
                        Some(this.parse_expr())
                    };
                    (None, val, Some(dir))
                } else {
                    (None, Some(this.parse_expr()), None)
                };
                let span = arg_start.merge(this.prev_span());
                if let Some(d) = dir {
                    let idx = u32::try_from(args.len()).unwrap_or(u32::MAX);
                    sort_dirs.push((idx, d));
                }
                args.push(CallArg { label, value, span });
                if !this.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                    break;
                }
            }
            (args, sort_dirs)
        });
        self.expect_close("(", open_span, TokenKind::RParen);
        (args, sort_dirs)
    }

    fn take_call_arg_label(&mut self) -> Option<SymId> {
        if self.peek_at(1) != TokenKind::Colon {
            return None;
        }
        match self.peek() {
            TokenKind::Ident(sym) => {
                self.bump();
                Some(sym)
            }
            TokenKind::Kw(Keyword::Else) => {
                self.bump();
                Some(self.interner.intern(Keyword::Else.as_str()))
            }
            _ => None,
        }
    }

    pub(crate) fn attach_call_sort_dirs(&mut self, expr: ExprId, dirs: &[(u32, SortDir)]) {
        for &(idx, dir) in dirs {
            self.arena.set_call_arg_sort_dir(expr, idx, dir);
        }
    }

    pub(crate) fn attach_expr_param_pats(&mut self, expr: ExprId, pats: &[(u32, PatId)]) {
        for &(idx, pat) in pats {
            self.arena.set_expr_param_pat(expr, idx, pat);
        }
    }

    pub(crate) fn attach_decl_param_pats(&mut self, decl: DeclId, pats: &[(u32, PatId)]) {
        for &(idx, pat) in pats {
            self.arena.set_decl_param_pat(decl, idx, pat);
        }
    }

    pub(crate) fn attach_annot_sort_dirs(
        &mut self,
        decl: DeclId,
        annot_idx: u32,
        dirs: &[(u32, SortDir)],
    ) {
        for &(arg_idx, dir) in dirs {
            self.arena
                .set_annot_arg_sort_dir(decl, annot_idx, arg_idx, dir);
        }
    }

    pub(crate) fn attach_annot_expr_sort_dirs(
        &mut self,
        expr: ExprId,
        annot_idx: u32,
        dirs: &[(u32, SortDir)],
    ) {
        for &(arg_idx, dir) in dirs {
            self.arena
                .set_annot_expr_arg_sort_dir(expr, annot_idx, arg_idx, dir);
        }
    }
}
