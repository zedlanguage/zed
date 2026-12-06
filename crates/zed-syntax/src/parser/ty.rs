//! Zed surface type expression parser (`Arrow`, `Diff`, `Or`, `And`, `Not`,
//! `Range` refinements, generic applications, records, tuples, arrays, literals).

use zed_intern::SymId;

use crate::ast::{ArrowParam, RangeKind, Type, TypeArg, TypeField, TypeId};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses a complete type expression (including `TypeFacet*` and `TypeBounds` `for A in U`).
    pub(crate) fn parse_type(&mut self) -> TypeId {
        let ty = self.parse_arrow_type();
        self.parse_type_facets(ty);
        if self.at_kw(Keyword::For) {
            self.parse_type_bounds(ty);
        }
        ty
    }

    /// Parses a type union (used after `is` / `is not` and inside `(n is T)`).
    pub(crate) fn parse_type_union(&mut self) -> TypeId {
        self.parse_type_or_or_diff().0
    }

    pub(crate) fn parse_arrow_type(&mut self) -> TypeId {
        let start = self.current().span;
        if !self.enter_depth() {
            return self.arena.alloc_type(Type::Error, start);
        }
        let id = self.parse_arrow_type_inner(start);
        self.leave_depth();
        id
    }

    fn parse_arrow_type_inner(&mut self, start: zed_span::Span) -> TypeId {
        if let Some(params) = self.try_parse_arrow_params()
            && let Some(partial) = self.eat_arrow_op()
        {
            let ret = self.parse_arrow_type();
            let span = start.merge(self.prev_span());
            return self.arena.alloc_type(
                Type::Arrow {
                    params,
                    partial,
                    ret,
                },
                span,
            );
        }
        let (lhs, is_compound) = self.parse_type_or_or_diff();
        if self.at(TokenKind::DotDot) {
            return self.parse_range_arrow_type(start, lhs, is_compound);
        }
        if let Some(partial) = self.eat_arrow_op() {
            if is_compound {
                let op_span = self.prev_span();
                let op_text = self.slice(op_span).to_owned();
                self.push_error(crate::token::SyntaxError::UnexpectedToken {
                    expected: "parenthesized union, intersection, or difference before `->` (write `(A | B) -> C` or `A | (B -> C)`)",
                    found: op_text,
                    span: op_span,
                });
            }
            let ret = self.parse_arrow_type();
            let span = start.merge(self.prev_span());
            let param = ArrowParam {
                positional: false,
                name: None,
                ty: lhs,
            };
            return self.arena.alloc_type(
                Type::Arrow {
                    params: vec![param],
                    partial,
                    ret,
                },
                span,
            );
        }
        lhs
    }

    fn eat_arrow_op(&mut self) -> Option<bool> {
        if self.eat(TokenKind::Arrow).is_some() {
            Some(false)
        } else if self.eat(TokenKind::PartialArrow).is_some() {
            Some(true)
        } else {
            None
        }
    }

    /// Checks whether `(...)` at the current position is followed by `->` or `->?`
    /// and holds arrow parameters (including `()`, `(x: T)`, `(A, B)`, and `(T,)`).
    fn try_parse_arrow_params(&mut self) -> Option<Vec<ArrowParam>> {
        if !self.at(TokenKind::LParen)
            || (self.peek_at(1) == TokenKind::DotDot && self.peek_at(2) == TokenKind::RParen)
        {
            return None;
        }
        let close = self.find_matching_paren(self.pos)?;
        let after = self.tokens.get(close + 1).map(|t| t.kind);
        if !matches!(after, Some(TokenKind::Arrow | TokenKind::PartialArrow)) {
            return None;
        }
        let open_span = self.bump().span; // `(`
        let mut params = Vec::new();
        let mut first_had_comma = false;
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let positional = self.eat_kw(Keyword::Positional).is_some();
            let name = if positional {
                let Some((sym, _)) = self.expect_ident("parameter name after `positional`") else {
                    if !self.sync_to_delim_item(TokenKind::RParen) {
                        break;
                    }
                    continue;
                };
                if self.expect(TokenKind::Colon).is_none() {
                    if !self.sync_to_delim_item(TokenKind::RParen) {
                        break;
                    }
                    continue;
                }
                Some(sym)
            } else if matches!(self.peek(), TokenKind::Ident(_))
                && self.peek_at(1) == TokenKind::Colon
            {
                let Some((sym, _)) = self.expect_ident("parameter name") else {
                    break;
                };
                self.bump(); // `:`
                Some(sym)
            } else {
                None
            };
            let ty = self.parse_type();
            params.push(ArrowParam {
                positional,
                name,
                ty,
            });
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
            if params.len() == 1 {
                first_had_comma = true;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        if params.len() == 1 && first_had_comma && !params[0].positional && params[0].name.is_none()
        {
            let tuple_span = open_span.merge(self.prev_span());
            let inner = params[0].ty;
            params[0].ty = self.arena.alloc_type(Type::Tuple(vec![inner]), tuple_span);
        }
        Some(params)
    }

    fn parse_type_or_or_diff(&mut self) -> (TypeId, bool) {
        let start = self.current().span;
        let first_not = self.parse_type_not();
        if self.at(TokenKind::Backslash) {
            let mut cur = first_not;
            while self.eat(TokenKind::Backslash).is_some() {
                let rhs = self.parse_type_not();
                let span = start.merge(self.prev_span());
                cur = self.arena.alloc_type(
                    Type::Diff {
                        base: cur,
                        without: rhs,
                    },
                    span,
                );
            }
            return (cur, true);
        }
        let had_amp = self.at(TokenKind::Amp);
        let first = self.finish_type_and(start, first_not);
        if !self.at(TokenKind::Pipe) {
            return (first, had_amp);
        }
        let mut items = vec![first];
        while self.eat(TokenKind::Pipe).is_some() {
            items.push(self.parse_type_and());
        }
        let span = start.merge(self.prev_span());
        (self.arena.alloc_type(Type::Or(items), span), true)
    }

    fn parse_type_and(&mut self) -> TypeId {
        let start = self.current().span;
        let first = self.parse_type_not();
        self.finish_type_and(start, first)
    }

    fn finish_type_and(&mut self, start: zed_span::Span, first: TypeId) -> TypeId {
        if !self.at(TokenKind::Amp) {
            return first;
        }
        let mut items = vec![first];
        while self.eat(TokenKind::Amp).is_some() {
            items.push(self.parse_type_not());
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_type(Type::And(items), span)
    }

    pub(crate) fn parse_type_not(&mut self) -> TypeId {
        if let Some(tok) = self.eat(TokenKind::Bang) {
            if !self.enter_depth() {
                return self.arena.alloc_type(Type::Error, tok.span);
            }
            let inner = self.parse_type_not();
            self.leave_depth();
            let span = tok.span.merge(self.prev_span());
            return self.arena.alloc_type(Type::Not(inner), span);
        }
        self.parse_type_postfix()
    }

    fn parse_type_postfix(&mut self) -> TypeId {
        let start = self.current().span;
        let mut base = self.parse_type_primary();
        while self.eat(TokenKind::LBracket).is_some() {
            let low = if self.eat(TokenKind::Underscore).is_some() {
                None
            } else {
                Some(self.parse_additive_expr())
            };
            let kind = if self.eat(TokenKind::DotDotLt).is_some() {
                RangeKind::Below
            } else if self.eat(TokenKind::DotDotEq).is_some() {
                RangeKind::Through
            } else if self.eat(TokenKind::DotDot).is_some() {
                RangeKind::Open
            } else {
                let found = self.current();
                self.error_unexpected("range operator (`..=`, `..<`, or `..`)", found);
                RangeKind::Open
            };
            let high = match kind {
                RangeKind::Open => None,
                RangeKind::Below | RangeKind::Through => {
                    if self.eat(TokenKind::Underscore).is_some() {
                        None
                    } else {
                        Some(self.parse_additive_expr())
                    }
                }
            };
            self.expect(TokenKind::RBracket);
            let span = start.merge(self.prev_span());
            base = self.arena.alloc_type(
                Type::Range {
                    base,
                    low,
                    kind,
                    high,
                },
                span,
            );
        }
        self.parse_matching_grammar_suffix(base);
        base
    }

    fn parse_type_primary(&mut self) -> TypeId {
        let tok = self.current();
        match tok.kind {
            TokenKind::Underscore => {
                self.bump();
                self.arena.alloc_type(Type::Infer, tok.span)
            }
            TokenKind::WildAtom => {
                self.bump();
                self.arena.alloc_type(Type::AnyAtom, tok.span)
            }
            TokenKind::Atom(name) => {
                self.bump();
                if self.at(TokenKind::LParen) {
                    if self.peek_at(1) == TokenKind::DotDot && self.peek_at(2) == TokenKind::RParen
                    {
                        self.bump(); // `(`
                        self.bump(); // `..`
                        self.bump(); // `)`
                        let span = tok.span.merge(self.prev_span());
                        let id = self.arena.alloc_type(
                            Type::AtomApply {
                                name,
                                args: Vec::new(),
                            },
                            span,
                        );
                        self.arena.mark_any_payload_atom(id);
                        id
                    } else {
                        let args = self.parse_type_arg_list();
                        let span = tok.span.merge(self.prev_span());
                        self.arena.alloc_type(Type::AtomApply { name, args }, span)
                    }
                } else {
                    self.arena.alloc_type(Type::Atom(name), tok.span)
                }
            }
            TokenKind::Ident(_) => {
                let path = self.parse_path();
                if self.at(TokenKind::LParen) {
                    let args = self.parse_type_arg_list();
                    let span = tok.span.merge(self.prev_span());
                    self.arena.alloc_type(Type::Apply { path, args }, span)
                } else {
                    let span = tok.span.merge(self.prev_span());
                    self.arena.alloc_type(Type::Name(path), span)
                }
            }
            TokenKind::Kw(Keyword::True) => {
                self.bump();
                self.arena.alloc_type(Type::LitBool(true), tok.span)
            }
            TokenKind::Kw(Keyword::False) => {
                self.bump();
                self.arena.alloc_type(Type::LitBool(false), tok.span)
            }
            TokenKind::StringLit => {
                self.bump();
                self.validate_string_interpolations(tok.span);
                let sym = self.intern_span(tok.span);
                self.arena.alloc_type(Type::LitString(sym), tok.span)
            }
            TokenKind::Minus | TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit => {
                self.parse_signed_lit_type()
            }
            TokenKind::LBracket => self.parse_array_type(tok.span),
            TokenKind::LParen => self.parse_tuple_or_group_type(),
            TokenKind::LBrace => self.parse_record_type(),
            _ => {
                self.error_unexpected("type", tok);
                self.arena.alloc_type(Type::Error, tok.span)
            }
        }
    }

    fn parse_signed_lit_type(&mut self) -> TypeId {
        let start = self.current().span;
        let neg = self.eat(TokenKind::Minus).is_some();
        let tok = self.current();
        let node = match tok.kind {
            TokenKind::IntLit => {
                self.bump();
                Type::LitInt {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            TokenKind::RatLit => {
                self.bump();
                Type::LitRat {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            TokenKind::FloatLit => {
                self.bump();
                Type::LitFloat {
                    neg,
                    text: self.intern_span(tok.span),
                }
            }
            _ => {
                self.error_unexpected("numeric literal in type", tok);
                Type::Error
            }
        };
        let span = start.merge(self.prev_span());
        self.arena.alloc_type(node, span)
    }

    fn parse_tuple_or_group_type(&mut self) -> TypeId {
        let start = self.bump().span; // `(`
        if self.eat(TokenKind::RParen).is_some() {
            let span = start.merge(self.prev_span());
            return self.arena.alloc_type(Type::Tuple(Vec::new()), span);
        }
        if self.eat(TokenKind::DotDot).is_some() {
            self.expect_close("(", start, TokenKind::RParen);
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_type(Type::Tuple(Vec::new()), span);
            self.arena.mark_any_tuple_type(id);
            return id;
        }
        let err_before = self.errors.len();
        let first = self.parse_type();
        if self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
            let mut items = vec![first];
            while !self.at(TokenKind::RParen) && !self.at_eof() {
                let item_err = self.errors.len();
                items.push(self.parse_type());
                if !self.finish_delim_item(TokenKind::RParen, item_err, "`,` or `)`") {
                    break;
                }
            }
            self.expect_close("(", start, TokenKind::RParen);
            let span = start.merge(self.prev_span());
            self.arena.alloc_type(Type::Tuple(items), span)
        } else {
            self.expect_close("(", start, TokenKind::RParen);
            first
        }
    }

    fn parse_record_type(&mut self) -> TypeId {
        let start = self.bump().span; // `{`
        if self.eat(TokenKind::DotDot).is_some() {
            self.expect_close("{", start, TokenKind::RBrace);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_type(Type::Record(Vec::new()), span);
        }
        if self.at(TokenKind::RBrace) {
            let found = self.current();
            self.error_unexpected("record field or `..` (write `{..}` for any record)", found);
            self.bump(); // `}`
            let span = start.merge(self.prev_span());
            return self.arena.alloc_type(Type::Error, span);
        }
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let field_start = self.current().span;
            let Some((name, _)) = self.expect_ident("field name") else {
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            };
            if self.expect(TokenKind::Colon).is_none() {
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            }
            let ty = self.parse_type();
            let span = field_start.merge(self.prev_span());
            fields.push(TypeField { name, ty, span });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", start, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_type(Type::Record(fields), span)
    }

    pub(crate) fn parse_type_arg_list(&mut self) -> Vec<TypeArg> {
        let open_span = self.bump().span; // `(`
        let mut args = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let name = if matches!(self.peek(), TokenKind::Ident(_))
                && self.peek_at(1) == TokenKind::Colon
            {
                let Some((sym, _)) = self.expect_ident("type argument name") else {
                    break;
                };
                self.bump(); // `:`
                Some(sym)
            } else {
                None
            };
            let ty = self.parse_type();
            args.push(TypeArg { name, ty });
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        args
    }

    pub(crate) fn parse_path(&mut self) -> Vec<SymId> {
        let mut path = Vec::new();
        if let Some((first, _)) = self.expect_ident("identifier") {
            path.push(first);
            while self.at(TokenKind::Dot) && matches!(self.peek_at(1), TokenKind::Ident(_)) {
                self.bump(); // `.`
                if let Some((seg, _)) = self.expect_ident("path segment") {
                    path.push(seg);
                }
            }
        }
        path
    }
}
