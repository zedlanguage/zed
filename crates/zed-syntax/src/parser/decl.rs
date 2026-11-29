//! Top-level declaration parser for Zed L0–L2+.

use zed_span::Span;

use crate::ast::{
    Annot, Decl, DeclId, Expr, ImportKind, Param, StructField, TestCase, TypeParamDecl,
};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses a single top-level item (annotated decl, unit annotation, or plain decl)
    /// with linear non-cascading panic-mode recovery.
    pub(crate) fn parse_decl(&mut self) -> DeclId {
        if let TokenKind::Annot(_) = self.peek() {
            let start = self.current().span;
            let first = self.parse_annot();
            if self.eat(TokenKind::Semi).is_some() {
                let span = start.merge(self.prev_span());
                return self.arena.alloc_decl(Decl::UnitAnnot(first), span);
            }
            let mut annots = vec![first];
            while matches!(self.peek(), TokenKind::Annot(_)) {
                annots.push(self.parse_annot());
            }
            let inner = self.parse_decl_unannotated();
            let span = start.merge(self.prev_span());
            return self.arena.alloc_decl(
                Decl::Annotated {
                    annots,
                    decl: inner,
                },
                span,
            );
        }
        self.parse_decl_unannotated()
    }

    fn parse_annot(&mut self) -> Annot {
        let tok = self.bump();
        let name = match tok.kind {
            TokenKind::Annot(sym) => sym,
            _ => self.interner.intern("_"),
        };
        let (has_parens, args) = if self.at(TokenKind::LParen) {
            (true, self.parse_call_args())
        } else {
            (false, Vec::new())
        };
        let span = tok.span.merge(self.prev_span());
        Annot {
            name,
            args,
            has_parens,
            span,
        }
    }

    fn parse_decl_unannotated(&mut self) -> DeclId {
        let start = self.current().span;
        let local = self.eat_kw(Keyword::Local).is_some();

        match self.peek() {
            TokenKind::Kw(Keyword::Import) => self.parse_import(start),
            TokenKind::Kw(Keyword::Struct) => self.parse_struct(start, local),
            TokenKind::Kw(Keyword::Type) => self.parse_type_alias(start, local),
            _ if self.looks_like_method_decl() => self.parse_method(start, local),
            _ if self.looks_like_function_decl() => self.parse_function(start, local),
            _ if self.looks_like_push() => self.parse_push_decl(start),
            _ if self.looks_like_binding() => self.parse_binding_decl(start, local),
            _ if self.looks_like_signature() => self.parse_signature_decl(start, local),
            _ => {
                let expr = self.parse_expr();
                if matches!(self.arena.expr(expr), Some(Expr::Error)) {
                    self.sync_to_decl();
                    let span = start.merge(self.prev_span());
                    return self.arena.alloc_decl(Decl::Error, span);
                }
                if (!matches!(self.arena.expr(expr), Some(Expr::If { .. }))
                    || self.at(TokenKind::Semi))
                    && self.expect(TokenKind::Semi).is_none()
                {
                    self.sync_to_decl();
                }
                let span = start.merge(self.prev_span());
                self.arena.alloc_decl(Decl::Expr(expr), span)
            }
        }
    }

    fn parse_signature_decl(&mut self, start: Span, local: bool) -> DeclId {
        let Some((name, _)) = self.expect_ident("signature name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        self.expect(TokenKind::Colon);
        let ty = self.parse_type();
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_decl();
        }
        let span = start.merge(self.prev_span());
        self.arena
            .alloc_decl(Decl::Signature { local, name, ty }, span)
    }

    fn parse_import(&mut self, start: Span) -> DeclId {
        self.bump(); // `import`
        let path = self.parse_path();
        let kind = if self.at(TokenKind::Dot) && self.peek_at(1) == TokenKind::LBrace {
            self.bump(); // `.`
            let open_brace = self.bump().span; // `{`
            let mut names = Vec::new();
            while !self.at(TokenKind::RBrace) && !self.at_eof() {
                let err_before = self.errors.len();
                if let Some((sym, _)) = self.expect_ident("imported item name") {
                    names.push(sym);
                } else {
                    if !self.sync_to_delim_item(TokenKind::RBrace) {
                        break;
                    }
                    continue;
                }
                if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                    break;
                }
            }
            self.expect_close("{", open_brace, TokenKind::RBrace);
            ImportKind::Selective { names }
        } else {
            let alias = if self.eat_kw(Keyword::As).is_some() {
                self.expect_ident("import alias").map(|(s, _)| s)
            } else {
                None
            };
            ImportKind::Unit { alias }
        };
        let pin = if let TokenKind::Annot(_) = self.peek() {
            self.bump();
            self.expect(TokenKind::LParen);
            let lit = if self.at(TokenKind::StringLit) {
                let tok = self.bump();
                Some(self.intern_span(tok.span))
            } else {
                let found = self.current();
                self.error_unexpected("pin hash string literal", found);
                None
            };
            self.eat(TokenKind::Comma);
            self.expect(TokenKind::RParen);
            lit
        } else {
            None
        };
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_decl();
        }
        let span = start.merge(self.prev_span());
        self.arena
            .alloc_decl(Decl::Import { path, kind, pin }, span)
    }

    fn parse_struct(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `struct`
        let Some((name, _)) = self.expect_ident("struct name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        let type_params = if self.at(TokenKind::LParen) {
            self.parse_type_param_decls()
        } else {
            Vec::new()
        };
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            let span = start.merge(self.prev_span());
            return self.arena.alloc_decl(
                Decl::Struct {
                    local,
                    name,
                    type_params,
                    fields: Vec::new(),
                },
                span,
            );
        };
        let open_brace = open_tok.span;
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let f_start = self.current().span;
            if self.eat_kw(Keyword::Import).is_some() {
                let path = self.parse_path();
                let args = if self.at(TokenKind::LParen) {
                    self.parse_type_arg_list()
                } else {
                    Vec::new()
                };
                let span = f_start.merge(self.prev_span());
                fields.push(StructField::Import { path, args, span });
            } else {
                let field_local = self.eat_kw(Keyword::Local).is_some();
                let Some((fname, _)) = self.expect_ident("field name") else {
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
                let default = if self.eat(TokenKind::Eq).is_some() {
                    Some(self.parse_expr())
                } else {
                    None
                };
                let span = f_start.merge(self.prev_span());
                fields.push(StructField::Typed {
                    local: field_local,
                    name: fname,
                    ty,
                    default,
                    span,
                });
            }
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_brace, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            },
            span,
        )
    }

    fn parse_type_alias(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `type`
        let Some((name, _)) = self.expect_ident("type name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        let type_params = if self.at(TokenKind::LParen) {
            self.parse_type_param_decls()
        } else {
            Vec::new()
        };
        self.expect(TokenKind::Eq);
        let ty = self.parse_type();
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_decl();
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::TypeAlias {
                local,
                name,
                type_params,
                ty,
            },
            span,
        )
    }

    fn parse_type_param_decls(&mut self) -> Vec<TypeParamDecl> {
        let open_span = self.bump().span; // `(`
        let mut params = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let p_start = self.current().span;
            let positional = self.eat_kw(Keyword::Positional).is_some();
            let Some((name, _)) = self.expect_ident("type parameter name") else {
                if !self.sync_to_delim_item(TokenKind::RParen) {
                    break;
                }
                continue;
            };
            let span = p_start.merge(self.prev_span());
            params.push(TypeParamDecl {
                positional,
                name,
                span,
            });
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        params
    }

    fn parse_function(&mut self, start: Span, local: bool) -> DeclId {
        let Some((name, _)) = self.expect_ident("function name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        let params = self.parse_param_list();
        let ret_ty = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let (body, tests) = self.parse_fn_body_and_tests();
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            },
            span,
        )
    }

    fn parse_method(&mut self, start: Span, local: bool) -> DeclId {
        let Some((receiver, _)) = self.expect_ident("receiver type name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        self.expect(TokenKind::Dot);
        let Some((name, _)) = self.expect_ident("method name") else {
            self.sync_to_decl();
            return self
                .arena
                .alloc_decl(Decl::Error, start.merge(self.prev_span()));
        };
        let params = if self.at(TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret_ty = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let (body, tests) = self.parse_fn_body_and_tests();
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::Method {
                local,
                receiver,
                name,
                params,
                ret_ty,
                body,
                tests,
            },
            span,
        )
    }

    fn parse_fn_body_and_tests(&mut self) -> (crate::ast::ExprId, Vec<TestCase>) {
        let mut tests = Vec::new();
        let body = if self.eat(TokenKind::Eq).is_some() {
            let expr = self.parse_expr();
            if self.at_kw(Keyword::Test) {
                while self.at_kw(Keyword::Test) {
                    tests.extend(self.parse_test_table());
                }
            } else if self.expect(TokenKind::Semi).is_none() {
                self.sync_to_decl();
            }
            expr
        } else {
            let block = self.parse_block_expr();
            while self.at_kw(Keyword::Test) {
                tests.extend(self.parse_test_table());
            }
            block
        };
        (body, tests)
    }

    fn parse_test_table(&mut self) -> Vec<TestCase> {
        self.bump(); // `test`
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            return Vec::new();
        };
        let open_brace = open_tok.span;
        let mut cases = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            let c_start = self.current().span;
            let input = self.parse_expr12(false);
            if self.eat(TokenKind::Arrow).is_none() {
                if self.errors.len() == err_before {
                    let found = self.current();
                    self.error_unexpected("`->`", found);
                }
                if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                }
                continue;
            }
            let expected = self.parse_expr12(false);
            let span = c_start.merge(self.prev_span());
            cases.push(TestCase {
                input,
                expected,
                span,
            });
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_brace, TokenKind::RBrace);
        cases
    }

    pub(crate) fn parse_param_list(&mut self) -> Vec<Param> {
        let Some(open_tok) = self.expect(TokenKind::LParen) else {
            return Vec::new();
        };
        let open_span = open_tok.span;
        let mut params = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at_eof() {
            let err_before = self.errors.len();
            let p_start = self.current().span;
            let positional = self.eat_kw(Keyword::Positional).is_some();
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
                Some(self.parse_expr())
            } else {
                None
            };
            let span = p_start.merge(self.prev_span());
            params.push(Param {
                positional,
                name,
                ty,
                default,
                span,
            });
            if !self.finish_delim_item(TokenKind::RParen, err_before, "`,` or `)`") {
                break;
            }
        }
        self.expect_close("(", open_span, TokenKind::RParen);
        params
    }

    fn parse_push_decl(&mut self, start: Span) -> DeclId {
        let (target, value) = self.parse_push_parts();
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(Decl::Push { target, value }, span)
    }

    fn parse_binding_decl(&mut self, start: Span, local: bool) -> DeclId {
        let (targets, ty, value) = self.parse_binding_parts();
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::Bind {
                local,
                targets,
                ty,
                value,
            },
            span,
        )
    }
}
