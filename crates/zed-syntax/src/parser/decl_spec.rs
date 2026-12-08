//! Parsers for `interface`, `law`, `proof`, `emit`, and `without` surface forms
//! (`syntax.peg:75,90,99-103,114-124,195`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::ast::{Decl, DeclId, Expr, ExprId, InterfaceMember, Stmt, StmtId, StructLaw, TestCase};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses `base without facet[(args...)] Suffix*` (`syntax.peg:195`, `design/04-04 §2.3.5`).
    pub(crate) fn parse_without_tail(&mut self, start: Span, base: ExprId) -> ExprId {
        self.bump(); // `without`
        let Some((facet, _)) = self.expect_ident("facet name after `without`") else {
            return self
                .arena
                .alloc_expr(Expr::Error, start.merge(self.prev_span()));
        };
        let (args, sort_dirs) = if self.at(TokenKind::LParen) {
            let (parsed, dirs) = self.parse_call_args();
            (Some(parsed), dirs)
        } else {
            (None, Vec::new())
        };
        let span = start.merge(self.prev_span());
        let without_expr = self
            .arena
            .alloc_expr(Expr::Without { base, facet, args }, span);
        self.attach_call_sort_dirs(without_expr, &sort_dirs);
        self.parse_postfix_suffixes(start, without_expr)
    }

    /// Parses `emit target <- value;` or `emit value;` (`syntax.peg:75`).
    pub(crate) fn parse_emit_stmt(&mut self, start: Span) -> StmtId {
        self.bump(); // `emit`
        if self.looks_like_push_from(self.pos) {
            let (target, value) = self.parse_push_parts(false);
            let span = start.merge(self.prev_span());
            return self.arena.alloc_stmt(
                Stmt::Emit {
                    target: Some(target),
                    value,
                },
                span,
            );
        }
        let value = self.parse_expr();
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_stmt();
        }
        let span = start.merge(self.prev_span());
        self.arena.alloc_stmt(
            Stmt::Emit {
                target: None,
                value,
            },
            span,
        )
    }

    /// Parses `[local] interface Name[(TypeParams)] { members... }` (`syntax.peg:99-102`).
    pub(crate) fn parse_interface(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `interface`
        let Some((name, _)) = self.expect_ident("interface name") else {
            return self.abort_decl(start);
        };
        let type_params = if self.at(TokenKind::LParen) {
            self.parse_type_param_decls()
        } else {
            Vec::new()
        };
        let Some(open_tok) = self.expect(TokenKind::LBrace) else {
            return self.arena.alloc_decl(
                Decl::Interface {
                    local,
                    name,
                    type_params,
                    members: Vec::new(),
                },
                start.merge(self.prev_span()),
            );
        };
        let open_brace = open_tok.span;
        let mut members = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            if let Some(member) = self.parse_interface_member() {
                members.push(member);
            } else if !self.sync_to_delim_item(TokenKind::RBrace) {
                break;
            } else {
                continue;
            }
            if !self.finish_delim_item(TokenKind::RBrace, err_before, "`,` or `}`") {
                break;
            }
        }
        self.expect_close("{", open_brace, TokenKind::RBrace);
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(
            Decl::Interface {
                local,
                name,
                type_params,
                members,
            },
            span,
        )
    }

    fn parse_interface_member(&mut self) -> Option<InterfaceMember> {
        let m_start = self.current().span;
        if self.eat_kw(Keyword::Law).is_some() {
            let (name, _) = self.expect_ident("law name")?;
            let (params, _) = if self.at(TokenKind::LParen) {
                self.parse_param_list()
            } else {
                let found = self.current();
                self.error_unexpected("`(`", found);
                return None;
            };
            self.expect(TokenKind::Eq)?;
            let body = self.parse_expr();
            let span = m_start.merge(self.prev_span());
            return Some(InterfaceMember::Law {
                name,
                params,
                body,
                span,
            });
        }
        if self.eat_kw(Keyword::Import).is_some() {
            let path = self.parse_path();
            let args = if self.at(TokenKind::LParen) {
                self.parse_type_arg_list()
            } else {
                Vec::new()
            };
            let span = m_start.merge(self.prev_span());
            return Some(InterfaceMember::Import { path, args, span });
        }
        let (name, _) = self.expect_ident("interface field name")?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_type();
        let span = m_start.merge(self.prev_span());
        Some(InterfaceMember::Field { name, ty, span })
    }

    /// Parses a `law name(params) = expr` entry nested inside a `struct` body (`syntax.peg:90`).
    pub(crate) fn parse_struct_law_entry(&mut self, insert_before: usize) -> Option<StructLaw> {
        let l_start = self.bump().span; // `law`
        let (name, _) = self.expect_ident("law name")?;
        let (params, _) = if self.at(TokenKind::LParen) {
            self.parse_param_list()
        } else {
            let found = self.current();
            self.error_unexpected("`(`", found);
            return None;
        };
        self.expect(TokenKind::Eq)?;
        let body = self.parse_expr();
        let span = l_start.merge(self.prev_span());
        Some(StructLaw {
            insert_before,
            name,
            params,
            body,
            span,
        })
    }

    /// Parses `[local] law Name(Params) = Expr (';' | 'proof' Block)` (`syntax.peg:103`).
    pub(crate) fn parse_law_decl(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `law`
        let Some((name, _)) = self.expect_ident("law name") else {
            return self.abort_decl(start);
        };
        let (params, param_pats) = if self.at(TokenKind::LParen) {
            self.parse_param_list()
        } else {
            let found = self.current();
            self.error_unexpected("`(`", found);
            (Vec::new(), Vec::new())
        };
        if self.expect(TokenKind::Eq).is_none() {
            return self.abort_decl(start);
        }
        let body = self.parse_expr();
        let proof = if self.at_kw(Keyword::Proof) {
            Some(self.parse_proof_trailer_block())
        } else {
            if self.expect(TokenKind::Semi).is_none() {
                self.sync_to_decl();
            }
            None
        };
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(
            Decl::Law {
                local,
                name,
                params,
                body,
                proof,
            },
            span,
        );
        self.attach_decl_param_pats(id, &param_pats);
        id
    }

    /// Parses `[local] proof [Name [(Params)]] Block` (`design/04-06 §4`, `syntax.peg:124`).
    pub(crate) fn parse_proof_decl(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `proof`
        let (name, params, param_pats) = if let TokenKind::Ident(sym) = self.peek() {
            self.bump();
            let (ps, pats) = if self.at(TokenKind::LParen) {
                self.parse_param_list()
            } else {
                (Vec::new(), Vec::new())
            };
            (Some(sym), ps, pats)
        } else {
            (None, Vec::new(), Vec::new())
        };
        let body = self.parse_body_block(true);
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(
            Decl::Proof {
                local,
                name,
                params,
                body,
            },
            span,
        );
        self.attach_decl_param_pats(id, &param_pats);
        id
    }

    /// Parses a `proof { ... }` trailer block (`syntax.peg:124`).
    pub(crate) fn parse_proof_trailer_block(&mut self) -> ExprId {
        self.bump(); // `proof`
        self.parse_body_block(true)
    }

    /// Parses a function/method body followed by zero or more `test`/`proof` trailers (`syntax.peg:114-117`).
    pub(crate) fn parse_fn_body_and_trailers(&mut self) -> (ExprId, Vec<TestCase>, Vec<ExprId>) {
        let mut tests = Vec::new();
        let mut proofs = Vec::new();
        let body = if self.eat(TokenKind::Eq).is_some() {
            let expr = self.parse_expr();
            if self.at_kw(Keyword::Test) || self.at_kw(Keyword::Proof) {
                self.parse_callable_trailers(&mut tests, &mut proofs);
            } else if self.expect(TokenKind::Semi).is_none() {
                self.sync_to_decl();
            }
            expr
        } else {
            let block = self.parse_body_block(true);
            self.parse_callable_trailers(&mut tests, &mut proofs);
            block
        };
        (body, tests, proofs)
    }

    fn parse_callable_trailers(&mut self, tests: &mut Vec<TestCase>, proofs: &mut Vec<ExprId>) {
        while self.at_kw(Keyword::Test) || self.at_kw(Keyword::Proof) {
            if self.at_kw(Keyword::Test) {
                tests.extend(self.parse_test_table());
            } else {
                proofs.push(self.parse_proof_trailer_block());
            }
        }
    }
}
