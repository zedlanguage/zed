//! Top-level declaration parser for Zed L0–L2+.

use zed_span::Span;

use crate::ast::{Annot, Decl, DeclId, Expr, ImportKind, SortDir, StructField, TypeParamDecl};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses a single top-level item (annotated decl, unit annotation, or plain decl)
    /// with linear non-cascading panic-mode recovery.
    pub(crate) fn parse_decl(&mut self) -> DeclId {
        let start = self.current().span;
        if !self.enter_depth() {
            if !self.at_eof() && !self.at(TokenKind::RBrace) {
                self.bump();
            }
            self.sync_to_decl();
            return self.arena.alloc_decl(Decl::Error, start);
        }
        let id = self.parse_decl_inner();
        self.leave_depth();
        id
    }

    fn parse_decl_inner(&mut self) -> DeclId {
        if let TokenKind::Annot(_) = self.peek() {
            let start = self.current().span;
            let (first, first_dirs) = self.parse_annot();
            if self.eat(TokenKind::Semi).is_some() {
                let span = start.merge(self.prev_span());
                let id = self.arena.alloc_decl(Decl::UnitAnnot(first), span);
                self.attach_annot_sort_dirs(id, 0, &first_dirs);
                return id;
            }
            let mut annots = vec![first];
            let mut annot_dirs = vec![first_dirs];
            while matches!(self.peek(), TokenKind::Annot(_)) {
                let (a, dirs) = self.parse_annot();
                annots.push(a);
                annot_dirs.push(dirs);
            }
            let inner = self.parse_decl_unannotated();
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_decl(
                Decl::Annotated {
                    annots,
                    decl: inner,
                },
                span,
            );
            for (idx, dirs) in annot_dirs.iter().enumerate() {
                self.attach_annot_sort_dirs(id, u32::try_from(idx).unwrap_or(u32::MAX), dirs);
            }
            return id;
        }
        self.parse_decl_unannotated()
    }

    pub(crate) fn parse_annot(&mut self) -> (Annot, Vec<(u32, SortDir)>) {
        let tok = self.bump();
        let name = match tok.kind {
            TokenKind::Annot(sym) => sym,
            _ => self.interner.intern("_"),
        };
        let (has_parens, args, dirs) = if self.at(TokenKind::LParen) {
            let (args, dirs) = self.parse_call_args();
            (true, args, dirs)
        } else {
            (false, Vec::new(), Vec::new())
        };
        let span = tok.span.merge(self.prev_span());
        (
            Annot {
                name,
                args,
                has_parens,
                span,
            },
            dirs,
        )
    }

    pub(crate) fn parse_decl_unannotated(&mut self) -> DeclId {
        let start = self.current().span;
        let local_tok = self.eat_kw(Keyword::Local);
        let local = local_tok.is_some();
        if let Some(tok) = local_tok
            && self.is_dot_assign()
            && self.in_block_depth > 0
        {
            self.emit_retired_local(tok.span);
        }
        self.consume_top_level_leading_dot();

        match self.peek() {
            TokenKind::Kw(Keyword::Initial) if local => {
                if let Some(tok) = local_tok
                    && !self.is_dot_assign()
                {
                    self.emit_local_initial_error(tok.span);
                }
                let _ = self.parse_initial_stmt(start);
                let span = start.merge(self.prev_span());
                self.arena.alloc_decl(Decl::Error, span)
            }
            TokenKind::Kw(Keyword::Import) => self.parse_import(start),
            TokenKind::Kw(Keyword::Struct) => self.parse_struct(start, local),
            TokenKind::Kw(Keyword::Type) => self.parse_type_alias(start, local),
            TokenKind::Kw(Keyword::Interface) => self.parse_interface(start, local),
            TokenKind::Kw(Keyword::Law) => self.parse_law_decl(start, local),
            TokenKind::Kw(Keyword::Proof) => self.parse_proof_decl(start, local),
            _ if self.looks_like_method_decl() => self.parse_method(start, local),
            _ if self.looks_like_function_decl() => self.parse_function(start, local),
            _ if self.in_block_depth > 0 && self.looks_like_dot_indexed_def_at(self.pos) => {
                self.parse_dot_indexed_def_decl(start)
            }
            _ if self.looks_like_indexed_def_at(self.pos) => {
                self.parse_indexed_def_decl(start, local)
            }
            _ if self.looks_like_ack_push_at(self.pos) => self.parse_ack_push_decl(start),
            _ if self.looks_like_push() => self.parse_push_decl(start),
            _ if self.looks_like_tuple_destruct_at(self.pos) => {
                self.parse_tuple_destruct_decl(start, local)
            }
            _ if self.looks_like_record_destruct_at(self.pos) => {
                self.parse_record_destruct_decl(start, local)
            }
            _ if self.in_block_depth > 0 && self.looks_like_dot_binding_at(self.pos) => {
                self.parse_dot_binding_decl(start, local)
            }
            _ if self.looks_like_binding() => self.parse_binding_decl(start, local),
            _ if self.looks_like_dot_binding_at(self.pos) => {
                self.parse_dot_binding_decl(start, local)
            }
            _ if self.looks_like_signature() => self.parse_signature_decl(start, local),
            _ => {
                let decl_pos = self.pos;
                let expr = self.parse_expr();
                if matches!(self.arena.expr(expr), Some(Expr::Error)) {
                    if self.pos == decl_pos && !self.at_eof() && !self.at(TokenKind::RBrace) {
                        self.bump();
                    }
                    self.sync_to_decl();
                    let span = start.merge(self.prev_span());
                    return self.arena.alloc_decl(Decl::Error, span);
                }
                if self.expect(TokenKind::Semi).is_none() {
                    self.sync_to_decl();
                }
                let span = start.merge(self.prev_span());
                self.arena.alloc_decl(Decl::Expr(expr), span)
            }
        }
    }

    pub(crate) fn abort_decl(&mut self, start: Span) -> DeclId {
        self.sync_to_decl();
        self.arena
            .alloc_decl(Decl::Error, start.merge(self.prev_span()))
    }

    fn parse_signature_decl(&mut self, start: Span, local: bool) -> DeclId {
        let Some((name, _)) = self.expect_ident("signature name") else {
            return self.abort_decl(start);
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
        let (pin_annot, pin) = if let TokenKind::Annot(annot_sym) = self.peek() {
            self.bump();
            self.expect(TokenKind::LParen);
            let lit = if self.at(TokenKind::StringLit) {
                let tok = self.bump();
                self.validate_string_interpolations(tok.span);
                Some(self.intern_span(tok.span))
            } else {
                let found = self.current();
                self.error_unexpected("pin hash string literal", found);
                None
            };
            self.eat(TokenKind::Comma);
            self.expect(TokenKind::RParen);
            (Some(annot_sym), lit)
        } else {
            (None, None)
        };
        if self.expect(TokenKind::Semi).is_none() {
            self.sync_to_decl();
        }
        let span = start.merge(self.prev_span());
        let id = self
            .arena
            .alloc_decl(Decl::Import { path, kind, pin }, span);
        if let Some(annot_sym) = pin_annot {
            self.arena.set_import_pin_annot(id, annot_sym);
        }
        id
    }

    fn parse_struct(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `struct`
        let Some((name, _)) = self.expect_ident("struct name") else {
            return self.abort_decl(start);
        };
        let type_params = if self.at(TokenKind::LParen) {
            self.parse_type_param_decls()
        } else {
            Vec::new()
        };
        if type_params.is_empty() && self.at_kw(Keyword::Grammar) {
            let body = self.parse_grammar_block();
            let span = start.merge(self.prev_span());
            let id = self.arena.alloc_decl(
                Decl::Struct {
                    local,
                    name,
                    type_params,
                    fields: Vec::new(),
                },
                span,
            );
            if let Some(sym) = body {
                self.arena.set_struct_grammar(id, sym);
            }
            return id;
        }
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
        let mut laws = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at_eof() {
            let err_before = self.errors.len();
            if self.at_kw(Keyword::Law) {
                if let Some(law) = self.parse_struct_law_entry(fields.len()) {
                    laws.push(law);
                } else if !self.sync_to_delim_item(TokenKind::RBrace) {
                    break;
                } else {
                    continue;
                }
            } else if let Some(field) = self.parse_struct_field() {
                fields.push(field);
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
        let id = self.arena.alloc_decl(
            Decl::Struct {
                local,
                name,
                type_params,
                fields,
            },
            span,
        );
        self.arena.set_struct_laws(id, laws);
        id
    }

    fn parse_struct_field(&mut self) -> Option<StructField> {
        let f_start = self.current().span;
        if self.eat_kw(Keyword::Import).is_some() {
            let path = self.parse_path();
            let args = if self.at(TokenKind::LParen) {
                self.parse_type_arg_list()
            } else {
                Vec::new()
            };
            let span = f_start.merge(self.prev_span());
            return Some(StructField::Import { path, args, span });
        }
        let field_local = self.eat_kw(Keyword::Local).is_some();
        let (fname, _) = self.expect_ident("field name")?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_type();
        let default = if self.eat(TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let span = f_start.merge(self.prev_span());
        Some(StructField::Typed {
            local: field_local,
            name: fname,
            ty,
            default,
            span,
        })
    }

    fn parse_type_alias(&mut self, start: Span, local: bool) -> DeclId {
        self.bump(); // `type`
        let Some((name, _)) = self.expect_ident("type name") else {
            return self.abort_decl(start);
        };
        let type_params = if self.at(TokenKind::LParen) {
            self.parse_type_param_decls()
        } else {
            Vec::new()
        };
        if self.expect(TokenKind::Eq).is_some() {
            let _ = self.eat(TokenKind::Pipe);
        }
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

    pub(crate) fn parse_type_param_decls(&mut self) -> Vec<TypeParamDecl> {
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
            return self.abort_decl(start);
        };
        let (params, param_pats) = self.parse_param_list();
        let ret_ty = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let (body, tests, proofs) = self.parse_fn_body_and_trailers();
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                tests,
            },
            span,
        );
        self.attach_decl_param_pats(id, &param_pats);
        self.arena.set_decl_proofs(id, proofs);
        id
    }

    fn parse_method(&mut self, start: Span, local: bool) -> DeclId {
        let Some((receiver, _)) = self.expect_ident("receiver type name") else {
            return self.abort_decl(start);
        };
        self.expect(TokenKind::Dot);
        let Some((name, _)) = self.expect_ident("method name") else {
            return self.abort_decl(start);
        };
        let (params, param_pats) = if self.at(TokenKind::LParen) {
            self.parse_param_list()
        } else {
            (Vec::new(), Vec::new())
        };
        let ret_ty = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let (body, tests, proofs) = self.parse_fn_body_and_trailers();
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_decl(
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
        );
        self.attach_decl_param_pats(id, &param_pats);
        self.arena.set_decl_proofs(id, proofs);
        id
    }

    fn parse_push_decl(&mut self, start: Span) -> DeclId {
        let (target, value) = self.parse_push_parts(true);
        let span = start.merge(self.prev_span());
        self.arena.alloc_decl(Decl::Push { target, value }, span)
    }

    fn parse_binding_decl(&mut self, start: Span, local: bool) -> DeclId {
        let (targets, ty, value) = self.parse_binding_parts(true, false);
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
