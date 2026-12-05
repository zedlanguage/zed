//! Extended surface type grammar helpers (`syntax.peg` `ArrayType`,
//! `Arrow` domain ranges `L .. U -> R`, and `TypeBounds` `for A in U`).

use zed_intern::SymId;
use zed_span::Span;

use crate::ast::{ArrowParam, ShapeDim, Type, TypeBound, TypeFacet, TypeId};
use crate::parser::Parser;
use crate::token::{Keyword, TokenKind};

impl Parser<'_> {
    /// Parses `[T]` or fixed-shape `[T; ShapeDim, ...]` (`syntax.peg:346-347, 359`, `A3-23`).
    pub(crate) fn parse_array_type(&mut self, start: Span) -> TypeId {
        self.bump(); // `[`
        let inner = self.parse_type();
        let dims = if self.eat(TokenKind::Semi).is_some() {
            let mut dims = Vec::new();
            while !self.at(TokenKind::RBracket) && !self.at_eof() {
                let err_before = self.errors.len();
                dims.push(self.parse_shape_dim());
                if !self.finish_delim_item(TokenKind::RBracket, err_before, "`,` or `]`") {
                    break;
                }
            }
            if dims.is_empty() {
                let found = self.current();
                self.error_unexpected("array shape dimension after `;`", found);
            }
            Some(dims)
        } else {
            None
        };
        self.expect_close("[", start, TokenKind::RBracket);
        let span = start.merge(self.prev_span());
        let id = self.arena.alloc_type(Type::Array(inner), span);
        if let Some(dims) = dims
            && !dims.is_empty()
        {
            self.arena.set_array_type_dims(id, dims);
        }
        id
    }

    fn parse_shape_dim(&mut self) -> ShapeDim {
        let start = self.current().span;
        let name =
            if matches!(self.peek(), TokenKind::Ident(_)) && self.peek_at(1) == TokenKind::Colon {
                let sym = self.expect_ident("dimension name").map(|(s, _)| s);
                self.bump(); // `:`
                sym
            } else {
                None
            };
        let extent = if self.eat(TokenKind::Underscore).is_some() {
            None
        } else {
            Some(self.parse_additive_expr())
        };
        let span = start.merge(self.prev_span());
        ShapeDim { name, extent, span }
    }

    /// Parses `L .. U -> R` ranged morphism arrow (`syntax.peg:294`, `L1`).
    pub(crate) fn parse_range_arrow_type(
        &mut self,
        start: Span,
        low: TypeId,
        low_is_compound: bool,
    ) -> TypeId {
        if low_is_compound {
            let op_span = self.current().span;
            self.push_error(crate::token::SyntaxError::UnexpectedToken {
                expected: "parenthesized union, intersection, or difference before `..`",
                found: "..".to_owned(),
                span: op_span,
            });
        }
        self.bump(); // `..`
        let upper = self.parse_type_not();
        self.expect(TokenKind::Arrow);
        let ret = self.parse_arrow_type();
        let span = start.merge(self.prev_span());
        let param = ArrowParam {
            positional: false,
            name: None,
            ty: low,
        };
        let id = self.arena.alloc_type(
            Type::Arrow {
                params: vec![param],
                partial: false,
                ret,
            },
            span,
        );
        self.arena.set_arrow_domain_upper(id, upper);
        id
    }

    /// Parses `TypeBounds = 'for' (Name 'in' TypeUnion) % ','` (`syntax.peg:292`, `L1`).
    pub(crate) fn parse_type_bounds(&mut self, ty: TypeId) {
        self.bump(); // `for`
        let mut bounds = Vec::new();
        loop {
            let b_start = self.current().span;
            let Some((name, _)) = self.expect_ident("type variable name after `for`") else {
                break;
            };
            if self.expect(TokenKind::Kw(Keyword::In)).is_none() {
                break;
            }
            let bound = self.parse_type_union();
            let span = b_start.merge(self.prev_span());
            bounds.push(TypeBound { name, bound, span });
            if self.at(TokenKind::Comma)
                && matches!(self.peek_at(1), TokenKind::Ident(_))
                && self.peek_at(2) == TokenKind::Kw(Keyword::In)
            {
                self.bump(); // `,`
            } else {
                break;
            }
        }
        if !bounds.is_empty() {
            if let Some(prev) = self.arena.type_bounds(ty) {
                let mut merged = prev.to_vec();
                merged.extend(bounds);
                self.arena.set_type_bounds(ty, merged);
            } else {
                self.arena.set_type_bounds(ty, bounds);
            }
        }
    }

    fn eat_type_facet_head(&mut self) -> Option<(Span, SymId)> {
        if !self.at_kw(Keyword::With) || self.peek_at(2) != TokenKind::LParen {
            return None;
        }
        let TokenKind::Ident(facet) = self.peek_at(1) else {
            return None;
        };
        let start = self.bump().span; // `with`
        self.bump(); // `facet`
        Some((start, facet))
    }

    /// Parses zero or more trailing `TypeFacet = 'with' FacetCall` clauses
    /// (`syntax.peg:284-285`, `L7`) and attaches them to `ty`.
    pub(crate) fn parse_type_facets(&mut self, ty: TypeId) {
        let Some((start, facet)) = self.eat_type_facet_head() else {
            return;
        };
        let (args, _sort_dirs) = self.parse_call_args();
        let mut facets = vec![TypeFacet {
            facet,
            args,
            span: start.merge(self.prev_span()),
        }];
        while let Some((f_start, f_name)) = self.eat_type_facet_head() {
            let (f_args, _sort_dirs) = self.parse_call_args();
            facets.push(TypeFacet {
                facet: f_name,
                args: f_args,
                span: f_start.merge(self.prev_span()),
            });
        }
        if let Some(prev) = self.arena.type_facets(ty) {
            let mut merged = prev.to_vec();
            merged.extend(facets);
            self.arena.set_type_facets(ty, merged);
        } else {
            self.arena.set_type_facets(ty, facets);
        }
    }
}
