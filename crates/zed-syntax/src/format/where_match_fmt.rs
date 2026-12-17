//! Formatting and recognition helpers for `for <gens> where match [scrutinee] { Pat [where guard] -> expr, ... }`
//! comprehensions (`design/03-03 §3.4.1`).

use super::Fmt;
use super::PREC_ELSE;
use crate::ast::{AstArena, Expr, ExprId, MatchArm, Pat};
use crate::format::canon::CanonFmt;
use zed_intern::Interner;
use zed_span::Span;

/// Sentinel atom name appended as the synthetic catch-all arm in `for ... where match`.
pub const WHERE_MATCH_SKIP_ATOM: &str = "__where_match_skip";

/// Recognizes a `for ... where match` desugared `Expr::Match` body, returning
/// `(scrutinee, is_implicit_scrutinee, user_arms)`.
pub fn split_where_match_body<'a>(
    arena: &'a AstArena,
    interner: &Interner,
    body: ExprId,
) -> Option<(ExprId, bool, &'a [MatchArm])> {
    let Expr::Match { scrutinee, arms } = arena.expr(body)? else {
        return None;
    };
    let last = arms.last()?;
    if !matches!(arena.pat(last.pat), Some(Pat::Wild)) || last.guard.is_some() {
        return None;
    }
    let Expr::Atom(sym) = arena.expr(last.body)? else {
        return None;
    };
    if interner.resolve(*sym) != Some(WHERE_MATCH_SKIP_ATOM) {
        return None;
    }
    let implicit = arena
        .expr_span(*scrutinee)
        .is_some_and(|sp: Span| sp.start == sp.end);
    Some((*scrutinee, implicit, &arms[..arms.len() - 1]))
}

impl Fmt<'_> {
    /// Formats ` where match [scrutinee] { arms }` when `body` is a `where match` match node.
    pub(super) fn try_expand_for_where_match(&mut self, body: ExprId, ind: usize) -> bool {
        let Some((scrutinee, implicit, user_arms)) =
            split_where_match_body(self.arena, self.interner, body)
        else {
            return false;
        };
        self.push_str(" where match");
        if !implicit {
            self.push_char(' ');
            self.push_expr(scrutinee, PREC_ELSE, ind, true);
        }
        if user_arms.is_empty() {
            self.push_str(" {}");
            return true;
        }
        self.push_str(" { ");
        for (i, arm) in user_arms.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            self.push_pat(arm.pat);
            if let Some(g) = arm.guard {
                self.push_str(" where ");
                self.push_expr(g, PREC_ELSE, ind, false);
            }
            self.push_str(" -> ");
            self.push_expr(arm.body, PREC_ELSE, ind, false);
        }
        self.push_str(" }");
        true
    }
}

impl CanonFmt<'_> {
    /// Canonically formats ` where match [scrutinee] { arms }` for `for ... where match`.
    pub(super) fn try_expand_for_where_match(&mut self, body: ExprId) -> bool {
        let Some((scrutinee, implicit, user_arms)) =
            split_where_match_body(self.arena, self.interner, body)
        else {
            return false;
        };
        self.push_static(" where match");
        if !implicit {
            self.push_char(' ');
            self.push_expr(scrutinee, PREC_ELSE, true);
        }
        if user_arms.is_empty() {
            self.push_static(" {}");
            return true;
        }
        self.push_static(" { ");
        for (i, arm) in user_arms.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            self.push_pat(arm.pat);
            if let Some(g) = arm.guard {
                self.push_static(" where ");
                self.push_expr(g, PREC_ELSE, false);
            }
            self.push_static(" -> ");
            self.push_expr(arm.body, PREC_ELSE, false);
        }
        self.push_static(" }");
        true
    }
}
