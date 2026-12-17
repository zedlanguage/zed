//! Expression and `::frames`-lookback child traversal helpers for
//! [`super::gen_walk::LoopWalker`].

use zed_intern::SymId;
use zed_span::Span;

use super::gen_ast::FrameLookbackSite;
use super::gen_walk::LoopWalker;
use super::{AstArena, CallArg, DisplayExpr, Expr, ExprId};

impl LoopWalker<'_> {
    pub(super) fn push_call_arg_values(&mut self, args: &[CallArg], in_nested_for: bool) {
        for arg in args {
            if let Some(v) = arg.value {
                self.push_expr(v, in_nested_for);
            }
        }
    }

    pub(super) fn try_visit_frames_lookback(
        &mut self,
        id: ExprId,
        expr: &Expr,
        span: Span,
        in_nested_for: bool,
    ) -> bool {
        match expr {
            Expr::Index { receiver, index } => {
                if let Some((base_recv, facet_expr)) = self.match_frames_expr(*receiver) {
                    self.summary.frame_lookbacks.push(FrameLookbackSite {
                        expr: id,
                        loop_name: expr_name(self.arena, base_recv),
                        index: Some(*index),
                        bound_facet: facet_expr,
                        span,
                    });
                    self.push_expr(base_recv, in_nested_for);
                    if let Some(f_id) = facet_expr
                        && let Some(Expr::WithFacet { args, .. }) = self.arena.expr(f_id)
                    {
                        self.push_call_arg_values(args, in_nested_for);
                    }
                    self.push_expr(*index, in_nested_for);
                    return true;
                }
            }
            Expr::WithFacet { base, args, .. } => {
                if let Some(base_recv) = self.match_frames_read(*base) {
                    self.summary.frame_lookbacks.push(FrameLookbackSite {
                        expr: id,
                        loop_name: expr_name(self.arena, base_recv),
                        index: None,
                        bound_facet: Some(id),
                        span,
                    });
                    self.push_expr(base_recv, in_nested_for);
                    self.push_call_arg_values(args, in_nested_for);
                    return true;
                }
            }
            Expr::ReadFacet { receiver, facet }
                if self.interner.resolve(*facet) == Some("frames") =>
            {
                self.summary.frame_lookbacks.push(FrameLookbackSite {
                    expr: id,
                    loop_name: expr_name(self.arena, *receiver),
                    index: None,
                    bound_facet: None,
                    span,
                });
                self.push_expr(*receiver, in_nested_for);
                return true;
            }
            _ => {}
        }
        false
    }

    fn match_frames_read(&self, id: ExprId) -> Option<ExprId> {
        if let Some(Expr::ReadFacet { receiver, facet }) = self.arena.expr(id)
            && self.interner.resolve(*facet) == Some("frames")
        {
            return Some(*receiver);
        }
        None
    }

    fn match_frames_expr(&self, id: ExprId) -> Option<(ExprId, Option<ExprId>)> {
        if let Some(recv) = self.match_frames_read(id) {
            return Some((recv, None));
        }
        if let Some(Expr::WithFacet { base, .. }) = self.arena.expr(id)
            && let Some(recv) = self.match_frames_read(*base)
        {
            return Some((recv, Some(id)));
        }
        None
    }

    pub(super) fn push_generic_expr_children(&mut self, expr: &Expr, in_nested_for: bool) {
        match expr {
            Expr::Unary { operand, .. }
            | Expr::Annotated { expr: operand, .. }
            | Expr::Is { expr: operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::ReadFacet {
                receiver: operand, ..
            } => self.push_expr(*operand, in_nested_for),
            Expr::Binary { lhs, rhs, .. }
            | Expr::InfixCall { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => {
                self.push_expr(*lhs, in_nested_for);
                self.push_expr(*rhs, in_nested_for);
            }
            Expr::Range { start, end, .. } => {
                self.push_expr(*start, in_nested_for);
                if let Some(hi) = *end {
                    self.push_expr(hi, in_nested_for);
                }
            }
            Expr::Call { callee: recv, args }
            | Expr::MethodCall {
                receiver: recv,
                args,
                ..
            }
            | Expr::WithFacet {
                base: recv, args, ..
            } => {
                self.push_expr(*recv, in_nested_for);
                self.push_call_arg_values(args, in_nested_for);
            }
            Expr::Without { base, args, .. } => {
                self.push_expr(*base, in_nested_for);
                if let Some(a) = args {
                    self.push_call_arg_values(a, in_nested_for);
                }
            }
            Expr::Remap(r) => r.for_each_child_expr(|e| self.push_expr(e, in_nested_for)),
            Expr::Tuple(items)
            | Expr::Array(items)
            | Expr::ParBool {
                operands: items, ..
            }
            | Expr::Display(DisplayExpr::Set(items)) => {
                for &item in items {
                    self.push_expr(item, in_nested_for);
                }
            }
            Expr::StringInterp { parts, .. } => {
                for part in parts {
                    if let super::StringPart::Hole(h) = *part {
                        self.push_expr(h, in_nested_for);
                    }
                }
            }
            _ => self.push_control_expr_children(expr, in_nested_for),
        }
    }

    fn push_control_expr_children(&mut self, expr: &Expr, in_nested_for: bool) {
        match expr {
            Expr::Record(fields) => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.push_expr(v, in_nested_for);
                    }
                }
            }
            Expr::Display(DisplayExpr::Map(entries) | DisplayExpr::BiMap(entries)) => {
                for &(k, v) in entries {
                    self.push_expr(k, in_nested_for);
                    self.push_expr(v, in_nested_for);
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.push_expr(*cond, in_nested_for);
                self.push_expr(*then_branch, in_nested_for);
                if let Some(eb) = *else_branch {
                    self.push_expr(eb, in_nested_for);
                }
            }
            Expr::Else { expr: base, arms } => {
                self.push_expr(*base, in_nested_for);
                for arm in arms {
                    self.push_expr(arm.body, in_nested_for);
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.push_expr(*scrutinee, in_nested_for);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        self.push_expr(g, in_nested_for);
                    }
                    self.push_expr(arm.body, in_nested_for);
                }
            }
            Expr::With { base, updates } => {
                self.push_expr(*base, in_nested_for);
                for u in updates {
                    self.push_expr(u.value, in_nested_for);
                }
            }
            _ => {}
        }
    }
}

fn expr_name(arena: &AstArena, id: ExprId) -> Option<SymId> {
    match arena.expr(id) {
        Some(Expr::Name(sym)) => Some(*sym),
        _ => None,
    }
}
