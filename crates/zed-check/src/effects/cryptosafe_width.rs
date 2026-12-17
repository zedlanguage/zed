//! Static 64-bit inline integer width verification inside `@cryptosafe` scopes
//! (`design/04-04 §7.3`).
//!
//! Secret-dependent `int` operations inside `@cryptosafe` functions or blocks
//! whose result is not statically proved to stay within inline signed 64-bit
//! `i64` (`[-2^63, 2^63 - 1]`, guaranteeing zero heap `BigInt` allocation) fail
//! closed with [`E_CRYPTOSAFE_UNBOUNDED_INT`]. Strictly iterative `O(|AST|)`
//! post-order bound propagation with zero recursion and `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

#[path = "cryptosafe_width_bounds.rs"]
mod bounds;

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, Expr, ExprId, UnaryOp};
use zed_types::TypeNode;

use crate::env::TypeEnv;
use crate::lit::eval_const_int;

use self::bounds::{IntBound, def_type_bound, eval_bin_bound, eval_call_bound, type_bound};
use super::{
    CryptoCtx, CryptoScan, collect_cryptosafe_and_secrets, expr_secret_mask, propagate_secret_defs,
};

/// Permanent diagnostic code for secret-dependent `@cryptosafe` `int` operations
/// not statically proved to fit within inline signed 64-bit `i64` (`design/04-04 §7.3`).
pub const E_CRYPTOSAFE_UNBOUNDED_INT: &str = "E_CRYPTOSAFE_UNBOUNDED_INT";

struct WidthEval<'a> {
    ctx: &'a CryptoCtx<'a>,
    bind_map: FastHashMap<DefId, ExprId>,
    def_bounds: FastHashMap<DefId, IntBound>,
    memo: DenseMap<u32, IntBound>,
}

/// Checks every `@cryptosafe` scope in `top_decls`, emitting
/// [`E_CRYPTOSAFE_UNBOUNDED_INT`] on any secret-dependent integer operation
/// whose result is not statically proved to fit within inline signed 64-bit `i64`.
pub(in super::super) fn check_cryptosafe_int_width(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut scan = CryptoScan::new();
    let spans = {
        let ctx = CryptoCtx {
            env,
            ast,
            resolved,
            interner,
        };
        collect_cryptosafe_and_secrets(&ctx, top_decls, &mut scan);
        if scan.cryptosafe_exprs.is_empty() {
            return;
        }
        propagate_secret_defs(&ctx, &ctx.env.effects.dead_branches, &mut scan);

        let mut bind_map = FastHashMap::default();
        for &(def_id, rhs) in &scan.bind_rhss {
            if !scan.loop_defs.contains(&def_id) {
                bind_map.insert(def_id, rhs);
            }
        }

        let mut ordered: Vec<ExprId> = scan.cryptosafe_exprs.keys().copied().collect();
        ordered.sort_by_key(|e| {
            ast.expr_span(*e).map_or((0, 0, e.0), |s| {
                (s.end.0.saturating_sub(s.start.0), s.start.0, e.0)
            })
        });
        let mut eval = WidthEval {
            ctx: &ctx,
            bind_map,
            def_bounds: FastHashMap::default(),
            memo: DenseMap::new(),
        };
        for &root in &ordered {
            eval.eval_root(root);
        }
        collect_offender_spans(&ctx, &scan, &eval.memo, &ordered)
    };
    for span in spans {
        env.diags.push(DiagDoc::error(
            E_CRYPTOSAFE_UNBOUNDED_INT,
            span,
            "secret-dependent `int` operation inside `@cryptosafe` is not statically proved to fit \
                within 64 bits",
        ));
    }
}

fn collect_offender_spans(
    ctx: &CryptoCtx<'_>,
    scan: &CryptoScan,
    expr_bounds: &DenseMap<u32, IntBound>,
    ordered: &[ExprId],
) -> Vec<Span> {
    let mut sec_memo: DenseMap<u32, u64> = DenseMap::new();
    let mut reported: FastHashSet<ExprId> = FastHashSet::default();
    let mut spans = Vec::new();
    let mut kids = Vec::new();
    for &eid in ordered {
        if ctx.env.effects.dead_branches.is_branch_dead(eid)
            || !is_checked_int_op(ctx.ast, ctx.interner, eid)
            || !expr_is_int_carrier(ctx.env, eid)
        {
            continue;
        }
        let cs_mask = scan.cryptosafe_exprs.get(&eid).copied().unwrap_or(0);
        if expr_bounds.get(eid.0).copied() != Some(IntBound::Top)
            || (expr_secret_mask(ctx.ast, ctx.resolved, scan, eid, &mut sec_memo) & cs_mask) == 0
        {
            continue;
        }
        kids.clear();
        push_bound_children(ctx.ast, eid, &mut kids);
        let child_hit = kids.iter().any(|k| reported.contains(k));
        reported.insert(eid);
        if !child_hit {
            spans.push(ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic));
        }
    }
    spans
}

impl WidthEval<'_> {
    fn eval_root(&mut self, root: ExprId) {
        if self.memo.contains_key(root.0) {
            return;
        }
        enum Step {
            Visit(ExprId),
            Finish(ExprId),
            FinishDef(DefId, ExprId),
        }
        let mut stack = vec![Step::Visit(root)];
        let mut active: FastHashSet<DefId> = FastHashSet::default();
        let mut kids = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(eid) => {
                    if self.memo.contains_key(eid.0) {
                        continue;
                    }
                    stack.push(Step::Finish(eid));
                    if let Some(Expr::Name(_)) = self.ctx.ast.expr(eid)
                        && let Some(Resolution::Single(d)) = self.ctx.resolved.expr_resolution(eid)
                        && !self.def_bounds.contains_key(d)
                        && let Some(&rhs) = self.bind_map.get(d)
                        && active.insert(*d)
                    {
                        stack.push(Step::FinishDef(*d, rhs));
                        stack.push(Step::Visit(rhs));
                        continue;
                    }
                    kids.clear();
                    push_bound_children(self.ctx.ast, eid, &mut kids);
                    for &k in &kids {
                        if !self.memo.contains_key(k.0) {
                            stack.push(Step::Visit(k));
                        }
                    }
                }
                Step::FinishDef(def_id, rhs) => {
                    active.remove(&def_id);
                    let rhs_b = self.memo.get(rhs.0).copied().unwrap_or(IntBound::Top);
                    let ty_b = def_type_bound(self.ctx.env, def_id);
                    self.def_bounds.insert(def_id, rhs_b.meet(ty_b));
                }
                Step::Finish(eid) => {
                    let b = self.compute_expr(eid);
                    let _ = self.memo.insert(eid.0, b);
                }
            }
        }
    }

    fn compute_expr(&self, eid: ExprId) -> IntBound {
        let get = |id: ExprId| self.memo.get(id.0).copied().unwrap_or(IntBound::Top);
        let ty_b = self
            .ctx
            .env
            .expr_types
            .get(eid.0)
            .copied()
            .map_or(IntBound::Top, |t| type_bound(self.ctx.env, t));
        let raw = match self.ctx.ast.expr(eid) {
            Some(Expr::Int(_)) => eval_const_int(self.ctx.ast, self.ctx.interner, eid)
                .and_then(|v| v.to_i64())
                .map_or(IntBound::Top, |n| IntBound::Fin(n, n)),
            Some(Expr::Name(_)) => match self.ctx.resolved.expr_resolution(eid) {
                Some(Resolution::Single(d)) => self
                    .def_bounds
                    .get(d)
                    .copied()
                    .unwrap_or_else(|| def_type_bound(self.ctx.env, *d)),
                _ => IntBound::Top,
            },
            Some(Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            }) => match get(*operand) {
                IntBound::Fin(lo, hi) => hi
                    .checked_neg()
                    .zip(lo.checked_neg())
                    .map_or(IntBound::Top, |(nlo, nhi)| IntBound::Fin(nlo, nhi)),
                IntBound::Top => IntBound::Top,
            },
            Some(Expr::Binary { op, lhs, rhs }) => eval_bin_bound(*op, get(*lhs), get(*rhs)),
            Some(Expr::Call { callee, args }) => {
                eval_call_bound(self.ctx.ast, self.ctx.interner, &self.memo, *callee, args)
            }
            Some(Expr::Block { tail: Some(t), .. }) => get(*t),
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => else_branch.map_or_else(|| get(*then_branch), |e| get(*then_branch).join(get(e))),
            Some(Expr::Match { arms, .. }) => join_bounds(arms.iter().map(|a| a.body), &self.memo),
            Some(Expr::Else { expr, arms }) => {
                if arms.is_empty() {
                    get(*expr)
                } else {
                    get(*expr).join(join_bounds(arms.iter().map(|a| a.body), &self.memo))
                }
            }
            Some(
                Expr::Annotated { expr, .. }
                | Expr::WithFacet { base: expr, .. }
                | Expr::Without { base: expr, .. },
            ) => get(*expr),
            _ => IntBound::Top,
        };
        if raw == IntBound::Top && is_checked_int_op(self.ctx.ast, self.ctx.interner, eid) {
            IntBound::Top
        } else {
            raw.meet(ty_b)
        }
    }
}

fn push_bound_children(ast: &AstArena, eid: ExprId, out: &mut Vec<ExprId>) {
    match ast.expr(eid) {
        Some(Expr::Block { tail: Some(t), .. }) => out.push(*t),
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            out.push(*then_branch);
            if let Some(eb) = else_branch {
                out.push(*eb);
            }
        }
        Some(Expr::Match { arms, .. }) => out.extend(arms.iter().map(|a| a.body)),
        Some(Expr::Else { expr, arms }) => {
            out.push(*expr);
            out.extend(arms.iter().map(|a| a.body));
        }
        Some(
            Expr::Unary { operand, .. }
            | Expr::Annotated { expr: operand, .. }
            | Expr::WithFacet { base: operand, .. }
            | Expr::Without { base: operand, .. },
        ) => out.push(*operand),
        Some(Expr::Binary { lhs, rhs, .. }) => {
            out.push(*lhs);
            out.push(*rhs);
        }
        Some(Expr::Call { args, .. }) => out.extend(args.iter().filter_map(|a| a.value)),
        _ => {}
    }
}

fn join_bounds(mut iter: impl Iterator<Item = ExprId>, memo: &DenseMap<u32, IntBound>) -> IntBound {
    let Some(first) = iter.next() else {
        return IntBound::Top;
    };
    let mut acc = memo.get(first.0).copied().unwrap_or(IntBound::Top);
    for eid in iter {
        acc = acc.join(memo.get(eid.0).copied().unwrap_or(IntBound::Top));
    }
    acc
}

fn is_checked_int_op(ast: &AstArena, interner: &Interner, eid: ExprId) -> bool {
    match ast.expr(eid) {
        Some(Expr::Binary { op, .. }) => matches!(
            op,
            BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::IntDiv
                | BinOp::Mod
                | BinOp::Pow
        ),
        Some(Expr::Unary {
            op: UnaryOp::Neg, ..
        }) => true,
        Some(Expr::Call { callee, .. }) => matches!(
            ast.expr(*callee),
            Some(Expr::Name(sym)) if matches!(
                interner.resolve(*sym),
                Some("bitAnd" | "bitOr" | "bitXor" | "shl" | "shr")
            )
        ),
        _ => false,
    }
}

fn expr_is_int_carrier(env: &TypeEnv, eid: ExprId) -> bool {
    let Some(tid) = env.expr_types.get(eid.0).copied() else {
        return true;
    };
    match env.arena.get(tid) {
        Some(TypeNode::Int(_)) => true,
        Some(TypeNode::Union(parts)) => parts
            .iter()
            .any(|&p| matches!(env.arena.get(p), Some(TypeNode::Int(_)))),
        _ => false,
    }
}
