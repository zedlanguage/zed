//! Intermediate cost metrics (`DerivedCost`) and sound symbolic size extraction
//! for expressions, ranges, and collection pipelines (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, RangeKind};

use crate::lit::eval_const_int;

use super::annot::SizeScope;
use super::expr::{CostExpr, SizeVar};

/// Intermediate derived `(W_lb, W_ub, D_ub, alloc, stack, fused)` metrics for one AST node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DerivedCost {
    pub(super) work_lb: CostExpr,
    pub(super) work_ub: CostExpr,
    pub(super) depth_ub: CostExpr,
    pub(super) alloc_bytes_ub: CostExpr,
    pub(super) stack_bytes_ub: u64,
    pub(super) fused: bool,
    pub(super) is_lazy_stream: bool,
    pub(super) materialized: bool,
    pub(super) stream_size: Option<CostExpr>,
}

impl DerivedCost {
    pub(super) fn unit() -> Self {
        Self {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(1),
            depth_ub: CostExpr::constant(1),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 8,
            fused: true,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        }
    }

    pub(super) fn zero_cost() -> Self {
        Self {
            work_lb: CostExpr::zero(),
            work_ub: CostExpr::zero(),
            depth_ub: CostExpr::zero(),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 0,
            fused: true,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        }
    }

    pub(super) fn unbounded() -> Self {
        Self {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::Unbounded,
            depth_ub: CostExpr::Unbounded,
            alloc_bytes_ub: CostExpr::Unbounded,
            stack_bytes_ub: u64::MAX,
            fused: false,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        }
    }

    pub(super) fn seq(&self, next: &Self) -> Self {
        Self {
            work_lb: self.work_lb.add(&next.work_lb),
            work_ub: self.work_ub.add(&next.work_ub),
            depth_ub: self.depth_ub.add(&next.depth_ub),
            alloc_bytes_ub: self.alloc_bytes_ub.add(&next.alloc_bytes_ub),
            stack_bytes_ub: self.stack_bytes_ub.max(next.stack_bytes_ub),
            fused: self.fused && next.fused,
            is_lazy_stream: next.is_lazy_stream,
            materialized: next.materialized,
            stream_size: next.stream_size.clone(),
        }
    }

    pub(super) fn par_op(&self, other: &Self) -> Self {
        let one = CostExpr::constant(1);
        Self {
            work_lb: self.work_lb.add(&other.work_lb).add(&one),
            work_ub: self.work_ub.add(&other.work_ub).add(&one),
            depth_ub: self.depth_ub.max_join(&other.depth_ub).add(&one),
            alloc_bytes_ub: self.alloc_bytes_ub.add(&other.alloc_bytes_ub),
            stack_bytes_ub: self.stack_bytes_ub.max(other.stack_bytes_ub).max(8),
            fused: self.fused && other.fused,
            is_lazy_stream: false,
            materialized: false,
            stream_size: None,
        }
    }

    pub(super) fn branch_join(&self, other: &Self) -> Self {
        Self {
            work_lb: self.work_lb.min_join(&other.work_lb),
            work_ub: self.work_ub.max_join(&other.work_ub),
            depth_ub: self.depth_ub.max_join(&other.depth_ub),
            alloc_bytes_ub: self.alloc_bytes_ub.max_join(&other.alloc_bytes_ub),
            stack_bytes_ub: self.stack_bytes_ub.max(other.stack_bytes_ub),
            fused: self.fused && other.fused,
            is_lazy_stream: self.is_lazy_stream && other.is_lazy_stream,
            materialized: self.materialized || other.materialized,
            stream_size: match (&self.stream_size, &other.stream_size) {
                (Some(a), Some(b)) => Some(a.max_join(b)),
                _ => None,
            },
        }
    }

    pub(super) fn array_alloc_bytes(len: &CostExpr) -> CostExpr {
        CostExpr::constant(24).add(&len.mul(&CostExpr::constant(8)))
    }
}

/// Extracts a sound symbolic upper-bound size expression for a range, collection, or integer expr.
pub(super) fn size_expr_of(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    scope: &mut SizeScope,
) -> CostExpr {
    size_expr_bounded(ast, interner, eid, scope, 0)
}

/// Returns the exact statically known element count of `eid` iff `eid` is a
/// constant-endpoint range or array literal (safe for `work_lb`).
pub(super) fn exact_const_iter_len(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
) -> Option<u64> {
    match ast.expr(eid)? {
        Expr::Array(xs) => Some(xs.len() as u64),
        Expr::Range {
            start,
            kind,
            end: Some(hi_id),
        } => {
            let lo = eval_const_int(ast, interner, *start)?;
            let hi = eval_const_int(ast, interner, *hi_id)?;
            let extra = u64::from(matches!(kind, RangeKind::Through));
            let diff = hi.sub(&lo).add(&Int::from(extra));
            if diff.is_negative() {
                Some(0)
            } else {
                diff.to_u64()
            }
        }
        _ => None,
    }
}

pub(super) fn size_of_name(sym: SymId, scope: &SizeScope) -> CostExpr {
    if let Some(a) = scope.local_aliases.get(&sym) {
        return a.clone();
    }
    if let Some(&idx) = scope.param_idx.get(&sym) {
        let sv = if scope.param_is_coll.get(&idx).copied().unwrap_or(false) {
            SizeVar::Len(idx)
        } else {
            SizeVar::Param(idx)
        };
        return CostExpr::var(sv);
    }
    CostExpr::Unbounded
}

pub(super) fn is_proven_nonneg(ast: &AstArena, interner: &Interner, eid: ExprId) -> bool {
    if let Some(c) = eval_const_int(ast, interner, eid) {
        return !c.is_negative();
    }
    match ast.expr(eid) {
        Some(Expr::ReadFacet { facet, .. }) => {
            matches!(interner.resolve(*facet), Some("len" | "card" | "count"))
        }
        Some(Expr::Array(_)) => true,
        _ => false,
    }
}

fn size_expr_bounded(
    ast: &AstArena,
    interner: &Interner,
    mut eid: ExprId,
    scope: &mut SizeScope,
    depth: u8,
) -> CostExpr {
    if depth > 32 {
        return CostExpr::Unbounded;
    }
    while let Some(Expr::MethodCall {
        receiver, method, ..
    }) = ast.expr(eid)
        && matches!(
            interner.resolve(*method),
            Some("map" | "filter" | "rev" | "collect" | "toArray" | "sort" | "sortBy")
        )
    {
        eid = *receiver;
    }
    let Some(expr) = ast.expr(eid) else {
        return CostExpr::Unbounded;
    };
    if let Some(iv) = eval_const_int(ast, interner, eid) {
        return iv.to_u64().map_or(CostExpr::Unbounded, CostExpr::constant);
    }
    match expr {
        Expr::Name(sym) => size_of_name(*sym, scope),
        Expr::Field { receiver, field } => {
            if let Some(Expr::Name(psym)) = ast.expr(*receiver)
                && let Some(&idx) = scope.param_idx.get(psym)
            {
                return CostExpr::var(scope.intern_field_size(idx, *field));
            }
            CostExpr::Unbounded
        }
        Expr::ReadFacet { receiver, facet } => {
            size_of_read_facet(ast, interner, *receiver, *facet, scope)
        }
        Expr::Range { start, kind, end } => {
            range_trip_count(ast, interner, *start, *kind, *end, scope)
        }
        Expr::Array(xs) => CostExpr::constant(xs.len() as u64),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => size_expr_bounded(ast, interner, *lhs, scope, depth + 1).add(&size_expr_bounded(
            ast,
            interner,
            *rhs,
            scope,
            depth + 1,
        )),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => size_expr_bounded(ast, interner, *lhs, scope, depth + 1).mul(&size_expr_bounded(
            ast,
            interner,
            *rhs,
            scope,
            depth + 1,
        )),
        _ => CostExpr::Unbounded,
    }
}

fn size_of_read_facet(
    ast: &AstArena,
    interner: &Interner,
    receiver: ExprId,
    facet: SymId,
    scope: &mut SizeScope,
) -> CostExpr {
    let fname = interner.resolve(facet).unwrap_or("");
    if !matches!(fname, "len" | "card" | "count") {
        return CostExpr::Unbounded;
    }
    match ast.expr(receiver) {
        Some(Expr::Name(psym)) => scope
            .param_idx
            .get(psym)
            .map_or(CostExpr::Unbounded, |&idx| {
                CostExpr::var(if fname == "card" {
                    SizeVar::Card(idx)
                } else {
                    SizeVar::Len(idx)
                })
            }),
        Some(Expr::Field { receiver: b, field }) => {
            if let Some(Expr::Name(psym)) = ast.expr(*b)
                && let Some(&idx) = scope.param_idx.get(psym)
            {
                return CostExpr::var(scope.intern_field_size(idx, *field));
            }
            CostExpr::Unbounded
        }
        _ => CostExpr::Unbounded,
    }
}

fn range_trip_count(
    ast: &AstArena,
    interner: &Interner,
    start: ExprId,
    kind: RangeKind,
    end: Option<ExprId>,
    scope: &mut SizeScope,
) -> CostExpr {
    let Some(hi_id) = end else {
        return CostExpr::Unbounded;
    };
    let extra: u64 = u64::from(matches!(kind, RangeKind::Through));
    if let (Some(lo), Some(hi)) = (
        eval_const_int(ast, interner, start),
        eval_const_int(ast, interner, hi_id),
    ) {
        let diff = hi.sub(&lo).add(&Int::from(extra));
        return if diff.is_negative() {
            CostExpr::zero()
        } else {
            diff.to_u64()
                .map_or(CostExpr::Unbounded, CostExpr::constant)
        };
    }
    let hi_sz = size_expr_of(ast, interner, hi_id, scope);
    if hi_sz.is_unbounded() {
        return CostExpr::Unbounded;
    }
    if let Some(lo) = eval_const_int(ast, interner, start) {
        if lo.is_negative() {
            let Some(addend) = lo.neg().to_u64().and_then(|v| v.checked_add(extra)) else {
                return CostExpr::Unbounded;
            };
            return hi_sz.add(&CostExpr::constant(addend));
        }
        return if extra == 0 || lo >= Int::one() {
            hi_sz
        } else {
            hi_sz.add(&CostExpr::constant(1))
        };
    }
    if is_proven_nonneg(ast, interner, start) {
        if extra == 0 {
            hi_sz
        } else {
            hi_sz.add(&CostExpr::constant(1))
        }
    } else {
        CostExpr::Unbounded
    }
}
