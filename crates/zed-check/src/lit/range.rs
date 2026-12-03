//! Constant range-bound evaluation, pre-signature top-level constant seeding,
//! and exact integer / IEEE-754 floating-point range refinement lowering
//! (`[lo..=hi]`, `[lo..<hi]`, `[lo..]`).

use zed_diag::DiagDoc;
use zed_domains::{Bound, CanonFloat, FloatInterval, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, RangeKind, UnaryOp};
use zed_types::{FloatDomain, FloatKind, TypeId, TypeNode};

use crate::diag::E_INVALID_RANGE;
use crate::env::TypeEnv;
use crate::lit::{
    eval_float_bin, float_singleton_domain, parse_int_lexeme, round_decimal_float, round_float,
    round_int_float, split_float_suffix,
};

/// Packed AST bounds for [`lower_range_refinement`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct RangeSpec {
    pub(crate) base: TypeId,
    pub(crate) low: Option<ExprId>,
    pub(crate) kind: RangeKind,
    pub(crate) high: Option<ExprId>,
    pub(crate) span: Span,
}

#[derive(Clone)]
enum ConstVal {
    Int(Int),
    Float(f64, FloatKind),
}

/// Pre-seeds single-target unannotated top-level numeric constant bindings
/// (`MAX = 10; HI = 1.0;`) into `env.def_types` before Pass 1 type lowering so
/// range refinements (`int[0..=MAX]`, `f64[0.0..<HI]`) see constant bounds
/// regardless of declaration order.
pub(crate) fn seed_const_bind_defs(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut bind_exprs: FastHashMap<DefId, ExprId> = FastHashMap::default();
    let mut order: Vec<DefId> = Vec::new();
    for &raw_id in top_decls {
        let mut decl_id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
            decl_id = *decl;
        }
        if let Some(Decl::Bind {
            targets,
            ty: None,
            value,
            ..
        }) = ast.decl(decl_id)
            && targets.len() == 1
            && let Some(def_id) = resolved.decl_def(decl_id)
        {
            bind_exprs.insert(def_id, *value);
            order.push(def_id);
        }
    }
    if order.is_empty() {
        return;
    }
    let ctx = ConstEvalCtx {
        env: None,
        ast,
        resolved,
        interner,
        target_float: None,
    };
    let mut memo: FastHashMap<DefId, Option<ConstVal>> = FastHashMap::default();
    for def_id in order {
        let seed = SeedState {
            binds: &bind_exprs,
            memo: &mut memo,
        };
        if let Some(val) = eval_const_expr(&ctx, Some(seed), bind_exprs[&def_id], Some(def_id)) {
            let ty = match val {
                ConstVal::Int(n) => env.arena.int_singleton(n),
                ConstVal::Float(v, kind) => env.arena.float(float_singleton_domain(v, kind)),
            };
            env.set_def_type(def_id, ty);
        }
    }
}

/// Refines a lowered integer or float base type by a constant `[lo..=hi]` / `[lo..<hi]` range.
pub(crate) fn lower_range_refinement(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    spec: RangeSpec,
) -> TypeId {
    match env.arena.get(spec.base).cloned() {
        Some(TypeNode::Int(_)) => lower_int_range(env, ast, resolved, interner, spec),
        Some(TypeNode::Float(fd)) => {
            lower_float_range(env, ast, resolved, interner, spec, fd.kind())
        }
        _ => invalid_range_error(
            env,
            spec.span,
            "range refinement base must be `int` or a floating-point type",
        ),
    }
}

fn bound_expr(ast: &AstArena, expr: Option<ExprId>) -> Option<ExprId> {
    expr.filter(|&e| !matches!(ast.expr(e), Some(Expr::Error)))
}

fn lower_int_range(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    spec: RangeSpec,
) -> TypeId {
    let ctx = ConstEvalCtx {
        env: Some(env),
        ast,
        resolved,
        interner,
        target_float: None,
    };
    let lo = match bound_expr(ast, spec.low) {
        None => Bound::NegInf,
        Some(e) => match eval_range_int(&ctx, e) {
            Some(v) => Bound::Finite(v),
            None => {
                return invalid_range_error(
                    env,
                    spec.span,
                    "integer range lower bound must be a compile-time integer constant",
                );
            }
        },
    };
    let hi = match (spec.kind, bound_expr(ast, spec.high)) {
        (RangeKind::Open, _) | (_, None) => Bound::PosInf,
        (RangeKind::Through | RangeKind::Below, Some(e)) => {
            let Some(v) = eval_range_int(&ctx, e) else {
                return invalid_range_error(
                    env,
                    spec.span,
                    "integer range upper bound must be a compile-time integer constant",
                );
            };
            Bound::Finite(if spec.kind == RangeKind::Below {
                v.sub(&Int::one())
            } else {
                v
            })
        }
    };
    let iv = Interval::closed(lo, hi);
    if iv.is_empty() {
        return invalid_range_error(env, spec.span, "empty or inverted integer range refinement");
    }
    let range_ty = env.arena.int_interval(iv);
    env.arena.inter([spec.base, range_ty])
}

fn lower_float_range(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    spec: RangeSpec,
    fkind: FloatKind,
) -> TypeId {
    let ctx = ConstEvalCtx {
        env: Some(env),
        ast,
        resolved,
        interner,
        target_float: Some(fkind),
    };
    let lo = if let Some(e) = bound_expr(ast, spec.low) {
        let Some(v) = eval_range_f64(&ctx, e) else {
            return invalid_range_error(
                env,
                spec.span,
                "floating-point range lower bound must be a compile-time numeric constant",
            );
        };
        Some(v)
    } else {
        None
    };
    let hi = match (spec.kind, bound_expr(ast, spec.high)) {
        (RangeKind::Open, _) | (_, None) => None,
        (RangeKind::Through | RangeKind::Below, Some(e)) => {
            let Some(v) = eval_range_f64(&ctx, e) else {
                return invalid_range_error(
                    env,
                    spec.span,
                    "floating-point range upper bound must be a compile-time numeric constant",
                );
            };
            Some(v)
        }
    };
    let range_ty = env.arena.float(build_float_range(fkind, spec.kind, lo, hi));
    if range_ty == env.arena.never {
        return invalid_range_error(
            env,
            spec.span,
            "empty or inverted floating-point range refinement",
        );
    }
    env.arena.inter([spec.base, range_ty])
}

fn invalid_range_error(env: &mut TypeEnv, span: Span, msg: &str) -> TypeId {
    env.push_diag(DiagDoc::error(E_INVALID_RANGE, span, msg));
    env.arena.never
}

struct ConstEvalCtx<'a> {
    env: Option<&'a TypeEnv>,
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    target_float: Option<FloatKind>,
}

fn eval_range_int(ctx: &ConstEvalCtx<'_>, root: ExprId) -> Option<Int> {
    match eval_const_expr(ctx, None, root, None)? {
        ConstVal::Int(n) => Some(n),
        ConstVal::Float(_, _) => None,
    }
}

fn eval_range_f64(ctx: &ConstEvalCtx<'_>, root: ExprId) -> Option<f64> {
    match eval_const_expr(ctx, None, root, None)? {
        ConstVal::Float(v, _) => Some(v),
        ConstVal::Int(n) => Some(round_int_float(
            &n,
            ctx.target_float.unwrap_or(FloatKind::F64),
        )),
    }
}

enum EvalStep {
    Def(DefId),
    FinishDef(DefId),
    Expr(ExprId),
    Neg,
    Bin(BinOp),
}

struct SeedState<'a> {
    binds: &'a FastHashMap<DefId, ExprId>,
    memo: &'a mut FastHashMap<DefId, Option<ConstVal>>,
}

fn eval_const_expr(
    ctx: &ConstEvalCtx<'_>,
    mut seed: Option<SeedState<'_>>,
    root_expr: ExprId,
    root_def: Option<DefId>,
) -> Option<ConstVal> {
    let mut visiting: FastHashSet<DefId> = FastHashSet::default();
    let mut work = match root_def {
        Some(d) => vec![EvalStep::Def(d)],
        None => vec![EvalStep::Expr(root_expr)],
    };
    let mut vals: Vec<Option<ConstVal>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            EvalStep::Def(d) => {
                if let Some(s) = seed.as_ref() {
                    if let Some(cached) = s.memo.get(&d) {
                        vals.push(cached.clone());
                    } else if !visiting.insert(d) {
                        vals.push(None);
                    } else if let Some(&eid) = s.binds.get(&d) {
                        work.push(EvalStep::FinishDef(d));
                        work.push(EvalStep::Expr(eid));
                    } else {
                        visiting.remove(&d);
                        vals.push(None);
                    }
                } else {
                    vals.push(None);
                }
            }
            EvalStep::FinishDef(d) => {
                visiting.remove(&d);
                if let Some(s) = seed.as_mut() {
                    s.memo.insert(d, vals.last().cloned().flatten());
                }
            }
            EvalStep::Expr(eid) => step_const_expr(ctx, seed.is_some(), eid, &mut work, &mut vals),
            EvalStep::Neg => {
                let top = vals.pop().flatten().map(|v| match v {
                    ConstVal::Int(n) => ConstVal::Int(n.neg()),
                    ConstVal::Float(x, k) => ConstVal::Float(-x, k),
                });
                vals.push(top);
            }
            EvalStep::Bin(op) => {
                let rhs = vals.pop().flatten();
                let lhs = vals.pop().flatten();
                vals.push(eval_const_bin(op, lhs, rhs));
            }
        }
    }
    vals.pop().flatten()
}

fn step_const_expr(
    ctx: &ConstEvalCtx<'_>,
    seed_mode: bool,
    eid: ExprId,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<Option<ConstVal>>,
) {
    match ctx.ast.expr(eid) {
        Some(Expr::Int(s)) => vals.push(
            ctx.interner
                .resolve(*s)
                .and_then(|t| parse_int_lexeme(t, false))
                .map(ConstVal::Int),
        ),
        Some(Expr::Float(s)) => vals.push(ctx.interner.resolve(*s).and_then(|t| {
            let clean = t.replace('_', "");
            let (num_str, explicit) = split_float_suffix(&clean);
            let eff = explicit.or(ctx.target_float).unwrap_or(FloatKind::F64);
            let x = round_decimal_float(num_str, false, eff)?;
            (!x.is_nan()).then_some(ConstVal::Float(x, eff))
        })),
        Some(Expr::Name(_)) => match ctx.resolved.expr_resolution(eid) {
            Some(Resolution::Single(d)) if seed_mode => work.push(EvalStep::Def(*d)),
            Some(Resolution::Single(d)) => {
                vals.push(ctx.env.and_then(|e| singleton_const_from_env(e, *d)));
            }
            _ => vals.push(None),
        },
        Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) => {
            work.push(EvalStep::Neg);
            work.push(EvalStep::Expr(*operand));
        }
        Some(Expr::Binary { op, lhs, rhs })
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
        {
            work.push(EvalStep::Bin(*op));
            work.push(EvalStep::Expr(*rhs));
            work.push(EvalStep::Expr(*lhs));
        }
        _ => vals.push(None),
    }
}

fn singleton_const_from_env(env: &TypeEnv, def_id: DefId) -> Option<ConstVal> {
    let ty = env.effective_type(def_id)?;
    match env.arena.get(ty)? {
        TypeNode::Int(dom) => match dom.interval() {
            Interval::Range {
                lo: Bound::Finite(a),
                hi: Bound::Finite(b),
            } if a == b => Some(ConstVal::Int(a.clone())),
            _ => None,
        },
        TypeNode::Float(fd) => singleton_float_const(*fd),
        _ => None,
    }
}

fn singleton_iv_f64<F: CanonFloat>(iv: FloatInterval<F>) -> Option<f64> {
    iv.bounds()
        .filter(|(a, b)| a == b && !iv.may_nan())
        .map(|(a, _)| a.to_f64())
}

fn singleton_float_const(fd: FloatDomain) -> Option<ConstVal> {
    let (v, kind) = match fd {
        FloatDomain::F64(iv) => (singleton_iv_f64(iv)?, FloatKind::F64),
        FloatDomain::F32(iv) => (singleton_iv_f64(iv)?, FloatKind::F32),
        FloatDomain::F16(iv) => (singleton_iv_f64(iv)?, FloatKind::F16),
        FloatDomain::Bf16(iv) => (singleton_iv_f64(iv)?, FloatKind::Bf16),
    };
    Some(ConstVal::Float(v, kind))
}

fn eval_const_bin(op: BinOp, lhs: Option<ConstVal>, rhs: Option<ConstVal>) -> Option<ConstVal> {
    match (lhs?, rhs?) {
        (ConstVal::Int(a), ConstVal::Int(b)) => match op {
            BinOp::Add => Some(ConstVal::Int(a.add(&b))),
            BinOp::Sub => Some(ConstVal::Int(a.sub(&b))),
            BinOp::Mul => Some(ConstVal::Int(a.mul(&b))),
            _ => None,
        },
        (a, b) => {
            let kind = match (&a, &b) {
                (ConstVal::Float(_, k1), ConstVal::Float(_, k2)) if k1 == k2 => *k1,
                (ConstVal::Float(_, k), ConstVal::Int(_))
                | (ConstVal::Int(_), ConstVal::Float(_, k)) => *k,
                _ => return None,
            };
            let fa = match a {
                ConstVal::Float(x, _) => round_float(x, kind),
                ConstVal::Int(n) => round_int_float(&n, kind),
            };
            let fb = match b {
                ConstVal::Float(x, _) => round_float(x, kind),
                ConstVal::Int(n) => round_int_float(&n, kind),
            };
            let res = eval_float_bin(op, fa, fb, kind)?;
            (!res.is_nan()).then_some(ConstVal::Float(res, kind))
        }
    }
}

fn build_float_range(
    kind: FloatKind,
    range_kind: RangeKind,
    lo: Option<f64>,
    hi: Option<f64>,
) -> FloatDomain {
    let below = range_kind == RangeKind::Below && hi.is_some();
    let lo_v = lo.unwrap_or(f64::NEG_INFINITY);
    let hi_v = hi.unwrap_or(f64::INFINITY);
    match kind {
        FloatKind::F64 => FloatDomain::F64(float_iv_bounds(
            CanonF64::new(lo_v),
            CanonF64::new(hi_v),
            below,
            CanonF64::next_down,
        )),
        FloatKind::F32 => FloatDomain::F32(float_iv_bounds(
            CanonF32::new(lo_v as f32),
            CanonF32::new(hi_v as f32),
            below,
            CanonF32::next_down,
        )),
        FloatKind::F16 => FloatDomain::F16(float_iv_bounds(
            CanonF16::from_f64(lo_v),
            CanonF16::from_f64(hi_v),
            below,
            CanonF16::next_down,
        )),
        FloatKind::Bf16 => FloatDomain::Bf16(float_iv_bounds(
            CanonBf16::from_f64(lo_v),
            CanonBf16::from_f64(hi_v),
            below,
            CanonBf16::next_down,
        )),
    }
}

fn float_iv_bounds<F: CanonFloat>(
    lo: F,
    hi: F,
    below: bool,
    next_down: fn(F) -> F,
) -> FloatInterval<F> {
    let hi_adj = if below {
        let stepped = next_down(hi);
        if stepped == hi {
            return FloatInterval::empty();
        }
        stepped
    } else {
        hi
    };
    FloatInterval::closed(lo, hi_adj, false)
}
