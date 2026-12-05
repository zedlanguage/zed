//! Call, entrywise binary, and structured-matrix constructor dispatch helpers
//! for [`super::ast_eval`] with sound `O(rank)` local solving and cross-call
//! constraint recording (every function `<= 80` LOC).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::TensorShape;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId};

use crate::lit::eval_const_int;
use crate::tensor::ops::{EntrywiseOp, check_tensor_entrywise};
use crate::tensor::units::TensorType;

use super::E_LINALG_STRUCTURE_ERROR;
use super::ast_check::{AstLinalgType, extract_str_expr};
use super::ast_eval::LinalgEvalCtx;
use super::ast_unify::CallUnifierMap;
use super::contraction::{
    CheckedLinalgResult, check_batched_matmul, check_dot_op, check_frobenius_norm_op,
    check_hurwitz_cross, check_hurwitz_cross_exact, check_matvec, check_norm2_op, check_outer,
};
use super::einsum::{EinsumSpec, check_einsum};
use super::matrix_ops::{
    check_cholesky, check_det, check_inv_op, check_solve_op, check_trace, check_transpose,
};
use super::structure::{StructuredMatrixKind, closure_add};

pub(super) fn check_struct_ctor(
    ctx: &mut LinalgEvalCtx<'_>,
    structure: StructuredMatrixKind,
    arg_exprs: &[ExprId],
    arg_names: &[Option<String>],
    arg_vals: &[Option<AstLinalgType>],
    span: Span,
) -> Option<AstLinalgType> {
    let mut lbw = 1u16;
    let mut ubw = 1u16;
    let mut payload: Option<&AstLinalgType> = None;
    for (idx, (val, name_opt)) in arg_vals.iter().zip(arg_names).enumerate() {
        match name_opt.as_deref() {
            Some("lower_bw") => lbw = parse_nonneg_bw(ctx, arg_exprs[idx], "lower_bw", span),
            Some("upper_bw") => ubw = parse_nonneg_bw(ctx, arg_exprs[idx], "upper_bw", span),
            Some("diag" | "rows") | None if payload.is_none() => {
                payload = val.as_ref();
            }
            _ => {}
        }
    }
    let eff = match structure {
        StructuredMatrixKind::Banded { .. } => StructuredMatrixKind::Banded {
            lower_bw: lbw,
            upper_bw: ubw,
        },
        other => other,
    };
    let base = payload?;
    let tensor = build_structured_tensor(ctx, eff, base, span)?;
    Some(AstLinalgType::structured(tensor, eff))
}

fn parse_nonneg_bw(ctx: &mut LinalgEvalCtx<'_>, eid: ExprId, label: &str, span: Span) -> u16 {
    let Some(v) = eval_const_int(ctx.ast, ctx.interner, eid) else {
        return 1;
    };
    if let Some(n) = v.to_i64().filter(|&n| n >= 0) {
        u16::try_from(n).unwrap_or(u16::MAX)
    } else {
        ctx.report.diagnostics.push(DiagDoc::error(
            E_LINALG_STRUCTURE_ERROR,
            span,
            format!("`Banded` {label} must be a non-negative integer"),
        ));
        0
    }
}

fn build_structured_tensor(
    ctx: &mut LinalgEvalCtx<'_>,
    eff: StructuredMatrixKind,
    base: &AstLinalgType,
    span: Span,
) -> Option<TensorType> {
    let rank = base.tensor.shape.rank();
    if matches!(eff, StructuredMatrixKind::Diagonal { .. }) {
        if rank != 1 {
            ctx.report.diagnostics.push(DiagDoc::error(
                E_LINALG_STRUCTURE_ERROR,
                span,
                format!("`Diagonal` requires a rank-1 diagonal vector, found rank `{rank}`"),
            ));
            return None;
        }
        let ext = base.tensor.shape.axes[0].clone();
        return Some(TensorType {
            carrier: base.tensor.carrier,
            shape: TensorShape {
                axes: vec![ext.clone(), ext],
            },
            leaf_unit: base.tensor.leaf_unit.clone(),
            level_units: vec![base.tensor.level_units[0].clone(), None],
        });
    }
    if rank != 2 {
        ctx.report.diagnostics.push(DiagDoc::error(
            E_LINALG_STRUCTURE_ERROR,
            span,
            format!(
                "`{}` requires a rank-2 matrix payload, found rank `{rank}`",
                eff.as_str()
            ),
        ));
        return None;
    }
    let mut out = base.tensor.clone();
    if eff.requires_square() {
        let mut map = CallUnifierMap::new();
        let mut ta = map.remap_tensor(&base.tensor, &ctx.constraints.resolved_consts);
        let check = map
            .local
            .unify_size(0, &ta.shape.axes[0].extent, &ta.shape.axes[1].extent)
            .and_then(|()| map.local.solve());
        match check {
            Ok(sol) => {
                map.commit_solution(&sol, &mut ta, &mut ctx.constraints.resolved_consts);
                out = ta;
                ctx.constraints.record_eq(
                    ctx.unifier,
                    &base.tensor.shape.axes[0].extent,
                    &base.tensor.shape.axes[1].extent,
                    span,
                );
            }
            Err(err) => {
                ctx.report.diagnostics.push(DiagDoc::error(
                    E_LINALG_STRUCTURE_ERROR,
                    span,
                    format!("`{}` requires a square matrix: {err}", eff.as_str()),
                ));
                return None;
            }
        }
    }
    Some(out)
}

pub(super) fn dispatch_entrywise_binary(
    ctx: &mut LinalgEvalCtx<'_>,
    op: BinOp,
    lhs: &AstLinalgType,
    rhs: &AstLinalgType,
    span: Span,
) -> Result<AstLinalgType, Box<DiagDoc>> {
    let mut map = CallUnifierMap::new();
    let tl = map.remap_tensor(&lhs.tensor, &ctx.constraints.resolved_consts);
    let tr = map.remap_tensor(&rhs.tensor, &ctx.constraints.resolved_consts);
    let ew_op = if op == BinOp::Sub {
        EntrywiseOp::Sub
    } else {
        EntrywiseOp::Add
    };
    let mut tensor =
        check_tensor_entrywise(&mut map.local, ctx.env, ew_op, &tl, &tr, ctx.interner, span)?;
    map.commit_and_unmap(&mut tensor, &mut ctx.constraints.resolved_consts, span)?;
    ctx.constraints
        .record_entrywise_eqs(ctx.unifier, &lhs.tensor, &rhs.tensor, span);
    let structure = if op == BinOp::Sub
        && lhs.structure == StructuredMatrixKind::Spd
        && rhs.structure == StructuredMatrixKind::Spd
    {
        StructuredMatrixKind::Symmetric
    } else {
        closure_add(lhs.structure, rhs.structure)
    };
    Ok(AstLinalgType::structured(tensor, structure))
}

pub(super) fn dispatch_linalg_call(
    ctx: &mut LinalgEvalCtx<'_>,
    name: &str,
    arg_exprs: &[ExprId],
    args: &[Option<AstLinalgType>],
    span: Span,
) -> Option<Result<CheckedLinalgResult, Box<DiagDoc>>> {
    match name {
        "matmul" | "matvec" | "dot" | "outer" | "cross" | "cross3" | "cross7" | "solve" => {
            dispatch_binary_linalg(ctx, name, args, span)
        }
        "inv" | "cholesky" | "transpose" | "trace" | "det" | "norm2" | "frobeniusNorm" => {
            dispatch_unary_linalg(ctx, name, args, span)
        }
        "einsum" => dispatch_einsum_call(ctx, arg_exprs, args, span),
        _ => None,
    }
}

fn dispatch_binary_linalg(
    ctx: &mut LinalgEvalCtx<'_>,
    name: &str,
    args: &[Option<AstLinalgType>],
    span: Span,
) -> Option<Result<CheckedLinalgResult, Box<DiagDoc>>> {
    let a = args.first()?.as_ref()?;
    let b = args.get(1)?.as_ref()?;
    let mut map = CallUnifierMap::new();
    let ta = map.remap_tensor(&a.tensor, &ctx.constraints.resolved_consts);
    let tb = map.remap_tensor(&b.tensor, &ctx.constraints.resolved_consts);
    let res = match name {
        "matmul" => check_batched_matmul(
            &mut map.local,
            ctx.env,
            &ta,
            &tb,
            a.structure,
            b.structure,
            ctx.interner,
            span,
        ),
        "matvec" => check_matvec(
            &mut map.local,
            ctx.env,
            &ta,
            &tb,
            a.structure,
            ctx.interner,
            span,
        ),
        "dot" => check_dot_op(&mut map.local, ctx.env, &ta, &tb, ctx.interner, span),
        "outer" => check_outer(ctx.env, &ta, &tb, span),
        "cross" => check_hurwitz_cross(&mut map.local, ctx.env, &ta, &tb, ctx.interner, span),
        "cross3" => {
            check_hurwitz_cross_exact(&mut map.local, ctx.env, &ta, &tb, 3, ctx.interner, span)
        }
        "cross7" => {
            check_hurwitz_cross_exact(&mut map.local, ctx.env, &ta, &tb, 7, ctx.interner, span)
        }
        "solve" => check_solve_op(
            &mut map.local,
            ctx.env,
            &ta,
            &tb,
            a.structure,
            ctx.interner,
            span,
        ),
        _ => return None,
    };
    let mut checked = match res {
        Ok(c) => c,
        Err(d) => return Some(Err(d)),
    };
    if let Err(d) = map.commit_and_unmap(
        &mut checked.tensor,
        &mut ctx.constraints.resolved_consts,
        span,
    ) {
        return Some(Err(d));
    }
    ctx.constraints
        .record_binary_eqs(ctx.unifier, name, &a.tensor, &b.tensor, span);
    Some(Ok(checked))
}

fn dispatch_unary_linalg(
    ctx: &mut LinalgEvalCtx<'_>,
    name: &str,
    args: &[Option<AstLinalgType>],
    span: Span,
) -> Option<Result<CheckedLinalgResult, Box<DiagDoc>>> {
    let a = args.first()?.as_ref()?;
    let mut map = CallUnifierMap::new();
    let ta = map.remap_tensor(&a.tensor, &ctx.constraints.resolved_consts);
    let res = match name {
        "inv" if ta.shape.rank() > 0 => {
            check_inv_op(&mut map.local, ctx.env, &ta, a.structure, span)
        }
        "cholesky" => check_cholesky(
            &mut map.local,
            ctx.env,
            &ta,
            a.structure,
            ctx.interner,
            span,
        ),
        "transpose" => check_transpose(&ta, a.structure, span),
        "trace" => check_trace(
            &mut map.local,
            ctx.env,
            &ta,
            a.structure,
            ctx.interner,
            span,
        ),
        "det" => check_det(&mut map.local, ctx.env, &ta, a.structure, span),
        "norm2" => check_norm2_op(ctx.env, &ta, ctx.interner, span),
        "frobeniusNorm" => check_frobenius_norm_op(ctx.env, &ta, ctx.interner, span),
        _ => return None,
    };
    let mut checked = match res {
        Ok(c) => c,
        Err(d) => return Some(Err(d)),
    };
    if let Err(d) = map.commit_and_unmap(
        &mut checked.tensor,
        &mut ctx.constraints.resolved_consts,
        span,
    ) {
        return Some(Err(d));
    }
    ctx.constraints
        .record_unary_eqs(ctx.unifier, name, &a.tensor, span);
    Some(Ok(checked))
}

fn dispatch_einsum_call(
    ctx: &mut LinalgEvalCtx<'_>,
    arg_exprs: &[ExprId],
    args: &[Option<AstLinalgType>],
    span: Span,
) -> Option<Result<CheckedLinalgResult, Box<DiagDoc>>> {
    let spec_str = extract_str_expr(ctx.ast, *arg_exprs.first()?, ctx.interner)?;
    let spec = match EinsumSpec::parse(&spec_str, span) {
        Ok(s) => s,
        Err(d) => return Some(Err(d)),
    };
    let mut map = CallUnifierMap::new();
    let mut orig_ops = Vec::with_capacity(args.len().saturating_sub(1));
    let mut ops = Vec::with_capacity(args.len().saturating_sub(1));
    for a in args.iter().skip(1) {
        let t = &a.as_ref()?.tensor;
        orig_ops.push(t);
        ops.push(map.remap_tensor(t, &ctx.constraints.resolved_consts));
    }
    let mut checked = match check_einsum(&mut map.local, ctx.env, &spec, &ops, ctx.interner, span) {
        Ok(c) => c,
        Err(d) => return Some(Err(d)),
    };
    if let Err(d) = map.commit_and_unmap(
        &mut checked.tensor,
        &mut ctx.constraints.resolved_consts,
        span,
    ) {
        return Some(Err(d));
    }
    ctx.constraints
        .record_einsum_eqs(ctx.unifier, &spec, &orig_ops, span);
    Some(Ok(checked))
}
