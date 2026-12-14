//! Dense and `FixedRing(2)` family read interception (`try_enter_dense_family_read`)
//! and `ArrayGet` + `#notFound` bounds-guard lowering (`finish_dense_family_read`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{EdgeFact, PrimOp, ValueId};

use super::indexed_dense_ops::{emit_checked_1d_get, emit_checked_2d_get};
pub(super) use super::indexed_dense_ops::{emit_flat_2d_idx, emit_offset_idx};
use super::indexed_dense_scalar_lower::emit_scalar_ring_post_read;
use super::indexed_dense_scan::{HiSpec, expr_matches_hi};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::gen_check::boundary_expr::{RelativeOffset, classify_relative_offset};

/// Active or post-construction dense storage descriptor registered per family [`zed_resolve::DefId`].
#[derive(Clone, Debug)]
pub(crate) enum DenseFamilyEntry {
    RecFlat1D {
        buf: ValueId,
        lo0: i64,
        hi0_max: i64,
    },
    PostFlat1D {
        buf: ValueId,
        lo0: i64,
        hi0_v: ValueId,
        hi0_max: i64,
    },
    RecFlat2D {
        buf: ValueId,
        lo0: i64,
        lo1: i64,
        stride_v: ValueId,
        total_max: Option<i64>,
    },
    PostFlat2D {
        buf: ValueId,
        lo0: i64,
        hi0_v: ValueId,
        lo1: i64,
        hi1_v: ValueId,
        stride_v: ValueId,
        total_max: Option<i64>,
    },
    RecRing2 {
        i_sym: SymId,
        prev_row: ValueId,
        cur_row: ValueId,
        lo1: i64,
        hi1_max: i64,
    },
    PostRing2 {
        lo0: i64,
        hi0_spec: HiSpec,
        hi0_v: ValueId,
        hi0_max: i64,
        lo1: i64,
        hi1_spec: HiSpec,
        hi1_v: ValueId,
        hi1_max: i64,
        final_row: ValueId,
        last_col: Option<ValueId>,
    },
    /// In-recurrence `ScalarRing1D` registers: `regs[d - 1]` holds `f[i - d]`.
    RecScalarRing1D { i_sym: SymId, regs: Vec<ValueId> },
    /// Post-construction `ScalarRing1D` state answering only `f[hi]`.
    PostScalarRing1D {
        hi_spec: HiSpec,
        hi_v: ValueId,
        main_lo: i64,
        last: ValueId,
        bases: Vec<(i64, ValueId)>,
    },
}

/// Continuation mode for [`LowerStep::FinishDenseFamilyRead`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum DenseReadMode {
    Direct1D {
        arr: ValueId,
        lo: i64,
        hi_max: i64,
    },
    Checked1D {
        arr: ValueId,
        lo: i64,
        hi_v: ValueId,
        hi_max: i64,
    },
    Direct2D {
        buf: ValueId,
        lo0: i64,
        lo1: i64,
        stride_v: ValueId,
        total_max: Option<i64>,
    },
    Checked2D {
        buf: ValueId,
        lo0: i64,
        hi0_v: ValueId,
        lo1: i64,
        hi1_v: ValueId,
        stride_v: ValueId,
        total_max: Option<i64>,
    },
    /// Already-materialized value (scalar register or `ScalarRing1D` final read).
    Value {
        val: ValueId,
    },
}

/// Intercepts `Expr::Index` reads targeting any registered dense, `ScalarRing1D`,
/// or `FixedRing(2)` family.
pub(crate) fn try_enter_dense_family_read(
    ctx: &mut ZirLowerer<'_>,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> bool {
    if ctx.dense_families.is_empty() {
        return false;
    }
    let Expr::Index {
        receiver: inner_eid,
        index: c_expr,
    } = *expr
    else {
        return false;
    };
    if let Some(Expr::Index {
        receiver: base_eid,
        index: r_expr,
    }) = ctx.ast.expr(inner_eid)
        && let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(*base_eid)
        && let Some(entry) = ctx.dense_families.get(def_id).cloned()
    {
        return schedule_2d_dense_read(ctx, entry, (*r_expr, c_expr), fact, span, work);
    }
    if let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(inner_eid)
        && let Some(entry) = ctx.dense_families.get(def_id).cloned()
    {
        return schedule_1d_dense_read(ctx, entry, c_expr, fact, span, work);
    }
    false
}

/// Finishes [`LowerStep::FinishDenseFamilyRead`], emitting dense `ArrayGet`
/// (with `#notFound` bounds guard for post-construction reads).
pub(crate) fn finish_dense_family_read(
    ctx: &mut ZirLowerer<'_>,
    mode: DenseReadMode,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let reg = ctx.cur_region;
    let out = match mode {
        DenseReadMode::Value { val } => val,
        DenseReadMode::Direct1D { arr, lo, hi_max } => {
            let k_v = pop_val(vals);
            let idx = emit_offset_idx(ctx, reg, k_v, lo, hi_max, span);
            ctx.emit_prim(reg, PrimOp::ArrayGet, &[arr, idx], fact, span)
        }
        DenseReadMode::Checked1D {
            arr,
            lo,
            hi_v,
            hi_max,
        } => {
            let k_v = pop_val(vals);
            emit_checked_1d_get(ctx, reg, arr, k_v, (lo, hi_v, hi_max), &fact, span)
        }
        DenseReadMode::Direct2D {
            buf,
            lo0,
            lo1,
            stride_v,
            total_max,
        } => {
            let c_v = pop_val(vals);
            let r_v = pop_val(vals);
            let flat =
                emit_flat_2d_idx(ctx, reg, (r_v, c_v), (lo0, lo1, stride_v, total_max), span);
            ctx.emit_prim(reg, PrimOp::ArrayGet, &[buf, flat], fact, span)
        }
        DenseReadMode::Checked2D {
            buf,
            lo0,
            hi0_v,
            lo1,
            hi1_v,
            stride_v,
            total_max,
        } => {
            let c_v = pop_val(vals);
            let r_v = pop_val(vals);
            emit_checked_2d_get(
                ctx,
                reg,
                buf,
                (r_v, c_v),
                (lo0, hi0_v, lo1, hi1_v, stride_v, total_max),
                &fact,
                span,
            )
        }
    };
    vals.push(out);
}

fn schedule_1d_dense_read(
    ctx: &mut ZirLowerer<'_>,
    entry: DenseFamilyEntry,
    idx_expr: ExprId,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> bool {
    let mode = match entry {
        DenseFamilyEntry::RecFlat1D { buf, lo0, hi0_max } => DenseReadMode::Direct1D {
            arr: buf,
            lo: lo0,
            hi_max: hi0_max,
        },
        DenseFamilyEntry::PostFlat1D {
            buf,
            lo0,
            hi0_v,
            hi0_max,
        } => DenseReadMode::Checked1D {
            arr: buf,
            lo: lo0,
            hi_v: hi0_v,
            hi_max: hi0_max,
        },
        DenseFamilyEntry::RecScalarRing1D { i_sym, regs } => {
            let rel = classify_relative_offset(ctx.ast, ctx.interner, idx_expr, Some(i_sym));
            let RelativeOffset::NegativeLookback(d) = rel else {
                return false;
            };
            let Some(&val) = usize::try_from(d)
                .ok()
                .and_then(|d| d.checked_sub(1))
                .and_then(|j| regs.get(j))
            else {
                return false;
            };
            return push_value_read_step(val, fact, span, work);
        }
        DenseFamilyEntry::PostScalarRing1D {
            hi_spec,
            hi_v,
            main_lo,
            last,
            bases,
        } => {
            if !expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, idx_expr, hi_spec) {
                return false;
            }
            let val = emit_scalar_ring_post_read(ctx, (hi_v, main_lo, last), &bases, fact, span);
            return push_value_read_step(val, fact, span, work);
        }
        _ => return false,
    };
    push_1d_read_step(ctx, mode, idx_expr, fact, span, work);
    true
}

fn push_value_read_step(
    val: ValueId,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> bool {
    work.push(LowerStep::FinishDenseFamilyRead {
        mode: DenseReadMode::Value { val },
        fact: fact.clone(),
        span,
    });
    true
}

fn schedule_2d_dense_read(
    ctx: &mut ZirLowerer<'_>,
    entry: DenseFamilyEntry,
    (r_expr, c_expr): (ExprId, ExprId),
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> bool {
    match entry {
        DenseFamilyEntry::RecRing2 {
            i_sym,
            prev_row,
            cur_row,
            lo1,
            hi1_max,
        } => {
            let rel = classify_relative_offset(ctx.ast, ctx.interner, r_expr, Some(i_sym));
            let arr = match rel {
                RelativeOffset::NegativeLookback(1) => prev_row,
                RelativeOffset::ZeroOffset => cur_row,
                _ => return false,
            };
            push_1d_read_step(
                ctx,
                DenseReadMode::Direct1D {
                    arr,
                    lo: lo1,
                    hi_max: hi1_max,
                },
                c_expr,
                fact,
                span,
                work,
            );
            true
        }
        DenseFamilyEntry::PostRing2 {
            lo0,
            hi0_spec,
            hi0_v,
            hi0_max,
            lo1,
            hi1_spec,
            hi1_v,
            hi1_max,
            final_row,
            last_col,
        } => {
            if expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, r_expr, hi0_spec) {
                let mode = DenseReadMode::Checked1D {
                    arr: final_row,
                    lo: lo1,
                    hi_v: hi1_v,
                    hi_max: hi1_max,
                };
                push_1d_read_step(ctx, mode, c_expr, fact, span, work);
                true
            } else if expr_matches_hi(ctx.ast, ctx.resolved, ctx.interner, c_expr, hi1_spec)
                && let Some(col_arr) = last_col
            {
                let mode = DenseReadMode::Checked1D {
                    arr: col_arr,
                    lo: lo0,
                    hi_v: hi0_v,
                    hi_max: hi0_max,
                };
                push_1d_read_step(ctx, mode, r_expr, fact, span, work);
                true
            } else {
                false
            }
        }
        DenseFamilyEntry::RecFlat2D {
            buf,
            lo0,
            lo1,
            stride_v,
            total_max,
        } => {
            let mode = DenseReadMode::Direct2D {
                buf,
                lo0,
                lo1,
                stride_v,
                total_max,
            };
            push_2d_read_step(ctx, mode, (r_expr, c_expr), fact, span, work);
            true
        }
        DenseFamilyEntry::PostFlat2D {
            buf,
            lo0,
            hi0_v,
            lo1,
            hi1_v,
            stride_v,
            total_max,
        } => {
            let mode = DenseReadMode::Checked2D {
                buf,
                lo0,
                hi0_v,
                lo1,
                hi1_v,
                stride_v,
                total_max,
            };
            push_2d_read_step(ctx, mode, (r_expr, c_expr), fact, span, work);
            true
        }
        _ => false,
    }
}

fn push_1d_read_step(
    ctx: &mut ZirLowerer<'_>,
    mode: DenseReadMode,
    idx_expr: ExprId,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    work.push(LowerStep::FinishDenseFamilyRead {
        mode,
        fact: fact.clone(),
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(idx_expr));
}

fn push_2d_read_step(
    ctx: &mut ZirLowerer<'_>,
    mode: DenseReadMode,
    (r_expr, c_expr): (ExprId, ExprId),
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    work.push(LowerStep::FinishDenseFamilyRead {
        mode,
        fact: fact.clone(),
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(c_expr));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(r_expr));
}
