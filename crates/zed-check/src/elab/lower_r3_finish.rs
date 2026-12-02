//! Completion-step ZIR emission for `R3-02b2` ordered sequences, prefix scans,
//! and relational / `diff` / n-way / interval / range-algebra joins.

use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, EmptyLevelPolicy, PrimOp, ScanIdentity, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_r3_ops::{R3Step, SeqSliceMode};

/// Executes an [`R3Step`] completion frame inside [`crate::elab::lower_expr`].
pub(crate) fn run_r3_step(
    ctx: &mut ZirLowerer<'_>,
    step: R3Step,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let out = match step {
        R3Step::SeqSort { .. }
        | R3Step::SeqChunkBy { .. }
        | R3Step::SeqOrderedValues { .. }
        | R3Step::SeqFilter { .. } => emit_r3_seq_step(ctx, step, vals),
        R3Step::SeqSlice { .. } | R3Step::SeqSliceByKey { .. } => {
            emit_r3_seq_slice_step(ctx, step, vals)
        }
        R3Step::PrefixScan { .. }
        | R3Step::Join3 { .. }
        | R3Step::JoinDiff { .. }
        | R3Step::JoinNWay { .. } => emit_r3_scan_join_step(ctx, step, vals),
    };
    vals.push(out);
    Ok(())
}

fn emit_r3_seq_step(ctx: &mut ZirLowerer<'_>, step: R3Step, vals: &mut Vec<ValueId>) -> ValueId {
    match step {
        R3Step::SeqSort {
            flags,
            has_key_fn,
            fact,
            span,
        } => {
            let count = if has_key_fn { 2 } else { 1 };
            let args = drain_vals(vals, count);
            let fv = emit_i64_const(ctx, flags, span);
            let mut op_args = vec![args[0], fv];
            if has_key_fn {
                op_args.push(args[1]);
            }
            ctx.emit_prim(ctx.cur_region, PrimOp::SeqSort, &op_args, fact, span)
        }
        R3Step::SeqChunkBy { fact, span } => {
            let args = drain_vals(vals, 2);
            ctx.emit_prim(ctx.cur_region, PrimOp::SeqChunkBy, &args, fact, span)
        }
        R3Step::SeqOrderedValues { fact, span } => {
            let src = pop_val(vals);
            ctx.emit_prim(ctx.cur_region, PrimOp::SeqOrderedValues, &[src], fact, span)
        }
        R3Step::SeqFilter { is_set, fact, span } => {
            let args = drain_vals(vals, 2);
            let disc_fact = if is_set {
                fact.clone()
            } else {
                EdgeFact::typed(ZirType::Unknown)
            };
            let res = ctx.builder.emit_discard(
                ctx.cur_region,
                args[0],
                args[1],
                false,
                EmptyLevelPolicy::DropExplicit,
                None,
                disc_fact,
                span,
            );
            let disc = ctx.try_zir(res, (zed_zir::NodeId(0), ValueId(0))).1;
            if is_set {
                disc
            } else {
                ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::SeqOrderedValues,
                    &[disc],
                    fact,
                    span,
                )
            }
        }
        _ => pop_val(vals),
    }
}

fn emit_r3_seq_slice_step(
    ctx: &mut ZirLowerer<'_>,
    step: R3Step,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    match step {
        R3Step::SeqSlice { mode, fact, span } => {
            let args = drain_vals(vals, 2);
            let op_args = match mode {
                SeqSliceMode::Take => vec![args[0], emit_i64_const(ctx, 0, span), args[1]],
                SeqSliceMode::Drop => vec![args[0], args[1], emit_i64_const(ctx, i64::MAX, span)],
                SeqSliceMode::RangeArg => vec![
                    args[0],
                    args[1],
                    ctx.emit_const(
                        ctx.cur_region,
                        ConstVal::Unit,
                        EdgeFact::typed(ZirType::Unit),
                        span,
                    ),
                ],
            };
            ctx.emit_prim(ctx.cur_region, PrimOp::SeqSlice, &op_args, fact, span)
        }
        R3Step::SeqSliceByKey {
            flags,
            arg_count,
            fact,
            span,
        } => {
            let raw = drain_vals(vals, arg_count);
            let fv = emit_i64_const(ctx, flags, span);
            let mut op_args = Vec::with_capacity(arg_count + 1);
            op_args.push(raw[0]);
            op_args.push(fv);
            op_args.extend_from_slice(&raw[1..]);
            ctx.emit_prim(ctx.cur_region, PrimOp::SeqSliceByKey, &op_args, fact, span)
        }
        _ => pop_val(vals),
    }
}

fn emit_r3_scan_join_step(
    ctx: &mut ZirLowerer<'_>,
    step: R3Step,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    match step {
        R3Step::PrefixScan {
            flags,
            use_unit_step,
            has_explicit_init,
            synth_identity,
            fact,
            span,
        } => {
            let count = 1 + usize::from(!use_unit_step) + usize::from(has_explicit_init);
            let raw = drain_vals(vals, count);
            let mut idx = 1usize;
            let step_val = if use_unit_step {
                ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Unit,
                    EdgeFact::typed(ZirType::Unit),
                    span,
                )
            } else {
                let v = raw[idx];
                idx += 1;
                v
            };
            let fv = emit_i64_const(ctx, flags, span);
            let mut op_args = vec![raw[0], fv, step_val];
            if has_explicit_init {
                op_args.push(raw[idx]);
            } else if let Some(id) = synth_identity {
                op_args.push(emit_scan_identity_const(ctx, &id, span));
            }
            ctx.emit_prim(ctx.cur_region, PrimOp::PrefixScan, &op_args, fact, span)
        }
        R3Step::Join3 {
            flags,
            has_handlers,
            fact,
            span,
        } => {
            let count = if has_handlers { 5 } else { 2 };
            let raw = drain_vals(vals, count);
            let fv = emit_i64_const(ctx, flags, span);
            let mut op_args = vec![raw[0], raw[1], fv];
            if has_handlers {
                op_args.extend_from_slice(&raw[2..5]);
            }
            ctx.emit_prim(ctx.cur_region, PrimOp::Join3, &op_args, fact, span)
        }
        R3Step::JoinDiff { mode, fact, span } => {
            let raw = drain_vals(vals, 2);
            let mv = emit_i64_const(ctx, mode, span);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::JoinDiff,
                &[raw[0], raw[1], mv],
                fact,
                span,
            )
        }
        R3Step::JoinNWay {
            mode,
            count,
            fact,
            span,
        } => {
            let raw = drain_vals(vals, count);
            let mv = emit_i64_const(ctx, mode, span);
            let mut op_args = Vec::with_capacity(count + 1);
            op_args.push(mv);
            op_args.extend(raw);
            ctx.emit_prim(ctx.cur_region, PrimOp::JoinNWay, &op_args, fact, span)
        }
        _ => pop_val(vals),
    }
}

fn emit_i64_const(ctx: &mut ZirLowerer<'_>, n: i64, span: Span) -> ValueId {
    ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(n)),
        EdgeFact::typed(ZirType::Int),
        span,
    )
}

pub(super) fn scan_identity_const(id: &ScanIdentity) -> (ConstVal, ZirType) {
    match id {
        ScanIdentity::IntZero => (ConstVal::Int(Int::zero()), ZirType::Int),
        ScanIdentity::IntOne => (ConstVal::Int(Int::one()), ZirType::Int),
        ScanIdentity::IntMinusOne => (ConstVal::Int(Int::from(-1)), ZirType::Int),
        ScanIdentity::RatZero => (ConstVal::Rat(Rat::zero()), ZirType::Rat),
        ScanIdentity::RatOne => (ConstVal::Rat(Rat::one()), ZirType::Rat),
        ScanIdentity::BoolTrue => (ConstVal::Bool(true), ZirType::Bool),
        ScanIdentity::BoolFalse => (ConstVal::Bool(false), ZirType::Bool),
        ScanIdentity::FloatNegZero => (ConstVal::F64(CanonF64::new(-0.0)), ZirType::F64),
        ScanIdentity::FloatOne => (ConstVal::F64(CanonF64::new(1.0)), ZirType::F64),
        ScanIdentity::FloatPosInf => (ConstVal::F64(CanonF64::new(f64::INFINITY)), ZirType::F64),
        ScanIdentity::FloatNegInf => (
            ConstVal::F64(CanonF64::new(f64::NEG_INFINITY)),
            ZirType::F64,
        ),
        ScanIdentity::EmptyStr => (ConstVal::Str(String::new()), ZirType::Str),
        _ => (ConstVal::Unit, ZirType::Unit),
    }
}

fn emit_scan_identity_const(ctx: &mut ZirLowerer<'_>, id: &ScanIdentity, span: Span) -> ValueId {
    let (cv, ty) = scan_identity_const(id);
    ctx.emit_const(ctx.cur_region, cv, EdgeFact::typed(ty), span)
}
