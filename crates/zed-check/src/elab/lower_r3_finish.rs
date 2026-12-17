//! Completion-step ZIR emission for `R3-02b2` ordered sequences, prefix scans,
//! and relational / `diff` / n-way / interval / range-algebra joins.

use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};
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
        R3Step::CollPartWin {
            mode,
            count,
            skip_atom,
            partition_map_tags,
            fact,
            span,
        } => crate::elab::lower_coll_part_win::finish_zir_coll_part_win(
            ctx,
            mode,
            count,
            skip_atom,
            partition_map_tags,
            fact,
            span,
            vals,
        ),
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
        } => emit_r3_prefix_scan(
            ctx,
            flags,
            use_unit_step,
            has_explicit_init,
            synth_identity,
            fact,
            span,
            vals,
        ),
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

#[expect(
    clippy::too_many_arguments,
    reason = "PrefixScan ZIR emission forwards step descriptor fields from R3Step::PrefixScan"
)]
fn emit_r3_prefix_scan(
    ctx: &mut ZirLowerer<'_>,
    flags: i64,
    use_unit_step: bool,
    has_explicit_init: bool,
    synth_identity: Option<ScanIdentity>,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> ValueId {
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
        let acc_ty = match &fact.ty {
            ZirType::Array(elem) => Some(elem.as_ref()),
            _ => None,
        };
        op_args.push(emit_scan_identity_const(ctx, &id, acc_ty, span));
    }
    ctx.emit_prim(ctx.cur_region, PrimOp::PrefixScan, &op_args, fact, span)
}

fn emit_i64_const(ctx: &mut ZirLowerer<'_>, n: i64, span: Span) -> ValueId {
    ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(n)),
        EdgeFact::typed(ZirType::Int),
        span,
    )
}

#[cfg(test)]
pub(super) fn scan_identity_const(id: &ScanIdentity) -> (ConstVal, ZirType) {
    scan_identity_const_typed(id, false)
}

fn scan_identity_const_typed(id: &ScanIdentity, is_f32: bool) -> (ConstVal, ZirType) {
    match id {
        ScanIdentity::IntZero => (ConstVal::Int(Int::zero()), ZirType::Int),
        ScanIdentity::IntOne => (ConstVal::Int(Int::one()), ZirType::Int),
        ScanIdentity::IntMinusOne => (ConstVal::Int(Int::from(-1)), ZirType::Int),
        ScanIdentity::RatZero => (ConstVal::Rat(Rat::zero()), ZirType::Rat),
        ScanIdentity::RatOne => (ConstVal::Rat(Rat::one()), ZirType::Rat),
        ScanIdentity::BoolTrue => (ConstVal::Bool(true), ZirType::Bool),
        ScanIdentity::BoolFalse => (ConstVal::Bool(false), ZirType::Bool),
        ScanIdentity::FloatNegZero => float_identity_const(-0.0, is_f32),
        ScanIdentity::FloatOne => float_identity_const(1.0, is_f32),
        ScanIdentity::FloatPosInf => float_identity_const(f64::INFINITY, is_f32),
        ScanIdentity::FloatNegInf => float_identity_const(f64::NEG_INFINITY, is_f32),
        ScanIdentity::EmptyStr => (ConstVal::Str(String::new()), ZirType::Str),
        _ => (ConstVal::Unit, ZirType::Unit),
    }
}

fn float_identity_const(val: f64, is_f32: bool) -> (ConstVal, ZirType) {
    if is_f32 {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "exact IEEE special values (-0.0, 1.0, +/-inf) convert losslessly to f32"
        )]
        let f = CanonF32::new(val as f32);
        (ConstVal::F32(f), ZirType::F32)
    } else {
        (ConstVal::F64(CanonF64::new(val)), ZirType::F64)
    }
}

fn emit_scan_identity_const(
    ctx: &mut ZirLowerer<'_>,
    root: &ScanIdentity,
    acc_ty: Option<&ZirType>,
    span: Span,
) -> ValueId {
    enum Frame<'a> {
        Enter(&'a ScanIdentity, Option<&'a ZirType>),
        PackTuple(usize),
        PackRecord(Vec<SymId>),
    }
    let mut stack = vec![Frame::Enter(root, acc_ty)];
    let (mut out, mut out_tys): (Vec<ValueId>, Vec<ZirType>) = (Vec::new(), Vec::new());
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(ScanIdentity::Tuple(elems), Some(ZirType::Record(fields)))
                if fields.len() == elems.len() =>
            {
                let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                stack.push(Frame::PackRecord(names));
                for (idx, sub) in elems.iter().enumerate().rev() {
                    stack.push(Frame::Enter(sub, Some(&fields[idx].1)));
                }
            }
            Frame::Enter(ScanIdentity::Tuple(elems), ty_opt) => {
                stack.push(Frame::PackTuple(elems.len()));
                for (idx, sub) in elems.iter().enumerate().rev() {
                    let sub_ty = match ty_opt {
                        Some(ZirType::Tuple(ts)) => ts.get(idx),
                        _ => None,
                    };
                    stack.push(Frame::Enter(sub, sub_ty));
                }
            }
            Frame::Enter(ScanIdentity::EmptyArray, ty_opt) => {
                let arr_ty = match ty_opt {
                    Some(t) => t.clone(),
                    None => ZirType::Array(Box::new(ZirType::Unknown)),
                };
                let f = EdgeFact::typed(arr_ty.clone());
                let v = ctx.emit_prim(ctx.cur_region, PrimOp::ArrayMake, &[], f, span);
                out.push(v);
                out_tys.push(arr_ty);
            }
            Frame::Enter(ScanIdentity::EmptyBytes, _) => {
                let f = EdgeFact::typed(ZirType::Bytes);
                let v = ctx.emit_prim(ctx.cur_region, PrimOp::BytesMake, &[], f, span);
                out.push(v);
                out_tys.push(ZirType::Bytes);
            }
            Frame::Enter(other, ty_opt) => {
                let (cv, ty) =
                    scan_identity_const_typed(other, matches!(ty_opt, Some(ZirType::F32)));
                let v = ctx.emit_const(ctx.cur_region, cv, EdgeFact::typed(ty.clone()), span);
                out.push(v);
                out_tys.push(ty);
            }
            Frame::PackTuple(count) => {
                let start = out.len().saturating_sub(count);
                let items: Vec<ValueId> = out.drain(start..).collect();
                let tup_ty = ZirType::Tuple(out_tys.drain(start..).collect());
                let f = EdgeFact::typed(tup_ty.clone());
                out.push(ctx.emit_prim(ctx.cur_region, PrimOp::TupleMake, &items, f, span));
                out_tys.push(tup_ty);
            }
            Frame::PackRecord(names) => {
                let start = out.len().saturating_sub(names.len());
                let items: Vec<ValueId> = out.drain(start..).collect();
                let tys: Vec<ZirType> = out_tys.drain(start..).collect();
                let (v, rec_ty) = emit_scan_record_make(ctx, names, &items, tys, span);
                out.push(v);
                out_tys.push(rec_ty);
            }
        }
    }
    out.pop().unwrap_or(ValueId(0))
}

fn emit_scan_record_make(
    ctx: &mut ZirLowerer<'_>,
    names: Vec<SymId>,
    items: &[ValueId],
    tys: Vec<ZirType>,
    span: Span,
) -> (ValueId, ZirType) {
    let mut ops = Vec::with_capacity(names.len() * 2);
    for (&name, &val) in names.iter().zip(items.iter()) {
        let tag = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Atom(name),
            EdgeFact::typed(ZirType::Atom(Some(name))),
            span,
        );
        ops.push(tag);
        ops.push(val);
    }
    let rec_ty = ZirType::Record(names.into_iter().zip(tys).collect());
    let v = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::RecordMake,
        &ops,
        EdgeFact::typed(rec_ty.clone()),
        span,
    );
    (v, rec_ty)
}
