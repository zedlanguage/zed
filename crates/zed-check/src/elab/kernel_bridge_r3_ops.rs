//! Completion-step `zed-kernel` term emission for `R3-02b2` ordered sequences,
//! prefix scans, and relational / `diff` / n-way / interval / range-algebra joins.

use zed_intern::SymId;
use zed_kernel::{DiscardMode, MatchArm, Pattern, Prim, Term, TermId, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::ScanIdentity;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_r3::KR3Step;
use crate::elab::kernel_bridge_step::{drain_terms, pop_term};
use crate::elab::lower_r3_ops::SeqSliceMode;

/// Executes a [`KR3Step`] completion frame inside [`crate::elab::kernel_bridge_ops`].
pub(crate) fn run_kr3_step(
    ctx: &mut KernelLowerer<'_>,
    step: KR3Step,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let out = match step {
        KR3Step::SeqSort { .. }
        | KR3Step::SeqChunkBy { .. }
        | KR3Step::SeqOrderedValues { .. }
        | KR3Step::SeqFilter { .. }
        | KR3Step::SeqSlice { .. }
        | KR3Step::SeqSliceByKey { .. } => emit_kr3_seq_step(ctx, step, vals),
        KR3Step::PrefixScan { .. }
        | KR3Step::Join3 { .. }
        | KR3Step::JoinDiff { .. }
        | KR3Step::JoinNWay { .. } => emit_kr3_scan_join_step(ctx, step, vals),
        KR3Step::CollPartWin {
            mode,
            count,
            skip_atom,
            partition_map_tags,
            span,
        } => crate::elab::lower_coll_part_win::finish_kernel_coll_part_win(
            ctx,
            mode,
            count,
            skip_atom,
            partition_map_tags,
            span,
            vals,
        ),
    };
    vals.push(out);
    Ok(())
}

fn emit_kr3_seq_step(ctx: &mut KernelLowerer<'_>, step: KR3Step, vals: &mut Vec<TermId>) -> TermId {
    match step {
        KR3Step::SeqSort {
            flags,
            has_key_fn,
            span,
        } => {
            let count = if has_key_fn { 2 } else { 1 };
            let args = drain_terms(vals, count);
            let fv = k_int(ctx, flags, span);
            let mut op_args = vec![args[0], fv];
            if has_key_fn {
                op_args.push(args[1]);
            }
            k_prim(ctx, Prim::SeqSort, op_args, span)
        }
        KR3Step::SeqChunkBy { span } => {
            let args = drain_terms(vals, 2);
            k_prim(ctx, Prim::SeqChunkBy, args, span)
        }
        KR3Step::SeqOrderedValues { span } => {
            let src = pop_term(vals);
            k_prim(ctx, Prim::SeqOrderedValues, vec![src], span)
        }
        KR3Step::SeqFilter {
            is_set,
            two_arg,
            span,
        } => emit_kseq_filter(ctx, is_set, two_arg, span, vals),
        KR3Step::SeqSlice { mode, span } => {
            let args = drain_terms(vals, 2);
            let op_args = match mode {
                SeqSliceMode::Take => vec![args[0], k_int(ctx, 0, span), args[1]],
                SeqSliceMode::Drop => vec![args[0], args[1], k_int(ctx, i64::MAX, span)],
                SeqSliceMode::RangeArg => vec![
                    args[0],
                    args[1],
                    ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
                ],
            };
            k_prim(ctx, Prim::SeqSlice, op_args, span)
        }
        KR3Step::SeqSliceByKey {
            flags,
            arg_count,
            span,
        } => {
            let raw = drain_terms(vals, arg_count);
            let fv = k_int(ctx, flags, span);
            let mut op_args = Vec::with_capacity(arg_count + 1);
            op_args.push(raw[0]);
            op_args.push(fv);
            op_args.extend_from_slice(&raw[1..]);
            k_prim(ctx, Prim::SeqSliceByKey, op_args, span)
        }
        _ => pop_term(vals),
    }
}

fn emit_kr3_scan_join_step(
    ctx: &mut KernelLowerer<'_>,
    step: KR3Step,
    vals: &mut Vec<TermId>,
) -> TermId {
    match step {
        KR3Step::PrefixScan {
            flags,
            use_unit_step,
            has_explicit_init,
            synth_identity,
            record_fields,
            span,
        } => {
            let count = 1 + usize::from(!use_unit_step) + usize::from(has_explicit_init);
            let raw = drain_terms(vals, count);
            let mut idx = 1usize;
            let step_val = if use_unit_step {
                ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span)
            } else {
                let v = raw[idx];
                idx += 1;
                v
            };
            let fv = k_int(ctx, flags, span);
            let mut op_args = vec![raw[0], fv, step_val];
            if has_explicit_init {
                op_args.push(raw[idx]);
            } else if let Some(id) = synth_identity {
                op_args.push(k_scan_identity(ctx, &id, record_fields.as_deref(), span));
            }
            k_prim(ctx, Prim::PrefixScan, op_args, span)
        }
        KR3Step::Join3 {
            flags,
            has_handlers,
            span,
        } => {
            let count = if has_handlers { 5 } else { 2 };
            let raw = drain_terms(vals, count);
            let fv = k_int(ctx, flags, span);
            let mut op_args = vec![raw[0], raw[1], fv];
            if has_handlers {
                op_args.extend_from_slice(&raw[2..5]);
            }
            k_prim(ctx, Prim::Join3, op_args, span)
        }
        KR3Step::JoinDiff { mode, span } => {
            let raw = drain_terms(vals, 2);
            let mv = k_int(ctx, mode, span);
            k_prim(ctx, Prim::JoinDiff, vec![raw[0], raw[1], mv], span)
        }
        KR3Step::JoinNWay { mode, count, span } => {
            let raw = drain_terms(vals, count);
            let mv = k_int(ctx, mode, span);
            let mut op_args = Vec::with_capacity(count + 1);
            op_args.push(mv);
            op_args.extend(raw);
            k_prim(ctx, Prim::JoinNWay, op_args, span)
        }
        _ => pop_term(vals),
    }
}

fn emit_kseq_filter(
    ctx: &mut KernelLowerer<'_>,
    is_set: bool,
    two_arg: bool,
    span: Span,
    vals: &mut Vec<TermId>,
) -> TermId {
    let args = drain_terms(vals, 2);
    let source = if is_set {
        args[0]
    } else {
        k_prim(ctx, Prim::ArrayToFamily, vec![args[0]], span)
    };
    let pred_sym = ctx.fresh_sym();
    let key_var = ctx.fresh_sym();
    let val_var = ctx.fresh_sym();
    let callee = ctx.arena.alloc_spanned(Term::Var(pred_sym), span);
    let call_args = if two_arg {
        vec![
            ctx.arena.alloc_spanned(Term::Var(key_var), span),
            ctx.arena.alloc_spanned(Term::Var(val_var), span),
        ]
    } else {
        vec![ctx.arena.alloc_spanned(Term::Var(val_var), span)]
    };
    let pred = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: call_args,
        },
        span,
    );
    let disc = ctx.arena.alloc_spanned(
        Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            mode: DiscardMode::Shallow,
        },
        span,
    );
    let body = if is_set {
        disc
    } else {
        k_prim(ctx, Prim::SeqOrderedValues, vec![disc], span)
    };
    let guarded = guard_katom_operand(ctx, pred_sym, body, span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: pred_sym,
            value: args[1],
            body: guarded,
        },
        span,
    )
}

fn guard_katom_operand(
    ctx: &mut KernelLowerer<'_>,
    op_sym: SymId,
    body: TermId,
    span: Span,
) -> TermId {
    let scrutinee = ctx.arena.alloc_spanned(Term::Var(op_sym), span);
    let atom_sym = ctx.fresh_sym();
    let ret_atom = ctx.arena.alloc_spanned(Term::Var(atom_sym), span);
    ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee,
            arms: vec![
                MatchArm {
                    pattern: Pattern::AnyAtom(Some(atom_sym)),
                    body: ret_atom,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body,
                },
            ],
        },
        span,
    )
}

pub(crate) fn k_prim(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn k_int(ctx: &mut KernelLowerer<'_>, n: i64, span: Span) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(n))), span)
}

pub(super) fn k_scan_identity_value(id: &ScanIdentity) -> Value {
    match id {
        ScanIdentity::IntZero => Value::Int(Int::zero()),
        ScanIdentity::IntOne => Value::Int(Int::one()),
        ScanIdentity::IntMinusOne => Value::Int(Int::from(-1)),
        ScanIdentity::RatZero => Value::Rat(Rat::zero()),
        ScanIdentity::RatOne => Value::Rat(Rat::one()),
        ScanIdentity::BoolTrue => Value::Bool(true),
        ScanIdentity::BoolFalse => Value::Bool(false),
        ScanIdentity::FloatNegZero => Value::F64(CanonF64::new(-0.0)),
        ScanIdentity::FloatOne => Value::F64(CanonF64::new(1.0)),
        ScanIdentity::FloatPosInf => Value::F64(CanonF64::new(f64::INFINITY)),
        ScanIdentity::FloatNegInf => Value::F64(CanonF64::new(f64::NEG_INFINITY)),
        ScanIdentity::EmptyStr => Value::Str(String::new()),
        ScanIdentity::EmptyBytes => Value::Bytes(Vec::new()),
        _ => Value::Unit,
    }
}

fn k_scan_identity(
    ctx: &mut KernelLowerer<'_>,
    root: &ScanIdentity,
    record_fields: Option<&[SymId]>,
    span: Span,
) -> TermId {
    enum Frame<'a> {
        Enter(&'a ScanIdentity),
        PackTuple(usize),
    }
    let mut stack = vec![Frame::Enter(root)];
    let mut out: Vec<TermId> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(ScanIdentity::Tuple(elems)) => {
                stack.push(Frame::PackTuple(elems.len()));
                for sub in elems.iter().rev() {
                    stack.push(Frame::Enter(sub));
                }
            }
            Frame::Enter(ScanIdentity::EmptyArray) => {
                out.push(ctx.arena.alloc_spanned(Term::Tuple(Vec::new()), span));
            }
            Frame::Enter(ScanIdentity::EmptyBytes) => {
                out.push(k_prim(ctx, Prim::BytesMake, Vec::new(), span));
            }
            Frame::Enter(other) => {
                let val = k_scan_identity_value(other);
                out.push(ctx.arena.alloc_spanned(Term::Lit(val), span));
            }
            Frame::PackTuple(count) => {
                let start = out.len().saturating_sub(count);
                let items: Vec<TermId> = out.drain(start..).collect();
                let term = match record_fields {
                    Some(names) if stack.is_empty() && names.len() == items.len() => {
                        Term::Record(names.iter().copied().zip(items).collect())
                    }
                    _ => Term::Tuple(items),
                };
                out.push(ctx.arena.alloc_spanned(term, span));
            }
        }
    }
    out.pop().unwrap_or(TermId(0))
}
