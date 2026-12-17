//! Iterative RVSDG ZIR entry lowering for `R3-02b2` ordered sequences, prefix
//! scans, and relational / `diff` / n-way / interval / range-algebra joins.
//! Completion steps live in [`crate::elab::lower_r3_finish`].

use zed_span::Span;
use zed_syntax::ast::Expr;
use zed_zir::{EdgeFact, ScanIdentity};

use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
pub(crate) use crate::elab::lower_r3_finish::run_r3_step;
use crate::elab::r3_plan_flags::{
    SLICE_KEY_FLAG_DESC, SLICE_KEY_FLAG_HAS_KEY_FN, SLICE_KEY_FLAG_INCLUSIVE_HI,
    SLICE_KEY_FLAG_KEY_FN_MAY_FAIL, SLICE_KEY_FLAG_KEY_PROJ_IDENTITY, SLICE_KEY_FLAG_RANGE_ARG,
    SORT_FLAG_DESC, SORT_FLAG_HAS_KEY_FN, SORT_FLAG_REVERSE_ONLY, compute_scan_lower_info,
    encode_diff_mode, encode_join3_flags, encode_nway_mode, extract_all_arg_sources,
    is_pure_array_expr, is_pure_fn_expr, is_pure_set_expr,
};
use crate::elab::{ArgSource, ElabError};
use crate::join::CheckedJoinPlan;
use crate::order::{
    OrderDir, RangeSlicePlan, SeqOrderFact, SeqOrderPlan, SortPruningDecision, SortPruningPlan,
};
use crate::scan::CheckedScanPlan;

/// Worklist completion frames for `R3-02b2` ZIR lowering.
pub(crate) enum R3Step {
    SeqSort {
        flags: i64,
        has_key_fn: bool,
        fact: EdgeFact,
        span: Span,
    },
    SeqChunkBy {
        fact: EdgeFact,
        span: Span,
    },
    SeqOrderedValues {
        fact: EdgeFact,
        span: Span,
    },
    SeqFilter {
        is_set: bool,
        fact: EdgeFact,
        span: Span,
    },
    SeqSlice {
        mode: SeqSliceMode,
        fact: EdgeFact,
        span: Span,
    },
    SeqSliceByKey {
        flags: i64,
        arg_count: usize,
        fact: EdgeFact,
        span: Span,
    },
    PrefixScan {
        flags: i64,
        use_unit_step: bool,
        has_explicit_init: bool,
        synth_identity: Option<ScanIdentity>,
        fact: EdgeFact,
        span: Span,
    },
    Join3 {
        flags: i64,
        has_handlers: bool,
        fact: EdgeFact,
        span: Span,
    },
    JoinDiff {
        mode: i64,
        fact: EdgeFact,
        span: Span,
    },
    JoinNWay {
        mode: i64,
        count: usize,
        fact: EdgeFact,
        span: Span,
    },
    CollPartWin {
        mode: i64,
        count: usize,
        skip_atom: Option<zed_intern::SymId>,
        partition_map_tags: Vec<(zed_intern::SymId, zed_intern::SymId)>,
        fact: EdgeFact,
        span: Span,
    },
}

#[derive(Clone, Copy)]
pub(crate) enum SeqSliceMode {
    Take,
    Drop,
    RangeArg,
}

/// Enqueues ZIR lowering for a checked [`CheckedJoinPlan`].
pub(crate) fn enter_r3_join(
    ctx: &mut ZirLowerer<'_>,
    plan: CheckedJoinPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let all = extract_all_arg_sources(&expr);
    match plan {
        CheckedJoinPlan::Binary3 {
            plan: j3,
            left_semi,
            has_handlers,
        } => {
            let flags = encode_join3_flags(&j3, left_semi, has_handlers);
            let mut sources = vec![all[0], all[1]];
            if has_handlers && all.len() >= 8 {
                sources.push(all[5]);
                sources.push(all[6]);
                sources.push(all[7]);
            }
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::Join3 {
                    flags,
                    has_handlers,
                    fact,
                    span,
                })),
                sources,
            );
            Ok(())
        }
        CheckedJoinPlan::Diff(dp) => {
            let mode = encode_diff_mode(dp.mode);
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::JoinDiff { mode, fact, span })),
                vec![all[0], all[1]],
            );
            Ok(())
        }
        other => {
            let mode = encode_nway_mode(&other);
            let count = match &other {
                CheckedJoinPlan::NWay(_) => all.len(),
                _ => 2.min(all.len()),
            };
            let sources = all[..count].to_vec();
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::JoinNWay {
                    mode,
                    count,
                    fact,
                    span,
                })),
                sources,
            );
            Ok(())
        }
    }
}

/// Enqueues ZIR lowering for a checked [`CheckedScanPlan`].
pub(crate) fn enter_r3_scan(
    ctx: &mut ZirLowerer<'_>,
    eid: zed_syntax::ast::ExprId,
    checked: CheckedScanPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let Expr::MethodCall { receiver, args, .. } = expr else {
        return Err(ElabError::UnsupportedExpr {
            kind: "invalid scan expression",
            span,
        });
    };
    let is_one_arg = args.len() == 1;
    let perm = ctx.typed.indirect_call_arg_order(eid);
    let init_idx = crate::elab::call_reorder::written_index_for_slot(perm, 0);
    let step_idx = if is_one_arg {
        0
    } else {
        crate::elab::call_reorder::written_index_for_slot(perm, 1)
    };
    let step_expr = args.get(step_idx).and_then(|a| a.value);
    let info = compute_scan_lower_info(ctx.ast, ctx.interner, &checked, step_expr, !is_one_arg);
    let use_unit_step = info.fast_op != 0;
    let mut sources = vec![ArgSource::Expr(receiver)];
    if !use_unit_step {
        sources.push(call_arg_source(&args[step_idx], span)?);
    }
    if info.has_explicit_init {
        sources.push(call_arg_source(&args[init_idx], span)?);
    }
    let synth_identity = if info.synth_init {
        Some(checked.plan.identity)
    } else {
        None
    };
    push_eval_args(
        ctx,
        work,
        LowerStep::R3(Box::new(R3Step::PrefixScan {
            flags: info.flags,
            use_unit_step,
            has_explicit_init: info.has_explicit_init,
            synth_identity,
            fact,
            span,
        })),
        sources,
    );
    Ok(())
}

/// Enqueues ZIR lowering for a checked [`SeqOrderPlan`]. Returns `Ok(true)` if handled.
pub(crate) fn enter_r3_order(
    ctx: &mut ZirLowerer<'_>,
    plan: SeqOrderPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    match plan {
        SeqOrderPlan::MapOrder { .. } => Ok(false),
        SeqOrderPlan::Sort(sp) => enter_r3_sort(ctx, &sp, expr, fact, span, work),
        SeqOrderPlan::Reverse { .. } => {
            let all = extract_all_arg_sources(&expr);
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::SeqSort {
                    flags: SORT_FLAG_REVERSE_ONLY,
                    has_key_fn: false,
                    fact,
                    span,
                })),
                vec![all[0]],
            );
            Ok(true)
        }
        SeqOrderPlan::OrderedValues { .. } => {
            let all = extract_all_arg_sources(&expr);
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::SeqOrderedValues { fact, span })),
                vec![all[0]],
            );
            Ok(true)
        }
        SeqOrderPlan::ChunkBy(_) => {
            let all = extract_all_arg_sources(&expr);
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::SeqChunkBy { fact, span })),
                vec![all[0], all[1]],
            );
            Ok(true)
        }
        SeqOrderPlan::FilterOrder { .. } => {
            let Expr::MethodCall { receiver, args, .. } = expr else {
                return Ok(false);
            };
            let is_set = is_pure_set_expr(ctx.typed, receiver);
            let pred = call_arg_source(&args[0], span)?;
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::SeqFilter { is_set, fact, span })),
                vec![ArgSource::Expr(receiver), pred],
            );
            Ok(true)
        }
        SeqOrderPlan::RangeSlice(rp) => enter_r3_range_slice(ctx, &rp, expr, fact, span, work),
    }
}

fn enter_r3_sort(
    ctx: &mut ZirLowerer<'_>,
    sp: &SortPruningPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let Expr::MethodCall {
        receiver,
        method,
        args,
    } = expr
    else {
        return Ok(false);
    };
    if sp.decision == SortPruningDecision::ElideNoOp && is_pure_array_expr(ctx.typed, receiver) {
        work.push(LowerStep::EnterExpr(receiver));
        return Ok(true);
    }
    if sp.decision == SortPruningDecision::ReverseOnly {
        push_eval_args(
            ctx,
            work,
            LowerStep::R3(Box::new(R3Step::SeqSort {
                flags: SORT_FLAG_REVERSE_ONLY,
                has_key_fn: false,
                fact,
                span,
            })),
            vec![ArgSource::Expr(receiver)],
        );
        return Ok(true);
    }
    let mname = ctx.interner.resolve(method).unwrap_or("");
    let has_key_fn = matches!(mname, "sortBy" | "sortByDesc");
    let is_desc = sp.requested_dir == OrderDir::Desc;
    let mut flags = if is_desc { SORT_FLAG_DESC } else { 0 };
    let mut sources = vec![ArgSource::Expr(receiver)];
    if has_key_fn && let Some(a0) = args.first() {
        flags |= SORT_FLAG_HAS_KEY_FN;
        sources.push(call_arg_source(a0, span)?);
    }
    push_eval_args(
        ctx,
        work,
        LowerStep::R3(Box::new(R3Step::SeqSort {
            flags,
            has_key_fn,
            fact,
            span,
        })),
        sources,
    );
    Ok(true)
}

fn enter_r3_range_slice(
    ctx: &mut ZirLowerer<'_>,
    plan: &RangeSlicePlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let Expr::MethodCall {
        receiver,
        method,
        args,
    } = expr
    else {
        return Ok(false);
    };
    let mname = ctx.interner.resolve(method).unwrap_or("");
    match mname {
        "take" | "drop" | "slice" => {
            let mode = match mname {
                "take" => SeqSliceMode::Take,
                "drop" => SeqSliceMode::Drop,
                _ => SeqSliceMode::RangeArg,
            };
            let a0 = call_arg_source(&args[0], span)?;
            push_eval_args(
                ctx,
                work,
                LowerStep::R3(Box::new(R3Step::SeqSlice { mode, fact, span })),
                vec![ArgSource::Expr(receiver), a0],
            );
            Ok(true)
        }
        "sliceByKey" => enter_r3_slice_by_key(ctx, plan, receiver, &args, fact, span, work),
        _ => Ok(false),
    }
}

fn enter_r3_slice_by_key(
    ctx: &mut ZirLowerer<'_>,
    plan: &RangeSlicePlan,
    receiver: zed_syntax::ast::ExprId,
    args: &[zed_syntax::ast::CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let has_key_fn =
        args.len() >= 2 && args[0].value.is_some_and(|e| is_pure_fn_expr(ctx.typed, e));
    let bound_args = if has_key_fn { &args[1..] } else { args };
    let is_range = bound_args.len() == 1;
    let desc = matches!(plan.input_order, SeqOrderFact::Ordered(ref r) if r.dir == OrderDir::Desc);
    let mut flags = if desc { SLICE_KEY_FLAG_DESC } else { 0 };
    if has_key_fn {
        flags |= SLICE_KEY_FLAG_HAS_KEY_FN;
    }
    if plan.key_fn_may_fail {
        flags |= SLICE_KEY_FLAG_KEY_FN_MAY_FAIL;
    }
    if plan.key_proj_identity {
        flags |= SLICE_KEY_FLAG_KEY_PROJ_IDENTITY;
    }
    flags |= if is_range {
        SLICE_KEY_FLAG_RANGE_ARG
    } else {
        SLICE_KEY_FLAG_INCLUSIVE_HI
    };
    let mut sources = vec![ArgSource::Expr(receiver)];
    for ba in bound_args {
        sources.push(call_arg_source(ba, span)?);
    }
    if has_key_fn {
        sources.push(call_arg_source(&args[0], span)?);
    }
    let arg_count = sources.len();
    push_eval_args(
        ctx,
        work,
        LowerStep::R3(Box::new(R3Step::SeqSliceByKey {
            flags,
            arg_count,
            fact,
            span,
        })),
        sources,
    );
    Ok(true)
}

fn push_eval_args(
    ctx: &mut ZirLowerer<'_>,
    work: &mut Vec<LowerStep>,
    finish: LowerStep,
    sources: Vec<ArgSource>,
) {
    work.push(finish);
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
}

pub(super) fn call_arg_source(
    arg: &zed_syntax::ast::CallArg,
    span: Span,
) -> Result<ArgSource, ElabError> {
    if let Some(e) = arg.value {
        Ok(ArgSource::Expr(e))
    } else if let Some(sym) = arg.label {
        Ok(ArgSource::Pun {
            sym,
            span: arg.span,
            site: None,
        })
    } else {
        Err(ElabError::UnsupportedExpr {
            kind: "empty call argument",
            span,
        })
    }
}
