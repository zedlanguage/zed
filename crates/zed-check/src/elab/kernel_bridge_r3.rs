//! Iterative `zed-kernel` entry lowering for `R3-02b2` ordered sequences,
//! prefix scans, and relational / `diff` / n-way / interval / range-algebra
//! joins. Completion steps live in [`crate::elab::kernel_bridge_r3_ops`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::ScanIdentity;

use crate::elab::kernel_bridge::KernelLowerer;
pub(crate) use crate::elab::kernel_bridge_r3_ops::run_kr3_step;
use crate::elab::kernel_bridge_step::KStep;
use crate::elab::lower_r3_ops::{SeqSliceMode, call_arg_source};
use crate::elab::r3_plan_flags::{
    SLICE_KEY_FLAG_DESC, SLICE_KEY_FLAG_HAS_KEY_FN, SLICE_KEY_FLAG_INCLUSIVE_HI,
    SLICE_KEY_FLAG_KEY_FN_MAY_FAIL, SLICE_KEY_FLAG_KEY_PROJ_IDENTITY, SLICE_KEY_FLAG_RANGE_ARG,
    SORT_FLAG_DESC, SORT_FLAG_HAS_KEY_FN, SORT_FLAG_REVERSE_ONLY, compute_scan_lower_info,
    encode_diff_mode, encode_join3_flags, encode_nway_mode, extract_all_arg_sources,
    is_pure_array_expr, is_pure_fn_expr, is_pure_set_expr, pure_fn_arity,
};
use crate::elab::{ArgSource, ElabError};
use crate::join::CheckedJoinPlan;
use crate::order::{
    OrderDir, RangeSlicePlan, SeqOrderFact, SeqOrderPlan, SortPruningDecision, SortPruningPlan,
};
use crate::scan::CheckedScanPlan;

/// Worklist completion frames for `R3-02b2` `zed-kernel` lowering.
pub(crate) enum KR3Step {
    SeqSort {
        flags: i64,
        has_key_fn: bool,
        span: Span,
    },
    SeqChunkBy {
        span: Span,
    },
    SeqOrderedValues {
        span: Span,
    },
    SeqFilter {
        is_set: bool,
        two_arg: bool,
        span: Span,
    },
    SeqSlice {
        mode: SeqSliceMode,
        span: Span,
    },
    SeqSliceByKey {
        flags: i64,
        arg_count: usize,
        span: Span,
    },
    PrefixScan {
        flags: i64,
        use_unit_step: bool,
        has_explicit_init: bool,
        synth_identity: Option<ScanIdentity>,
        record_fields: Option<Vec<SymId>>,
        span: Span,
    },
    Join3 {
        flags: i64,
        has_handlers: bool,
        span: Span,
    },
    JoinDiff {
        mode: i64,
        span: Span,
    },
    JoinNWay {
        mode: i64,
        count: usize,
        span: Span,
    },
    CollPartWin {
        mode: i64,
        count: usize,
        skip_atom: Option<SymId>,
        partition_map_tags: Vec<(SymId, SymId)>,
        span: Span,
    },
}

/// Enqueues `zed-kernel` lowering for a checked [`CheckedJoinPlan`].
pub(crate) fn enter_kr3_join(
    plan: CheckedJoinPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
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
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::Join3 {
                    flags,
                    has_handlers,
                    span,
                })),
                sources,
            );
            Ok(())
        }
        CheckedJoinPlan::Diff(dp) => {
            let mode = encode_diff_mode(dp.mode);
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::JoinDiff { mode, span })),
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
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::JoinNWay { mode, count, span })),
                all[..count].to_vec(),
            );
            Ok(())
        }
    }
}

/// Enqueues `zed-kernel` lowering for a checked [`CheckedScanPlan`].
pub(crate) fn enter_kr3_scan(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    checked: CheckedScanPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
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
    let (synth_identity, record_fields) = if info.synth_init {
        let rec_fields = if matches!(checked.plan.identity, ScanIdentity::Tuple(_)) {
            extract_scan_record_fields(&ctx.typed.arena, ctx.typed.expr_type(receiver))
        } else {
            None
        };
        (Some(checked.plan.identity), rec_fields)
    } else {
        (None, None)
    };
    push_keval_args(
        work,
        KStep::R3(Box::new(KR3Step::PrefixScan {
            flags: info.flags,
            use_unit_step,
            has_explicit_init: info.has_explicit_init,
            synth_identity,
            record_fields,
            span,
        })),
        sources,
    );
    Ok(())
}

fn extract_scan_record_fields(arena: &TypeArena, recv_ty: Option<TypeId>) -> Option<Vec<SymId>> {
    let mut stack: Vec<TypeId> = recv_ty.into_iter().collect();
    while let Some(tid) = stack.pop() {
        match arena.get(tid) {
            Some(
                TypeNode::Array { elem, .. }
                | TypeNode::Set(elem)
                | TypeNode::Morphism { val: elem, .. },
            ) => stack.push(*elem),
            Some(TypeNode::Union(members)) => stack.extend(members.iter().copied()),
            Some(TypeNode::Record(rec)) => {
                return Some(rec.fields.iter().map(|f| f.name).collect());
            }
            _ => {}
        }
    }
    None
}

/// Enqueues `zed-kernel` lowering for a checked [`SeqOrderPlan`]. Returns `Ok(true)` if handled.
pub(crate) fn enter_kr3_order(
    ctx: &KernelLowerer<'_>,
    plan: SeqOrderPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<bool, ElabError> {
    match plan {
        SeqOrderPlan::MapOrder { .. } => Ok(false),
        SeqOrderPlan::Sort(sp) => enter_kr3_sort(ctx, &sp, expr, span, work),
        SeqOrderPlan::Reverse { .. } => {
            let all = extract_all_arg_sources(&expr);
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::SeqSort {
                    flags: SORT_FLAG_REVERSE_ONLY,
                    has_key_fn: false,
                    span,
                })),
                vec![all[0]],
            );
            Ok(true)
        }
        SeqOrderPlan::OrderedValues { .. } => {
            let all = extract_all_arg_sources(&expr);
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::SeqOrderedValues { span })),
                vec![all[0]],
            );
            Ok(true)
        }
        SeqOrderPlan::ChunkBy(_) => {
            let all = extract_all_arg_sources(&expr);
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::SeqChunkBy { span })),
                vec![all[0], all[1]],
            );
            Ok(true)
        }
        SeqOrderPlan::FilterOrder { .. } => {
            let Expr::MethodCall { receiver, args, .. } = expr else {
                return Ok(false);
            };
            let is_set = is_pure_set_expr(ctx.typed, receiver);
            let two_arg = args[0]
                .value
                .and_then(|e| pure_fn_arity(ctx.typed, e))
                .is_some_and(|n| n == 2);
            let pred = call_arg_source(&args[0], span)?;
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::SeqFilter {
                    is_set,
                    two_arg,
                    span,
                })),
                vec![ArgSource::Expr(receiver), pred],
            );
            Ok(true)
        }
        SeqOrderPlan::RangeSlice(rp) => enter_kr3_range_slice(ctx, &rp, expr, span, work),
    }
}

fn enter_kr3_sort(
    ctx: &KernelLowerer<'_>,
    sp: &SortPruningPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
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
        work.push(KStep::EnterExpr(receiver));
        return Ok(true);
    }
    if sp.decision == SortPruningDecision::ReverseOnly {
        push_keval_args(
            work,
            KStep::R3(Box::new(KR3Step::SeqSort {
                flags: SORT_FLAG_REVERSE_ONLY,
                has_key_fn: false,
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
    push_keval_args(
        work,
        KStep::R3(Box::new(KR3Step::SeqSort {
            flags,
            has_key_fn,
            span,
        })),
        sources,
    );
    Ok(true)
}

fn enter_kr3_range_slice(
    ctx: &KernelLowerer<'_>,
    plan: &RangeSlicePlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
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
            push_keval_args(
                work,
                KStep::R3(Box::new(KR3Step::SeqSlice { mode, span })),
                vec![ArgSource::Expr(receiver), a0],
            );
            Ok(true)
        }
        "sliceByKey" => enter_kr3_slice_by_key(ctx, plan, receiver, &args, span, work),
        _ => Ok(false),
    }
}

fn enter_kr3_slice_by_key(
    ctx: &KernelLowerer<'_>,
    plan: &RangeSlicePlan,
    receiver: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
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
    push_keval_args(
        work,
        KStep::R3(Box::new(KR3Step::SeqSliceByKey {
            flags,
            arg_count,
            span,
        })),
        sources,
    );
    Ok(true)
}

fn push_keval_args(work: &mut Vec<KStep>, finish: KStep, sources: Vec<ArgSource>) {
    work.push(finish);
    work.push(KStep::PopNonTail);
    for src in sources.into_iter().rev() {
        work.push(KStep::EvalArg(src));
    }
    work.push(KStep::PushNonTail);
}
