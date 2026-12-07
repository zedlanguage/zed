//! Elaboration hooks for `@intrinsic("<id>")`, `@cryptosafe`, and
//! `target::has_intrinsic("<id>")` into ZIR and `zed-kernel`
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.1 & §5b.5`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, ExprId};
use zed_zir::{EdgeFact, FuncId, ZirType};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KCallKind, KStep};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer};
use crate::intrinsics::{
    decl_has_cryptosafe_annot, extract_decl_intrinsic_annot, parse_intrinsic_annot_id,
    parse_target_has_intrinsic_call,
};

/// Records `@intrinsic("<id>")` and `@cryptosafe` tags on `fid` inside the ZIR module.
pub(crate) fn record_decl_intrinsic_and_cryptosafe(
    ctx: &mut ZirLowerer<'_>,
    raw_decl: DeclId,
    fid: FuncId,
) {
    if let Some(annot) = extract_decl_intrinsic_annot(ctx.ast, ctx.interner, raw_decl)
        && let Ok(id) = parse_intrinsic_annot_id(ctx.ast, ctx.interner, annot)
    {
        ctx.builder.record_intrinsic(fid, id);
    }
    if decl_has_cryptosafe_annot(ctx.ast, ctx.interner, raw_decl) {
        ctx.builder.record_cryptosafe(fid);
    }
}

fn bad_target_query_err(span: Span) -> ElabError {
    ElabError::UnsupportedExpr {
        kind: "invalid target::has_intrinsic argument",
        span,
    }
}

/// Schedules ZIR lowering for `target::has_intrinsic("<id>")` inside `enter_call`.
pub(crate) fn try_enter_target_has_intrinsic_zir(
    ctx: &ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    let Ok(id) = parsed else {
        return Some(Err(bad_target_query_err(span)));
    };
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::TargetHasIntrinsic(id),
        arg_count: 0,
        ret_fact: EdgeFact::typed(ZirType::Bool),
        span,
    });
    Some(Ok(()))
}

/// Schedules `zed-kernel` lowering for `target::has_intrinsic("<id>")` inside `enter_kcall`.
pub(crate) fn try_enter_target_has_intrinsic_kernel(
    ctx: &KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    if parsed.is_err() {
        return Some(Err(bad_target_query_err(span)));
    }
    work.push(KStep::FinishCall {
        call_id,
        kind: KCallKind::TargetHasIntrinsic,
        arg_count: 0,
        span,
    });
    Some(Ok(()))
}
