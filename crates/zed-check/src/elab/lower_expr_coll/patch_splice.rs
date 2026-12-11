//! Canonical `O(|Delta| log n)` RVSDG ZIR lowering for positional atomic-wave
//! `xs.splice(delta)` (`design/03-04 §4.5`, `R4-01b/patch-splice`), backed by
//! `zed-rt`'s persistent `WB(3, 2)` chunk-tree [`zed_rt::splice_pvec_owned`].

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{
    COLL_PATCH_FLAG_ARRAY_EDITS, COLL_PATCH_FLAG_CHECK_OOB, COLL_PATCH_FLAG_MAY_UPDATE,
    COLL_PATCH_FLAG_RANKED, COLL_PATCH_FLAG_SPLICE, EdgeFact, PatchOpKind, PatchTargetKind,
    ValueId,
};

use super::patch::{attach_dynamic_patch_plan, delta_expr_may_update, emit_coll_patch_node};
use crate::elab::lower_expr_step::ZirLowerer;

/// Emits `O(|Delta| log n)` ZIR for dynamic positional `xs.splice(delta)`
/// (`ArraySplice`) and attaches a validated [`zed_zir::SplicePlan`].
#[expect(
    clippy::too_many_arguments,
    reason = "array splice lowering threads lowerer, expr id, array, delta, mode flags, fact, and span"
)]
pub(super) fn emit_array_splice(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    arr_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    array_edits: bool,
    check_oob: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    if ctx.cur_fn_has_fuel {
        return super::patch_splice_fuel::emit_array_splice_fueled(
            ctx,
            arr_v,
            delta_v,
            ranked,
            array_edits,
            check_oob,
            fact,
            span,
        );
    }
    let may_update = delta_expr_may_update(ctx, eid);
    let mut flags = COLL_PATCH_FLAG_SPLICE;
    if ranked {
        flags |= COLL_PATCH_FLAG_RANKED;
    }
    if array_edits {
        flags |= COLL_PATCH_FLAG_ARRAY_EDITS;
    }
    if check_oob {
        flags |= COLL_PATCH_FLAG_CHECK_OOB;
    }
    if may_update {
        flags |= COLL_PATCH_FLAG_MAY_UPDATE;
    }
    let out_v = emit_coll_patch_node(ctx, arr_v, delta_v, flags, fact, span);
    attach_dynamic_patch_plan(
        ctx,
        PatchOpKind::Splice,
        PatchTargetKind::RankArray,
        arr_v,
        delta_v,
        out_v,
        may_update,
        check_oob,
        span,
    );
    out_v
}
