//! `RankArray` dynamic RVSDG lowering helpers backing [`crate::patch_dynamic_lower`].

use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::PatchOpKind;
use crate::patch_dynamic_lower::{
    DynLowerCtx, emit_dyn_update_val, emit_sticky_guard, emit_tag_dispatch,
};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

pub(crate) fn emit_array_remove_at(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    arr: ValueId,
    idx: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let zero = a.emit_int(reg, 0, sp);
    let one = a.emit_int(reg, 1, sp);
    let next = a.emit_prim(reg, PrimOp::Add, &[idx, one], pure_int_fact(), sp);
    let len = a.emit_prim(reg, PrimOp::ArrayLen, &[arr], pure_int_fact(), sp);
    let pre = a.emit_prim(
        reg,
        PrimOp::ArraySlice,
        &[arr, zero, idx],
        ctx.coll_fact.clone(),
        sp,
    );
    let suf = a.emit_prim(
        reg,
        PrimOp::ArraySlice,
        &[arr, next, len],
        ctx.coll_fact.clone(),
        sp,
    );
    a.emit_prim(
        reg,
        PrimOp::ArrayConcat,
        &[pre, suf],
        ctx.out_fact.clone(),
        sp,
    )
}

pub(crate) fn emit_array_insert_at(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    arr: ValueId,
    idx: ValueId,
    elem: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let zero = a.emit_int(reg, 0, sp);
    let len = a.emit_prim(reg, PrimOp::ArrayLen, &[arr], pure_int_fact(), sp);
    let pre = a.emit_prim(
        reg,
        PrimOp::ArraySlice,
        &[arr, zero, idx],
        ctx.coll_fact.clone(),
        sp,
    );
    let pre_v = a.emit_prim(
        reg,
        PrimOp::ArrayPush,
        &[pre, elem],
        ctx.coll_fact.clone(),
        sp,
    );
    let suf = a.emit_prim(
        reg,
        PrimOp::ArraySlice,
        &[arr, idx, len],
        ctx.coll_fact.clone(),
        sp,
    );
    a.emit_prim(
        reg,
        PrimOp::ArrayConcat,
        &[pre_v, suf],
        ctx.out_fact.clone(),
        sp,
    )
}

pub(crate) fn emit_dyn_rank_step(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let is_failed = a.emit_prim(reg, PrimOp::IsAnyAtom, &[cur], pure_bool_fact(), sp);
    let specs = ctx.step_specs();
    let (br_fail, pf) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_fail, &[pf[0]]);

    let (br_ok, po) = a.create_region(RegionKind::GammaBranch, &specs);
    let ok_res = emit_dyn_rank_bounds_guard(a, br_ok, po[0], po[1], po[2], po[3], ctx);
    a.set_region_results(br_ok, &[ok_res]);

    a.emit_gamma(
        reg,
        is_failed,
        &[cur, key, tag, val],
        &[br_ok, br_fail],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}

fn emit_dyn_rank_bounds_guard(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let specs = ctx.step_specs();
    let zero = a.emit_int(reg, 0, sp);
    let len = a.emit_prim(reg, PrimOp::ArrayLen, &[cur], pure_int_fact(), sp);
    let ge0 = a.emit_prim(reg, PrimOp::Le, &[zero, key], pure_bool_fact(), sp);
    let lt_len = a.emit_prim(reg, PrimOp::Lt, &[key, len], pure_bool_fact(), sp);
    let upper_ok = if ctx.plan.op_kind == PatchOpKind::Splice {
        let one = a.emit_int(reg, 1, sp);
        let is_ins = a.emit_prim(reg, PrimOp::Eq, &[tag, one], pure_bool_fact(), sp);
        let le_len = a.emit_prim(reg, PrimOp::Le, &[key, len], pure_bool_fact(), sp);
        let ins_ok = a.emit_prim(reg, PrimOp::And, &[is_ins, le_len], pure_bool_fact(), sp);
        a.emit_prim(reg, PrimOp::Or, &[lt_len, ins_ok], pure_bool_fact(), sp)
    } else {
        lt_len
    };
    let in_bounds = a.emit_prim(reg, PrimOp::And, &[ge0, upper_ok], pure_bool_fact(), sp);
    let (br_oob, pob) = a.create_region(RegionKind::GammaBranch, &specs);
    let oob_v = if ctx.plan.domain_prune.may_emit_oob {
        a.emit_const(
            br_oob,
            ConstVal::Atom(ctx.atoms.oob),
            atom_fact(ctx.atoms.oob),
            sp,
        )
    } else {
        pob[0]
    };
    a.set_region_results(br_oob, &[oob_v]);

    let (br_inb, pib) = a.create_region(RegionKind::GammaBranch, &specs);
    let inb_v = emit_dyn_rank_inbounds(a, br_inb, pib[0], pib[1], pib[2], pib[3], ctx);
    a.set_region_results(br_inb, &[inb_v]);

    a.emit_gamma(
        reg,
        in_bounds,
        &[cur, key, tag, val],
        &[br_oob, br_inb],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}

fn emit_dyn_rank_inbounds(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let bspecs = ctx.step_specs();
    let (br_set, ps) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let set_v = a.emit_prim(
        br_set,
        PrimOp::ArraySet,
        &[ps[0], ps[1], ps[3]],
        ctx.out_fact.clone(),
        sp,
    );
    a.set_region_results(br_set, &[set_v]);

    let (br_ins, pi) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let ins_v = if ctx.plan.op_kind == PatchOpKind::Splice && ctx.spec.may_contain_insert {
        emit_array_insert_at(a, br_ins, pi[0], pi[1], pi[3], ctx)
    } else {
        pi[0]
    };
    a.set_region_results(br_ins, &[ins_v]);

    let (br_del, br_upd) = emit_dyn_rank_del_upd_branches(a, ctx);
    emit_tag_dispatch(
        a,
        reg,
        cur,
        key,
        tag,
        val,
        ctx,
        [br_set, br_ins, br_del, br_upd],
    )
}

fn emit_dyn_rank_del_upd_branches(
    a: &mut ZirAppender<'_>,
    ctx: &DynLowerCtx<'_>,
) -> (RegionId, RegionId) {
    let sp = ctx.span;
    let bspecs = ctx.step_specs();
    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let del_v = if ctx.plan.op_kind == PatchOpKind::Splice && ctx.spec.may_contain_delete {
        let old = a.emit_prim(
            br_del,
            PrimOp::ArrayGet,
            &[pd[0], pd[1]],
            ctx.val_fact.clone(),
            sp,
        );
        emit_sticky_guard(
            a,
            br_del,
            pd[0],
            pd[1],
            old,
            pd[3],
            ctx,
            |a, br, arr, idx, _, _| emit_array_remove_at(a, br, arr, idx, ctx),
        )
    } else {
        pd[0]
    };
    a.set_region_results(br_del, &[del_v]);

    let (br_upd, pu) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let upd_v = if ctx.spec.may_contain_update {
        let old = a.emit_prim(
            br_upd,
            PrimOp::ArrayGet,
            &[pu[0], pu[1]],
            ctx.val_fact.clone(),
            sp,
        );
        emit_sticky_guard(
            a,
            br_upd,
            pu[0],
            pu[1],
            old,
            pu[3],
            ctx,
            |a, br, arr, idx, ov, pv| {
                let nv = emit_dyn_update_val(a, br, ov, pv, ctx);
                a.emit_prim(
                    br,
                    PrimOp::ArraySet,
                    &[arr, idx, nv],
                    ctx.out_fact.clone(),
                    sp,
                )
            },
        )
    } else {
        pu[0]
    };
    a.set_region_results(br_upd, &[upd_v]);
    (br_del, br_upd)
}
