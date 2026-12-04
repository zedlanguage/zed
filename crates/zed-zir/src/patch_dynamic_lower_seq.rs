//! `Seq` dynamic RVSDG lowering helpers backing [`crate::patch_dynamic_lower`].

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::PatchOpKind;
use crate::patch_dynamic_lower::{
    DynLowerCtx, emit_dyn_update_val, emit_sticky_guard, emit_tag_dispatch,
};
use crate::patch_dynamic_lower_rank::{emit_array_insert_at, emit_array_remove_at};
use crate::patch_lower::seq_pair_fact;
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

pub(crate) fn emit_dyn_seq_step(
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
    let (found, pos) = emit_seq_find_origin(a, br_ok, po[0], po[1], ctx);
    let fspecs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &fspecs);
    let abs_v = emit_dyn_seq_absent(a, br_abs, pa[0], pa[1], pa[2], pa[3], ctx);
    a.set_region_results(br_abs, &[abs_v]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &fspecs);
    let pres_v = emit_dyn_seq_present(a, br_pres, pp[0], pp[4], pp[2], pp[3], ctx);
    a.set_region_results(br_pres, &[pres_v]);

    let ok_res = a.emit_gamma(
        br_ok,
        found,
        &[po[0], po[1], po[2], po[3], pos],
        &[br_abs, br_pres],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0];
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

fn emit_seq_find_origin(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> (ValueId, ValueId) {
    let sp = ctx.span;
    let zero = a.emit_int(reg, 0, sp);
    let len = a.emit_prim(reg, PrimOp::ArrayLen, &[cur], pure_int_fact(), sp);
    let non_empty = a.emit_prim(reg, PrimOp::Lt, &[zero, len], pure_bool_fact(), sp);
    let gspecs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_empty, _) = a.create_region(RegionKind::GammaBranch, &gspecs);
    let f0 = a.emit_const(br_empty, ConstVal::Bool(false), pure_bool_fact(), sp);
    let z0 = a.emit_int(br_empty, 0, sp);
    a.set_region_results(br_empty, &[f0, z0]);

    let (br_scan, ps) = a.create_region(RegionKind::GammaBranch, &gspecs);
    let (found, pos) = emit_seq_find_theta(a, br_scan, ps[0], ps[1], ctx);
    a.set_region_results(br_scan, &[found, pos]);

    let res = a.emit_gamma(
        reg,
        non_empty,
        &[cur, key],
        &[br_empty, br_scan],
        &[pure_bool_fact(), pure_int_fact()],
        sp,
    );
    (res[0], res[1])
}

fn emit_seq_find_theta(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> (ValueId, ValueId) {
    let sp = ctx.span;
    let init_j = a.emit_int(reg, 0, sp);
    let init_f = a.emit_const(reg, ConstVal::Bool(false), pure_bool_fact(), sp);
    let init_p = a.emit_int(reg, 0, sp);
    let th_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_bool_fact()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (tb, tp) = a.create_region(RegionKind::ThetaBody, &th_specs);
    let pair_f = seq_pair_fact(ctx.plan, &ctx.val_fact);
    let pair = a.emit_prim(tb, PrimOp::ArrayGet, &[tp[3], tp[0]], pair_f, sp);
    let ek = a.emit_prim(tb, PrimOp::TupleGet(0), &[pair], pure_int_fact(), sp);
    let hit = a.emit_prim(tb, PrimOp::Eq, &[ek, tp[4]], pure_bool_fact(), sp);
    let nf = a.emit_prim(tb, PrimOp::Or, &[tp[1], hit], pure_bool_fact(), sp);
    let pspecs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &pspecs);
    a.set_region_results(br_keep, &[pk[0]]);
    let (br_hit, ph) = a.create_region(RegionKind::GammaBranch, &pspecs);
    a.set_region_results(br_hit, &[ph[1]]);
    let np = a.emit_gamma(
        tb,
        hit,
        &[tp[2], tp[0]],
        &[br_keep, br_hit],
        &[pure_int_fact()],
        sp,
    )[0];
    let one = a.emit_int(tb, 1, sp);
    let nj = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], pure_int_fact(), sp);
    let slen = a.emit_prim(tb, PrimOp::ArrayLen, &[tp[3]], pure_int_fact(), sp);
    let not_f = a.emit_prim(tb, PrimOp::Not, &[nf], pure_bool_fact(), sp);
    let more = a.emit_prim(tb, PrimOp::Lt, &[nj, slen], pure_bool_fact(), sp);
    let cont = a.emit_prim(tb, PrimOp::And, &[not_f, more], pure_bool_fact(), sp);
    a.set_region_results(tb, &[cont, nj, nf, np, tp[3], tp[4]]);

    let outs = a
        .emit_theta(
            reg,
            tb,
            &[init_j, init_f, init_p, cur, key],
            &[
                pure_int_fact(),
                pure_bool_fact(),
                pure_int_fact(),
                ctx.out_fact.clone(),
                pure_int_fact(),
            ],
            sp,
        )
        .1;
    (outs[1], outs[2])
}

fn emit_dyn_seq_absent(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    if ctx.plan.op_kind == PatchOpKind::Splice {
        return if ctx.plan.domain_prune.may_emit_missing {
            a.emit_const(
                reg,
                ConstVal::Atom(ctx.atoms.missing),
                atom_fact(ctx.atoms.missing),
                sp,
            )
        } else {
            cur
        };
    }
    let pair_f = seq_pair_fact(ctx.plan, &ctx.val_fact);
    let bspecs = ctx.step_specs();
    let (br_set, ps) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let pair = a.emit_prim(
        br_set,
        PrimOp::TupleMake,
        &[ps[1], ps[3]],
        pair_f.clone(),
        sp,
    );
    let set_v = a.emit_prim(
        br_set,
        PrimOp::ArrayPush,
        &[ps[0], pair],
        ctx.out_fact.clone(),
        sp,
    );
    a.set_region_results(br_set, &[set_v]);

    let (br_ins, pi) = a.create_region(RegionKind::GammaBranch, &bspecs);
    a.set_region_results(br_ins, &[pi[0]]);

    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let del_v = emit_seq_missing_push(
        a,
        br_del,
        pd[0],
        pd[1],
        ctx.spec.may_contain_delete,
        &pair_f,
        ctx,
    );
    a.set_region_results(br_del, &[del_v]);

    let (br_upd, pu) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let upd_v = emit_seq_missing_push(
        a,
        br_upd,
        pu[0],
        pu[1],
        ctx.spec.may_contain_update,
        &pair_f,
        ctx,
    );
    a.set_region_results(br_upd, &[upd_v]);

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

fn emit_seq_missing_push(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    enabled: bool,
    pair_f: &EdgeFact,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    if !enabled || !ctx.plan.domain_prune.may_emit_missing {
        return cur;
    }
    let sp = ctx.span;
    let miss = a.emit_const(
        reg,
        ConstVal::Atom(ctx.atoms.missing),
        atom_fact(ctx.atoms.missing),
        sp,
    );
    let pair = a.emit_prim(reg, PrimOp::TupleMake, &[key, miss], pair_f.clone(), sp);
    a.emit_prim(
        reg,
        PrimOp::ArrayPush,
        &[cur, pair],
        ctx.out_fact.clone(),
        sp,
    )
}

fn emit_dyn_seq_present(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    pos: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let pair_f = seq_pair_fact(ctx.plan, &ctx.val_fact);
    let (br_set, br_ins) = emit_seq_set_ins_branches(a, &pair_f, ctx);
    let (br_del, br_upd) = emit_seq_del_upd_branches(a, &pair_f, ctx);
    emit_tag_dispatch(
        a,
        reg,
        cur,
        pos,
        tag,
        val,
        ctx,
        [br_set, br_ins, br_del, br_upd],
    )
}

fn emit_seq_set_ins_branches(
    a: &mut ZirAppender<'_>,
    pair_f: &EdgeFact,
    ctx: &DynLowerCtx<'_>,
) -> (RegionId, RegionId) {
    let sp = ctx.span;
    let bspecs = ctx.step_specs();
    let (br_set, ps) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let pair_p = a.emit_prim(
        br_set,
        PrimOp::ArrayGet,
        &[ps[0], ps[1]],
        pair_f.clone(),
        sp,
    );
    let orig_k = a.emit_prim(br_set, PrimOp::TupleGet(0), &[pair_p], pure_int_fact(), sp);
    let new_pair = a.emit_prim(
        br_set,
        PrimOp::TupleMake,
        &[orig_k, ps[3]],
        pair_f.clone(),
        sp,
    );
    let set_v = a.emit_prim(
        br_set,
        PrimOp::ArraySet,
        &[ps[0], ps[1], new_pair],
        ctx.out_fact.clone(),
        sp,
    );
    a.set_region_results(br_set, &[set_v]);

    let (br_ins, pi) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let ins_v = if ctx.plan.op_kind == PatchOpKind::Splice && ctx.spec.may_contain_insert {
        let pair_p = a.emit_prim(
            br_ins,
            PrimOp::ArrayGet,
            &[pi[0], pi[1]],
            pair_f.clone(),
            sp,
        );
        let orig_k = a.emit_prim(br_ins, PrimOp::TupleGet(0), &[pair_p], pure_int_fact(), sp);
        let ins_pair = a.emit_prim(
            br_ins,
            PrimOp::TupleMake,
            &[orig_k, pi[3]],
            pair_f.clone(),
            sp,
        );
        emit_array_insert_at(a, br_ins, pi[0], pi[1], ins_pair, ctx)
    } else {
        pi[0]
    };
    a.set_region_results(br_ins, &[ins_v]);
    (br_set, br_ins)
}

fn emit_seq_del_upd_branches(
    a: &mut ZirAppender<'_>,
    pair_f: &EdgeFact,
    ctx: &DynLowerCtx<'_>,
) -> (RegionId, RegionId) {
    let sp = ctx.span;
    let bspecs = ctx.step_specs();
    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let del_v = if ctx.spec.may_contain_delete {
        let pair_p = a.emit_prim(
            br_del,
            PrimOp::ArrayGet,
            &[pd[0], pd[1]],
            pair_f.clone(),
            sp,
        );
        let old = a.emit_prim(
            br_del,
            PrimOp::TupleGet(1),
            &[pair_p],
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
        let pair_p = a.emit_prim(
            br_upd,
            PrimOp::ArrayGet,
            &[pu[0], pu[1]],
            pair_f.clone(),
            sp,
        );
        let old = a.emit_prim(
            br_upd,
            PrimOp::TupleGet(1),
            &[pair_p],
            ctx.val_fact.clone(),
            sp,
        );
        emit_seq_upd_sticky(a, br_upd, pu[0], pu[1], old, pu[3], pair_f, ctx)
    } else {
        pu[0]
    };
    a.set_region_results(br_upd, &[upd_v]);
    (br_del, br_upd)
}

#[expect(
    clippy::too_many_arguments,
    reason = "seq update sticky helper threads appender, region, cur, pos, old, payload, pair_f, and ctx"
)]
fn emit_seq_upd_sticky(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    pos: ValueId,
    old: ValueId,
    payload: ValueId,
    pair_f: &EdgeFact,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    emit_sticky_guard(
        a,
        reg,
        cur,
        pos,
        old,
        payload,
        ctx,
        |a, br, arr, idx, ov, pv| {
            let nv = emit_dyn_update_val(a, br, ov, pv, ctx);
            let cur_p = a.emit_prim(br, PrimOp::ArrayGet, &[arr, idx], pair_f.clone(), sp);
            let ok_k = a.emit_prim(br, PrimOp::TupleGet(0), &[cur_p], pure_int_fact(), sp);
            let np = a.emit_prim(br, PrimOp::TupleMake, &[ok_k, nv], pair_f.clone(), sp);
            a.emit_prim(
                br,
                PrimOp::ArraySet,
                &[arr, idx, np],
                ctx.out_fact.clone(),
                sp,
            )
        },
    )
}
