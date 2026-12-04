//! Accessor and bounded trailing-slice RVSDG emitters supporting
//! [`crate::frames_lower`] (`R4-01b/frame-ring`).

use zed_intern::SymId;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::frames::{FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec};
use crate::frames_lower::{arr_int_fact, bool_fact, int_fact};
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId};
use crate::theta_lower::ZirAppender;

struct AccessCtx {
    bounds: FrameBoundsProof,
    oob_atom: SymId,
    res_fact: EdgeFact,
    sp: Span,
}

#[derive(Clone, Copy)]
struct AccessParams {
    total: ValueId,
    ring: ValueId,
    sent: ValueId,
}

pub(crate) fn emit_access_fn(
    a: &mut ZirAppender<'_>,
    var: &FrameVarWindowSpec,
    site: FrameAccessSite,
    oob_atom: SymId,
    name: SymId,
) -> FuncId {
    let af = arr_int_fact();
    let specs = [
        ParamSpec::new(int_fact()),
        ParamSpec::new(af.clone()),
        ParamSpec::new(af.clone()),
    ];
    let (fid, fn_reg, p) = a.begin_function(name, &specs, true, site.span);
    let params = AccessParams {
        total: p[0],
        ring: p[1],
        sent: p[2],
    };
    let ctx = AccessCtx {
        bounds: site.bounds,
        oob_atom,
        res_fact: EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(oob_atom)),
        ])),
        sp: site.span,
    };

    let out = match site.kind {
        FrameAccessKind::RelativeLookback { dist } => {
            emit_relative_access(a, fn_reg, var, dist, params, &ctx)
        }
        FrameAccessKind::AbsoluteIndex { gen_index } => {
            emit_abs_access(a, fn_reg, gen_index, params, &ctx)
        }
        FrameAccessKind::SliceLastK { k } => {
            let kv = a.emit_int(fn_reg, i64::from(k), ctx.sp);
            emit_slice_last_k_zir(a, fn_reg, params.ring, kv, &af, ctx.sp)
        }
        FrameAccessKind::DynamicLookback { max_window } => {
            emit_dynamic_lookback_access(a, fn_reg, var, max_window, params, &ctx)
        }
    };
    a.set_region_results(fn_reg, &[out]);
    fid
}

fn emit_relative_access(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    var: &FrameVarWindowSpec,
    dist: u32,
    params: AccessParams,
    ctx: &AccessCtx,
) -> ValueId {
    let sp = ctx.sp;
    let dist_v = a.emit_int(reg, i64::from(dist), sp);
    let rlen = a.emit_prim(reg, PrimOp::ArrayLen, &[params.ring], int_fact(), sp);
    if ctx.bounds == FrameBoundsProof::StaticallyProved && var.sentinel_depth == 0 {
        let idx = a.emit_prim(reg, PrimOp::Sub, &[rlen, dist_v], int_fact(), sp);
        return a.emit_prim(reg, PrimOp::ArrayGet, &[params.ring, idx], int_fact(), sp);
    }
    let in_ring_len = a.emit_prim(reg, PrimOp::Ge, &[rlen, dist_v], bool_fact(), sp);
    let in_ring = if var.retention.covers_lookback(dist) {
        in_ring_len
    } else {
        a.emit_const(reg, ConstVal::Bool(false), bool_fact(), sp)
    };
    let af = arr_int_fact();
    let specs = [
        ParamSpec::new(af.clone()),
        ParamSpec::new(af),
        ParamSpec::new(int_fact()),
    ];
    let (br_hit, ph) = a.create_region(RegionKind::GammaBranch, &specs);
    let d_h = a.emit_int(br_hit, i64::from(dist), sp);
    let len_h = a.emit_prim(br_hit, PrimOp::ArrayLen, &[ph[0]], int_fact(), sp);
    let idx_h = a.emit_prim(br_hit, PrimOp::Sub, &[len_h, d_h], int_fact(), sp);
    let hit_v = a.emit_prim(br_hit, PrimOp::ArrayGet, &[ph[0], idx_h], int_fact(), sp);
    a.set_region_results(br_hit, &[hit_v]);

    let (br_miss, pm) = a.create_region(RegionKind::GammaBranch, &specs);
    let miss_v = emit_sentinel_or_oob(a, br_miss, dist, pm[1], pm[2], ctx);
    a.set_region_results(br_miss, &[miss_v]);

    let out_f = if ctx.bounds == FrameBoundsProof::StaticallyProved {
        int_fact()
    } else {
        ctx.res_fact.clone()
    };
    a.emit_gamma(
        reg,
        in_ring,
        &[params.ring, params.sent, params.total],
        &[br_miss, br_hit],
        &[out_f],
        sp,
    )[0]
}

fn emit_dynamic_lookback_access(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    var: &FrameVarWindowSpec,
    max_window: u64,
    params: AccessParams,
    ctx: &AccessCtx,
) -> ValueId {
    let sp = ctx.sp;
    let max_w_v = a.emit_int(reg, i64::try_from(max_window).unwrap_or(i64::MAX), sp);
    let one_v = a.emit_int(reg, 1, sp);
    let rem = a.emit_prim(reg, PrimOp::Mod, &[params.total, max_w_v], int_fact(), sp);
    let dyn_k = a.emit_prim(reg, PrimOp::Add, &[rem, one_v], int_fact(), sp);
    let rlen = a.emit_prim(reg, PrimOp::ArrayLen, &[params.ring], int_fact(), sp);
    if ctx.bounds == FrameBoundsProof::StaticallyProved && var.sentinel_depth == 0 {
        let idx = a.emit_prim(reg, PrimOp::Sub, &[rlen, dyn_k], int_fact(), sp);
        return a.emit_prim(reg, PrimOp::ArrayGet, &[params.ring, idx], int_fact(), sp);
    }
    let in_ring = a.emit_prim(reg, PrimOp::Ge, &[rlen, dyn_k], bool_fact(), sp);
    let af = arr_int_fact();
    let specs = [
        ParamSpec::new(af.clone()),
        ParamSpec::new(af),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_hit, ph) = a.create_region(RegionKind::GammaBranch, &specs);
    let len_h = a.emit_prim(br_hit, PrimOp::ArrayLen, &[ph[0]], int_fact(), sp);
    let idx_h = a.emit_prim(br_hit, PrimOp::Sub, &[len_h, ph[3]], int_fact(), sp);
    let hit_v = a.emit_prim(br_hit, PrimOp::ArrayGet, &[ph[0], idx_h], int_fact(), sp);
    a.set_region_results(br_hit, &[hit_v]);

    let (br_miss, pm) = a.create_region(RegionKind::GammaBranch, &specs);
    let miss_v = emit_sentinel_or_oob_val(a, br_miss, pm[3], pm[1], pm[2], ctx);
    a.set_region_results(br_miss, &[miss_v]);

    let out_f = if ctx.bounds == FrameBoundsProof::StaticallyProved {
        int_fact()
    } else {
        ctx.res_fact.clone()
    };
    a.emit_gamma(
        reg,
        in_ring,
        &[params.ring, params.sent, params.total, dyn_k],
        &[br_miss, br_hit],
        &[out_f],
        sp,
    )[0]
}

fn emit_sentinel_or_oob(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    dist: u32,
    sent_v: ValueId,
    total_v: ValueId,
    ctx: &AccessCtx,
) -> ValueId {
    let d_v = a.emit_int(reg, i64::from(dist), ctx.sp);
    emit_sentinel_or_oob_val(a, reg, d_v, sent_v, total_v, ctx)
}

fn emit_sentinel_or_oob_val(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    d_v: ValueId,
    sent_v: ValueId,
    total_v: ValueId,
    ctx: &AccessCtx,
) -> ValueId {
    let sp = ctx.sp;
    let neg_d = a.emit_prim(reg, PrimOp::Sub, &[d_v, total_v], int_fact(), sp);
    let slen = a.emit_prim(reg, PrimOp::ArrayLen, &[sent_v], int_fact(), sp);
    if ctx.bounds == FrameBoundsProof::StaticallyProved {
        let s_idx = a.emit_prim(reg, PrimOp::Sub, &[slen, neg_d], int_fact(), sp);
        return a.emit_prim(reg, PrimOp::ArrayGet, &[sent_v, s_idx], int_fact(), sp);
    }
    let zero = a.emit_int(reg, 0, sp);
    let pos = a.emit_prim(reg, PrimOp::Gt, &[neg_d, zero], bool_fact(), sp);
    let fits = a.emit_prim(reg, PrimOp::Le, &[neg_d, slen], bool_fact(), sp);
    let ok = a.emit_prim(reg, PrimOp::And, &[pos, fits], bool_fact(), sp);

    let specs = [
        ParamSpec::new(arr_int_fact()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_oob, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let oob_v = a.emit_const(
        br_oob,
        ConstVal::Atom(ctx.oob_atom),
        EdgeFact::typed(ZirType::Atom(Some(ctx.oob_atom))),
        sp,
    );
    a.set_region_results(br_oob, &[oob_v]);

    let (br_sent, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    let s_idx = a.emit_prim(br_sent, PrimOp::Sub, &[ps[1], ps[2]], int_fact(), sp);
    let sv = a.emit_prim(br_sent, PrimOp::ArrayGet, &[ps[0], s_idx], int_fact(), sp);
    a.set_region_results(br_sent, &[sv]);

    a.emit_gamma(
        reg,
        ok,
        &[sent_v, slen, neg_d],
        &[br_oob, br_sent],
        std::slice::from_ref(&ctx.res_fact),
        sp,
    )[0]
}

fn emit_abs_access(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    gen_index: u64,
    params: AccessParams,
    ctx: &AccessCtx,
) -> ValueId {
    let sp = ctx.sp;
    let g_v = a.emit_int(reg, i64::try_from(gen_index).unwrap_or(i64::MAX), sp);
    let rlen = a.emit_prim(reg, PrimOp::ArrayLen, &[params.ring], int_fact(), sp);
    let win_start = a.emit_prim(reg, PrimOp::Sub, &[params.total, rlen], int_fact(), sp);
    let idx = a.emit_prim(reg, PrimOp::Sub, &[g_v, win_start], int_fact(), sp);
    if ctx.bounds == FrameBoundsProof::StaticallyProved {
        return a.emit_prim(reg, PrimOp::ArrayGet, &[params.ring, idx], int_fact(), sp);
    }
    let in_lo = a.emit_prim(reg, PrimOp::Ge, &[g_v, win_start], bool_fact(), sp);
    let in_hi = a.emit_prim(reg, PrimOp::Lt, &[g_v, params.total], bool_fact(), sp);
    let in_win = a.emit_prim(reg, PrimOp::And, &[in_lo, in_hi], bool_fact(), sp);

    let specs = [ParamSpec::new(arr_int_fact()), ParamSpec::new(int_fact())];
    let (br_oob, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let oob_v = a.emit_const(
        br_oob,
        ConstVal::Atom(ctx.oob_atom),
        EdgeFact::typed(ZirType::Atom(Some(ctx.oob_atom))),
        sp,
    );
    a.set_region_results(br_oob, &[oob_v]);

    let (br_hit, ph) = a.create_region(RegionKind::GammaBranch, &specs);
    let hv = a.emit_prim(br_hit, PrimOp::ArrayGet, &[ph[0], ph[1]], int_fact(), sp);
    a.set_region_results(br_hit, &[hv]);

    a.emit_gamma(
        reg,
        in_win,
        &[params.ring, idx],
        &[br_oob, br_hit],
        std::slice::from_ref(&ctx.res_fact),
        sp,
    )[0]
}

pub(crate) fn emit_snapshot_fn(a: &mut ZirAppender<'_>, name: SymId, sp: Span) -> FuncId {
    let af = arr_int_fact();
    let specs = [ParamSpec::new(af.clone()), ParamSpec::new(int_fact())];
    let (fid, fn_reg, p) = a.begin_function(name, &specs, true, sp);
    let out = emit_slice_last_k_zir(a, fn_reg, p[0], p[1], &af, sp);
    a.set_region_results(fn_reg, &[out]);
    fid
}

pub(crate) fn emit_slice_last_k_zir(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    arr: ValueId,
    k_val: ValueId,
    af: &EdgeFact,
    sp: Span,
) -> ValueId {
    let zero = a.emit_int(reg, 0, sp);
    let k_pos = a.emit_prim(reg, PrimOp::Gt, &[k_val, zero], bool_fact(), sp);
    let specs = [ParamSpec::new(af.clone()), ParamSpec::new(int_fact())];
    let (br_empty, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let empty = a.emit_prim(br_empty, PrimOp::ArrayMake, &[], af.clone(), sp);
    a.set_region_results(br_empty, &[empty]);

    let (br_pos, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let len = a.emit_prim(br_pos, PrimOp::ArrayLen, &[pp[0]], int_fact(), sp);
    let over = a.emit_prim(br_pos, PrimOp::Gt, &[len, pp[1]], bool_fact(), sp);
    let ispecs = [
        ParamSpec::new(af.clone()),
        ParamSpec::new(int_fact()),
        ParamSpec::new(int_fact()),
    ];
    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &ispecs);
    a.set_region_results(br_keep, &[pk[0]]);
    let (br_trim, pt) = a.create_region(RegionKind::GammaBranch, &ispecs);
    let start = a.emit_prim(br_trim, PrimOp::Sub, &[pt[1], pt[2]], int_fact(), sp);
    let sliced = a.emit_prim(
        br_trim,
        PrimOp::ArraySlice,
        &[pt[0], start, pt[1]],
        af.clone(),
        sp,
    );
    a.set_region_results(br_trim, &[sliced]);
    let pos_out = a.emit_gamma(
        br_pos,
        over,
        &[pp[0], len, pp[1]],
        &[br_keep, br_trim],
        std::slice::from_ref(af),
        sp,
    )[0];
    a.set_region_results(br_pos, &[pos_out]);

    a.emit_gamma(
        reg,
        k_pos,
        &[arr, k_val],
        &[br_empty, br_pos],
        std::slice::from_ref(af),
        sp,
    )[0]
}
