//! Pure `Int -> Int` ZIR helpers implementing exact Griewank–Walther binomial
//! Revolve arithmetic (`beta(c, r)`, `min_reps(n, c)`, `revolve_delta(n, c)`)
//! for runtime checkpointed `Theta` loops (composable with `ad_jvp` for `hvp`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId};

use super::ctrl::VjpState;

/// Cached pure-integer ZIR helper functions for binomial Revolve checkpointing.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RevolveZirHelpers {
    pub(crate) beta_fn: FuncId,
    pub(crate) min_reps_fn: FuncId,
    pub(crate) delta_fn: FuncId,
}

/// Lazily emits and caches `revolve_beta`, `revolve_min_reps`, and `revolve_delta`
/// pure `Int`-only helpers in `st.builder`.
pub(crate) fn ensure_revolve_helpers(st: &mut VjpState<'_>, span: Span) -> RevolveZirHelpers {
    if let Some(h) = st.revolve_helpers {
        return h;
    }
    let beta_fn = emit_revolve_beta_fn(st, span);
    let min_reps_fn = emit_revolve_min_reps_fn(st, beta_fn, span);
    let delta_fn = emit_revolve_delta_fn(st, beta_fn, min_reps_fn, span);
    let helpers = RevolveZirHelpers {
        beta_fn,
        min_reps_fn,
        delta_fn,
    };
    st.revolve_helpers = Some(helpers);
    helpers
}

/// Emits `revolve_beta(c: Int, r: Int) -> Int = C(c + r, min(c, r))` (capped at `10^12`).
fn emit_revolve_beta_fn(st: &mut VjpState<'_>, span: Span) -> FuncId {
    let name = st.fresh_helper_sym();
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (fid, b, p) = st.builder.begin_function(name, &specs, false, span);
    let z0 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let c_pos = st
        .builder
        .emit_prim_ty(b, PrimOp::Gt, &[p[0], z0], ZirType::Bool, span);
    let r_pos = st
        .builder
        .emit_prim_ty(b, PrimOp::Gt, &[p[1], z0], ZirType::Bool, span);
    let both_pos = st
        .builder
        .emit_prim_ty(b, PrimOp::And, &[c_pos, r_pos], ZirType::Bool, span);

    let (br_one, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let k1 = st
        .builder
        .emit_const_ty(br_one, ConstVal::Int(Int::one()), ZirType::Int, span);
    st.builder.set_region_results(br_one, &[k1]);

    let (br_loop, lp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let res = emit_beta_loop(st, br_loop, lp[0], lp[1], span);
    st.builder.set_region_results(br_loop, &[res]);

    let out = st.builder.emit_gamma(
        b,
        both_pos,
        &[p[0], p[1]],
        &[br_one, br_loop],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    st.builder.set_region_results(b, &[out]);
    fid
}

fn emit_beta_loop(
    st: &mut VjpState<'_>,
    parent: RegionId,
    c: ValueId,
    r: ValueId,
    span: Span,
) -> ValueId {
    let c_lt_r = st
        .builder
        .emit_prim_ty(parent, PrimOp::Lt, &[c, r], ZirType::Bool, span);
    let k = emit_select_int(st, parent, c_lt_r, c, r, span);
    let sum = st
        .builder
        .emit_prim_ty(parent, PrimOp::Add, &[c, r], ZirType::Int, span);
    let base = st
        .builder
        .emit_prim_ty(parent, PrimOp::Sub, &[sum, k], ZirType::Int, span);
    let one = st
        .builder
        .emit_const_ty(parent, ConstVal::Int(Int::one()), ZirType::Int, span);

    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (tb, tp) = st.builder.create_region(RegionKind::ThetaBody, &tb_specs);
    let t1 = st
        .builder
        .emit_const_ty(tb, ConstVal::Int(Int::one()), ZirType::Int, span);
    let cap = st.builder.emit_const_ty(
        tb,
        ConstVal::Int(Int::from(1_000_000_000_000i64)),
        ZirType::Int,
        span,
    );
    let num_f = st
        .builder
        .emit_prim_ty(tb, PrimOp::Add, &[tp[2], tp[0]], ZirType::Int, span);
    let prod = st
        .builder
        .emit_prim_ty(tb, PrimOp::Mul, &[tp[1], num_f], ZirType::Int, span);
    let raw_next = st
        .builder
        .emit_prim_ty(tb, PrimOp::Div, &[prod, tp[0]], ZirType::Int, span);
    let capped = st
        .builder
        .emit_prim_ty(tb, PrimOp::Gt, &[raw_next, cap], ZirType::Bool, span);
    let next_res = emit_select_int(st, tb, capped, cap, raw_next, span);
    let next_i = st
        .builder
        .emit_prim_ty(tb, PrimOp::Add, &[tp[0], t1], ZirType::Int, span);
    let not_cap = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[next_res, cap], ZirType::Bool, span);
    let more = st
        .builder
        .emit_prim_ty(tb, PrimOp::Le, &[next_i, tp[3]], ZirType::Bool, span);
    let cont = st
        .builder
        .emit_prim_ty(tb, PrimOp::And, &[more, not_cap], ZirType::Bool, span);
    st.builder
        .set_region_results(tb, &[cont, next_i, next_res, tp[2], tp[3]]);

    let outs = st.builder.emit_theta(
        parent,
        tb,
        &[one, one, base, k],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    );
    outs[1]
}

/// Emits `revolve_min_reps(n: Int, c: Int) -> Int`: smallest `r >= 0` with `beta(c, r) >= n`.
fn emit_revolve_min_reps_fn(st: &mut VjpState<'_>, beta_fn: FuncId, span: Span) -> FuncId {
    let name = st.fresh_helper_sym();
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (fid, b, p) = st.builder.begin_function(name, &specs, false, span);
    let k0 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let k1 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::one()), ZirType::Int, span);
    let n_le_1 = st
        .builder
        .emit_prim_ty(b, PrimOp::Le, &[p[0], k1], ZirType::Bool, span);
    let c_le_0 = st
        .builder
        .emit_prim_ty(b, PrimOp::Le, &[p[1], k0], ZirType::Bool, span);
    let trivial = st
        .builder
        .emit_prim_ty(b, PrimOp::Or, &[n_le_1, c_le_0], ZirType::Bool, span);

    let (br_z, _) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let z0 = st
        .builder
        .emit_const_ty(br_z, ConstVal::Int(Int::zero()), ZirType::Int, span);
    st.builder.set_region_results(br_z, &[z0]);

    let br_s = emit_revolve_min_reps_search_branch(st, beta_fn, &specs, span);

    let out = st.builder.emit_gamma(
        b,
        trivial,
        &[p[0], p[1]],
        &[br_s, br_z],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    st.builder.set_region_results(b, &[out]);
    fid
}

fn emit_revolve_min_reps_search_branch(
    st: &mut VjpState<'_>,
    beta_fn: FuncId,
    specs: &[ParamSpec],
    span: Span,
) -> RegionId {
    let (br_s, sp) = st.builder.create_region(RegionKind::GammaBranch, specs);
    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (tb, tp) = st.builder.create_region(RegionKind::ThetaBody, &tb_specs);
    let bv = st.builder.emit_apply(
        tb,
        ApplyTarget::Direct(beta_fn),
        &[tp[2], tp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let cap = st.builder.emit_const_ty(
        tb,
        ConstVal::Int(Int::from(1_000_000_000_000i64)),
        ZirType::Int,
        span,
    );
    let lt_n = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[bv, tp[1]], ZirType::Bool, span);
    let lt_cap = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[bv, cap], ZirType::Bool, span);
    let r_lt_n = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[tp[0], tp[1]], ZirType::Bool, span);
    let can_grow = st
        .builder
        .emit_prim_ty(tb, PrimOp::And, &[lt_cap, r_lt_n], ZirType::Bool, span);
    let need_more =
        st.builder
            .emit_prim_ty(tb, PrimOp::And, &[lt_n, can_grow], ZirType::Bool, span);
    let t1 = st
        .builder
        .emit_const_ty(tb, ConstVal::Int(Int::one()), ZirType::Int, span);
    let r_inc = st
        .builder
        .emit_prim_ty(tb, PrimOp::Add, &[tp[0], t1], ZirType::Int, span);
    let next_r = emit_select_int(st, tb, need_more, r_inc, tp[0], span);
    st.builder
        .set_region_results(tb, &[need_more, next_r, tp[1], tp[2]]);
    let r0 = st
        .builder
        .emit_const_ty(br_s, ConstVal::Int(Int::one()), ZirType::Int, span);
    let r_out = st.builder.emit_theta(
        br_s,
        tb,
        &[r0, sp[0], sp[1]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    )[0];
    st.builder.set_region_results(br_s, &[r_out]);
    br_s
}

/// Emits `revolve_delta(n: Int, c: Int) -> Int`: optimal Griewank–Walther binomial
/// forward checkpoint offset in `[1, n - 1]` for `n >= 2, c >= 2`.
fn emit_revolve_delta_fn(
    st: &mut VjpState<'_>,
    beta_fn: FuncId,
    min_reps_fn: FuncId,
    span: Span,
) -> FuncId {
    let name = st.fresh_helper_sym();
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (fid, b, p) = st.builder.begin_function(name, &specs, false, span);
    let (n, c) = (p[0], p[1]);
    let k0 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let k1 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::one()), ZirType::Int, span);
    let k2 = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::from(2i64)), ZirType::Int, span);
    let r = st.builder.emit_apply(
        b,
        ApplyTarget::Direct(min_reps_fn),
        &[n, c],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let r_ge_2 = st
        .builder
        .emit_prim_ty(b, PrimOp::Ge, &[r, k2], ZirType::Bool, span);
    let r_m2 = st
        .builder
        .emit_prim_ty(b, PrimOp::Sub, &[r, k2], ZirType::Int, span);
    let b_left_raw = st.builder.emit_apply(
        b,
        ApplyTarget::Direct(beta_fn),
        &[c, r_m2],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let lo1 = emit_select_int(st, b, r_ge_2, b_left_raw, k0, span);
    let c_m1 = st
        .builder
        .emit_prim_ty(b, PrimOp::Sub, &[c, k1], ZirType::Int, span);
    let b_right = st.builder.emit_apply(
        b,
        ApplyTarget::Direct(beta_fn),
        &[c_m1, r],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let lo2 = st
        .builder
        .emit_prim_ty(b, PrimOp::Sub, &[n, b_right], ZirType::Int, span);
    let lo1_gt = st
        .builder
        .emit_prim_ty(b, PrimOp::Gt, &[lo1, lo2], ZirType::Bool, span);
    let lo = emit_select_int(st, b, lo1_gt, lo1, lo2, span);
    let lo_lt_1 = st
        .builder
        .emit_prim_ty(b, PrimOp::Lt, &[lo, k1], ZirType::Bool, span);
    let clamped_lo = emit_select_int(st, b, lo_lt_1, k1, lo, span);
    let max_d = st
        .builder
        .emit_prim_ty(b, PrimOp::Sub, &[n, k1], ZirType::Int, span);
    let too_hi = st
        .builder
        .emit_prim_ty(b, PrimOp::Gt, &[clamped_lo, max_d], ZirType::Bool, span);
    let delta = emit_select_int(st, b, too_hi, max_d, clamped_lo, span);
    st.builder.set_region_results(b, &[delta]);
    fid
}

/// Emits `if cond { when_true } else { when_false }` over `Int`.
pub(crate) fn emit_select_int(
    st: &mut VjpState<'_>,
    parent: RegionId,
    cond: ValueId,
    when_true: ValueId,
    when_false: ValueId,
    span: Span,
) -> ValueId {
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_f, fp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_f, &[fp[0]]);
    let (br_t, tp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    st.builder.set_region_results(br_t, &[tp[1]]);
    st.builder.emit_gamma(
        parent,
        cond,
        &[when_false, when_true],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0]
}
