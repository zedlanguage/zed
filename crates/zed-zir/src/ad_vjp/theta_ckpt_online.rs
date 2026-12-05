//! Stumm–Walther online binomial checkpoint eviction for bounded-slot
//! (`<= max_slots`) RVSDG `Theta` loops when `T` is unknown or exceeds `step_hint`.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, PrimOp, RegionId, RegionKind, ValueId};

use super::ctrl::VjpState;
use super::theta_ckpt::CkptTypes;
use super::theta_revolve::emit_select_int;

/// Stumm–Walther online binomial checkpoint update: fills until `max_slots`,
/// then evicts the leftmost `j in 1..max_slots` whose merged interval fits
/// within `beta(max_slots - j + 1, r - 1)` and pushes `(next_t, next_s)`.
pub(crate) fn emit_online_binomial_update(
    st: &mut VjpState<'_>,
    parent: RegionId,
    next_t: ValueId,
    next_s: ValueId,
    ckpts: ValueId,
    cty: &CkptTypes<'_>,
    span: Span,
) -> ValueId {
    let len = st
        .builder
        .emit_prim_ty(parent, PrimOp::ArrayLen, &[ckpts], ZirType::Int, span);
    let cap = st.builder.emit_const_ty(
        parent,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let has_room = st
        .builder
        .emit_prim_ty(parent, PrimOp::Lt, &[len, cap], ZirType::Bool, span);
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.state_ty.clone()),
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
    ];
    let (br_push, pp) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let entry = st.builder.emit_prim_ty(
        br_push,
        PrimOp::TupleMake,
        &[pp[0], pp[1]],
        cty.ckpt_ty.clone(),
        span,
    );
    let pushed = st.builder.emit_prim_ty(
        br_push,
        PrimOp::ArrayPush,
        &[pp[2], entry],
        cty.ckpts_ty.clone(),
        span,
    );
    st.builder.set_region_results(br_push, &[pushed]);

    let (br_evict, ep) = st.builder.create_region(RegionKind::GammaBranch, &specs);
    let evicted = emit_online_evict_and_push(st, br_evict, ep[0], ep[1], ep[2], cty, span);
    st.builder.set_region_results(br_evict, &[evicted]);

    st.builder.emit_gamma(
        parent,
        has_room,
        &[next_t, next_s, ckpts],
        &[br_evict, br_push],
        &[EdgeFact::typed(cty.ckpts_ty.clone())],
        span,
    )[0]
}

fn emit_online_evict_and_push(
    st: &mut VjpState<'_>,
    parent: RegionId,
    next_t: ValueId,
    next_s: ValueId,
    ckpts: ValueId,
    cty: &CkptTypes<'_>,
    span: Span,
) -> ValueId {
    let k1 = st
        .builder
        .emit_const_ty(parent, ConstVal::Int(Int::one()), ZirType::Int, span);
    let z0 = st
        .builder
        .emit_const_ty(parent, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let cap = st.builder.emit_const_ty(
        parent,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let step_p1 = st
        .builder
        .emit_prim_ty(parent, PrimOp::Add, &[next_t, k1], ZirType::Int, span);
    let r = st.builder.emit_apply(
        parent,
        ApplyTarget::Direct(cty.revolve.min_reps_fn),
        &[step_p1, cap],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let r_m1 = st
        .builder
        .emit_prim_ty(parent, PrimOp::Sub, &[r, k1], ZirType::Int, span);
    let victim = emit_find_online_victim(st, parent, next_t, ckpts, r_m1, cty, span);
    let has_victim =
        st.builder
            .emit_prim_ty(parent, PrimOp::Gt, &[victim, z0], ZirType::Bool, span);

    let s_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.state_ty.clone()),
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_keep, kp) = st.builder.create_region(RegionKind::GammaBranch, &s_specs);
    st.builder.set_region_results(br_keep, &[kp[2]]);
    let br_spl = build_splice_push_branch(st, &s_specs, cty, span);

    st.builder.emit_gamma(
        parent,
        has_victim,
        &[next_t, next_s, ckpts, victim],
        &[br_keep, br_spl],
        &[EdgeFact::typed(cty.ckpts_ty.clone())],
        span,
    )[0]
}

fn build_splice_push_branch(
    st: &mut VjpState<'_>,
    s_specs: &[ParamSpec; 4],
    cty: &CkptTypes<'_>,
    span: Span,
) -> RegionId {
    let (br, sp) = st.builder.create_region(RegionKind::GammaBranch, s_specs);
    let sz0 = st
        .builder
        .emit_const_ty(br, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let sk1 = st
        .builder
        .emit_const_ty(br, ConstVal::Int(Int::one()), ZirType::Int, span);
    let scap = st.builder.emit_const_ty(
        br,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let vp1 = st
        .builder
        .emit_prim_ty(br, PrimOp::Add, &[sp[3], sk1], ZirType::Int, span);
    let left = st.builder.emit_prim_ty(
        br,
        PrimOp::ArraySlice,
        &[sp[2], sz0, sp[3]],
        cty.ckpts_ty.clone(),
        span,
    );
    let right = st.builder.emit_prim_ty(
        br,
        PrimOp::ArraySlice,
        &[sp[2], vp1, scap],
        cty.ckpts_ty.clone(),
        span,
    );
    let merged = st.builder.emit_prim_ty(
        br,
        PrimOp::ArrayConcat,
        &[left, right],
        cty.ckpts_ty.clone(),
        span,
    );
    let entry = st.builder.emit_prim_ty(
        br,
        PrimOp::TupleMake,
        &[sp[0], sp[1]],
        cty.ckpt_ty.clone(),
        span,
    );
    let pushed = st.builder.emit_prim_ty(
        br,
        PrimOp::ArrayPush,
        &[merged, entry],
        cty.ckpts_ty.clone(),
        span,
    );
    st.builder.set_region_results(br, &[pushed]);
    br
}

fn emit_find_online_victim(
    st: &mut VjpState<'_>,
    parent: RegionId,
    next_t: ValueId,
    ckpts: ValueId,
    r_m1: ValueId,
    cty: &CkptTypes<'_>,
    span: Span,
) -> ValueId {
    let tb = build_victim_scan_body(st, cty, span);
    let init_j = st
        .builder
        .emit_const_ty(parent, ConstVal::Int(Int::one()), ZirType::Int, span);
    let init_v = st
        .builder
        .emit_const_ty(parent, ConstVal::Int(Int::zero()), ZirType::Int, span);
    st.builder.emit_theta(
        parent,
        tb,
        &[init_j, init_v, next_t, ckpts, r_m1],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(cty.ckpts_ty.clone()),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    )[1]
}

fn build_victim_scan_body(st: &mut VjpState<'_>, cty: &CkptTypes<'_>, span: Span) -> RegionId {
    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (tb, tp) = st.builder.create_region(RegionKind::ThetaBody, &tb_specs);
    let t1 = st
        .builder
        .emit_const_ty(tb, ConstVal::Int(Int::one()), ZirType::Int, span);
    let tz0 = st
        .builder
        .emit_const_ty(tb, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let tcap = st.builder.emit_const_ty(
        tb,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let jm1 = st
        .builder
        .emit_prim_ty(tb, PrimOp::Sub, &[tp[0], t1], ZirType::Int, span);
    let prev_ck = st.builder.emit_prim_ty(
        tb,
        PrimOp::ArrayGet,
        &[tp[3], jm1],
        cty.ckpt_ty.clone(),
        span,
    );
    let prev_t = st
        .builder
        .emit_prim_ty(tb, PrimOp::TupleGet(0), &[prev_ck], ZirType::Int, span);
    let jp1 = st
        .builder
        .emit_prim_ty(tb, PrimOp::Add, &[tp[0], t1], ZirType::Int, span);
    let nxt_t = emit_victim_next_t(st, tb, tp[3], jp1, tp[2], tcap, cty, span);
    let gap = st
        .builder
        .emit_prim_ty(tb, PrimOp::Sub, &[nxt_t, prev_t], ZirType::Int, span);
    let avail = st
        .builder
        .emit_prim_ty(tb, PrimOp::Sub, &[tcap, jm1], ZirType::Int, span);
    let allowed = st.builder.emit_apply(
        tb,
        ApplyTarget::Direct(cty.revolve.beta_fn),
        &[avail, tp[4]],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let fits = st
        .builder
        .emit_prim_ty(tb, PrimOp::Le, &[gap, allowed], ZirType::Bool, span);
    let new_victim = emit_select_int(st, tb, fits, tp[0], tp[1], span);
    let still_none =
        st.builder
            .emit_prim_ty(tb, PrimOp::Eq, &[new_victim, tz0], ZirType::Bool, span);
    let more = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[jp1, tcap], ZirType::Bool, span);
    let cont = st
        .builder
        .emit_prim_ty(tb, PrimOp::And, &[still_none, more], ZirType::Bool, span);
    st.builder
        .set_region_results(tb, &[cont, jp1, new_victim, tp[2], tp[3], tp[4]]);
    tb
}

#[expect(clippy::too_many_arguments, reason = "victim neighbor step lookup")]
fn emit_victim_next_t(
    st: &mut VjpState<'_>,
    tb: RegionId,
    ckpts: ValueId,
    jp1: ValueId,
    next_t: ValueId,
    tcap: ValueId,
    cty: &CkptTypes<'_>,
    span: Span,
) -> ValueId {
    let has_next_ck = st
        .builder
        .emit_prim_ty(tb, PrimOp::Lt, &[jp1, tcap], ZirType::Bool, span);
    let ns_specs = [
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (b_end, ep) = st.builder.create_region(RegionKind::GammaBranch, &ns_specs);
    st.builder.set_region_results(b_end, &[ep[2]]);
    let (b_arr, ap) = st.builder.create_region(RegionKind::GammaBranch, &ns_specs);
    let nxt_ck = st.builder.emit_prim_ty(
        b_arr,
        PrimOp::ArrayGet,
        &[ap[0], ap[1]],
        cty.ckpt_ty.clone(),
        span,
    );
    let nxt_ck_t =
        st.builder
            .emit_prim_ty(b_arr, PrimOp::TupleGet(0), &[nxt_ck], ZirType::Int, span);
    st.builder.set_region_results(b_arr, &[nxt_ck_t]);
    st.builder.emit_gamma(
        tb,
        has_next_ck,
        &[ckpts, jp1, next_t],
        &[b_end, b_arr],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0]
}
