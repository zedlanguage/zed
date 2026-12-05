//! Bounded-slot (`<= max_slots`) Griewank–Walther binomial Revolve (`step_hint`)
//! and Stumm–Walther online binomial forward checkpointing for RVSDG `Theta`
//! loops, plus direct `step_vjp` helper allocation.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, NodeId, PrimOp, RegionId, RegionKind, ValueId};

use super::cotan::{cotan_type_for, pack_tuple_values, packed_tuple_type, unpack_tuple_values};
use super::ctrl::{FwdRegionState, RegionJob, ThetaJob, ThetaRevInfo, VjpState};
use super::ctrl_flow::vjp_primal_zir_type;
use super::theta_ckpt_online::emit_online_binomial_update;
use super::theta_revolve::{RevolveZirHelpers, emit_select_int, ensure_revolve_helpers};

/// Allocates the direct `step_vjp(s_packed, bar_packed) -> next_bar_packed` helper.
pub(crate) fn alloc_theta_vjp_helper(
    st: &mut VjpState<'_>,
    orig_body: RegionId,
    state_orig_tys: &[ZirType],
    state_vjp_tys: &[ZirType],
    state_ty: &ZirType,
    span: Span,
) -> FuncId {
    let nd = st.config.not_diff_atom();
    let state_ctys: Vec<ZirType> = state_orig_tys
        .iter()
        .map(|t| cotan_type_for(t, st.slice_has_kinks, nd))
        .collect();
    let bar_ty = packed_tuple_type(&state_ctys);
    let name = st.fresh_helper_sym();
    let (vjp_fid, vjp_body, params) = st.builder.begin_function(
        name,
        &[
            ParamSpec::typed(None, state_ty.clone()),
            ParamSpec::typed(None, bar_ty),
        ],
        false,
        span,
    );
    st.worklist.push(RegionJob::Theta(ThetaJob::VjpStep {
        orig_rid: orig_body,
        dst_rid: vjp_body,
        s_packed_param: params[0],
        bar_packed_param: params[1],
        state_orig_tys: state_orig_tys.to_vec(),
        state_vjp_tys: state_vjp_tys.to_vec(),
    }));
    vjp_fid
}

pub(crate) struct CkptTypes<'a> {
    pub(crate) state_ty: &'a ZirType,
    pub(crate) ckpt_ty: &'a ZirType,
    pub(crate) ckpts_ty: &'a ZirType,
    pub(crate) max_slots: usize,
    pub(crate) step_hint: Option<usize>,
    pub(crate) revolve: RevolveZirHelpers,
}

/// Allocates `step_primal` + `step_vjp` helpers and emits the bounded-slot binomial checkpointing loop.
#[expect(
    clippy::too_many_arguments,
    reason = "checkpointed theta forward emitter with optional Revolve step_hint"
)]
pub(crate) fn fwd_theta_checkpointed(
    st: &mut VjpState<'_>,
    fwd: &mut FwdRegionState,
    nid: NodeId,
    orig_body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    max_slots: usize,
    step_hint: Option<usize>,
    span: Span,
) {
    let nd = st.config.not_diff_atom();
    let state_orig_tys: Vec<ZirType> = inputs.iter().map(|&v| st.orig_ty(v)).collect();
    let state_vjp_tys: Vec<ZirType> = state_orig_tys
        .iter()
        .map(|t| vjp_primal_zir_type(t, st.slice_has_kinks, nd))
        .collect();
    let state_ty = packed_tuple_type(&state_vjp_tys);
    let (step_primal_fid, step_vjp_fid) = alloc_ckpt_helpers(
        st,
        orig_body,
        &state_orig_tys,
        &state_vjp_tys,
        &state_ty,
        span,
    );
    let revolve = ensure_revolve_helpers(st, span);

    let ckpt_ty = ZirType::Tuple(vec![ZirType::Int, state_ty.clone()]);
    let ckpts_ty = ZirType::Array(Box::new(ckpt_ty.clone()));
    let cty = CkptTypes {
        state_ty: &state_ty,
        ckpt_ty: &ckpt_ty,
        ckpts_ty: &ckpts_ty,
        max_slots,
        step_hint: step_hint.filter(|&t| t >= 2),
        revolve,
    };
    let init_vals: Vec<ValueId> = inputs.iter().map(|&v| fwd.primal(v)).collect();
    let (s_init, _) = pack_tuple_values(
        &mut st.builder,
        fwd.dst_rid,
        &init_vals,
        &state_vjp_tys,
        span,
    );
    let th_outs = emit_ckpt_fwd_theta(st, fwd.dst_rid, s_init, &cty, step_primal_fid, span);

    let unpacked_s = unpack_tuple_values(
        &mut st.builder,
        fwd.dst_rid,
        th_outs[0],
        &state_vjp_tys,
        span,
    );
    for (&ov, &pv) in outputs.iter().zip(unpacked_s.iter()) {
        fwd.record_primal(st, ov, pv);
    }
    let bundle_ty = ZirType::Tuple(vec![ZirType::Int, ckpts_ty]);
    let bundle = st.builder.emit_prim_ty(
        fwd.dst_rid,
        PrimOp::TupleMake,
        &[th_outs[1], th_outs[3]],
        bundle_ty,
        span,
    );
    fwd.node_pullbacks.insert(nid, bundle);
    st.theta_infos.insert(
        nid,
        ThetaRevInfo::Checkpointed {
            max_slots,
            state_ty,
            step_primal_fid,
            step_vjp_fid,
        },
    );
    st.stats.theta_loops_checkpointed += 1;
}

fn alloc_ckpt_helpers(
    st: &mut VjpState<'_>,
    orig_body: RegionId,
    state_orig_tys: &[ZirType],
    state_vjp_tys: &[ZirType],
    state_ty: &ZirType,
    span: Span,
) -> (FuncId, FuncId) {
    let sp_name = st.fresh_helper_sym();
    let (step_primal_fid, sp_body, sp_params) = st.builder.begin_function(
        sp_name,
        &[ParamSpec::typed(None, state_ty.clone())],
        false,
        span,
    );
    st.worklist.push(RegionJob::Theta(ThetaJob::PrimalStep {
        orig_rid: orig_body,
        dst_rid: sp_body,
        packed_param: sp_params[0],
        state_orig_tys: state_orig_tys.to_vec(),
        state_vjp_tys: state_vjp_tys.to_vec(),
    }));
    let step_vjp_fid =
        alloc_theta_vjp_helper(st, orig_body, state_orig_tys, state_vjp_tys, state_ty, span);
    (step_primal_fid, step_vjp_fid)
}

fn emit_ckpt_fwd_theta(
    st: &mut VjpState<'_>,
    dst_rid: RegionId,
    s_init: ValueId,
    cty: &CkptTypes<'_>,
    step_primal_fid: FuncId,
    span: Span,
) -> Vec<ValueId> {
    let z0 = st
        .builder
        .emit_const_ty(dst_rid, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let next_save0 = if let Some(t_hint) = cty.step_hint
        && cty.max_slots >= 2
    {
        let th_v = st.builder.emit_const_ty(
            dst_rid,
            ConstVal::Int(Int::from(t_hint as i64)),
            ZirType::Int,
            span,
        );
        let c_v = st.builder.emit_const_ty(
            dst_rid,
            ConstVal::Int(Int::from(cty.max_slots as i64)),
            ZirType::Int,
            span,
        );
        st.builder.emit_apply(
            dst_rid,
            ApplyTarget::Direct(cty.revolve.delta_fn),
            &[th_v, c_v],
            &[EdgeFact::typed(ZirType::Int)],
            span,
        )[0]
    } else {
        z0
    };
    let ckpt0 = st.builder.emit_prim_ty(
        dst_rid,
        PrimOp::TupleMake,
        &[z0, s_init],
        cty.ckpt_ty.clone(),
        span,
    );
    let ckpts0 = st.builder.emit_prim_ty(
        dst_rid,
        PrimOp::ArrayMake,
        &[ckpt0],
        cty.ckpts_ty.clone(),
        span,
    );
    let fwd_body = build_ckpt_fwd_body(st, cty, step_primal_fid, span);
    st.builder.emit_theta(
        dst_rid,
        fwd_body,
        &[s_init, z0, next_save0, ckpts0],
        &[
            EdgeFact::typed(cty.state_ty.clone()),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(cty.ckpts_ty.clone()),
        ],
        span,
    )
}

fn build_ckpt_fwd_body(
    st: &mut VjpState<'_>,
    cty: &CkptTypes<'_>,
    step_primal_fid: FuncId,
    span: Span,
) -> RegionId {
    let specs = [
        ParamSpec::typed(None, cty.state_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
    ];
    let (b, bp) = st.builder.create_region(RegionKind::ThetaBody, &specs);
    let step_ret_ty = ZirType::Tuple(vec![ZirType::Bool, cty.state_ty.clone()]);
    let step_outs = st.builder.emit_apply(
        b,
        ApplyTarget::Direct(step_primal_fid),
        &[bp[0]],
        &[EdgeFact::typed(step_ret_ty)],
        span,
    );
    let pred =
        st.builder
            .emit_prim_ty(b, PrimOp::TupleGet(0), &[step_outs[0]], ZirType::Bool, span);
    let next_s = st.builder.emit_prim_ty(
        b,
        PrimOp::TupleGet(1),
        &[step_outs[0]],
        cty.state_ty.clone(),
        span,
    );
    let one = st
        .builder
        .emit_const_ty(b, ConstVal::Int(Int::one()), ZirType::Int, span);
    let next_t = st
        .builder
        .emit_prim_ty(b, PrimOp::Add, &[bp[1], one], ZirType::Int, span);

    let (next_save, next_ckpts) = if cty.max_slots <= 1 {
        (bp[2], bp[3])
    } else {
        emit_ckpt_update_if_cont(st, b, pred, &[next_t, next_s, bp[2], bp[3]], cty, span)
    };
    st.builder
        .set_region_results(b, &[pred, next_s, next_t, next_save, next_ckpts]);
    b
}

fn emit_ckpt_update_if_cont(
    st: &mut VjpState<'_>,
    parent: RegionId,
    pred: ValueId,
    fwd_args: &[ValueId; 4],
    cty: &CkptTypes<'_>,
    span: Span,
) -> (ValueId, ValueId) {
    let g_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.state_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, cty.ckpts_ty.clone()),
    ];
    let out_facts = [
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(cty.ckpts_ty.clone()),
    ];
    let (br_skip, sp) = st.builder.create_region(RegionKind::GammaBranch, &g_specs);
    st.builder.set_region_results(br_skip, &[sp[2], sp[3]]);

    let (br_do, dp) = st.builder.create_region(RegionKind::GammaBranch, &g_specs);
    let do_outs = if let Some(t_hint) = cty.step_hint {
        let th_v = st.builder.emit_const_ty(
            br_do,
            ConstVal::Int(Int::from(t_hint as i64)),
            ZirType::Int,
            span,
        );
        let in_hint =
            st.builder
                .emit_prim_ty(br_do, PrimOp::Lt, &[dp[0], th_v], ZirType::Bool, span);
        let br_online = build_online_step_branch(st, &g_specs, cty, span);
        let br_hint = build_hint_step_branch(st, &g_specs, &out_facts, t_hint, cty, span);
        st.builder
            .emit_gamma(br_do, in_hint, &dp, &[br_online, br_hint], &out_facts, span)
    } else {
        let nc = emit_online_binomial_update(st, br_do, dp[0], dp[1], dp[3], cty, span);
        vec![dp[2], nc]
    };
    st.builder.set_region_results(br_do, &do_outs);

    let outs = st
        .builder
        .emit_gamma(parent, pred, fwd_args, &[br_skip, br_do], &out_facts, span);
    (outs[0], outs[1])
}

fn build_hint_step_branch(
    st: &mut VjpState<'_>,
    g_specs: &[ParamSpec; 4],
    out_facts: &[EdgeFact; 2],
    t_hint: usize,
    cty: &CkptTypes<'_>,
    span: Span,
) -> RegionId {
    let (br, p) = st.builder.create_region(RegionKind::GammaBranch, g_specs);
    let is_target = st
        .builder
        .emit_prim_ty(br, PrimOp::Eq, &[p[0], p[2]], ZirType::Bool, span);
    let len = st
        .builder
        .emit_prim_ty(br, PrimOp::ArrayLen, &[p[3]], ZirType::Int, span);
    let cap = st.builder.emit_const_ty(
        br,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let has_room = st
        .builder
        .emit_prim_ty(br, PrimOp::Lt, &[len, cap], ZirType::Bool, span);
    let do_save =
        st.builder
            .emit_prim_ty(br, PrimOp::And, &[is_target, has_room], ZirType::Bool, span);

    let (br_no, np) = st.builder.create_region(RegionKind::GammaBranch, g_specs);
    st.builder.set_region_results(br_no, &[np[2], np[3]]);
    let br_yes = build_hint_save_push_branch(st, g_specs, t_hint, cty, span);

    let outs = st
        .builder
        .emit_gamma(br, do_save, &p, &[br_no, br_yes], out_facts, span);
    st.builder.set_region_results(br, &outs);
    br
}

fn build_hint_save_push_branch(
    st: &mut VjpState<'_>,
    g_specs: &[ParamSpec; 4],
    t_hint: usize,
    cty: &CkptTypes<'_>,
    span: Span,
) -> RegionId {
    let (br_yes, yp) = st.builder.create_region(RegionKind::GammaBranch, g_specs);
    let entry = st.builder.emit_prim_ty(
        br_yes,
        PrimOp::TupleMake,
        &[yp[0], yp[1]],
        cty.ckpt_ty.clone(),
        span,
    );
    let pushed = st.builder.emit_prim_ty(
        br_yes,
        PrimOp::ArrayPush,
        &[yp[3], entry],
        cty.ckpts_ty.clone(),
        span,
    );
    let new_len = st
        .builder
        .emit_prim_ty(br_yes, PrimOp::ArrayLen, &[pushed], ZirType::Int, span);
    let cap_y = st.builder.emit_const_ty(
        br_yes,
        ConstVal::Int(Int::from(cty.max_slots as i64)),
        ZirType::Int,
        span,
    );
    let th_y = st.builder.emit_const_ty(
        br_yes,
        ConstVal::Int(Int::from(t_hint as i64)),
        ZirType::Int,
        span,
    );
    let k1 = st
        .builder
        .emit_const_ty(br_yes, ConstVal::Int(Int::one()), ZirType::Int, span);
    let free = st
        .builder
        .emit_prim_ty(br_yes, PrimOp::Sub, &[cap_y, new_len], ZirType::Int, span);
    let free_p1 = st
        .builder
        .emit_prim_ty(br_yes, PrimOp::Add, &[free, k1], ZirType::Int, span);
    let rem = st
        .builder
        .emit_prim_ty(br_yes, PrimOp::Sub, &[th_y, yp[0]], ZirType::Int, span);
    let has_more =
        st.builder
            .emit_prim_ty(br_yes, PrimOp::Lt, &[new_len, cap_y], ZirType::Bool, span);
    let delta = st.builder.emit_apply(
        br_yes,
        ApplyTarget::Direct(cty.revolve.delta_fn),
        &[rem, free_p1],
        &[EdgeFact::typed(ZirType::Int)],
        span,
    )[0];
    let cand_next =
        st.builder
            .emit_prim_ty(br_yes, PrimOp::Add, &[yp[0], delta], ZirType::Int, span);
    let next_save = emit_select_int(st, br_yes, has_more, cand_next, th_y, span);
    st.builder.set_region_results(br_yes, &[next_save, pushed]);
    br_yes
}

fn build_online_step_branch(
    st: &mut VjpState<'_>,
    g_specs: &[ParamSpec; 4],
    cty: &CkptTypes<'_>,
    span: Span,
) -> RegionId {
    let (br, p) = st.builder.create_region(RegionKind::GammaBranch, g_specs);
    let nc = emit_online_binomial_update(st, br, p[0], p[1], p[3], cty, span);
    st.builder.set_region_results(br, &[p[2], nc]);
    br
}
